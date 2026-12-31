import OMAStatements.S_mo_280585

-- Reduction mo-280585.R1 of Artin representations appearing in Mordell-Weil groups of elliptic curves
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_280585_R1

open scoped Classical TensorProduct
open OMA.S_mo_280585 WeierstrassCurve.Affine

/- For each cyclic extension of degree greater than two, seek a single point of infinite
order whose traces to all proper subfields vanish. Its orbit will detect every faithful
complex character of this cyclic group. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    IsCyclic (K ≃ₐ[ℚ] K) → (∃ g : K ≃ₐ[ℚ] K, g * g ≠ 1) →
      ∃ E : WeierstrassCurve ℚ, E.IsElliptic ∧
        ∃ P : (E.baseChange K).toAffine.Point, ¬ IsOfFinAddOrder P ∧
          ∀ N : Subgroup (K ≃ₐ[ℚ] K), N ≠ ⊥ →
            ∑ n : N, Point.map (W' := E.toAffine) n.val.toAlgHom P = 0

/- In the noncommutative case only groups with cyclic center are needed. Test integral
class functions which are symmetric under inversion and have zero sum on every coset
of every nontrivial normal subgroup. The curve and point may depend on the weights. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    (∃ a b : K ≃ₐ[ℚ] K, a * b ≠ b * a) → IsCyclic (Subgroup.center (K ≃ₐ[ℚ] K)) →
    ∀ w : (K ≃ₐ[ℚ] K) → ℤ, 0 < w 1 → (∀ g, |w g| ≤ w 1) →
      (∀ g, w g⁻¹ = w g) →
      (∀ g h, w (g * h) = w (h * g)) →
      (∀ N : Subgroup (K ≃ₐ[ℚ] K), N.Normal → N ≠ ⊥ →
        ∀ g : K ≃ₐ[ℚ] K, ∑ n : N, w (g * n) = 0) →
      ∃ E : WeierstrassCurve ℚ, E.IsElliptic ∧
        ∃ P : (E.baseChange K).toAffine.Point,
          ¬ IsOfFinAddOrder (∑ g : K ≃ₐ[ℚ] K, w g • Point.map (W' := E.toAffine) g.toAlgHom P)

variable {K : Type*} [Field K] [NumberField K]

/- The trivial and quadratic characters are handled unconditionally. On the twist
y² = x³ + 3d²x, doubling changes the scaled x-coordinate r = x/d to
(r² - 3)² / (4r(r² + 3)). Its 2-adic norm grows strictly when it starts above one. -/
lemma norm_four : padicNorm 2 4 = 1 / 4 := by
  have h : padicNorm 2 2 = 1 / 2 := by
    simpa only [Nat.cast_ofNat, one_div] using padicNorm.padicNorm_p_of_prime (p := 2)
  rw [show (4 : ℚ) = 2 * 2 by norm_num, padicNorm.mul, h]
  norm_num

lemma grow (r : ℚ) (hr : 1 < padicNorm 2 r) :
    r ≠ 0 ∧ r ^ 2 + 3 ≠ 0 ∧
    padicNorm 2 r < padicNorm 2 ((r ^ 2 - 3) ^ 2 / (4 * r * (r ^ 2 + 3))) := by
  have hp : 0 < padicNorm 2 r := by linarith
  have h3 : padicNorm 2 3 ≤ 1 := by
    simpa using (padicNorm.of_nat (p := 2) 3)
  have h : padicNorm 2 3 < padicNorm 2 (r ^ 2) := by
    rw [sq, padicNorm.mul]
    nlinarith
  have he := (padicNorm.add_eq_max_of_ne h.ne').trans (max_eq_left h.le)
  have h' : padicNorm 2 (-3) < padicNorm 2 (r ^ 2) := by rwa [padicNorm.neg]
  have he' := (padicNorm.add_eq_max_of_ne h'.ne').trans (max_eq_left h'.le)
  refine ⟨fun e => ?_, fun e => ?_, ?_⟩
  · rw [e, padicNorm.zero] at hr
    norm_num at hr
  · rw [e, padicNorm.zero, sq, padicNorm.mul] at he
    nlinarith
  · rw [padicNorm.div, sq (r ^ 2 - 3), padicNorm.mul, sub_eq_add_neg, he',
      padicNorm.mul, padicNorm.mul, norm_four, he, sq, padicNorm.mul]
    field_simp
    norm_num

set_option maxHeartbeats 800000 in
lemma double_scaled (W : WeierstrassCurve.Affine K) (D : K) (hD : D ≠ 0)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (h4 : W.a₄ = 3 * D ^ 2)
    (h6 : W.a₆ = 0) (r : ℚ) (hr : r ≠ 0) (hr' : r ^ 2 + 3 ≠ 0)
    (y : K) (hy : W.Nonsingular (D * r) y) :
    ∃ (z : K) (hz : W.Nonsingular (D * ↑((r ^ 2 - 3) ^ 2 / (4 * r * (r ^ 2 + 3)) : ℚ)) z),
      Point.some _ _ hy + Point.some _ _ hy = Point.some _ _ hz := by
  have eqn := (W.equation_iff _ _).mp ((W.nonsingular_iff _ _).mp hy).1
  simp only [h1, h2, h3, h4, h6, zero_mul, add_zero] at eqn
  have eq : y ^ 2 = D ^ 3 * (r : K) * ((r : K) ^ 2 + 3) := by rw [eqn]; ring
  have hR : (r : K) ≠ 0 := by exact_mod_cast hr
  have hR' : (r : K) ^ 2 + 3 ≠ 0 := by exact_mod_cast hr'
  have hn : y ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : 2 ≠ 0)] at eq
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hD) hR) hR') eq.symm
  have hne : y ≠ W.negY (D * r) y := by
    simp only [negY, h1, h3, zero_mul, sub_zero]
    intro e
    apply hn
    linear_combination e/2
  have ha : ¬ (D * (r : K) = D * r ∧ y = W.negY (D * r) y) := fun h => hne h.2
  have hx : W.addX (D * r) (D * r) (W.slope (D * r) (D * r) y y) =
      D * ↑((r ^ 2 - 3) ^ 2 / (4 * r * (r ^ 2 + 3)) : ℚ) := by
    rw [slope_of_Y_ne rfl hne]
    simp only [addX, negY, h1, h2, h3, h4, zero_mul, mul_zero, sub_zero, add_zero,
      sub_neg_eq_add, ← two_mul, div_pow, mul_pow, eq]
    push_cast
    field_simp
    ring
  rw [Point.add_some ha, ← hx]
  exact ⟨_, _, rfl⟩

lemma scaled_infinite (W : WeierstrassCurve.Affine K) (D : K) (hD : D ≠ 0)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (h4 : W.a₄ = 3 * D ^ 2)
    (h6 : W.a₆ = 0) (y : K) (hy : W.Nonsingular (D * ↑(1 / 4 : ℚ)) y) :
    ¬ IsOfFinAddOrder (Point.some _ _ hy) := by
  intro ht
  let S := AddSubgroup.zmultiples (Point.some _ _ hy)
  let T : Set ℚ := {r | ∃ (z : K) (h : W.Nonsingular (D * r) z), Point.some _ _ h ∈ S}
  have h0 : (1 / 4:ℚ) ∈ T := ⟨y, hy, AddSubgroup.mem_zmultiples _⟩
  let X : W.Point → K := fun P => match P with
    | .zero => 0
    | .some x _ _ => x
  have hi : Function.Injective (fun r : ℚ => D * (r : K)) :=
    fun _ _ h => Rat.cast_injective (mul_left_cancel₀ hD h)
  have hf : T.Finite := by
    apply Set.Finite.subset ((ht.finite_zmultiples.image X).preimage hi.injOn)
    rintro r ⟨z, hz, hm⟩
    exact ⟨Point.some _ _ hz, hm, rfl⟩
  obtain ⟨r, hr, hm⟩ := T.exists_max_image (padicNorm 2) hf ⟨_, h0⟩
  have hr' : 1 < padicNorm 2 r := by
    apply lt_of_lt_of_le _ (hm _ h0)
    rw [padicNorm.div, padicNorm.one, norm_four]
    norm_num
  obtain ⟨ha, hb, hl⟩ := grow r hr'
  obtain ⟨z, hz, hmem⟩ := hr
  obtain ⟨z', hz', he⟩ := double_scaled W D hD h1 h2 h3 h4 h6 r ha hb z hz
  exact hl.not_ge (hm _ ⟨z', hz', he ▸ S.add_mem hmem hmem⟩)

-- For b² = d the point (d/4, 7db/8) transforms by the same signs as b.

set_option maxHeartbeats 800000 in
lemma sign_curve (b : K) (hb : b ≠ 0) (d : ℚ) (hd : (d : K) = b ^ 2)
    (s : (K ≃ₐ[ℚ] K) → ℤ) (hs : ∀ g, s g = 1 ∨ s g = -1)
    (he : ∀ g, g b = s g • b) :
    ∃ E : WeierstrassCurve ℚ, E.IsElliptic ∧
      ∃ P : (E.baseChange K).toAffine.Point, ¬ IsOfFinAddOrder P ∧
        ∀ g : K ≃ₐ[ℚ] K, Point.map (W' := E.toAffine) g.toAlgHom P = s g • P := by
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, 3 * d ^ 2, 0⟩
  have hdK : (d : K) ≠ 0 := hd.symm ▸ pow_ne_zero 2 hb
  have hdQ : d ≠ 0 := by exact_mod_cast hdK
  have hE : E.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, E]
    simp [hdQ]
  let W := (E.baseChange K).toAffine
  have h1 : W.a₁ = 0 := map_zero (algebraMap ℚ K)
  have h2 : W.a₂ = 0 := map_zero (algebraMap ℚ K)
  have h3 : W.a₃ = 0 := map_zero (algebraMap ℚ K)
  have h4 : W.a₄ = 3 * (d : K) ^ 2 := by
    change algebraMap ℚ K (3 * d ^ 2) = _
    simp
  have h6 : W.a₆ = 0 := map_zero (algebraMap ℚ K)
  let y := 7 * (d : K) * b / 8
  have hy : W.Nonsingular ((d : K) * ↑(1 / 4 : ℚ)) y := by
    rw [nonsingular_iff, equation_iff]
    simp only [h1, h2, h3, h4, h6, zero_mul, add_zero, sub_zero]
    constructor
    · dsimp [y]
      push_cast
      rw [hd]
      ring
    · right
      intro e
      have h0 : y = 0 := by linear_combination e/2
      exact (show y ≠ 0 by dsimp [y]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hdK) hb) (by norm_num)) h0
  refine ⟨E, hE, Point.some _ _ hy, scaled_infinite W d hdK h1 h2 h3 h4 h6 y hy, ?_⟩
  intro g
  rw [Point.map_some]
  have eg := he g
  rcases hs g with H|H
  · rw [H, one_smul] at eg ⊢
    rw [Point.some.injEq]
    simp [y, eg, map_ofNat]
  · rw [H, neg_one_zsmul] at eg ⊢
    rw [Point.neg_some, Point.some.injEq]
    change _ ∧ _ = W.negY _ y
    simp [y, eg, negY, h1, h3, map_ofNat, neg_div]

-- Independence of the field embeddings gives an eigenvector whose square is rational.
lemma sign_element [IsGalois ℚ K] (s : (K ≃ₐ[ℚ] K) → ℤ)
    (hs : ∀ g, s g = 1 ∨ s g = -1) (hm : ∀ g h, s (g * h) = s g * s h) :
    ∃ (b : K), b ≠ 0 ∧ (∃ d : ℚ, (d : K) = b ^ 2) ∧ ∀ g, g b = s g • b := by
  have li := (linearIndependent_algHom_toLinearMap ℚ K K).comp
    (fun g : K ≃ₐ[ℚ] K => g.toAlgHom) AlgEquiv.coe_toAlgHom_injective
  have ex : ∃ x : K, ∑ g : K ≃ₐ[ℚ] K, s g • g x ≠ 0 := by
    by_contra! h
    have he : ∑ g : K ≃ₐ[ℚ] K, (s g : K) • g.toAlgHom.toLinearMap = 0 := by
      ext x
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
        AlgEquiv.coe_toAlgHom, LinearMap.zero_apply, zsmul_eq_mul, smul_eq_mul] using h x
    have h0 := Fintype.linearIndependent_iff.mp li (fun g => (s g : K)) he 1
    rcases hs 1 with h1|h1 <;> simp [h1] at h0
  obtain ⟨x, hx⟩ := ex
  let b := ∑ g : K ≃ₐ[ℚ] K, s g • g x
  have hb (g : K ≃ₐ[ℚ] K) : g b = s g • b := by
    dsimp [b]
    rw [map_sum, Finset.smul_sum]
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro h
    rw [map_zsmul]
    change s h • (g * h) x = s g • s (g * h) • (g * h) x
    rw [hm]
    rcases hs g with e|e <;> simp [e]
  refine ⟨b, hx, ?_, hb⟩
  have hfix : b ^ 2 ∈ (⊥ : IntermediateField ℚ K) := by
    apply (IsGalois.mem_bot_iff_fixed _).mpr
    intro g
    rw [map_pow, hb]
    rcases hs g with e|e <;> simp [e]
  simpa only [IntermediateField.mem_bot, Set.mem_range, eq_ratCast] using hfix

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]

lemma signs_of_squares (ρ : Representation ℂ G V) [ρ.IsIrreducible] [Nontrivial V]
    (h : ∀ g, ρ g * ρ g = 1) :
    ∃ s : G → ℤ, (∀ g, s g = 1 ∨ s g = -1) ∧
      (∀ g k, s (g * k) = s g * s k) ∧ ∀ g v, ρ g v = s g • v := by
  have invEq (g : G) : ρ g⁻¹ = ρ g :=
    calc
      ρ g⁻¹ = ρ g⁻¹ * (ρ g * ρ g) := by rw [h, mul_one]
      _ = ρ g := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hc (g k : G) : ρ g * ρ k = ρ k * ρ g := by
    rw [← map_mul, ← invEq (g * k), mul_inv_rev, map_mul, invEq, invEq]
  have alt (g : G) : ∃ n : ℤ, (n = 1 ∨ n = -1) ∧ ∀ v, ρ g v = n • v := by
    let f : ρ.IntertwiningMap ρ := ⟨ρ g - 1, fun k => by
      change (ρ g - 1) * ρ k = ρ k * (ρ g - 1)
      rw [sub_mul, mul_sub, one_mul, mul_one, hc]⟩
    rcases Representation.IsIrreducible.injective_or_eq_zero f with hi|hz
    · refine ⟨-1, Or.inr rfl, fun v => ?_⟩
      rw [neg_one_zsmul, ← add_eq_zero_iff_eq_neg]
      apply hi
      rw [map_zero]
      change (ρ g) (ρ g v + v) - (ρ g v + v) = 0
      rw [map_add, ← Module.End.mul_apply, h, Module.End.one_apply, add_comm, sub_self]
    · refine ⟨1, Or.inl rfl, fun v => ?_⟩
      rw [one_smul, ← sub_eq_zero]
      exact congrArg (fun F : ρ.IntertwiningMap ρ => F v) hz
  choose s hs he using alt
  refine ⟨s, hs, ?_, he⟩
  intro g k
  obtain ⟨v, hv⟩ := exists_ne (0:V)
  have eq := he (g * k) v
  rw [map_mul, Module.End.mul_apply, he g, he k, ← mul_smul] at eq
  rw [← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ] at eq
  exact Int.cast_injective (α := ℂ) (smul_left_injective ℂ hv eq.symm)

/- Pass to the field fixed by the kernel. The finite basis allows a model in Type,
so neither arithmetic hypothesis needs to quantify over universes. -/
lemma descend {U : Type*} [Group U] (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible]
    (q : G →* U) (hq : Function.Surjective q) (hk : q.ker = MonoidHom.ker ρ) :
    ∃ σ : Representation ℂ U V, Function.Injective σ ∧ σ.IsIrreducible ∧
      ∀ g, σ (q g) = ρ g := by
  choose j hj using hq
  have he (x y : G) : ρ x = ρ y ↔ q x = q y := by
    rw [MonoidHom.eq_iff, MonoidHom.eq_iff (f := q), hk]
  let σ : Representation ℂ U V := {
    toFun := fun u => ρ (j u)
    map_one' := by rw [← map_one ρ]; exact (he _ _).mpr (by rw [hj, map_one])
    map_mul' := fun a b => by rw [← map_mul]; exact (he _ _).mpr (by rw [hj, map_mul, hj, hj]) }
  have comm (g : G) : σ (q g) = ρ g := (he _ _).mpr (hj _)
  refine ⟨σ, fun a b hab => ?_, ?_, comm⟩
  · simpa only [hj] using (he (j a) (j b)).mp hab
  have : Nontrivial (Subrepresentation ρ) := ((isSimpleOrder_iff _).mp hρ).1
  apply (isSimpleOrder_iff _).mpr
  constructor
  · refine ⟨⊥, ⊤, fun h => bot_ne_top (α := Subrepresentation ρ) ?_⟩
    exact Subrepresentation.ext (congrArg (fun W : Subrepresentation σ => W.toSubmodule) h)
  intro W
  let W' : Subrepresentation ρ := ⟨W.toSubmodule, fun g _ hv => by
    rw [← comm]; exact W.apply_mem_toSubmodule _ hv⟩
  rcases eq_bot_or_eq_top W' with h|h
  · exact Or.inl (Subrepresentation.ext (congrArg (fun W : Subrepresentation ρ => W.toSubmodule) h))
  · exact Or.inr (Subrepresentation.ext (congrArg (fun W : Subrepresentation ρ => W.toSubmodule) h))

lemma nontrivial_rep (ρ : Representation ℂ G V) [h : ρ.IsIrreducible] : Nontrivial V := by
  have : Nontrivial (Subrepresentation ρ) := ((isSimpleOrder_iff _).mp h).1
  by_contra! ha
  exact bot_ne_top (α := Subrepresentation ρ) (Subrepresentation.ext (Subsingleton.elim _ _))
lemma small_model [IsGalois ℚ K] : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L),
    Nonempty (L ≃ₐ[ℚ] K) := by
  have : Small.{0} K := small_of_injective (Module.finBasis ℚ K).equivFun.injective
  let T := Shrink.{0} K
  let e : T ≃ₐ[ℚ] K := Shrink.algEquiv ℚ K
  have : CharZero T := charZero_of_injective_algebraMap (algebraMap ℚ T).injective
  have : NumberField T := {
    to_charZero := inferInstance
    to_finiteDimensional := FiniteDimensional.of_injective e.toLinearMap e.injective }
  have : IsGalois ℚ T := IsGalois.of_equiv_equiv (F := ℚ) (E := K)
    (f := RingEquiv.refl ℚ) (g := e.symm.toRingEquiv)
    (by apply RingHom.ext; intro x; exact (e.symm.commutes x).symm)
  exact ⟨T, inferInstance, inferInstance, inferInstance, ⟨e⟩⟩

lemma small_galois_quotient [IsGalois ℚ K] (H : Subgroup (K ≃ₐ[ℚ] K)) [H.Normal] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (i : L →ₐ[ℚ] K) (q : (K ≃ₐ[ℚ] K) →* (L ≃ₐ[ℚ] L)),
      Function.Surjective q ∧ q.ker = H ∧ ∀ g x, i (q g x) = g (i x) := by
  let T := IntermediateField.fixedField H
  have : NumberField T := NumberField.of_module_finite ℚ T
  have : IsGalois ℚ T := IsGalois.of_fixedField_normal_subgroup H
  obtain ⟨L, f, n, a, ⟨e⟩⟩ := small_model (K := T)
  let r : (K ≃ₐ[ℚ] K) →* (T ≃ₐ[ℚ] T) := AlgEquiv.restrictNormalHom T
  let q := e.symm.autCongr.toMonoidHom.comp r
  refine ⟨L, f, n, a, T.val.comp e.toAlgHom, q, ?_, ?_, ?_⟩
  · exact e.symm.autCongr.surjective.comp (AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := T) K)
  · have hr : r.ker = H := T.restrictNormalHom_ker.trans
      (IntermediateField.fixingSubgroup_fixedField H)
    rw [← hr]
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    change e.symm.autCongr (r g) = 1 ↔ r g = 1
    rw [← e.symm.autCongr.map_one, e.symm.autCongr.injective.eq_iff]
  · intro g x
    change T.val (e (e.symm (r g (e x)))) = g (T.val (e x))
    rw [e.apply_symm_apply]
    exact AlgEquiv.restrictNormal_commutes g T (e x)

-- Flatness over the integers preserves injectivity after extending the scalars.
lemma lift_occurrence {L : Type} [Field L] [NumberField L]
    (i : L →ₐ[ℚ] K) (q : (K ≃ₐ[ℚ] K) →* (L ≃ₐ[ℚ] L))
    (comm : ∀ g x, i (q g x) = g (i x))
    (ρ : Representation ℂ (K ≃ₐ[ℚ] K) V) (σ : Representation ℂ (L ≃ₐ[ℚ] L) V)
    (he : ∀ g, σ (q g) = ρ g)
    (E : WeierstrassCurve ℚ) (f : V →ₗ[ℂ] mordellWeil E L)
    (hf : Function.Injective f) (h : ∀ g v, f (σ g v) = galoisAction E g (f v)) :
    ∃ k : V →ₗ[ℂ] mordellWeil E K, Function.Injective k ∧
        ∀ g v, k (ρ g v) = galoisAction E g (k v) := by
  let j := (Point.map (W' := E.toAffine) i).toIntLinearMap
  have hj : Function.Injective j := Point.map_injective i
  let J : mordellWeil E L →ₗ[ℂ] mordellWeil E K := j.baseChange ℂ
  have hJ : Function.Injective J := Module.Flat.lTensor_preserves_injective_linearMap j hj
  have hcomm (g : K ≃ₐ[ℚ] K) (x : mordellWeil E L) :
      J (galoisAction E (q g) x) = galoisAction E g (J x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul z P =>
      change z ⊗ₜ[ℤ] (Point.map (W' := E.toAffine) i
        (Point.map (W' := E.toAffine) (q g).toAlgHom P)) = z ⊗ₜ[ℤ]
          (Point.map (W' := E.toAffine) g.toAlgHom (Point.map (W' := E.toAffine) i P))
      congr 1
      cases P with
      | zero => rfl
      | some x y hxy =>
        simp only [Point.map_some, AlgEquiv.coe_toAlgHom, comm]
  refine ⟨J.comp f, hJ.comp hf, fun g v => ?_⟩
  simp only [LinearMap.comp_apply, ← he, h, hcomm]

/- Average a rank-one map over the group. One nonzero value suffices because the
kernel of the resulting intertwiner is a subrepresentation. -/
lemma orbit_mul (E : WeierstrassCurve ℚ) (g h : K ≃ₐ[ℚ] K)
    (P : (E.baseChange K).toAffine.Point) :
    galoisAction E g ((1 : ℂ) ⊗ₜ[ℤ] Point.map (W' := E.toAffine) h.toAlgHom P) =
    (1 : ℂ) ⊗ₜ[ℤ] Point.map (W' := E.toAffine) (g * h).toAlgHom P := by
  cases P <;> rfl

lemma orbit_embedding (ρ : Representation ℂ (K ≃ₐ[ℚ] K) V) [ρ.IsIrreducible]
    (E : WeierstrassCurve ℚ) (P : (E.baseChange K).toAffine.Point)
    (L : V →ₗ[ℂ] ℂ) (v : V)
    (hn : ∑ g : K ≃ₐ[ℚ] K, L (ρ g⁻¹ v) • ((1 : ℂ) ⊗ₜ[ℤ]
      Point.map (W' := E.toAffine) g.toAlgHom P) ≠ 0) :
    ∃ f : V →ₗ[ℂ] mordellWeil E K, Function.Injective f ∧
      ∀ g v, f (ρ g v) = galoisAction E g (f v) := by
  let A : Representation ℂ (K ≃ₐ[ℚ] K) (mordellWeil E K) := {
    toFun := galoisAction E
    map_one' := by
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul z Q => cases Q <;> rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    map_mul' := by
      intro g h
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul z Q => cases Q <;> rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy] }
  let f : V →ₗ[ℂ] mordellWeil E K :=
    ∑ g : K ≃ₐ[ℚ] K, (L.comp (ρ g⁻¹)).smulRight
      ((1 : ℂ) ⊗ₜ[ℤ] Point.map (W' := E.toAffine) g.toAlgHom P)
  have hf (h : K ≃ₐ[ℚ] K) (w : V) : f (ρ h w) = galoisAction E h (f w) := by
    simp only [f, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
      map_sum, map_smul, orbit_mul]
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft h)
    intro g
    change _ = L (ρ (h * g)⁻¹ (ρ h w)) • _
    simp only [mul_inv_rev, ← Module.End.mul_apply, ← map_mul,
      mul_assoc, inv_mul_cancel, mul_one]
    rfl
  let F : ρ.IntertwiningMap A := ⟨f, fun h => LinearMap.ext (hf h)⟩
  refine ⟨f, ?_, hf⟩
  apply (Representation.IsIrreducible.injective_or_eq_zero F).resolve_right
  intro hz
  apply hn
  have H : f v = 0 := congrArg (fun k : ρ.IntertwiningMap A => k v) hz
  simpa only [f, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply] using H

/- A point of infinite order can be detected by an additive functional to the rationals.
The extension uses divisibility, so finite generation is unnecessary. -/
lemma get_dual {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    (v : W) (hv : v ≠ 0) : ∃ L : W →ₗ[k] k, L v = 1 := by
  have h : LinearMap.ker (LinearMap.toSpanSingleton k W v) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    exact (smul_eq_zero.mp (show a • v = 0 from ha)).resolve_right hv
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ h
  exact ⟨L, by simpa using LinearMap.congr_fun hL 1⟩

lemma rational_detector {M : Type*} [AddCommGroup M] (u : M)
    (hu : ¬ IsOfFinAddOrder u) : ∃ p : M →ₗ[ℤ] ℚ, p u = 1 := by
  have hinj : Function.Injective (LinearMap.toSpanSingleton ℤ M u) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro n hn
    by_contra h
    exact hu (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨n, h, hn⟩)
  obtain ⟨p, hp⟩ := (Module.Baer.of_divisible ℚ).extension_property _
    hinj (Int.castAddHom ℚ).toIntLinearMap
  exact ⟨p, by simpa using LinearMap.congr_fun hp 1⟩

lemma coefficient_test {M G : Type*} [AddCommGroup M] [Fintype G]
    (p : M →ₗ[ℤ] ℚ) (t : ℂ →ₗ[ℚ] ℚ) (a : G → ℂ) (Q : G → M)
    (h : ∑ g, p (Q g) * t (a g) ≠ 0) :
    ∑ g, a g • ((1 : ℂ) ⊗ₜ[ℤ] Q g) ≠ 0 := by
  intro he
  let B : ℂ →ₗ[ℤ] M →ₗ[ℤ] ℚ := (LinearMap.mul ℤ ℚ).flip.comp
    (t.restrictScalars ℤ) |>.compl₂ p
  have e := congrArg (TensorProduct.lift B) he
  apply h
  rw [map_sum, map_zero] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro i _
  change p (Q i) * t (a i) = p (Q i) * t (a i * 1)
  rw [mul_one]

lemma signs_realized [IsGalois ℚ K] (ρ : Representation ℂ (K ≃ₐ[ℚ] K) V)
    [ρ.IsIrreducible] (h : ∀ g, ρ g * ρ g = 1) :
    ∃ E : WeierstrassCurve ℚ, E.IsElliptic ∧
      ∃ f : V →ₗ[ℂ] mordellWeil E K, Function.Injective f ∧
        ∀ g v, f (ρ g v) = galoisAction E g (f v) := by
  have := nontrivial_rep ρ
  obtain ⟨s, hs, hm, he⟩ := signs_of_squares ρ h
  obtain ⟨b, hb, ⟨d, hd⟩, hb'⟩ := sign_element s hs hm
  obtain ⟨E, hE, P, hP, hg⟩ := sign_curve b hb d hd s hs hb'
  obtain ⟨v, hv⟩ := exists_ne (0:V)
  obtain ⟨L, hL⟩ := get_dual (k := ℂ) v hv
  obtain ⟨t, ht⟩ := get_dual (k := ℚ) (1:ℂ) one_ne_zero
  obtain ⟨p, hp⟩ := rational_detector P hP
  refine ⟨E, hE, orbit_embedding ρ E P L v (coefficient_test p t _ _ ?_)⟩
  have e (g : K ≃ₐ[ℚ] K) : ρ g⁻¹ = ρ g := by
    calc
      ρ g⁻¹ = ρ g⁻¹ * (ρ g * ρ g) := by rw [h, mul_one]
      _ = ρ g := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have z (g : K ≃ₐ[ℚ] K) :
      p (Point.map (W' := E.toAffine) g.toAlgHom P) * t (L (ρ g⁻¹ v)) = 1 := by
    rw [e, he, hg]
    rcases hs g with hs'|hs' <;> simp [hs', hp, hL, ht]
  simp only [z, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact_mod_cast Fintype.card_ne_zero

-- On a central subgroup every operator is scalar by the eigenspace argument.
lemma scalar_on_center [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    [ρ.IsIrreducible] (hi : Function.Injective ρ)
    {U : Type*} [Group U] (e : U →* G) (he' : Function.Injective e)
    (hc : ∀ (a : U) (b : G), e a * b = b * e a) :
    ∃ χ : U →* ℂ, Function.Injective χ ∧ ∀ g v, ρ (e g)⁻¹ v = χ g • v := by
  have := nontrivial_rep ρ
  have hex (g : U) : ∃ c : ℂ, ∀ v, ρ (e g)⁻¹ v = c • v := by
    obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue (ρ (e g)⁻¹)
    obtain ⟨x, hx⟩ := hc'.exists_hasEigenvector
    let f : ρ.IntertwiningMap ρ := ⟨ρ (e g)⁻¹ - c • (1 : Module.End ℂ V), fun k => by
      ext w
      change ρ (e g)⁻¹ (ρ k w) - c • ρ k w = ρ k (ρ (e g)⁻¹ w - c • w)
      rw [map_sub, map_smul, ← Module.End.mul_apply, ← Module.End.mul_apply,
        ← map_mul, ← map_mul, ← map_inv, hc]⟩
    rcases Representation.IsIrreducible.injective_or_eq_zero f with hj|hz
    · exact (hx.2 (hj (by rw [map_zero]; exact sub_eq_zero.mpr hx.apply_eq_smul))).elim
    · exact ⟨c, fun v => sub_eq_zero.mp (congrArg (fun F : ρ.IntertwiningMap ρ => F v) hz)⟩
  choose c he using hex
  obtain ⟨v, hv⟩ := exists_ne (0:V)
  let χ : U →* ℂ := {
    toFun := c
    map_one' := by
      apply smul_left_injective ℂ hv
      dsimp only
      rw [← he, map_one, inv_one, map_one, Module.End.one_apply, one_smul]
    map_mul' := fun a b => by
      apply smul_left_injective ℂ hv
      dsimp only
      have eq : (e b)⁻¹ * (e a)⁻¹ = (e a)⁻¹ * (e b)⁻¹ := by rw [← map_inv, hc]
      rw [← he, map_mul, mul_inv_rev, eq, map_mul, Module.End.mul_apply, he a, he b, mul_smul] }
  refine ⟨χ, fun a b hab => ?_, he⟩
  change c a = c b at hab
  apply he'
  apply inv_injective
  apply hi
  ext w
  rw [he, he, hab]

lemma scalar_character [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    [ρ.IsIrreducible] (hi : Function.Injective ρ)
    (hc : ∀ a b : G, a * b = b * a) :
    ∃ χ : G →* ℂ, Function.Injective χ ∧ ∀ g v, ρ g⁻¹ v = χ g • v :=
  scalar_on_center ρ hi (MonoidHom.id G) Function.injective_id hc

lemma cyclic_center [Finite G] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    [ρ.IsIrreducible] (hi : Function.Injective ρ) : IsCyclic (Subgroup.center G) := by
  obtain ⟨χ, hχ, _⟩ := scalar_on_center ρ hi (Subgroup.center G).subtype
    Subtype.val_injective (fun a b => (Subgroup.mem_center_iff.mp a.property b).symm)
  exact isCyclic_of_injective_ringHom χ hχ

lemma transfer_vanishing [Fintype G] (χ ψ : G →* ℂ)
    (hχ : Function.Injective χ) (hψ : Function.Injective ψ)
    (a : G → ℚ) (h : ∑ g, (a g : ℂ) * χ g = 0) :
    ∑ g, (a g : ℂ) * ψ g = 0 := by
  have := isCyclic_of_injective_ringHom χ hχ
  obtain ⟨z, hz⟩ := IsCyclic.exists_monoid_generator (α := G)
  choose n hn using fun g => (Submonoid.mem_powers_iff _ _).mp (hz g)
  let f : Polynomial ℚ := ∑ g, Polynomial.C (a g) * Polynomial.X ^ (n g)
  have ev (φ : G →* ℂ) : Polynomial.aeval (φ z) f = ∑ g, (a g : ℂ) * φ g := by
    simp only [f, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      eq_ratCast]
    exact Finset.sum_congr rfl (fun g _ => by rw [← map_pow, hn])
  have minp (φ : G →* ℂ) (hi : Function.Injective φ) :
      Polynomial.cyclotomic (orderOf z) ℚ = minpoly ℚ (φ z) := by
    apply Polynomial.cyclotomic_eq_minpoly_rat _ (orderOf_pos z)
    rw [← orderOf_injective φ hi z]
    exact IsPrimitiveRoot.orderOf _
  have hd := minpoly.dvd ℚ (χ z) ((ev χ).trans h)
  rw [← minp χ hχ, minp ψ hψ] at hd
  obtain ⟨b, hb⟩ := hd
  rw [← ev, hb, map_mul, minpoly.aeval, zero_mul]

/- The rational coefficients have the same vanishing behavior for all faithful
characters, since the values at a generator have the same cyclotomic polynomial.
The nonfaithful characters vanish against the coefficients by the coset conditions.
Summing all powers of one faithful character now recovers the identity coefficient. -/
lemma detect_primitive [Fintype G] (χ : G →* ℂ) (hi : Function.Injective χ)
    (a : G → ℚ) (ha : a 1 = 1)
    (hz : ∀ (N : Subgroup G), N ≠ ⊥ → ∀ g : G, ∑ n : N, a (g * n) = 0) :
    ∑ g, (a g : ℂ) * χ g ≠ 0 := by
  intro h
  have allzero (ψ : G →* ℂ) : ∑ g, (a g : ℂ) * ψ g = 0 := by
    by_cases hj : Function.Injective ψ
    · exact transfer_vanishing χ ψ hi hj a h
    obtain ⟨N, hk, hn⟩ : ∃ N : Subgroup G, N ≠ ⊥ ∧ ∀ n : N, ψ n = 1 :=
      ⟨ψ.ker, mt (MonoidHom.ker_eq_bot_iff ψ).mp hj, fun n => MonoidHom.mem_ker.mp n.property⟩
    have ret (n : N) :
        ∑ g, (a (g * n) : ℂ) * ψ g = ∑ g, (a g : ℂ) * ψ g := by
      apply Fintype.sum_equiv (Equiv.mulRight (n : G))
      intro g
      change _ = (a (g * n) : ℂ) * ψ (g * n)
      rw [map_mul, hn n, mul_one]
    have hsum : ∑ n : N, ∑ g, (a (g * n) : ℂ) * ψ g = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro g _
      rw [← Finset.sum_mul, ← Rat.cast_sum]
      rw [hz N hk g, Rat.cast_zero, zero_mul]
    simp only [ret, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  have hh : (∑ i ∈ Finset.range (Fintype.card G), ∑ g, (a g : ℂ) * (χ g) ^ i) = 0 :=
    Finset.sum_eq_zero (fun i _ => by simpa only [MonoidHom.pow_apply] using allzero (χ^i))
  rw [Finset.sum_comm, Finset.sum_eq_single (1:G)] at hh
  · simp [ha, Fintype.card_ne_zero] at hh
  · intro g _ hg
    rw [← Finset.mul_sum]
    have hg' : χ g ≠ 1 := by rw [← χ.map_one]; exact hi.ne hg
    have ht := geom_sum_mul (χ g) (Fintype.card G)
    rw [← map_pow, pow_card_eq_one, map_one, sub_self] at ht
    rw [(mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr hg'), mul_zero]
  · simp

lemma cyclic_nonzero (χ : (K ≃ₐ[ℚ] K) →* ℂ) (hi : Function.Injective χ)
    (E : WeierstrassCurve ℚ) (P : (E.baseChange K).toAffine.Point)
    (hp : ¬ IsOfFinAddOrder P)
    (hz : ∀ N : Subgroup (K ≃ₐ[ℚ] K), N ≠ ⊥ →
      ∑ n : N, Point.map (W' := E.toAffine) (n.val.toAlgHom) P = 0) :
    ∃ p : (E.baseChange K).toAffine.Point →ₗ[ℤ] ℚ,
      ∑ g : K ≃ₐ[ℚ] K, (p (Point.map (W' := E.toAffine) g.toAlgHom P) : ℂ) * χ g ≠ 0 := by
  obtain ⟨p, hp'⟩ := rational_detector P hp
  refine ⟨p, detect_primitive χ hi (fun g => p (Point.map (W' := E.toAffine) g.toAlgHom P))
    ?_ ?_⟩
  · rw [show Point.map (W' := E.toAffine) (1 : K ≃ₐ[ℚ] K).toAlgHom P = P by cases P <;> rfl]
    exact hp'
  intro N hN g
  have he (n : N) : Point.map (W' := E.toAffine) (g * n.val).toAlgHom P =
      Point.map (W' := E.toAffine) g.toAlgHom
        (Point.map (W' := E.toAffine) n.val.toAlgHom P) := by cases P <;> rfl
  simp only [he, ← map_sum, hz N hN, map_zero]

lemma complex_test {M G' : Type*} [AddCommGroup M] [Fintype G']
    (p : M →ₗ[ℤ] ℚ) (a : G' → ℂ) (Q : G' → M)
    (h : ∑ g, (p (Q g) : ℂ) * a g ≠ 0) :
    ∑ g, a g • ((1 : ℂ) ⊗ₜ[ℤ] Q g) ≠ 0 := by
  intro he
  let r := (algebraMap ℚ ℂ).toAddMonoidHom.toIntLinearMap.comp p
  let B : ℂ →ₗ[ℤ] M →ₗ[ℤ] ℂ := (LinearMap.mul ℤ ℂ).flip.compl₂ r
  have e := congrArg (TensorProduct.lift B) he
  apply h
  rw [map_sum, map_zero] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro i _
  change (p (Q i) : ℂ) * a i = algebraMap ℚ ℂ (p (Q i)) * (a i * 1)
  rw [mul_one, eq_ratCast]

lemma cyclic_case [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (K ≃ₐ[ℚ] K) V) [ρ.IsIrreducible] (hi : Function.Injective ρ)
    (hc : ∀ g h : K ≃ₐ[ℚ] K, g * h = h * g)
    (E : WeierstrassCurve ℚ) (P : (E.baseChange K).toAffine.Point)
    (hp : ¬ IsOfFinAddOrder P)
    (hz : ∀ N : Subgroup (K ≃ₐ[ℚ] K), N ≠ ⊥ →
      ∑ n : N, Point.map (W' := E.toAffine) n.val.toAlgHom P = 0) :
    ∃ f : V →ₗ[ℂ] mordellWeil E K, Function.Injective f ∧
      ∀ g v, f (ρ g v) = galoisAction E g (f v) := by
  have := nontrivial_rep ρ
  obtain ⟨χ, hχ, he⟩ := scalar_character ρ hi hc
  obtain ⟨p, hs⟩ := cyclic_nonzero χ hχ E P hp hz
  obtain ⟨v, hv⟩ := exists_ne (0:V)
  obtain ⟨L, hL⟩ := get_dual (k := ℂ) v hv
  refine orbit_embedding ρ E P L v (complex_test p _ _ ?_)
  simpa only [he, map_smul, hL, smul_eq_mul, mul_one] using hs

/- For a faithful irreducible representation the norm of a nontrivial normal
subgroup is an intertwiner with nonzero kernel. Its trace after translation
therefore vanishes, which gives the coset conditions on the weights. -/
lemma normal_sum_zero (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (hi : Function.Injective ρ) (N : Subgroup G) [N.Normal] [Fintype N] (hn : N ≠ ⊥) :
    ∑ n : N, ρ n = 0 := by
  let A : Module.End ℂ V := ∑ n : N, ρ n
  have hc (g : G) : A * ρ g = ρ g * A := by
    dsimp [A]
    rw [Finset.sum_mul, Finset.mul_sum]
    symm
    apply Fintype.sum_equiv (MulAut.conjNormal (H := N) g).toEquiv
    intro n
    change ρ g * ρ (n : G) = ρ ((MulAut.conjNormal g) n : N).val * ρ g
    rw [MulAut.conjNormal_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]
  let f : ρ.IntertwiningMap ρ := ⟨A, hc⟩
  rcases Representation.IsIrreducible.injective_or_eq_zero f with ha|ha
  · obtain ⟨n, hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hn
    have he : A * ρ n = A := by
      dsimp [A]
      rw [Finset.sum_mul]
      apply Fintype.sum_equiv (Equiv.mulRight n)
      intro m
      rw [← map_mul]
      rfl
    exfalso
    apply hne
    apply Subtype.ext
    apply hi
    change ρ n = ρ (1:G)
    rw [map_one]
    ext v
    apply ha
    exact LinearMap.congr_fun he v
  · exact congrArg Representation.IntertwiningMap.toLinearMap ha

lemma character_primitive [Fintype G] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    [ρ.IsIrreducible] (hi : Function.Injective ρ) (N : Subgroup G) (hn : N.Normal)
    (hne : N ≠ ⊥) (g : G) : ∑ n : N, ρ.character (g * n)⁻¹ = 0 := by
  have hz : ∑ n : N, ρ (n.val)⁻¹ = 0 := by
    refine Eq.trans ?_ (normal_sum_zero ρ hi N hne)
    exact Fintype.sum_equiv (Equiv.inv N) _ _ (fun n => rfl)
  change ∑ n : N, LinearMap.trace ℂ V (ρ (g * n)⁻¹) = 0
  simp only [mul_inv_rev, map_mul, ← map_sum, ← Finset.sum_mul, hz, zero_mul, map_zero]

open scoped nonZeroDivisors

lemma clear_coeffs {G : Type*} [Fintype G] (f : G → ℚ) :
    ∃ (d : ℚ) (w : G → ℤ), d ≠ 0 ∧ ∀ g, (w g : ℚ) = d * f g := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ f
  have ex (g : G) : ∃ x : ℤ, (x : ℚ) = (b.val : ℚ) * f g := by
    obtain ⟨x, hx⟩ := hb g
    exact ⟨x, by simpa only [eq_intCast, zsmul_eq_mul] using hx⟩
  choose w hw using ex
  exact ⟨b.val, w, Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero b.property), hw⟩

-- Project the traces to the rationals and clear the denominators.
lemma make_weights [Fintype G] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    [ρ.IsIrreducible] (hi : Function.Injective ρ) :
    ∃ (t : ℂ →ₗ[ℚ] ℚ) (w : G → ℤ), (∀ g, (w g : ℚ) = t (ρ.character g⁻¹)) ∧
      w 1 ≠ 0 ∧ (∀ g h, w (g * h) = w (h * g)) ∧
      ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → ∀ g : G, ∑ n : N, w (g * n) = 0 := by
  have := nontrivial_rep ρ
  have hn : ρ.character 1 ≠ 0 := by
    rw [Representation.char_one]
    exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := V)).ne'
  obtain ⟨t, ht⟩ := get_dual (k := ℚ) _ hn
  obtain ⟨d, w, hd, hw⟩ := clear_coeffs (fun g => t (ρ.character g⁻¹))
  refine ⟨d • t, w, hw, ?_, ?_, ?_⟩
  · intro he
    have h1 := hw 1
    rw [he, Int.cast_zero, inv_one, ht, mul_one] at h1
    exact hd h1.symm
  · intro g h
    apply Int.cast_injective (α := ℚ)
    rw [hw, hw, mul_inv_rev, mul_inv_rev, ρ.char_mul_comm]
  intro N hN hne g
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sum, Int.cast_zero]
  simp only [hw, ← Finset.mul_sum, ← map_sum, character_primitive ρ hi N hN hne g,
    map_zero, mul_zero]

lemma trace_detector [Fintype G] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (t : ℂ →ₗ[ℚ] ℚ) (w : G → ℤ) (hw : ∀ g, (w g : ℚ) = t (ρ.character g⁻¹))
    {M : Type*} [AddCommGroup M] (Q : G → M)
    (p : M →ₗ[ℤ] ℚ) (hp : p (∑ g, w g • Q g) = 1) :
    ∃ (v : V) (L : V →ₗ[ℂ] ℂ), ∑ g, p (Q g) * t (L (ρ g⁻¹ v)) ≠ 0 := by
  by_contra! h
  let b := Module.finBasis ℂ V
  have hz : ∑ g, p (Q g) * t (ρ.character g⁻¹) = 0 := by
    simp only [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b,
      Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun j _ => h (b j) (b.coord j))
  simp only [map_sum, map_zsmul, zsmul_eq_mul, hw] at hp
  exact one_ne_zero (α := ℚ) (by rw [← hp]; simpa only [mul_comm] using hz)

/- Autocorrelation gives symmetric weights while preserving the coset conditions.
A point detected by the new weights has a translate detected by the original ones. -/
lemma symmetry_filter [Fintype G] (w : G → ℤ) (h1 : w 1 ≠ 0)
    (hc : ∀ g h, w (g * h) = w (h * g))
    (hz : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → ∀ g : G, ∑ n : N, w (g * n) = 0) :
    let u := fun g : G => ∑ k : G, w (g * k) * w k
    0 < u 1 ∧ (∀ g, u g⁻¹ = u g) ∧ (∀ g h, u (g * h) = u (h * g)) ∧
      ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → ∀ g : G, ∑ n : N, u (g * n) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [one_mul]
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨1, Finset.mem_univ _, mul_self_pos.mpr h1⟩
  · intro g
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro k
    change w (g * k) * w k = w (g⁻¹ * (g * k)) * w (g * k)
    rw [inv_mul_cancel_left, mul_comm]
  · intro g h
    apply Fintype.sum_equiv (MulAut.conj h).toEquiv
    intro k
    change w (g * h * k) * w k = w (h * g * (h * k * h⁻¹)) * w (h * k * h⁻¹)
    have cw (a b : G) : w (a * b * a⁻¹) = w b := by rw [hc, inv_mul_cancel_left]
    rw [cw h k, show h * g * (h * k * h⁻¹) = h * (g * h * k) * h⁻¹ by group, cw]
  · intro N hN hne g
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    rw [← Finset.sum_mul]
    have ht : ∑ n : N, w (g * n * k) = 0 := by
      refine Eq.trans ?_ (hz N hN hne (k * g))
      exact Finset.sum_congr rfl (fun n _ => by rw [hc (g * n) k, mul_assoc])
    rw [ht, zero_mul]

lemma extract_translate [Fintype G] {M : Type*} [AddCommGroup M]
    (w : G → ℤ) (Q : G → M) (p : M →ₗ[ℤ] ℚ)
    (h : p (∑ g : G, (∑ k : G, w (g * k) * w k) • Q g) = 1) :
    ∃ k : G, ¬ IsOfFinAddOrder (∑ g : G, w g • Q (g * k⁻¹)) := by
  by_contra! ht
  have hz (k : G) : p (∑ g : G, (w (g * k) * w k) • Q g) = 0 := by
    obtain ⟨n, hn, he⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp (ht k)
    have he' := congrArg p he
    rw [map_zsmul, map_zero, zsmul_eq_mul] at he'
    have h0 := (mul_eq_zero.mp he').resolve_left (Int.cast_ne_zero.mpr hn)
    have eq : ∑ g : G, (w (g * k) * w k) • Q g = w k • ∑ g : G, w g • Q (g * k⁻¹) := by
      rw [Finset.smul_sum]
      apply Fintype.sum_equiv (Equiv.mulRight k)
      intro g
      change _ = w k • w (g * k) • Q (g * k * k⁻¹)
      rw [mul_inv_cancel_right, ← mul_smul, mul_comm]
    rw [eq, map_zsmul, h0, smul_zero]
  simp only [Finset.sum_smul] at h
  rw [Finset.sum_comm, map_sum, Finset.sum_eq_zero (fun k _ => hz k)] at h
  exact zero_ne_one h

lemma corr_bound [Fintype G] (w : G → ℤ) (g : G) :
    |∑ k : G, w (g * k) * w k| ≤ ∑ k : G, w (1 * k) * w k := by
  simp only [one_mul]
  have eq : ∑ k, w (g * k) * w (g * k) = ∑ k, w k * w k :=
    Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  have lo : 0 ≤ ∑ k : G, (w (g * k) * w (g * k) + w k * w k + 2 * (w (g * k) * w k)) :=
    Finset.sum_nonneg (fun k _ => by nlinarith [sq_nonneg (w (g * k) + w k)])
  have up : 0 ≤ ∑ k : G, (w (g * k) * w (g * k) + w k * w k - 2 * (w (g * k) * w k)) :=
    Finset.sum_nonneg (fun k _ => by nlinarith [sq_nonneg (w (g * k) - w k)])
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, eq] at lo
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, eq] at up
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma nonabelian_case [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (K ≃ₐ[ℚ] K) V) [ρ.IsIrreducible] (hi : Function.Injective ρ)
    (arith : ∀ w : (K ≃ₐ[ℚ] K) → ℤ, 0 < w 1 → (∀ g, |w g| ≤ w 1) →
      (∀ g, w g⁻¹ = w g) →
      (∀ g h, w (g * h) = w (h * g)) →
      (∀ N : Subgroup (K ≃ₐ[ℚ] K), N.Normal → N ≠ ⊥ →
        ∀ g : K ≃ₐ[ℚ] K, ∑ n : N, w (g * n) = 0) →
      ∃ E : WeierstrassCurve ℚ, E.IsElliptic ∧
        ∃ P : (E.baseChange K).toAffine.Point,
          ¬ IsOfFinAddOrder (∑ g : K ≃ₐ[ℚ] K, w g • Point.map (W' := E.toAffine) g.toAlgHom P)) :
    ∃ E : WeierstrassCurve ℚ, E.IsElliptic ∧
      ∃ f : V →ₗ[ℂ] mordellWeil E K, Function.Injective f ∧
        ∀ g v, f (ρ g v) = galoisAction E g (f v) := by
  obtain ⟨t, w, hw, h1, hc, hz⟩ := make_weights ρ hi
  obtain ⟨hu, hs, hc', hz'⟩ := symmetry_filter w h1 hc hz
  obtain ⟨E, hE, P, hP⟩ := arith (fun g => ∑ k, w (g * k) * w k) hu (corr_bound w) hs hc' hz'
  obtain ⟨p, hp⟩ := rational_detector _ hP
  obtain ⟨k, hk⟩ := extract_translate w
    (fun g => Point.map (W' := E.toAffine) g.toAlgHom P) p hp
  let Q := Point.map (W' := E.toAffine) (k⁻¹).toAlgHom P
  have he (g : K ≃ₐ[ℚ] K) :
      Point.map (W' := E.toAffine) (g * k⁻¹).toAlgHom P =
        Point.map (W' := E.toAffine) g.toAlgHom Q := by
    dsimp only [Q]
    cases P <;> rfl
  simp only [he] at hk
  obtain ⟨p', hp'⟩ := rational_detector _ hk
  obtain ⟨v, L, hn⟩ := trace_detector ρ t w hw
    (fun g => Point.map (W' := E.toAffine) g.toAlgHom Q) p' hp'
  exact ⟨E, hE, orbit_embedding ρ E Q L v (coefficient_test p' t _ _ hn)⟩

-- The two branches apply only after passing to the faithful quotient.
theorem main : H1 → H2 → type_of% @OMA.S_mo_280585.main := by
  intro hcyc hnon K _ _ _ V _ _ _ ρ ir
  by_cases hs : ∀ g, ρ g * ρ g = 1
  · exact signs_realized ρ hs
  obtain ⟨L, fL, nL, aL, i, q, hq, hker, comm⟩ := small_galois_quotient (MonoidHom.ker ρ)
  obtain ⟨σ, hi, irr, he⟩ := descend ρ q hq hker
  have hnew : ∃ g : L ≃ₐ[ℚ] L, g * g ≠ 1 := by
    by_contra! hn
    exact hs (fun g => by rw [← he, ← map_mul, hn, map_one])
  suffices ∃ E : WeierstrassCurve ℚ, E.IsElliptic ∧
      ∃ f : V →ₗ[ℂ] mordellWeil E L, Function.Injective f ∧
        ∀ g v, f (σ g v) = galoisAction E g (f v) by
    obtain ⟨E, hE, f, hf, h⟩ := this
    exact ⟨E, hE, lift_occurrence i q comm ρ σ he E f hf h⟩
  by_cases hc : ∀ g h : L ≃ₐ[ℚ] L, g * h = h * g
  · obtain ⟨χ, hχ, _⟩ := scalar_character σ hi hc
    obtain ⟨E, hE, P, hp, hz⟩ := hcyc L (isCyclic_of_injective_ringHom χ hχ) hnew
    exact ⟨E, hE, cyclic_case σ hi hc E P hp hz⟩
  push Not at hc
  exact nonabelian_case σ hi (hnon L hc (cyclic_center σ hi))

end OMA.R_mo_280585_R1
