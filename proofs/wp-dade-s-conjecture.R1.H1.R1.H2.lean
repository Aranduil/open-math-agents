import OMAReductions.R_wp_dade_s_conjecture_R1_H1_R1

/-!
Dade’s ordinary conjecture for solvable groups with Sylow subgroups of order p.
Step wp-dade-s-conjecture.R1.H1.R1.H2. Credit to @dywsy21.

Write Q for a Sylow p-subgroup and N for its normalizer. The chain sum compares
the counts for G and N, since the only nonempty chains are Sylow singletons.
Orthogonality and reduction of the character convolution matrix rule out defect zero.

For defect one, choose a maximal normal p′-subgroup K and put D = K ∩ N.
Solvability gives G = KN, D = C_K(Q), and C_G(Q) = DQ. The common quotient G/K
has order below p² and every commuting pair lies in a cyclic subgroup.

Reduction modulo P and fusion in the centralizer give a matching character of N.
Schur’s lemma converts both block tests into nonzero pairings of restrictions to
K and D respectively. Frobenius’s commutator formula expresses each count as a
weighted sum on pairs of group elements. Nielsen transformations in the quotient
reduce their comparison to coset pairs of the form (1,b).

Clifford theory identifies each such weighted sum with the number of constituents
fixed by b. This number is below p. Two successive fixed-point sums show the two
numbers agree modulo P, so they agree as integers.
-/

open OMA.S_wp_dade_s_conjecture

namespace DadePrime

/-! Chains and the order of a Sylow normalizer -/

section

lemma prime_dvd_group {G : Type} [Group G] {p : ℕ}
    (hv : padicValNat p (Nat.card G) = 1) : p ∣ Nat.card G := by
  have h : p ^ padicValNat p (Nat.card G) ∣ Nat.card G := pow_padicValNat_dvd
  rwa [hv, pow_one] at h

lemma normalizer_valuation {G : Type} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hv : padicValNat p (Nat.card G) = 1)
    (Q : Sylow p G) :
    padicValNat p (Nat.card (Subgroup.normalizer (Q : Set G))) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let N := Subgroup.normalizer (Q : Set G)
  have hd : p ∣ Nat.card N := (Q.dvd_card_of_dvd_card (prime_dvd_group hv)).trans
    (Subgroup.card_dvd_of_le (Q : Subgroup G).le_normalizer)
  have hl : 1 ≤ padicValNat p (Nat.card N) :=
    (padicValNat_dvd_iff_le Nat.card_pos.ne').mp (by rwa [pow_one])
  have hu : padicValNat p (Nat.card N) ≤ padicValNat p (Nat.card G) :=
    (padicValNat_dvd_iff_le Nat.card_pos.ne').mp
      (dvd_trans pow_padicValNat_dvd N.card_subgroup_dvd_card)
  exact le_antisymm (hu.trans_eq hv) hl

-- Enumerate the support before summing, since the ambient type of lists is infinite.
lemma sum_prime_chains {G : Type} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hv : padicValNat p (Nat.card G) = 1)
    (hlen : ∀ C : List (Subgroup G), IsPChain p C → C.length ≤ 1)
    (f : List (Subgroup G) → ℤ) :
    (∑ᶠ C : List (Subgroup G), @ite ℤ (IsPChain p C) (Classical.propDecidable _) (f C) 0) =
      f [] + ∑ᶠ Q : Sylow p G, f [(Q : Subgroup G)] := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let := Fintype.ofFinite (Sylow p G)
  let j := fun Q : Sylow p G => [(Q : Subgroup G)]
  have hj : Function.Injective j := fun _ _ e => Sylow.ext (List.cons.inj e).1
  have ht (Q : Sylow p G) : IsPChain p (j Q) := by
    simp [IsPChain, j, Q.ne_bot_of_dvd_card (prime_dvd_group hv), Q.isPGroup']
  have hnil : IsPChain p ([] : List (Subgroup G)) := by simp [IsPChain]
  rw [finsum_eq_finsetSum_of_support_subset _ (s := insert [] (Finset.univ.image j)) ?_,
    Finset.sum_insert (by simp [j]), Finset.sum_image hj.injOn, finsum_eq_sum_of_fintype]
  · simp only [if_pos hnil, if_pos (ht _), j]
  intro C hC
  have hc : IsPChain p C := by
    by_contra h
    exact hC (if_neg h)
  have hl := hlen C hc
  cases C with
  | nil => exact Finset.mem_insert_self ..
  | cons U t =>
    obtain rfl : t = [] := by simpa using hl
    obtain ⟨hu, hu'⟩ := hc.2 U List.mem_cons_self
    obtain ⟨Q, hQ⟩ := hu'.exists_le_sylow
    have he : U = (Q : Subgroup G) := by
      by_contra hne
      have hlt := lt_of_le_of_ne hQ hne
      have bad := hlen [U, ↑Q] (by
        simp [IsPChain, hlt, hu, hu', Q.ne_bot_of_dvd_card (prime_dvd_group hv), Q.isPGroup'])
      simp at bad
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨Q, Finset.mem_univ _, by rw [he]⟩)

lemma prime_chain_sum {G : Type} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hv : padicValNat p (Nat.card G) = 1)
    (hlen : ∀ C : List (Subgroup G), IsPChain p C → C.length ≤ 1)
    (d : ℕ) (P : Ideal AlgebraicIntegers) (χ : IrreducibleCharacter G)
    (m : ℕ) (he : ∀ Q : Sylow p G,
      localCount p d P χ (Subgroup.normalizer (Q : Set G)) = m) :
    alternatingCount p d P χ =
      (Nat.card G : ℤ) * ((localCount p d P χ ⊤ : ℤ) - m) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let := Fintype.ofFinite (Sylow p G)
  let Q₀ : Sylow p G := Classical.arbitrary _
  let N := Subgroup.normalizer (Q₀ : Set G)
  have hsize (Q : Sylow p G) : Nat.card (Sylow p G) *
      Nat.card (Subgroup.normalizer (Q : Set G)) = Nat.card G := by
    rw [Q.card_eq_index_normalizer, Subgroup.index_mul_card]
  have hc (Q : Sylow p G) : Nat.card (Subgroup.normalizer (Q : Set G)) = Nat.card N :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos ((hsize Q).trans (hsize Q₀).symm)
  have hc' : (Fintype.card (Sylow p G) : ℤ) * (Nat.card N : ℤ) = (Nat.card G : ℤ) := by
    rw [Fintype.card_eq_nat_card]
    exact_mod_cast hsize Q₀
  unfold alternatingCount
  rw [sum_prime_chains hp hv hlen, finsum_eq_sum_of_fintype]
  have hempty : chainNormalizer ([] : List (Subgroup G)) = ⊤ := rfl
  have hsingle (Q : Sylow p G) :
      chainNormalizer [(Q : Subgroup G)] = Subgroup.normalizer (Q : Set G) :=
    inf_top_eq _
  simp only [hempty, hsingle, List.length_nil, pow_zero, one_mul, Subgroup.card_top,
    List.length_cons, zero_add, pow_one, hc, he, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [← hc']
  ring

end

/-! Characters under isomorphism and the full subgroup -/

section

lemma irr_ext {G : Type} [Group G] {χ ψ : IrreducibleCharacter G}
    (hd : χ.degree = ψ.degree) (hv : ∀ g : G, χ.values g = ψ.values g) : χ = ψ := by
  have he := funext hv
  cases χ
  cases ψ
  cases hd
  cases he
  rfl

-- Pull back a representation without changing its vector space.
lemma irr_transport {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (χ : IrreducibleCharacter H) :
    ∃ ψ : IrreducibleCharacter G, ψ.degree = χ.degree ∧
      ∀ g : G, ψ.values g = χ.values (e g) := by
  obtain ⟨ρ, hi, hv⟩ := χ.realized
  let σ : Representation ℂ G (Fin χ.degree → ℂ) := ρ.comp e.toMonoidHom
  let E : Subrepresentation ρ ≃o Subrepresentation σ :=
    { toFun := fun U => ⟨U.toSubmodule, fun g => U.apply_mem_toSubmodule (e g)⟩
      invFun := fun U =>
        ⟨U.toSubmodule, fun h x hx => by
          simpa [σ] using U.apply_mem_toSubmodule (e.symm h) hx⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hs : σ.IsIrreducible := E.isSimpleOrder_iff.mp hi
  refine ⟨⟨χ.degree, χ.positive, σ.character, σ, hs, rfl⟩, rfl, ?_⟩
  intro g
  rw [hv]
  rfl

lemma irr_equiv {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    ∃ E : IrreducibleCharacter H ≃ IrreducibleCharacter G, ∀ χ,
      (E χ).degree = χ.degree ∧ ∀ g, (E χ).values g = χ.values (e g) := by
  choose f hd hv using irr_transport e
  choose g he hw using irr_transport e.symm
  refine ⟨⟨f, g, ?_, ?_⟩, fun χ => ⟨hd χ, hv χ⟩⟩
  · exact fun χ => irr_ext ((he _).trans (hd _)) (fun x => by rw [hw, hv, e.apply_symm_apply])
  · exact fun χ => irr_ext ((hd _).trans (he _)) (fun x => by rw [hv, hw, e.symm_apply_apply])

lemma irr_class {G : Type} [Group G] (χ : IrreducibleCharacter G)
    {x y : G} (hc : IsConj x y) : χ.values x = χ.values y := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp hc
  obtain ⟨ρ, _, he⟩ := χ.realized
  rw [he, Representation.char_conj]

open scoped Classical in
lemma central_sum {G : Type} [Group G] [Fintype G] (χ : IrreducibleCharacter G)
    (g : G) :
    centralValue χ g = (∑ x : G, if IsConj g x then χ.values x else 0) /
      (χ.degree : ℂ) := by
  unfold centralValue
  rw [← Finset.sum_filter]
  have he : (∑ x : G with IsConj g x, χ.values x) =
      ∑ _x : {x : G // IsConj g x}, χ.values g := by
    rw [Finset.sum_subtype _ (p := IsConj g) (by simp) χ.values]
    exact Finset.sum_congr rfl fun x _ => (irr_class χ x.property).symm
  rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

open scoped Classical in
lemma restricted_sum {G : Type} [Group G] [Fintype G] (H : Subgroup G) [fh : Fintype H]
    (φ : IrreducibleCharacter H) (g : G) :
    restrictedCentralValue H φ g =
      (∑ x : H, if IsConj g (x : G) then φ.values x else 0) / (φ.degree : ℂ) := by
  unfold restrictedCentralValue
  rw [show Fintype.ofFinite H = fh from Subsingleton.elim _ _]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1

lemma localCount_top {G : Type} [Group G] [Finite G] (p d : ℕ)
    (P : Ideal AlgebraicIntegers) (χ : IrreducibleCharacter G) :
    localCount p d P χ ⊤ =
    Nat.card {φ : IrreducibleCharacter G // defect p φ = d ∧ SameBlock P φ χ} := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨e, he⟩ := irr_equiv (Subgroup.topEquiv (G := G))
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv e fun φ => ?_)
  have hc : defect p (e φ) = defect p φ := by
    rw [defect, defect, (he φ).1, Subgroup.card_top]
  rw [hc]
  apply and_congr_right
  intro _
  have heq (g : G) : restrictedCentralValue ⊤ (e φ) g = centralValue φ g := by
    rw [restricted_sum, central_sum, (he φ).1]
    congr 1
    refine Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ fun x => ?_
    rw [(he φ).2]
    congr 1
  unfold SameBlock InducesToBlock
  simp only [heq]

lemma cong_mul {P : Ideal AlgebraicIntegers} {x y z : ℂ} (h : Congruent P x y)
    (hz : IsIntegral ℤ z) : Congruent P (z * x) (z * y) := by
  obtain ⟨a, ha, he⟩ := h
  exact ⟨(⟨z,hz⟩ : AlgebraicIntegers) * a, P.mul_mem_left _ ha,
    by change z * (a : ℂ) = _; rw [he, mul_sub]⟩

lemma defect_one_iff {G : Type} [Group G] {p : ℕ} (hp : p.Prime)
    (hv : padicValNat p (Nat.card G) = 1) (χ : IrreducibleCharacter G) :
    defect p χ = 1 ↔ ¬ p ∣ χ.degree := by
  unfold defect
  rw [hv]
  constructor
  · intro he hd
    have h := (padicValNat_dvd_iff_le_of_ne_one hp.ne_one χ.positive.ne').mp
      (show p ^ 1 ∣ χ.degree by rwa [pow_one])
    omega
  · intro hd
    rw [padicValNat.eq_zero_of_not_dvd hd, Nat.sub_zero]

lemma isConj_inv {G : Type} [Group G] {x y : G} (h : IsConj x y) :
    IsConj x⁻¹ y⁻¹ := by
  obtain ⟨a, rfl⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨a, conj_inv.symm⟩

lemma value_one {G : Type} [Group G] (φ : IrreducibleCharacter G) :
    φ.values 1 = (φ.degree : ℂ) := by
  obtain ⟨ρ, _, hr⟩ := φ.realized
  simp [hr]

lemma irr_ext_values {G : Type} [Group G] {φ ψ : IrreducibleCharacter G}
    (he : φ.values = ψ.values) : φ = ψ := by
  have hd : φ.degree = ψ.degree := by
    have h := congrFun he 1
    rw [value_one, value_one] at h
    exact Nat.cast_injective (R := ℂ) h
  exact irr_ext hd (congrFun he)

lemma irr_orthogonal {G : Type} [Group G] [Fintype G] (φ ψ : IrreducibleCharacter G)
    (h : φ ≠ ψ) : (∑ g : G, φ.values g * ψ.values g⁻¹) = 0 := by
  classical
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have := invertibleOfNonzero hG
  obtain ⟨ρ, hρ, hr⟩ := φ.realized
  obtain ⟨σ, hσ, hs⟩ := ψ.realized
  have hno : ¬ Nonempty (Representation.Equiv σ ρ) := by
    rintro ⟨e⟩
    exact h (irr_ext_values (hr.trans ((Representation.char_iso e).symm.trans hs.symm)))
  have ho := Representation.char_orthonormal ρ σ
  rw [if_neg hno] at ho
  rw [hr, hs]
  simpa [← mul_assoc, mul_inv_cancel₀ hG] using congrArg ((Nat.card G : ℂ) * ·) ho

end

/-! Schur’s lemma and character values -/

section

lemma scalar_of_commutes {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (T : Module.End ℂ V) (hT : ∀ g : G, T * ρ g = ρ g * T) :
    ∃ a : ℂ, T = a • (1 : Module.End ℂ V) := by
  let S : Representation.IntertwiningMap ρ ρ := ⟨T, hT⟩
  obtain ⟨a, ha⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 S
  exact ⟨a, congrArg Representation.IntertwiningMap.toLinearMap ha.symm⟩

/-- Trace form of Schur's lemma for a weighted group-ring element whose coefficients
    are invariant under conjugation by the ambient group. -/
lemma schur_convolution {G H : Type} [Group G] [Group H] [Fintype H]
    (i : H →* G) (χ : IrreducibleCharacter G) (f : H → ℂ)
    (hc : ∀ g : G, ∃ e : H ≃* H, (∀ x, i x * g = g * i (e x)) ∧ (∀ x, f (e x) = f x)) :
    ∃ a : ℂ, ∀ y : G, (∑ x : H, χ.values (i x * y) * f x) = a * χ.values y := by
  obtain ⟨ρ, hρ, hr⟩ := χ.realized
  let T := ∑ x : H, f x • ρ (i x)
  have hT (g : G) : T * ρ g = ρ g * T := by
    obtain ⟨e, he, hf⟩ := hc g
    unfold T
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
    change (f x • ρ (i x)) * ρ g = ρ g * (f (e x) • ρ (i (e x)))
    rw [smul_mul_assoc, mul_smul_comm, hf, ← map_mul, ← map_mul, he]
  obtain ⟨a, ha⟩ := scalar_of_commutes ρ T hT
  refine ⟨a, fun y => ?_⟩
  calc
    _ = LinearMap.trace ℂ _ (T * ρ y) := by
      unfold T
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm, ← map_mul, hr]
      rfl
    _ = _ := by rw [ha, smul_mul_assoc, one_mul, map_smul, smul_eq_mul, hr]; rfl

lemma weight_scalar {G : Type} [Group G] (K : Subgroup G) [K.Normal] [Fintype K]
    (χ : IrreducibleCharacter G) (f : K → ℂ)
    (hf : ∀ x y : K, IsConj (x : G) (y : G) → f x = f y) (g : G) :
    (χ.degree : ℂ) * (∑ k : K, χ.values ((k : G) * g) * f k) =
      χ.values g * (∑ k : K, χ.values k * f k) := by
  obtain ⟨a, ha⟩ := schur_convolution K.subtype χ f (by
    intro x
    refine ⟨MulAut.conjNormal x⁻¹, fun k => ?_, fun k => ?_⟩
    · rw [Subgroup.subtype_apply, Subgroup.subtype_apply, MulAut.conjNormal_apply,
        inv_inv, ← mul_assoc x, mul_inv_cancel_left]
    · exact hf _ _ (isConj_iff.mpr ⟨x⁻¹, rfl⟩).symm)
  have h1 := ha 1
  simp only [Subgroup.subtype_apply, mul_one, value_one] at h1
  simp only [Subgroup.subtype_apply] at ha
  rw [ha g, h1]
  ring

/-- Schur's lemma identifies a conjugation-invariant sum of operators with a scalar.
    Lifting the sum from the integral group ring shows the scalar is integral. -/
lemma sum_class_isIntegral {G : Type} [Group G] [Fintype G] (φ : IrreducibleCharacter G)
    (A : G → Prop) [DecidablePred A] (ha : ∀ x y, IsConj x y → (A x ↔ A y)) :
    IsIntegral ℤ ((∑ x : G, if A x then φ.values x else 0) / (φ.degree : ℂ)) := by
  classical
  have : NeZero φ.degree := ⟨φ.positive.ne'⟩
  obtain ⟨ρ, hρ, hr⟩ := φ.realized
  let T := ∑ x : G, if A x then ρ x else 0
  have ht (g : G) : T * ρ g = ρ g * T := by
    unfold T
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (MulAut.conj g⁻¹).toEquiv _ _ fun x => ?_
    change (if A x then ρ x else 0) * ρ g =
      ρ g * (if A (g⁻¹ * x * (g⁻¹)⁻¹) then ρ (g⁻¹ * x * (g⁻¹)⁻¹) else 0)
    have hconj := ha x (g⁻¹ * x * (g⁻¹)⁻¹) (isConj_iff.mpr ⟨g⁻¹, rfl⟩)
    by_cases hx : A x
    · rw [if_pos hx, if_pos (hconj.mp hx), inv_inv, ← map_mul, ← map_mul, ← mul_assoc, mul_inv_cancel_left]
    · rw [if_neg hx, if_neg (mt hconj.mpr hx), zero_mul, mul_zero]
  obtain ⟨a, ha'⟩ := scalar_of_commutes ρ T ht
  have hT := ha'.symm
  have htrace := congrArg (LinearMap.trace ℂ (Fin φ.degree → ℂ)) hT
  have heq : (∑ x : G, if A x then φ.values x else 0) / (φ.degree : ℂ) = a := by
    rw [div_eq_iff (Nat.cast_ne_zero.mpr φ.positive.ne'), hr]
    simpa [T, map_sum, apply_ite, Representation.character] using htrace.symm
  rw [heq]
  have : Module.Finite ℤ (MonoidAlgebra ℤ G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G ℤ)
  let S : MonoidAlgebra ℤ G := ∑ x : G, if A x then MonoidAlgebra.single x 1 else 0
  have hi := (IsIntegral.of_finite ℤ S).map (MonoidAlgebra.lift ℤ _ G ρ)
  apply (isIntegral_algebraMap_iff
    (algebraMap ℂ (Module.End ℂ (Fin φ.degree → ℂ))).injective).mp
  rw [Algebra.algebraMap_eq_smul_one, hT]
  simpa [T, S, map_sum, apply_ite, MonoidAlgebra.lift_single] using hi

/-- The values on all powers of a single group element are power sums of the same
    algebraic integers, since the operator has finite order in characteristic zero. -/
lemma exists_power_sum_roots {G : Type} [Group G] [Finite G] (φ : IrreducibleCharacter G)
    (x : G) : ∃ d : ℕ, ∃ z : Fin d → AlgebraicIntegers,
      (∀ i, (z i : ℂ) ^ orderOf x = 1) ∧ ∀ n : ℕ, φ.values (x ^ n) = ∑ i, (z i : ℂ) ^ n := by
  classical
  obtain ⟨ρ, _, hρ⟩ := φ.realized
  have hfin : (ρ x) ^ orderOf x = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hsem : Module.End.IsSemisimple (ρ x) := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (1 : ℂ)
        (Nat.cast_ne_zero.mpr (orderOf_pos x).ne') one_ne_zero).squarefree
    simp [hfin]
  let S := ⋃ μ : ℂ, (Module.End.eigenspace (ρ x) μ : Set (Fin φ.degree → ℂ))
  have hspan : Submodule.span ℂ S = ⊤ := by
    simp only [S, Submodule.span_iUnion, Submodule.span_eq, hsem.iSup_eigenspace_eq_top]
  obtain ⟨f, hf, hsf, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  let d := Module.finrank ℂ (Submodule.span ℂ S)
  let b : Module.Basis (Fin d) ℂ (Fin φ.degree → ℂ) :=
    Module.Basis.mk hli (hsf.trans hspan).ge
  have hev (i : Fin d) : ∃ μ : ℂ, Module.End.HasEigenvector (ρ x) μ (b i) := by
    obtain ⟨μ, hμ⟩ := Set.mem_iUnion.mp (hf i)
    refine ⟨μ, ?_, b.ne_zero i⟩
    simp only [b, Module.Basis.coe_mk]
    exact hμ
  choose μ hμ using hev
  have hroot (i : Fin d) : μ i ^ orderOf x = 1 := by
    have he := (hμ i).pow_apply (orderOf x)
    rw [hfin, Module.End.one_apply] at he
    exact smul_left_injective ℂ (b.ne_zero i) (he.symm.trans (one_smul ℂ (b i)).symm)
  have hint (i : Fin d) : IsIntegral ℤ (μ i) := by
    apply IsIntegral.of_pow (orderOf_pos x)
    rw [hroot]
    exact isIntegral_one
  refine ⟨d, fun i => ⟨μ i, hint i⟩, hroot, fun n => ?_⟩
  rw [hρ, Representation.character, map_pow, LinearMap.trace_eq_matrix_trace ℂ b,
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, (hμ i).pow_apply]
  simp

lemma congruent_value_mul {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (P : Ideal AlgebraicIntegers) (hP : P.IsMaximal) (hpP : (p : AlgebraicIntegers) ∈ P)
    (φ : IrreducibleCharacter G) {x q : G} (hxq : Commute x q) (hq : q ^ p = 1) :
    Congruent P (φ.values (x * q)) (φ.values x) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (AlgebraicIntegers ⧸ P) p := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact hpP
  obtain ⟨d, z, _, hz⟩ := exists_power_sum_roots φ (x * q)
  obtain ⟨e, w, _, hw⟩ := exists_power_sum_roots φ x
  have heq : ∑ i, z i ^ p = ∑ j, w j ^ p := by
    apply Subtype.ext
    change (integralClosure ℤ ℂ).val (∑ i, z i ^ p) =
      (integralClosure ℤ ℂ).val (∑ j, w j ^ p)
    simp only [map_sum, map_pow]
    change (∑ i, (z i : ℂ) ^ p) = ∑ j, (w j : ℂ) ^ p
    rw [← hz p, ← hw p, hxq.mul_pow, hq, mul_one]
  refine ⟨(∑ i, z i) - ∑ j, w j, ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    apply frobenius_inj (AlgebraicIntegers ⧸ P) p
    simpa only [map_sum, frobenius_def, map_pow] using congrArg (Ideal.Quotient.mk P) heq
  · change (integralClosure ℤ ℂ).val ((∑ i, z i) - ∑ j, w j) = _
    rw [map_sub, map_sum, map_sum]
    simpa using congrArg₂ (· - ·) (hz 1).symm (hw 1).symm

lemma centralValue_isIntegral {G : Type} [Group G] [Finite G] (φ : IrreducibleCharacter G)
    (g : G) : IsIntegral ℤ (centralValue φ g) := by
  classical
  let := Fintype.ofFinite G
  have hA : ∀ x y : G, IsConj x y → (IsConj g x ↔ IsConj g y) :=
    fun _ _ hxy => ⟨fun h => h.trans hxy, fun h => h.trans hxy.symm⟩
  rw [central_sum]
  exact sum_class_isIntegral φ (IsConj g) hA

end

/-! Orthogonality and the global defect-zero obstruction -/

section

lemma values_isIntegral {G : Type} [Group G] [Finite G] (φ : IrreducibleCharacter G)
    (g : G) : IsIntegral ℤ (φ.values g) := by
  obtain ⟨d, z, _, he⟩ := exists_power_sum_roots φ g
  have h := he 1
  simp only [pow_one] at h
  rw [h]
  exact IsIntegral.sum _ fun i _ => (z i).2

lemma sum_values_self {G : Type} [Group G] [Fintype G] (φ : IrreducibleCharacter G) :
    ∑ g : G, φ.values g * φ.values g⁻¹ = (Nat.card G : ℂ) := by
  classical
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have := invertibleOfNonzero hG
  obtain ⟨ρ, hρ, hr⟩ := φ.realized
  have h := Representation.char_orthonormal ρ ρ
  rw [if_pos ⟨Representation.Equiv.refl ρ⟩] at h
  rw [hr]
  simpa [← mul_assoc, mul_inv_cancel₀ hG] using congrArg ((Nat.card G : ℂ) * ·) h

lemma sum_centralValues {G : Type} [Group G] [Fintype G] [Fintype (ConjClasses G)]
    (r : ConjClasses G → G) (hr : ∀ c, ConjClasses.mk (r c) = c)
    (φ ψ : IrreducibleCharacter G) :
    (∑ c : ConjClasses G, centralValue ψ (r c) * φ.values (r c)⁻¹) =
      (∑ g : G, ψ.values g * φ.values g⁻¹) / (ψ.degree : ℂ) := by
  classical
  rw [← Fintype.sum_fiberwise (@ConjClasses.mk G _) (fun g => ψ.values g * φ.values g⁻¹),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hcard : Nat.card {g : G // IsConj (r c) g} =
      Nat.card {g : G // ConjClasses.mk g = c} := by
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl G) fun g => ?_)
    change IsConj (r c) g ↔ ConjClasses.mk g = c
    rw [← ConjClasses.mk_eq_mk_iff_isConj, hr c, eq_comm]
  have hsum : (∑ g : {g : G // ConjClasses.mk g = c}, ψ.values g * φ.values (g : G)⁻¹) =
      ∑ _g : {g : G // ConjClasses.mk g = c}, ψ.values (r c) * φ.values (r c)⁻¹ := by
    refine Finset.sum_congr rfl fun g _ => ?_
    have hc : IsConj (r c) (g : G) :=
      ConjClasses.mk_eq_mk_iff_isConj.mp ((hr c).trans g.property.symm)
    obtain ⟨x, hx⟩ := isConj_iff.mp hc
    obtain ⟨ρ, _, hρ⟩ := φ.realized
    obtain ⟨σ, _, hσ⟩ := ψ.realized
    rw [← hx, hρ, hσ, Representation.char_conj, mul_inv_rev, inv_inv, mul_inv_rev,
      ← mul_assoc, Representation.char_conj]
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, centralValue, hcard,
    Nat.card_eq_fintype_card]
  ring

/-- In a block containing two different degrees, orthogonality detects the ratio
    |G| / φ(1) as an element of the given ideal. -/
lemma sameBlock_degree_quotient_mem {G : Type} [Group G] [Finite G]
    {P : Ideal AlgebraicIntegers} {φ ψ : IrreducibleCharacter G} (hb : SameBlock P φ ψ)
    (hne : φ.degree ≠ ψ.degree) :
    ∃ a : AlgebraicIntegers, a ∈ P ∧ (a : ℂ) = (Nat.card G : ℂ) / (φ.degree : ℂ) := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite (ConjClasses G)
  choose r hr using (fun c : ConjClasses G => c.exists_rep)
  choose b hmem heq using (fun g => hb g)
  let v : ConjClasses G → AlgebraicIntegers :=
    fun c => ⟨φ.values (r c)⁻¹, values_isIntegral φ _⟩
  refine ⟨∑ c, b (r c) * v c, P.sum_mem (fun c _ => P.mul_mem_right _ (hmem _)), ?_⟩
  change (integralClosure ℤ ℂ).val (∑ c, b (r c) * v c) = _
  rw [map_sum]
  calc
    _ = ∑ c, (centralValue φ (r c) * φ.values (r c)⁻¹ -
        centralValue ψ (r c) * φ.values (r c)⁻¹) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul]
      change (b (r c) : ℂ) * φ.values (r c)⁻¹ = _
      rw [heq, sub_mul]
    _ = _ := by
      rw [Finset.sum_sub_distrib, sum_centralValues r hr, sum_centralValues r hr,
        sum_values_self, irr_orthogonal ψ φ (fun e => hne (congrArg IrreducibleCharacter.degree e.symm)),
        zero_div, sub_zero]

lemma sameBlock_ne_zero {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hv : padicValNat p (Nat.card G) = 1) {P : Ideal AlgebraicIntegers} (hP : P.IsMaximal)
    (hpP : (p : AlgebraicIntegers) ∈ P) {φ ψ : IrreducibleCharacter G}
    (hb : SameBlock P φ ψ) (hψ : 0 < defect p ψ) : defect p φ ≠ 0 := by
  intro hφ
  have hne : φ.degree ≠ ψ.degree := by
    intro he
    unfold defect at hφ hψ
    rw [he] at hφ
    exact hψ.ne' hφ
  obtain ⟨a, ha, he⟩ := sameBlock_degree_quotient_mem hb hne
  have hdiv : p ∣ φ.degree := by
    apply dvd_of_one_le_padicValNat
    unfold defect at hφ
    omega
  obtain ⟨k, hk⟩ := hdiv
  obtain ⟨m, hm⟩ := dvd_of_one_le_padicValNat hv.ge
  have hc : p.Coprime m := by
    apply hp.coprime_iff_not_dvd.mpr
    rintro ⟨n, hn⟩
    have h2 : p ^ 2 ∣ Nat.card G := by
      rw [hm, hn, ← mul_assoc, ← pow_two]
      exact dvd_mul_right _ _
    have := (padicValNat_dvd_iff_le_of_ne_one hp.ne_one Nat.card_pos.ne').mp h2
    omega
  have heq : (m : AlgebraicIntegers) = a * (k : AlgebraicIntegers) := by
    apply Subtype.ext
    change (integralClosure ℤ ℂ).val (m : AlgebraicIntegers) =
      (integralClosure ℤ ℂ).val (a * (k : AlgebraicIntegers))
    rw [map_mul, map_natCast, map_natCast]
    change (m : ℂ) = (a : ℂ) * (k : ℂ)
    have hk0 : (k : ℂ) ≠ 0 := by
      apply Nat.cast_ne_zero.mpr
      exact (mul_ne_zero_iff.mp (hk ▸ φ.positive.ne' : p * k ≠ 0)).2
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [he, hm, hk, Nat.cast_mul, Nat.cast_mul]
    field_simp
  have : P.IsPrime := hP.isPrime
  apply Ideal.IsPrime.notMem_of_isCoprime_of_mem hc.cast hpP
  rw [heq]
  exact P.mul_mem_right _ ha

end

/-! The normal Sylow subgroup and convolution in characteristic p -/

section

lemma sum_normal_scalar {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (Q : Subgroup G) [Q.Normal] [Fintype Q] :
    (∑ q : Q, ρ q) = 0 ∨ (∑ q : Q, ρ q) = (Nat.card Q : ℂ) • (1 : Module.End ℂ V) := by
  let T := ∑ q : Q, ρ q
  have hc (g : G) : T * ρ g = ρ g * T := by
    dsimp [T]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (MulAut.conjNormal g).symm.toEquiv _ _ fun q => ?_
    change ρ (q : G) * ρ g = ρ g * ρ (((MulAut.conjNormal g).symm q : Q) : G)
    rw [MulAut.conjNormal_symm_apply, ← map_mul, ← map_mul, ← mul_assoc, mul_inv_cancel_left]
  obtain ⟨a, ha⟩ := scalar_of_commutes ρ T hc
  have ht (q : Q) : ρ q * T = T := by
    unfold T
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft q) _ _ fun r => ?_
    exact (map_mul ρ (q : G) (r : G)).symm
  by_cases h : T = 0
  · exact Or.inl h
  right
  have hsq : T * T = (Nat.card Q : ℂ) • T := by
    calc T * T = (∑ q : Q, ρ q) * T := rfl
      _ = (Nat.card Q : ℂ) • T := by
        rw [Finset.sum_mul]
        simp only [ht, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
          Nat.cast_smul_eq_nsmul]
  have heq : a = (Nat.card Q : ℂ) := by
    apply smul_left_injective ℂ h
    calc a • T = (a • (1 : Module.End ℂ V)) * T := by simp
      _ = _ := by rw [← ha, hsq]
  exact heq ▸ ha

lemma values_normal_sum {G : Type} [Group G] (Q : Subgroup G) [Q.Normal] [Fintype Q]
    (φ : IrreducibleCharacter G) (x y : G) :
    (∑ q : Q, φ.values (x * q * y)) = 0 ∨
      (∑ q : Q, φ.values (x * q * y)) = (Nat.card Q : ℂ) * φ.values (x * y) := by
  obtain ⟨ρ, hρ, hv⟩ := φ.realized
  rw [hv]
  simp only [Representation.character, map_mul, ← map_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  rcases sum_normal_scalar ρ Q with h | h
  · left
    simp [h]
  · right
    simp [h]

lemma values_convolution {G : Type} [Group G] [Fintype G]
    (φ : IrreducibleCharacter G) (g : G) :
    (φ.degree : ℂ) * (∑ h : G, φ.values (h * g⁻¹) * φ.values h⁻¹) =
      (Nat.card G : ℂ) * φ.values g⁻¹ := by
  obtain ⟨a, ha⟩ := schur_convolution (MonoidHom.id G) φ (fun h => φ.values h⁻¹) (by
    intro x
    refine ⟨MulAut.conj x⁻¹, fun h => ?_, fun h => ?_⟩
    · simp [mul_assoc]
    · exact irr_class φ (isConj_inv (isConj_iff.mpr ⟨x⁻¹, rfl⟩).symm))
  simp only [MonoidHom.id_apply] at ha
  have h1 := ha 1
  simp only [mul_one, sum_values_self, value_one] at h1
  rw [ha g⁻¹, h1]
  ring

/- In characteristic p the difference of an order-p translation from the
identity is nilpotent. Its last nonzero iterate gives a fixed vector. -/
lemma fixed_of_difference {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] {p : ℕ} [Fact p.Prime] [CharP K p] (T : Module.End K V)
    (hT : T ^ p = 1) (S : V → Prop) (stable : ∀ w, S w → S (T w - w))
    (v : V) (hv : v ≠ 0) (hs : S v) :
    ∃ w, w ≠ 0 ∧ S w ∧ T w = w := by
  have : CharP (Module.End K V) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap K (Module.End K V)) p
      (Fact.out : p.Prime).ne_zero
  have hnil : (T - 1) ^ p = 0 := by
    rw [sub_pow_char_of_commute p (Commute.one_right T), hT, one_pow, sub_self]
  suffices h : ∀ m : ℕ, ∀ x, x ≠ 0 → S x → ((T - 1) ^ m) x = 0 →
      ∃ w, w ≠ 0 ∧ S w ∧ T w = w by
    exact h p v hv hs (by rw [hnil]; rfl)
  intro m
  induction m with
  | zero =>
    intro x hx _ heq
    exact (hx (by simpa using heq)).elim
  | succ m ih =>
    intro x hx hxS heq
    by_cases he : T x = x
    · exact ⟨x, hx, hxS, he⟩
    rw [pow_succ, Module.End.mul_apply] at heq
    exact ih (T x - x) (sub_ne_zero.mpr he) (stable x hxS) heq

lemma invariant_convolution_vector {G K : Type} [Group G] [Fintype G] [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (Q : Subgroup G) (hQ : Nat.card Q = p)
    (a : G → K) (n : K) (v : G → K) (hv : v ≠ 0)
    (he : ∀ g : G, (∑ h : G, a (h * g⁻¹) * v h) = n * v g) :
    ∃ w : G → K, w ≠ 0 ∧ (∀ g : G, (∑ h : G, a (h * g⁻¹) * w h) = n * w g) ∧
      ∀ g : G, ∀ q : Q, w (g * q) = w g := by
  have : IsCyclic Q := isCyclic_of_prime_card hQ
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := Q)
  let T : Module.End K (G → K) :=
    { toFun := fun w g => w (g * q)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ht (m : ℕ) (w : G → K) (g : G) : (T ^ m) w g = w (g * (q : G) ^ m) := by
    induction m generalizing g with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      change (T ^ m) w (g * q) = _
      rw [ih, mul_assoc, pow_succ']
  have hT : T ^ p = 1 := by
    ext w g
    rw [ht, ← Q.coe_pow, ← hQ, pow_card_eq_one', Q.coe_one, mul_one]
    rfl
  let S := fun w : G → K => ∀ g : G, (∑ h : G, a (h * g⁻¹) * w h) = n * w g
  have stable : ∀ w, S w → S (T w - w) := by
    intro w hw g
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hw g]
    congr 1
    refine Eq.trans ?_ (hw (g * q))
    refine Fintype.sum_equiv (Equiv.mulRight (q : G)) _ _ fun h => ?_
    change a (h * g⁻¹) * w (h * q) = a (h * q * (g * q)⁻¹) * w (h * q)
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  obtain ⟨w, hw, hwe, hf⟩ := fixed_of_difference (p := p) T hT S stable v hv he
  refine ⟨w, hw, hwe, fun g r => ?_⟩
  obtain ⟨m, rfl : q ^ m = r⟩ := mem_powers_iff_mem_zpowers.mpr (hq r)
  rw [Q.coe_pow, ← ht m w g]
  have hfix : (T ^ m) w = w := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Module.End.mul_apply, hf, ih]
  rw [hfix]

lemma convolution_reduction {G A K : Type} [Group G] [Fintype G] [CommRing A] [IsDomain A]
    [Field K] (f : A →+* K) (a : G → A) (n : A) (v : G → A) (hv : v ≠ 0)
    (he : ∀ g : G, (∑ h : G, a (h * g⁻¹) * v h) = n * v g) :
    ∃ w : G → K, w ≠ 0 ∧ ∀ g : G, (∑ h : G, f (a (h * g⁻¹)) * w h) = f n * w g := by
  classical
  let M : Matrix G G A := Matrix.of fun g h => a (h * g⁻¹)
  have hdet : (M - n • (1 : Matrix G G A)).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
    exact funext he
  have hmap := congrArg f hdet
  have hsmul : f.mapMatrix (n • (1 : Matrix G G A)) = f n • (1 : Matrix G G K) := by
    ext i j
    by_cases heq : i = j <;> simp [heq]
  rw [RingHom.map_det, map_zero, map_sub, hsmul] at hmap
  obtain ⟨w, hw, hw'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hmap
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw'
  exact ⟨w, hw, fun g => congrFun hw' g⟩

lemma convolution_fixed_zero {G K : Type} [Group G] [Fintype G] [Field K]
    (Q : Subgroup G) [Fintype Q] (a : G → K) (w : G → K)
    (ha : ∀ x y : G, (∑ q : Q, a (x * q * y)) = 0)
    (hw : ∀ x : G, ∀ q : Q, w (x * q) = w x) (g : G) :
    (∑ h : G, a (h * g⁻¹) * w h) = 0 := by
  classical
  let : Fintype (G ⧸ Q) := Fintype.ofFinite _
  rw [← Fintype.sum_fiberwise (QuotientGroup.mk : G → G ⧸ Q) (fun h => a (h * g⁻¹) * w h)]
  refine Finset.sum_eq_zero fun c _ => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  let e : Q ≃ {z : G // QuotientGroup.mk z = (x : G ⧸ Q)} :=
    { toFun := fun q => ⟨x * q, (QuotientGroup.eq.mpr (by simp)).symm⟩
      invFun := fun z => ⟨x⁻¹ * z, QuotientGroup.eq.mp z.property.symm⟩
      left_inv := fun q => Subtype.ext (inv_mul_cancel_left _ _)
      right_inv := fun z => Subtype.ext (mul_inv_cancel_left _ _) }
  rw [← e.sum_comp]
  change (∑ q : Q, a (x * q * g⁻¹) * w (x * q)) = 0
  simp_rw [hw]
  rw [← Finset.sum_mul, ha, zero_mul]

/- Write the degree and group order as p times d and n. The convolution matrix
with entries d times the character has eigenvalue n. Its determinant relation
survives reduction modulo P, with n nonzero. A Sylow-fixed eigenvector then
contradicts the vanishing of all coset sums modulo P. -/
lemma normal_sylow_degree {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hv : padicValNat p (Nat.card G) = 1) (Q : Sylow p G) (hn : (Q : Subgroup G).Normal)
    (P : Ideal AlgebraicIntegers) (hP : P.IsMaximal) (hpP : (p : AlgebraicIntegers) ∈ P)
    (φ : IrreducibleCharacter G) : ¬ p ∣ φ.degree := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let : Fintype G := Fintype.ofFinite _
  let : Fintype (Q : Subgroup G) := Fintype.ofFinite _
  have hQ : Nat.card (Q : Subgroup G) = p := by
    rw [Q.card_eq_multiplicity, Nat.factorization_def _ hp, hv, pow_one]
  let : Field (AlgebraicIntegers ⧸ P) := Ideal.Quotient.field P
  let f := Ideal.Quotient.mk P
  have : CharP (AlgebraicIntegers ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpP)
  rintro ⟨d, hd⟩
  obtain ⟨n, hG⟩ : p ∣ Nat.card G := hQ ▸ (Q : Subgroup G).card_subgroup_dvd_card
  have hnp : ¬ p ∣ n := by
    intro h
    have hdvd : p ^ 2 ∣ Nat.card G := by rw [hG, sq]; exact mul_dvd_mul_left _ h
    have := (padicValNat_dvd_iff_le (Nat.card_pos (α := G)).ne').mp hdvd
    omega
  let u : G → AlgebraicIntegers := fun g => ⟨φ.values g, values_isIntegral φ g⟩
  let a : G → AlgebraicIntegers := fun g => d * u g
  let v : G → AlgebraicIntegers := fun g => u g⁻¹
  have hne : v ≠ 0 := by
    intro he
    have h1 : φ.values 1 = (φ.degree : ℂ) := by
      obtain ⟨ρ, _, heq⟩ := φ.realized
      simp [heq]
    have hz := congrArg (fun z : AlgebraicIntegers => (z : ℂ)) (congrFun he 1)
    simp [v, u, h1, φ.positive.ne'] at hz
  have he (g : G) : (∑ h : G, a (h * g⁻¹) * v h) = (n : AlgebraicIntegers) * v g := by
    apply Subtype.ext
    have hconv := values_convolution φ g
    rw [hd, hG, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc] at hconv
    have hc := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℂ) ≠ 0) hconv
    simpa [a, v, u, Finset.mul_sum, mul_assoc] using hc
  obtain ⟨w, hw, hwe⟩ := convolution_reduction f a n v hne he
  obtain ⟨z, hz, hze, hf⟩ :=
    invariant_convolution_vector (p := p) (Q : Subgroup G) hQ (fun x => f (a x)) (f n) w hw hwe
  have ha (x y : G) : (∑ q : (Q : Subgroup G), f (a (x * q * y))) = 0 := by
    have hu : (∑ q : (Q : Subgroup G), u (x * q * y)) = 0 ∨
        (∑ q : (Q : Subgroup G), u (x * q * y)) = (p : AlgebraicIntegers) * u (x * y) := by
      rcases values_normal_sum (Q : Subgroup G) φ x y with h | h
      · left
        apply Subtype.ext
        simpa [u] using h
      · right
        apply Subtype.ext
        rw [hQ] at h
        simpa [u] using h
    simp only [a, ← map_sum, ← Finset.mul_sum]
    rcases hu with h | h <;> simp [h]
  have hnz : f n ≠ 0 := by
    rw [map_natCast, Ne, CharP.cast_eq_zero_iff _ p]
    exact hnp
  apply hz
  funext g
  have heq := hze g
  rw [convolution_fixed_zero (Q : Subgroup G) (fun x => f (a x)) z ha hf g] at heq
  exact (mul_eq_zero.mp heq.symm).resolve_left hnz

end

/-! The quotient by a maximal normal p′-subgroup -/

section

open Subgroup

-- A maximal normal subgroup of order prime to p kills every normal
-- subgroup of order prime to p in the quotient.
lemma exists_quotient_no_normal_prime_to {G : Type} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) :
    ∃ K : Subgroup G, ∃ _ : K.Normal, ¬ p ∣ Nat.card K ∧
      ∀ H : Subgroup (G ⧸ K), H.Normal → ¬ p ∣ Nat.card H → H = ⊥ := by
  obtain ⟨K, ⟨hn, hk⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun K : Subgroup G => K.Normal ∧ ¬ p ∣ Nat.card K)
    ⟨⊥, inferInstance, by rw [card_bot]; exact hp.not_dvd_one⟩
  refine ⟨K, hn, hk, ?_⟩
  intro H hnH hH
  have hle : K ≤ H.comap (QuotientGroup.mk' K) := by
    simpa only [QuotientGroup.ker_mk'] using H.ker_le_comap (QuotientGroup.mk' K)
  have hcard : Nat.card (H.comap (QuotientGroup.mk' K)) = Nat.card K * Nat.card H :=
    QuotientGroup.card_preimage_mk K (H : Set (G ⧸ K))
  have he : H.comap (QuotientGroup.mk' K) = K :=
    le_antisymm (hmax ⟨inferInstance, by rw [hcard]; exact hp.not_dvd_mul hk hH⟩ hle) hle
  have h1 : Nat.card K * Nat.card H = Nat.card K * 1 := by rw [← hcard, he, mul_one]
  exact card_eq_one.mp (Nat.eq_of_mul_eq_mul_left Nat.card_pos h1)

-- A minimal normal subgroup is abelian, and its Sylow subgroup is characteristic.
lemma sylow_normal_no_normal_prime_to {G : Type} [Group G] [Finite G]
    [Group.IsSolvable G] {p : ℕ} (hp : p.Prime) (hv : padicValNat p (Nat.card G) = 1)
    (hcore : ∀ H : Subgroup G, H.Normal → ¬ p ∣ Nat.card H → H = ⊥)
    (Q : Sylow p G) : (Q : Subgroup G).Normal := by
  have : Fact p.Prime := ⟨hp⟩
  have htop : (⊤ : Subgroup G) ≠ ⊥ := by
    intro h
    have he : Nat.card G = 1 := by rw [← Subgroup.card_top, h, card_bot]
    have hz := padicValNat.eq_zero_of_not_dvd (show ¬ p ∣ Nat.card G from he ▸ hp.not_dvd_one)
    exact zero_ne_one (hz.symm.trans hv)
  obtain ⟨A, ⟨hn, ha⟩, hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun A : Subgroup G => A.Normal ∧ A ≠ ⊥) ⟨⊤, inferInstance, htop⟩
  have : IsMulCommutative A := by
    apply commutator_self_eq_bot_iff.mp
    by_contra hne
    have hlt := Group.IsSolvable.commutator_lt_of_ne_bot ha
    exact hlt.not_ge (hmin ⟨inferInstance, hne⟩ hlt.le)
  have hd : p ∣ Nat.card A := by_contra fun h => ha (hcore A hn h)
  let T : Sylow p A := Classical.arbitrary _
  have : (T : Subgroup A).Characteristic :=
    T.characteristic_of_normal (normal_of_isMulCommutative _)
  have hnormal : (T.map A.subtype).Normal := inferInstance
  have hle : T.map A.subtype ≤ (Q : Subgroup G) :=
    (T.isPGroup'.map A.subtype).le_sylow_of_normal Q
  have hne : T.map A.subtype ≠ ⊥ :=
    fun h => T.ne_bot_of_dvd_card hd ((map_eq_bot_iff_of_injective _ A.subtype_injective).mp h)
  have hdiv : p ∣ Nat.card (T.map A.subtype) :=
    (T.isPGroup'.map A.subtype).card_eq_or_dvd.resolve_left (fun h => hne (card_eq_one.mp h))
  have heq : T.map A.subtype = (Q : Subgroup G) := by
    apply eq_of_le_of_card_ge hle
    rw [Q.card_eq_multiplicity, Nat.factorization_def _ hp, hv, pow_one]
    exact Nat.le_of_dvd Nat.card_pos hdiv
  rw [← heq]
  exact hnormal

-- In the centralizer the transfer kernel is a characteristic normal complement.
lemma transfer_ker_characteristic {G : Type} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (T : Sylow p G)
    (hc : normalizer (T : Set G) ≤ centralizer (T : Set G)) :
    (MonoidHom.transferSylow T hc).ker.Characteristic := by
  let f := MonoidHom.transferSylow T hc
  have hpf : ¬ p ∣ Nat.card f.ker := MonoidHom.not_dvd_card_ker_transferSylow T hc
  apply characteristic_iff_map_le.mpr
  intro e
  apply (map_eq_bot_iff _ (f := f)).mp
  apply card_eq_one.mp
  refine (T.isPGroup'.to_subgroup _).card_eq_or_dvd.resolve_right ?_
  intro hd
  exact hpf ((hd.trans (card_map_dvd _ _)).trans (card_map_dvd _ _))

lemma centralizer_sylow_no_normal_prime_to {G : Type} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hcore : ∀ H : Subgroup G, H.Normal → ¬ p ∣ Nat.card H → H = ⊥)
    (Q : Sylow p G) [Q.Normal] [IsMulCommutative Q] :
    centralizer (Q : Set G) = (Q : Subgroup G) := by
  let C := centralizer (Q : Set G)
  have : C.Normal := Subgroup.normal_centralizer (H := (Q : Subgroup G))
  have hQC : (Q : Subgroup G) ≤ C := Q.le_centralizer
  let T : Sylow p C := Q.subtype hQC
  have hc : normalizer (T : Set C) ≤ centralizer (T : Set C) := by
    intro c _ t ht
    exact Subtype.ext (c.2 (t : G) ht)
  let L := (MonoidHom.transferSylow T hc).ker
  have : L.Characteristic := transfer_ker_characteristic T hc
  have hn : (L.map C.subtype).Normal := inferInstance
  have hL : L = ⊥ := by
    apply (L.map_eq_bot_iff_of_injective C.subtype_injective).mp
    exact hcore _ hn (fun h => MonoidHom.not_dvd_card_ker_transferSylow T hc
      (h.trans (L.card_map_dvd _)))
  have htop : (T : Subgroup C) = ⊤ := by
    have hs : L ⊔ (T : Subgroup C) = ⊤ :=
      (MonoidHom.ker_transferSylow_isComplement' T hc).sup_eq_top
    rwa [hL, bot_sup_eq] at hs
  exact le_antisymm (subgroupOf_eq_top.mp htop) hQC

-- Pulling back a self-centralizing normal subgroup of order p gives
-- the kernel of a map to the cyclic automorphism group of order p - 1.
lemma cyclic_quotient_of_self_centralizing {G H : Type} [Group G] [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (f : G →* H) (B : Subgroup H) [B.Normal]
    (hb : Nat.card B = p) (hc : centralizer (B : Set H) = B) :
    ∃ _ : (B.comap f).Normal, IsCyclic (G ⧸ B.comap f) ∧ (B.comap f).index ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic B := isCyclic_of_prime_card hb
  have : IsCyclic (ZMod (Nat.card B))ˣ := by rw [hb]; infer_instance
  have : IsCyclic (MulAut B) :=
    isCyclic_of_injective (IsCyclic.mulAutMulEquiv B).toMonoidHom
      (IsCyclic.mulAutMulEquiv B).injective
  have hk : (MulAut.conjNormal (H := B)).ker = centralizer (B : Set H) := by
    ext x
    rw [MonoidHom.mem_ker, mem_centralizer_iff]
    constructor
    · intro he y hy
      have h := congrArg (fun e : MulAut B => (e ⟨y, hy⟩ : H)) he
      change x * y * x⁻¹ = y at h
      exact (mul_inv_eq_iff_eq_mul.mp h).symm
    · intro h
      apply MulEquiv.ext
      intro y
      apply Subtype.ext
      change x * (y : H) * x⁻¹ = (y : H)
      exact mul_inv_eq_iff_eq_mul.mpr (h y y.2).symm
  let φ := (MulAut.conjNormal (H := B)).comp f
  have he : B.comap f = φ.ker := by
    change B.comap f = ((MulAut.conjNormal (H := B)).comp f).ker
    rw [← MonoidHom.comap_ker, hk, hc]
  rw [he]
  refine ⟨inferInstance, isCyclic_of_injective _ (QuotientGroup.kerLift_injective φ), ?_⟩
  have hd := card_dvd_of_injective _ (QuotientGroup.kerLift_injective φ)
  rwa [IsCyclic.card_mulAut, hb, Nat.totient_prime hp] at hd

lemma normalizer_inf_prime_to {G : Type} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {K : Subgroup G} [K.Normal] (hk : ¬ p ∣ Nat.card K)
    (Q : Sylow p G) :
    K ⊓ normalizer (Q : Set G) = K ⊓ centralizer (Q : Set G) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdis : Disjoint K (Q : Subgroup G) := by
    rw [disjoint_iff, ← card_eq_one]
    exact (Q.isPGroup'.to_le inf_le_right).card_eq_or_dvd.resolve_right
      (fun h => hk (h.trans (card_dvd_of_le inf_le_left)))
  refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left _ (centralizer_le_normalizer _))
  apply commutator_eq_bot_iff_le_centralizer.mp
  apply le_bot_iff.mp
  refine (le_inf ?_ ?_).trans hdis.eq_bot.le
  · exact (commutator_mono inf_le_left le_rfl).trans (commutator_le_left _ _)
  · exact le_normalizer_iff_commutator_le_right.mp inf_le_right

lemma common_generator_of_cyclic_subgroup {L : Type} [Group L] [Finite L]
    (C : Subgroup L) [IsCyclic C] {a b : L} (ha : a ∈ C) (hb : b ∈ C) :
    ∃ z : L, ∃ m n : ℕ, a = z ^ m ∧ b = z ^ n := by
  obtain ⟨z, hz⟩ := IsCyclic.exists_monoid_generator (α := C)
  obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp (hz ⟨a, ha⟩)
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp (hz ⟨b, hb⟩)
  exact ⟨z, m, n, congrArg Subtype.val hm.symm, congrArg Subtype.val hn.symm⟩

-- Outside the normal subgroup of order p, each centralizer injects into
-- the cyclic quotient, since any nontrivial intersection would contain all of B.
lemma commuting_cyclic_of_self_centralizing {L : Type} [Group L] [Finite L]
    {p : ℕ} (hp : p.Prime) (B : Subgroup L) [B.Normal] (hb : Nat.card B = p)
    (hc : centralizer (B : Set L) = B) (a b : L) (h : Commute a b) :
    ∃ z : L, ∃ m n : ℕ, a = z ^ m ∧ b = z ^ n := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic B := isCyclic_of_prime_card hb
  have : IsCyclic (L ⧸ B) := by
    obtain ⟨_, hcy, _⟩ := cyclic_quotient_of_self_centralizing hp (MonoidHom.id L) B hb hc
    exact hcy
  have hcentral (x : L) (hx : x ∉ B) : IsCyclic (centralizer ({x} : Set L)) := by
    let C := centralizer ({x} : Set L)
    have hd : Disjoint B C := by
      rw [disjoint_iff]
      by_contra hne
      have hdiv : Nat.card (B ⊓ C : Subgroup L) ∣ p := hb ▸ card_dvd_of_le inf_le_left
      have hcard := (hp.eq_one_or_self_of_dvd _ hdiv).resolve_left
        (fun he => hne (card_eq_one.mp he))
      have he : B ⊓ C = B := eq_of_le_of_card_ge inf_le_left (by rw [hcard, hb])
      have hle : B ≤ C := inf_eq_left.mp he
      apply hx
      rw [← hc]
      exact fun y hy => mem_centralizer_singleton_iff.mp (hle hy)
    apply isCyclic_of_injective ((QuotientGroup.mk' B).comp C.subtype)
    rw [← MonoidHom.ker_eq_bot_iff, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    exact subgroupOf_eq_bot.mpr hd
  by_cases ha : a ∈ B
  · by_cases hbb : b ∈ B
    · exact common_generator_of_cyclic_subgroup B ha hbb
    have := hcentral b hbb
    exact common_generator_of_cyclic_subgroup (centralizer ({b} : Set L))
      (mem_centralizer_singleton_iff.mpr h.eq) (mem_centralizer_singleton_iff.mpr rfl)
  have := hcentral a ha
  exact common_generator_of_cyclic_subgroup (centralizer ({a} : Set L))
    (mem_centralizer_singleton_iff.mpr rfl) (mem_centralizer_singleton_iff.mpr h.eq.symm)

lemma prime_structure_commuting {G : Type} [Group G] [Finite G] (hsol : Group.IsSolvable G)
    {p : ℕ} (hp : p.Prime) (hv : padicValNat p (Nat.card G) = 1) (Q : Sylow p G) :
    ∃ K : Subgroup G, ∃ _ : K.Normal, ¬ p ∣ Nat.card K ∧ K ⊔ normalizer (Q : Set G) = ⊤ ∧
      K ⊓ normalizer (Q : Set G) = K ⊓ centralizer (Q : Set G) ∧
      centralizer (Q : Set G) = (K ⊓ centralizer (Q : Set G)) ⊔ (Q : Subgroup G) ∧
      (∀ a b : G ⧸ K, Commute a b → ∃ z : G ⧸ K, ∃ m n : ℕ, a = z ^ m ∧ b = z ^ n) ∧
      ∃ _ : (K ⊔ (Q : Subgroup G)).Normal, IsCyclic (G ⧸ (K ⊔ (Q : Subgroup G))) ∧
        (K ⊔ (Q : Subgroup G)).index ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, hn, hk, hcore⟩ := exists_quotient_no_normal_prime_to (G := G) hp
  have hqv : padicValNat p (Nat.card (G ⧸ K)) = 1 := by
    rw [← K.index_mul_card, K.index_eq_card,
      padicValNat.mul Nat.card_pos.ne' Nat.card_pos.ne',
      padicValNat.eq_zero_of_not_dvd hk, add_zero] at hv
    exact hv
  let f := QuotientGroup.mk' K
  let B := Q.mapSurjective (QuotientGroup.mk'_surjective K)
  have hb : Nat.card B = p := by
    rw [B.card_eq_multiplicity, Nat.factorization_def _ hp, hqv, pow_one]
  have : IsCyclic B := isCyclic_of_prime_card hb
  have : B.Normal := sylow_normal_no_normal_prime_to hp hqv hcore B
  have hc := centralizer_sylow_no_normal_prime_to hcore B
  have he : B.comap f = K ⊔ (Q : Subgroup G) := by
    change (Q.map (QuotientGroup.mk' K)).comap (QuotientGroup.mk' K) = _
    rw [comap_map_eq, QuotientGroup.ker_mk', sup_comm]
  have hstr := cyclic_quotient_of_self_centralizing hp f (B : Subgroup (G ⧸ K)) hb hc
  rw [he] at hstr
  obtain ⟨hn', hcy, hi⟩ := hstr
  refine ⟨K, hn, hk, ?_, normalizer_inf_prime_to hp hk Q, ?_,
    commuting_cyclic_of_self_centralizing hp (B : Subgroup (G ⧸ K)) hb hc, hn', hcy, hi⟩
  · have hs := Q.normalizer_sup_eq_top' (show (Q : Subgroup G) ≤ K ⊔ (Q : Subgroup G)
        from le_sup_right)
    rw [sup_left_comm, sup_of_le_left (show (Q : Subgroup G) ≤ normalizer (Q : Set G)
        from Q.le_normalizer)] at hs
    exact hs
  · have hQ : Nat.card Q = p := by
      rw [Q.card_eq_multiplicity, Nat.factorization_def _ hp, hv, pow_one]
    have : IsCyclic Q := isCyclic_of_prime_card hQ
    have hle : centralizer (Q : Set G) ≤ K ⊔ (Q : Subgroup G) := by
      rw [← he, ← map_le_iff_le_comap]
      have hl : (centralizer (Q : Set G)).map f ≤ centralizer (B : Set (G ⧸ K)) :=
        map_centralizer_le_centralizer_image _ _
      exact hl.trans hc.le
    refine le_antisymm ?_ (sup_le inf_le_right Q.le_centralizer)
    intro x hx
    obtain ⟨k, hkk, q, hqq, rfl⟩ := mem_sup_of_normal_left.mp (hle hx)
    exact mul_mem_sup ⟨hkk, (mul_mem_cancel_right (Q.le_centralizer hqq)).mp hx⟩ hqq

end

/-! Fixed points, fusion and class sums modulo P -/

section

open scoped Classical
open Subgroup MulAction

lemma cong_refl {P : Ideal AlgebraicIntegers} (x : ℂ) : Congruent P x x :=
  ⟨0, P.zero_mem, by simp⟩

lemma cong_symm {P : Ideal AlgebraicIntegers} {x y : ℂ} (h : Congruent P x y) :
    Congruent P y x := by
  obtain ⟨a, ha, he⟩ := h
  exact ⟨-a, P.neg_mem ha, by rw [Subalgebra.coe_neg, he, neg_sub]⟩

lemma cong_trans {P : Ideal AlgebraicIntegers} {x y z : ℂ}
    (h : Congruent P x y) (k : Congruent P y z) : Congruent P x z := by
  obtain ⟨a, ha, he⟩ := h
  obtain ⟨b, hb, hf⟩ := k
  exact ⟨a + b, P.add_mem ha hb, by rw [Subalgebra.coe_add, he, hf, sub_add_sub_cancel]⟩

lemma cong_sum {P : Ideal AlgebraicIntegers} {X : Type} [Fintype X] {f g : X → ℂ}
    (h : ∀ x, Congruent P (f x) (g x)) : Congruent P (∑ x, f x) (∑ x, g x) := by
  unfold OMA.S_wp_dade_s_conjecture.Congruent at h
  choose a ha he using h
  refine ⟨∑ x, a x, P.sum_mem fun x _ => ha x, ?_⟩
  change (integralClosure ℤ ℂ).val (∑ x, a x) = _
  rw [map_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => he x

lemma cong_cancel_nat {P : Ideal AlgebraicIntegers} {p n : ℕ} (hp : p.Prime)
    (hpP : (p : AlgebraicIntegers) ∈ P) (hn : ¬ p ∣ n)
    {x y : ℂ} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (h : Congruent P (n * x) (n * y)) : Congruent P x y := by
  obtain ⟨a, ha, he⟩ := h
  let b : AlgebraicIntegers := ⟨x - y, hx.sub hy⟩
  have hnb : (n : AlgebraicIntegers) * b ∈ P := by
    have heq : (n : AlgebraicIntegers) * b = a := by
      apply Subtype.ext
      change (integralClosure ℤ ℂ).val ((n : AlgebraicIntegers) * b) = (a : ℂ)
      rw [map_mul, map_natCast, he, ← mul_sub]
      rfl
    exact heq.symm ▸ ha
  refine ⟨b, ?_, rfl⟩
  obtain ⟨s, t, hst⟩ := (hp.coprime_iff_not_dvd.mpr hn).cast (R := AlgebraicIntegers)
  have hm : (s * p + t * n) * b ∈ P := by
    rw [add_mul, mul_assoc, mul_assoc]
    exact P.add_mem (P.mul_mem_left s (P.mul_mem_right b hpP)) (P.mul_mem_left t hnb)
  rwa [hst, one_mul] at hm

-- Each nontrivial orbit contributes a multiple of p, even with integral weights.
lemma sum_congr_fixed {A X : Type} [Group A] [Fintype X] [MulAction A X]
    {p : ℕ} (hp : p.Prime) (hA : IsPGroup p A)
    (P : Ideal AlgebraicIntegers) (hpP : (p : AlgebraicIntegers) ∈ P)
    (f : X → ℂ) (hf : ∀ x, IsIntegral ℤ (f x)) (hc : ∀ a : A, ∀ x : X, f x = f (a • x)) :
    Congruent P (∑ x, f x) (∑ x, if x ∈ fixedPoints A X then f x else 0) := by
  have : Fact p.Prime := ⟨hp⟩
  let π := @Quotient.mk'' X (orbitRel A X)
  rw [← Fintype.sum_fiberwise π f, ← Fintype.sum_fiberwise π
    (fun x => if x ∈ fixedPoints A X then f x else 0)]
  apply cong_sum
  intro c
  refine Quotient.inductionOn' c fun x => ?_
  have hmem (y : {y // π y = π x}) : (y : X) ∈ orbit A x := Quotient.exact' y.2
  by_cases h : x ∈ fixedPoints A X
  · apply cong_sum
    intro y
    rw [if_pos ((mem_fixedPoints'.mp h _ (hmem y)).symm ▸ h)]
    exact cong_refl _
  have hno (y : {y // π y = π x}) : (y : X) ∉ fixedPoints A X := by
    intro hy
    apply h
    rw [mem_fixedPoints'.mp hy x (mem_orbit_symm.mp (hmem y))]
    exact hy
  have hfib (y : {y // π y = π x}) : f y = f x := by
    obtain ⟨a, ha⟩ := mem_orbit_iff.mp (hmem y)
    rw [← ha]
    exact (hc a x).symm
  have hcard : Fintype.card {y // π y = π x} = Fintype.card (orbit A x) := by
    simp only [π, Quotient.eq'']
    congr
  obtain ⟨k, hk⟩ := hA.card_orbit x
  rw [Nat.card_eq_fintype_card] at hk
  have hk0 : k ≠ 0 := fun h0 => h (mem_fixedPoints_iff_card_orbit_eq_one.mpr
    (by rw [hk, h0, pow_zero]))
  change Congruent P (∑ y : {y // π y = π x}, f y)
    (∑ y : {y // π y = π x}, if (y : X) ∈ fixedPoints A X then f y else 0)
  simp only [hfib, if_neg (hno _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hcard, hk, mul_zero]
  have hpow : ((p ^ k : ℕ) : AlgebraicIntegers) ∈ P := by
    rw [Nat.cast_pow]
    exact P.pow_mem_of_mem hpP k (Nat.pos_of_ne_zero hk0)
  let b : AlgebraicIntegers := ⟨f x, hf x⟩
  refine ⟨_, P.mul_mem_right b hpow, ?_⟩
  change (integralClosure ℤ ℂ).val (((p ^ k : ℕ) : AlgebraicIntegers) * b) = _
  rw [map_mul, map_natCast, sub_zero]
  rfl

lemma sum_congr_centralized {G : Type} [Group G] {p : ℕ} (hp : p.Prime)
    (Q : Sylow p G) (P : Ideal AlgebraicIntegers) (hpP : (p : AlgebraicIntegers) ∈ P)
    (H : Subgroup G) [Fintype H] (hH : (Q : Subgroup G) ≤ normalizer (H : Set G))
    (f : H → ℂ) (hf : ∀ x, IsIntegral ℤ (f x))
    (hc : ∀ (q : Q) (x y : H), (q : G) * (x : G) * (q : G)⁻¹ = (y : G) → f x = f y) :
    Congruent P (∑ x : H, f x) (∑ x : H, if (x : G) ∈ centralizer (Q : Set G) then f x else 0) := by
  let : MulAction Q H := MulAction.compHom H (Subgroup.inclusion hH)
  have he (x : H) : x ∈ fixedPoints Q H ↔ (x : G) ∈ centralizer (Q : Set G) := by
    rw [mem_fixedPoints, mem_centralizer_iff]
    constructor
    · intro h q hq
      exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val (h ⟨q, hq⟩))
    · intro h q
      exact Subtype.ext (mul_inv_eq_iff_eq_mul.mpr (h q q.2))
  have h := sum_congr_fixed hp Q.isPGroup' P hpP f hf (fun q x => hc q x _ rfl)
  simpa only [he] using h

lemma sum_congr_global_fixed {G : Type} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (Q : Sylow p G) (P : Ideal AlgebraicIntegers) (hpP : (p : AlgebraicIntegers) ∈ P)
    (f : G → ℂ) (hf : ∀ x, IsIntegral ℤ (f x)) (hc : ∀ x y, IsConj x y → f x = f y) :
    Congruent P (∑ x, f x) (∑ x, if x ∈ centralizer (Q : Set G) then f x else 0) := by
  let : MulAction Q G := MulAction.compHom G (ConjAct.toConjAct.toMonoidHom.comp (Q : Subgroup G).subtype)
  have he (x : G) : x ∈ fixedPoints Q G ↔ x ∈ centralizer (Q : Set G) := by
    rw [mem_fixedPoints, mem_centralizer_iff]
    constructor
    · intro h q hq
      exact mul_inv_eq_iff_eq_mul.mp (h ⟨q, hq⟩)
    · intro h q
      exact mul_inv_eq_iff_eq_mul.mpr (h q q.2)
  have h := sum_congr_fixed hp Q.isPGroup' P hpP f hf
    (fun q x => hc x _ (isConj_iff.mpr ⟨(q : G), rfl⟩))
  simpa only [he] using h

-- Both weighted sums reduce to the same centralizer.
lemma compare_fixed_sums {G : Type} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (Q : Sylow p G) [Fintype (normalizer (Q : Set G))]
    (P : Ideal AlgebraicIntegers) (hpP : (p : AlgebraicIntegers) ∈ P)
    (f : G → ℂ) (hf : ∀ x, IsIntegral ℤ (f x)) (hc : ∀ x y, IsConj x y → f x = f y)
    (u : normalizer (Q : Set G) → ℂ) (hu : ∀ x, IsIntegral ℤ (u x))
    (hh : ∀ x y, IsConj x y → u x = u y)
    (h : ∀ x : normalizer (Q : Set G), (x : G) ∈ centralizer (Q : Set G) →
      Congruent P (f x) (u x)) : Congruent P (∑ x, f x) (∑ x, u x) := by
  let N := normalizer (Q : Set G)
  have hloc := sum_congr_centralized hp Q P hpP N (Q.le_normalizer.trans N.le_normalizer)
    u hu (fun q x y he => hh x y
      (isConj_iff.mpr ⟨(⟨q, Q.le_normalizer q.2⟩ : N), Subtype.ext he⟩))
  refine cong_trans (sum_congr_global_fixed hp Q P hpP f hf hc) (cong_trans ?_ (cong_symm hloc))
  have he :
      (∑ x : G, if x ∈ centralizer (Q : Set G) then f x else 0) =
      ∑ x : N, if (x : G) ∈ centralizer (Q : Set G) then f x else 0 := by
    let s := Finset.univ.filter fun x : G => x ∈ N
    calc
      _ = ∑ x ∈ s, if x ∈ centralizer (Q : Set G) then f x else 0 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ s)
        intro x hux hx
        exact if_neg (fun hc => hx (Finset.mem_filter.mpr ⟨hux, centralizer_le_normalizer _ hc⟩))
      _ = _ := Finset.sum_subtype (p := fun x => x ∈ N) (F := inferInstanceAs (Fintype N))
        s (fun x => by simp [s]) (fun x => if x ∈ centralizer (Q : Set G) then f x else 0)
  rw [he]
  apply cong_sum
  intro x
  by_cases hx : (x : G) ∈ centralizer (Q : Set G)
  · simpa only [if_pos hx] using h x hx
  · simp only [if_neg hx]
    exact cong_refl _

lemma class_indicator_invariant {G H : Type} [Group G] [Group H] [DecidableRel (@IsConj G _)] (e : H →* G) (g : G)
    (u : H → ℂ) (hu : ∀ x y, IsConj x y → u x = u y) (x y : H) (h : IsConj x y) :
    (if IsConj g (e x) then u x else 0) = (if IsConj g (e y) then u y else 0) := by
  have hxy := e.map_isConj h
  have hi : IsConj g (e x) ↔ IsConj g (e y) :=
    ⟨fun k => k.trans hxy, fun k => k.trans hxy.symm⟩
  simp only [hi, hu x y h]

lemma compare_class_sums {G : Type} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (Q : Sylow p G) [Fintype (normalizer (Q : Set G))]
    (P : Ideal AlgebraicIntegers) (hpP : (p : AlgebraicIntegers) ∈ P)
    (f : G → ℂ) (hf : ∀ x, IsIntegral ℤ (f x)) (hc : ∀ x y, IsConj x y → f x = f y)
    (u : normalizer (Q : Set G) → ℂ) (hu : ∀ x, IsIntegral ℤ (u x))
    (hh : ∀ x y, IsConj x y → u x = u y) (g : G)
    (h : ∀ x : normalizer (Q : Set G), (x : G) ∈ centralizer (Q : Set G) →
      IsConj g (x : G) → Congruent P (f x) (u x)) :
    Congruent P (∑ x : G, if IsConj g x then f x else 0)
      (∑ x : normalizer (Q : Set G), if IsConj g (x : G) then u x else 0) := by
  refine compare_fixed_sums hp Q P hpP (fun x => if IsConj g x then f x else 0)
    ?_ (class_indicator_invariant (MonoidHom.id G) g f hc)
    (fun x => if IsConj g (x : G) then u x else 0)
    ?_ (class_indicator_invariant (normalizer (Q : Set G)).subtype g u hh) ?_
  · intro x
    split
    · exact hf x
    · exact isIntegral_zero
  · intro x
    split
    · exact hu x
    · exact isIntegral_zero
  · intro x hx
    by_cases hgx : IsConj g (x : G)
    · simpa only [if_pos hgx] using h x hx hgx
    · simp only [if_neg hgx]
      exact cong_refl _

lemma class_card_prime_to {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (Q : Sylow p G) (x : G) (hx : x ∈ centralizer (Q : Set G)) :
    ¬ p ∣ Nat.card {y : G // IsConj x y} := by
  have : Fact p.Prime := ⟨hp⟩
  have he : Nat.card {y : G // IsConj x y} = (centralizer ({x} : Set G)).index := by
    have hi : (centralizer ({x} : Set G)).index = (stabilizer (ConjAct G) x).index :=
      (congrArg Subgroup.index (centralizer_eq_comap_stabilizer x)).trans
        (index_comap_of_surjective (stabilizer (ConjAct G) x)
          (f := (ConjAct.toConjAct (G := G)).toMonoidHom) ConjAct.toConjAct.surjective)
    rw [hi, index_eq_card, ← Nat.card_congr (orbitEquivQuotientStabilizer (ConjAct G) x)]
    apply Nat.card_congr
    exact Equiv.subtypeEquiv (Equiv.refl G) fun y => by
      change IsConj x y ↔ y ∈ orbit (ConjAct G) x
      rw [ConjAct.mem_orbit_conjAct, isConj_comm]
  have hle : (Q : Subgroup G) ≤ centralizer ({x} : Set G) := by
    intro q hq y hy
    obtain rfl : y = x := hy
    exact (hx q hq).symm
  rw [he]
  exact fun h => Q.not_dvd_index (h.trans (index_dvd_of_le hle))

lemma class_sum_eq_card_mul {G : Type} [Group G] [Fintype G] (f : G → ℂ)
    (hc : ∀ x y, IsConj x y → f x = f y) (g : G) :
    (∑ x : G, if IsConj g x then f x else 0) =
      (Nat.card {y : G // IsConj g y} : ℂ) * f g := by
  rw [← Finset.sum_filter, Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun x hx => (hc g x (Finset.mem_filter.mp hx).2).symm

-- Two elements of the centralizer fused in G are already fused in the normalizer.
lemma fusion_in_normalizer {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (Q : Sylow p G) (x y : normalizer (Q : Set G)) (hx : (x : G) ∈ centralizer (Q : Set G))
    (hy : (y : G) ∈ centralizer (Q : Set G)) (h : IsConj (x : G) (y : G)) : IsConj x y := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  have he : (g⁻¹)⁻¹ * (x : G) * g⁻¹ = (y : G) := by rwa [inv_inv]
  obtain ⟨n, hn, hh⟩ := Q.conj_eq_normalizer_conj_of_mem_centralizer x g⁻¹ hx (he.symm ▸ hy)
  exact isConj_iff.mpr ⟨(⟨n, hn⟩ : normalizer (Q : Set G))⁻¹, Subtype.ext
    (by change n⁻¹ * (x : G) * (n⁻¹)⁻¹ = (y : G); rw [inv_inv, ← hh, he])⟩

lemma sum_congr_of_centralizer {G : Type} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (Q : Sylow p G) [Fintype (normalizer (Q : Set G))]
    (P : Ideal AlgebraicIntegers) (hpP : (p : AlgebraicIntegers) ∈ P)
    (f : G → ℂ) (hf : ∀ x, IsIntegral ℤ (f x)) (hc : ∀ x y, IsConj x y → f x = f y)
    (u : normalizer (Q : Set G) → ℂ) (hu : ∀ x, IsIntegral ℤ (u x))
    (hh : ∀ x y, IsConj x y → u x = u y) :
    (∀ g : G, Congruent P (∑ x : G, if IsConj g x then f x else 0)
      (∑ x : normalizer (Q : Set G), if IsConj g (x : G) then u x else 0)) ↔
    ∀ x : normalizer (Q : Set G), (x : G) ∈ centralizer (Q : Set G) →
      Congruent P (f x) (u x) := by
  constructor
  · intro h x hx
    have he := compare_class_sums hp Q P hpP (fun _ => u x) (fun _ => hu x)
      (fun _ _ _ => rfl) u hu hh x (fun y hy hxy => by
        rw [hh x y (fusion_in_normalizer hp Q x y hx hy hxy)]
        exact cong_refl _)
    have hs := cong_trans (h x) (cong_symm he)
    rw [class_sum_eq_card_mul f hc, class_sum_eq_card_mul (fun _ => u x) (fun _ _ _ => rfl)] at hs
    exact cong_cancel_nat hp hpP (class_card_prime_to hp Q x hx) (hf x) (hu x) hs
  · exact fun h g => compare_class_sums hp Q P hpP f hf hc u hu hh g (fun x hx _ => h x hx)

end

/-! Character expansion, column sums and Frobenius’s formula -/

section

lemma irr_finite (G : Type) [Group G] [Finite G] : Finite (IrreducibleCharacter G) := by
  classical
  let : Fintype G := Fintype.ofFinite _
  have hi : LinearIndependent ℂ (fun φ : IrreducibleCharacter G => φ.values) := by
    rw [linearIndependent_iff']
    intro s l hl i hi
    have hf := congrArg (fun f : G → ℂ => ∑ g, f g * i.values g⁻¹) hl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hf
    rw [Finset.sum_comm] at hf
    simp_rw [← Finset.mul_sum] at hf
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => by rw [irr_orthogonal j i hj, mul_zero]),
      sum_values_self] at hf
    exact (mul_eq_zero.mp hf).resolve_right (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact hi.finite

lemma subrep_nontrivial {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) : Nontrivial (Subrepresentation ρ) := by
  refine ⟨⊥, ⊤, fun h => ?_⟩
  exact bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule h)

lemma irr_realization {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    ∃ φ : IrreducibleCharacter G, φ.values = ρ.character := by
  let n := Module.finrank ℂ V
  have hn : 0 < n := Module.finrank_pos
  have : NeZero n := ⟨hn.ne'⟩
  let e : V ≃ₗ[ℂ] (Fin n → ℂ) := (Module.finBasis ℂ V).equivFun
  let σ : Representation ℂ G (Fin n → ℂ) := (e.conjAlgEquiv ℂ).toMonoidHom.comp ρ
  have hm (g : G) (v : V) : σ g (e v) = e (ρ g v) := by
    change e (ρ g (e.symm (e v))) = _
    rw [e.symm_apply_apply]
  have hs : σ.IsIrreducible := by
    have := subrep_nontrivial σ
    apply IsSimpleOrder.of_forall_eq_top
    intro S hS
    let U : Subrepresentation ρ :=
      { toSubmodule := S.toSubmodule.comap e.toLinearMap
        apply_mem_toSubmodule := fun g v hv => by
          change e (ρ g v) ∈ S.toSubmodule
          rw [← hm]
          exact S.apply_mem_toSubmodule g hv }
    have hu (v : V) : v ∈ U.toSubmodule ↔ e v ∈ S.toSubmodule := Iff.rfl
    rcases eq_bot_or_eq_top U with hu' | hu'
    · apply (hS _).elim
      apply Subrepresentation.toSubmodule_injective
      ext w
      obtain ⟨v, rfl⟩ := e.surjective w
      rw [← hu, hu']
      change v ∈ (⊥ : Submodule ℂ V) ↔ e v ∈ (⊥ : Submodule ℂ (Fin n → ℂ))
      simp
    · apply Subrepresentation.toSubmodule_injective
      ext w
      obtain ⟨v, rfl⟩ := e.surjective w
      rw [← hu, hu']
      exact iff_of_true (Submodule.mem_top) (Submodule.mem_top)
  refine ⟨⟨n, hn, σ.character, ⟨σ, hs, rfl⟩⟩, ?_⟩
  funext g
  exact LinearMap.trace_conj' (ρ g) e

lemma character_isCompl {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V} {U W : Subrepresentation ρ}
    (h : IsCompl U W) :
    ρ.character = U.toRepresentation.character + W.toRepresentation.character := by
  have hc : IsCompl U.toSubmodule W.toSubmodule :=
    IsCompl.of_eq (congrArg Subrepresentation.toSubmodule h.inf_eq_bot)
      (congrArg Subrepresentation.toSubmodule h.sup_eq_top)
  let e := Submodule.prodEquivOfIsCompl U.toSubmodule W.toSubmodule hc
  funext g
  have he : e.conj (LinearMap.prodMap (U.toRepresentation g) (W.toRepresentation g)) = ρ g := by
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := e.surjective v
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    exact (map_add (ρ g) (w.1 : V) (w.2 : V)).symm
  rw [Pi.add_apply, Representation.character, ← he, LinearMap.trace_conj',
    LinearMap.trace_prodMap']
  rfl

/- Maschke complements give induction on the degree without choosing a global
decomposition or identifying equivalent irreducible representations. -/
lemma character_induction {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (P : (G → ℂ) → Prop) (h0 : P 0)
    (hadd : ∀ f g, P f → P g → P (f + g))
    (hirr : ∀ φ : IrreducibleCharacter G, P φ.values) (ρ : Representation ℂ G V) :
    P ρ.character := by
  suffices h : ∀ n : ℕ, ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
      [FiniteDimensional ℂ W] (σ : Representation ℂ G W),
      Module.finrank ℂ W = n → P σ.character by
    exact h _ V ρ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ σ hn
    rcases subsingleton_or_nontrivial W with hw | hw
    · have hz : σ.character = 0 := by
        funext g
        rw [Representation.character, Subsingleton.elim (σ g) 0, map_zero]
        rfl
      rwa [hz]
    by_cases hs : σ.IsIrreducible
    · obtain ⟨φ, he⟩ := irr_realization σ
      rw [← he]
      exact hirr φ
    have := subrep_nontrivial σ
    obtain ⟨S, hSb, hSt⟩ : ∃ S : Subrepresentation σ, S ≠ ⊥ ∧ S ≠ ⊤ := by
      by_contra! h
      exact hs (IsSimpleOrder.of_forall_eq_top h)
    obtain ⟨T, hT⟩ := exists_isCompl S
    have ht : T ≠ ⊤ := by
      intro he
      apply hSb
      simpa [he] using hT.inf_eq_bot
    have aux (U : Subrepresentation σ) (hu : U ≠ ⊤) : P U.toRepresentation.character := by
      have hU : U.toSubmodule ≠ ⊤ := fun he => hu (Subrepresentation.toSubmodule_injective he)
      exact ih _ ((Submodule.finrank_lt hU).trans_eq hn) _ U.toRepresentation rfl
    rw [character_isCompl hT]
    exact hadd _ _ (aux S hSt) (aux T ht)

lemma character_expansion {G V : Type} [Group G] [Fintype G]
    [Fintype (IrreducibleCharacter G)] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (g : G) :
    (Nat.card G : ℂ) * ρ.character g = ∑ φ : IrreducibleCharacter G,
      (∑ h : G, ρ.character h * φ.values h⁻¹) * φ.values g := by
  classical
  refine character_induction (fun f => (Nat.card G : ℂ) * f g =
    ∑ φ : IrreducibleCharacter G, (∑ h : G, f h * φ.values h⁻¹) * φ.values g) ?_ ?_ ?_ ρ
  · simp
  · intro f f' hf hf'
    simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    rw [hf, hf']
  · intro ψ
    rw [Finset.sum_eq_single ψ, sum_values_self]
    · intro φ _ hne
      rw [irr_orthogonal ψ φ hne.symm, zero_mul]
    · simp

open scoped Classical in
lemma regular_expansion {G : Type} [Group G] [Fintype G] [Fintype (IrreducibleCharacter G)]
    (g : G) : (∑ φ : IrreducibleCharacter G, (φ.degree : ℂ) * φ.values g) =
      if g = 1 then (Nat.card G : ℂ) else 0 := by
  let ρ : Representation ℂ G (G → ℂ) :=
    { toFun := fun x => { toFun := fun w y => w (y * x)
                          map_add' := fun _ _ => rfl
                          map_smul' := fun _ _ => rfl }
      map_one' := by
        apply LinearMap.ext
        intro w
        funext y
        change w (y * 1) = w y
        rw [mul_one]
      map_mul' := fun x z => by
        apply LinearMap.ext
        intro w
        funext y
        change w (y * (x * z)) = w (y * x * z)
        rw [mul_assoc] }
  have hr (x : G) : ρ.character x = if x = 1 then (Nat.card G : ℂ) else 0 := by
    rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ G),
      Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    by_cases hx : x = 1
    · subst x
      simp [ρ, Nat.card_eq_fintype_card]
    · rw [if_neg hx]
      apply Finset.sum_eq_zero
      intro i _
      change (Pi.single i 1 : G → ℂ) (i * x) = 0
      exact Pi.single_eq_of_ne (fun he => hx (mul_left_cancel (he.trans (mul_one i).symm))) _
  have h := character_expansion ρ g
  simp only [hr, ite_mul, zero_mul, Fintype.sum_ite_eq', inv_one, value_one, mul_assoc,
    ← Finset.mul_sum] at h
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card G : ℂ) ≠ 0) h).symm

lemma conjugate_sum {G : Type} [Group G] [Fintype G] (φ : IrreducibleCharacter G)
    (x y : G) : (φ.degree : ℂ) * (∑ t : G, φ.values (t * x * t⁻¹ * y)) =
      (Nat.card G : ℂ) * φ.values x * φ.values y := by
  obtain ⟨ρ, hρ, hv⟩ := φ.realized
  let T := ∑ t : G, ρ (t * x * t⁻¹)
  have hc (g : G) : T * ρ g = ρ g * T := by
    unfold T
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun t => ?_
    rw [← map_mul, ← map_mul]
    congr 1
    change t * x * t⁻¹ * g = g * (g⁻¹ * t * x * (g⁻¹ * t)⁻¹)
    group
  obtain ⟨a, ha⟩ := scalar_of_commutes ρ T hc
  have htr := congrArg (LinearMap.trace ℂ _) ha
  simp only [T, map_sum, map_smul, smul_eq_mul, LinearMap.trace_one,
    Module.finrank_pi, Fintype.card_fin] at htr
  have he : (φ.degree : ℂ) * a = (Nat.card G : ℂ) * φ.values x := by
    rw [mul_comm, ← htr, hv]
    change (∑ t : G, ρ.character (t * x * t⁻¹)) = _
    simp [Nat.card_eq_fintype_card]
  have h := congrArg (fun F => LinearMap.trace ℂ _ (F * ρ y)) ha
  rw [smul_mul_assoc, one_mul, map_smul, smul_eq_mul] at h
  unfold T at h
  rw [Finset.sum_mul, map_sum] at h
  simp_rw [← map_mul] at h
  rw [← he, mul_assoc, hv]
  exact congrArg ((φ.degree : ℂ) * ·) h

open scoped Classical in
lemma column_sum {G : Type} [Group G] [Fintype G] [Fintype (IrreducibleCharacter G)]
    (x y : G) : (∑ φ : IrreducibleCharacter G, φ.values x * φ.values y⁻¹) =
      ∑ t : G, if t * x * t⁻¹ = y then (1 : ℂ) else 0 := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card G : ℂ) ≠ 0)
  rw [Finset.mul_sum, Finset.mul_sum]
  calc
    _ = ∑ φ : IrreducibleCharacter G, ∑ t : G,
        (φ.degree : ℂ) * φ.values (t * x * t⁻¹ * y⁻¹) := by
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [← Finset.mul_sum, conjugate_sum, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [regular_expansion, mul_inv_eq_one]
      split <;> simp

open scoped Classical in
lemma frobenius_commutator {G : Type} [Group G] [Fintype G] [Fintype (IrreducibleCharacter G)]
    (g : G) : (∑ φ : IrreducibleCharacter G, φ.values g / (φ.degree : ℂ)) * (Nat.card G : ℂ) =
      ∑ x : G, ∑ y : G, if x * y * x⁻¹ * y⁻¹ = g then (1 : ℂ) else 0 := by
  conv_rhs => rw [Finset.sum_comm]
  calc
    _ = ∑ φ : IrreducibleCharacter G, ∑ y : G, φ.values (g * y) * φ.values y⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun φ _ => ?_
      have hdeg : (φ.degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr φ.positive.ne'
      have hc := values_convolution φ g⁻¹
      rw [inv_inv] at hc
      rw [div_mul_eq_mul_div, div_eq_iff hdeg, mul_comm (φ.values g), mul_comm _ (φ.degree : ℂ),
        ← hc]
      obtain ⟨ρ, _, hv⟩ := φ.realized
      rw [hv]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ρ.char_mul_comm g y]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [column_sum]
      symm
      refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x => ?_
      have he : x * y * x⁻¹ * y⁻¹ = g ↔ x⁻¹ * (g * y) * (x⁻¹)⁻¹ = y := by
        rw [inv_inv, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul,
          mul_assoc x⁻¹, inv_mul_eq_iff_eq_mul, eq_comm]
      exact if_congr he rfl rfl

end

/-! Restrictions to a normal subgroup and Clifford theory -/

section

lemma norm_formula {G : Type} [Group G]
    (K : Subgroup G) [Fintype K] (χ : IrreducibleCharacter G)
    (s : Finset (IrreducibleCharacter K)) (m : ℕ)
    (hr : ∀ k : K, χ.values k = (m : ℂ) * ∑ θ ∈ s, θ.values k) :
    (∑ k : K, χ.values k * χ.values (k : G)⁻¹) =
      ((m ^ 2 * s.card : ℕ) : ℂ) * (Nat.card K : ℂ) := by
  classical
  have hm (θ : IrreducibleCharacter K) (hθ : θ ∈ s) :
      (∑ k : K, χ.values k * θ.values k⁻¹) = (Nat.card K : ℂ) * m := by
    simp_rw [hr, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem θ hθ (fun η _ hne => irr_orthogonal η θ hne),
      sum_values_self, mul_comm]
  calc
    _ = (m : ℂ) * ∑ θ ∈ s, ∑ k : K, χ.values k * θ.values k⁻¹ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Subgroup.coe_inv, hr k⁻¹, ← Finset.mul_sum]
      ring
    _ = _ := by
      rw [Finset.sum_congr rfl hm, Finset.sum_const, nsmul_eq_mul]
      push_cast
      ring

lemma values_inv_conj {G : Type} [Group G] [Finite G] (φ : IrreducibleCharacter G)
    (x : G) : φ.values x⁻¹ = (starRingEnd ℂ) (φ.values x) := by
  obtain ⟨d, z, hz, he⟩ := exists_power_sum_roots φ x
  have hpred : x ^ (orderOf x - 1) = x⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
  have h1 := he 1
  simp only [pow_one] at h1
  rw [← hpred, he, h1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one (hz i) (orderOf_pos x).ne')]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos x), hz]

lemma irr_action {G : Type} [Group G] (K : Subgroup G) [K.Normal] :
    ∃ act : MulAction G (IrreducibleCharacter K), ∀ (g : G) (θ : IrreducibleCharacter K),
      (act.smul g θ).degree = θ.degree ∧
      ∀ k : K, (act.smul g θ).values k = θ.values (MulAut.conjNormal g⁻¹ k) := by
  choose f hd hv using (fun g : G => irr_transport (MulAut.conjNormal (H := K) g⁻¹))
  have h1 (θ : IrreducibleCharacter K) : f 1 θ = θ := by
    apply irr_ext (hd _ _)
    intro k
    rw [hv, inv_one, map_one]
    rfl
  have hmul (g h : G) (θ : IrreducibleCharacter K) : f (g * h) θ = f g (f h θ) := by
    apply irr_ext ((hd _ _).trans ((hd _ _).trans (hd _ _)).symm)
    intro k
    rw [hv, hv, hv, mul_inv_rev, map_mul]
    rfl
  exact ⟨{ smul := f, one_smul := h1, mul_smul := hmul }, fun g θ => ⟨hd g θ, hv g θ⟩⟩

lemma irr_inner_stabilizer {G : Type} [Group G] (K : Subgroup G) [K.Normal]
    [act : MulAction G (IrreducibleCharacter K)]
    (hv : ∀ (g : G) (θ : IrreducibleCharacter K) (k : K),
      (g • θ).values k = θ.values (MulAut.conjNormal g⁻¹ k))
    (θ : IrreducibleCharacter K) : K ≤ MulAction.stabilizer G θ := by
  intro g hg
  change g • θ = θ
  apply irr_ext_values
  funext k
  rw [hv]
  apply irr_class
  symm
  exact isConj_iff.mpr ⟨(⟨g⁻¹, K.inv_mem hg⟩ : K), rfl⟩

lemma clifford_fixed {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (K Q : Subgroup G) [K.Normal] (hQ : IsPGroup p Q) (hN : (K ⊔ Q).Normal)
    (s : Finset (IrreducibleCharacter K)) (hs : ¬ p ∣ s.card)
    (hc : ∀ θ ∈ s, ∀ g : G, ∃ η ∈ s, ∀ k : K, η.values k = θ.values (MulAut.conjNormal g k))
    (ht : ∀ θ ∈ s, ∀ η ∈ s, ∃ g : G, ∀ k : K, η.values k = θ.values (MulAut.conjNormal g k)) :
    ∀ θ ∈ s, ∀ q : Q, ∀ k : K, θ.values (MulAut.conjNormal (q : G) k) = θ.values k := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨act, hact⟩ := irr_action K
  have hv (g : G) (θ : IrreducibleCharacter K) (k : K) :
      (g • θ).values k = θ.values (MulAut.conjNormal g⁻¹ k) := (hact g θ).2 k
  intro θ hθ
  have he : MulAction.orbit G θ = (s : Set (IrreducibleCharacter K)) := by
    ext η
    rw [MulAction.mem_orbit_iff, Finset.mem_coe]
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨ψ, hψ, heψ⟩ := hc θ hθ g⁻¹
      rwa [irr_ext_values (show (g • θ).values = ψ.values by
        funext k
        rw [hv, heψ])]
    · intro hη
      obtain ⟨g, hg⟩ := ht θ hθ η hη
      refine ⟨g⁻¹, irr_ext_values ?_⟩
      funext k
      rw [hv, inv_inv, hg]
  have hndvd : ¬ p ∣ Nat.card (MulAction.orbit G θ) := by
    rwa [Nat.card_coe_set_eq, he, Set.ncard_coe_finset]
  obtain ⟨δ, hδ⟩ := hQ.nonempty_fixed_point_of_prime_not_dvd_card (MulAction.orbit G θ) hndvd
  have hstab : K ⊔ Q ≤ MulAction.stabilizer G δ.val := by
    refine sup_le (irr_inner_stabilizer K hv _) ?_
    intro q hq
    exact congrArg Subtype.val (hδ (⟨q, hq⟩ : Q))
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp δ.property
  intro q k
  have hmem : (g * (q : G)⁻¹ * g⁻¹) ∈ K ⊔ Q :=
    hN.conj_mem _ (show (q : G)⁻¹ ∈ K ⊔ Q from (le_sup_right : Q ≤ K ⊔ Q) (Q.inv_mem q.property)) g
  have heq : (g * (q : G)⁻¹ * g⁻¹) • δ.val = δ.val := hstab hmem
  rw [← hg, mul_smul, inv_smul_smul, mul_smul] at heq
  have hf : (q : G)⁻¹ • θ = θ := MulAction.injective g heq
  simpa only [hv, inv_inv] using congrArg (fun η : IrreducibleCharacter K => η.values k) hf

lemma restriction_convolution {G : Type} [Group G]
    (K : Subgroup G) [Fintype K] (χ : IrreducibleCharacter G) (θ : IrreducibleCharacter K)
    (k : K) :
    (θ.degree : ℂ) * (∑ x : K, χ.values (↑(x * k) : G) * θ.values x⁻¹) =
      (∑ x : K, χ.values x * θ.values x⁻¹) * θ.values k := by
  obtain ⟨a, ha⟩ := schur_convolution (MonoidHom.id K) θ
    (fun x : K => χ.values ((x⁻¹ : K) : G)) (by
      intro g
      refine ⟨(MulAut.conj g).symm, fun x => ?_, fun x => ?_⟩
      · change x * g = g * (g⁻¹ * x * g)
        group
      · apply irr_class
        symm
        apply isConj_iff.mpr
        refine ⟨(g : G)⁻¹, ?_⟩
        change (g : G)⁻¹ * ((x⁻¹ : K) : G) * (g : G)⁻¹⁻¹ =
          (((g⁻¹ * x * g)⁻¹ : K) : G)
        simp [mul_assoc])
  have he (y : K) :
      (∑ x : K, χ.values (↑(x * y) : G) * θ.values x⁻¹) = a * θ.values y := by
    refine Eq.trans ?_ (ha y)
    refine Fintype.sum_equiv ((Equiv.mulRight y).trans (Equiv.inv K)) _ _ fun x => ?_
    change χ.values (↑(x * y) : G) * θ.values x⁻¹ =
      θ.values ((x * y)⁻¹ * y) * χ.values (↑((x * y)⁻¹⁻¹) : G)
    rw [inv_inv, mul_comm, mul_inv_rev]
    congr 1
    apply irr_class
    exact isConj_iff.mpr ⟨y⁻¹, by rw [inv_inv]⟩
  have h1 := he 1
  simp only [mul_one, value_one] at h1
  rw [he, h1]
  ring

lemma restriction_constituent {G : Type} [Group G]
    (K : Subgroup G) [Fintype K] (χ : IrreducibleCharacter G) :
    ∃ θ : IrreducibleCharacter K, ∃ m : ℕ, 0 < m ∧
      (∑ k : K, χ.values k * θ.values k⁻¹) = (Nat.card K : ℂ) * m := by
  classical
  have := irr_finite K
  let := Fintype.ofFinite (IrreducibleCharacter K)
  obtain ⟨ρ, _, hr⟩ := χ.realized
  let σ : Representation ℂ K (Fin χ.degree → ℂ) := ρ.comp K.subtype
  have hv (k : K) : σ.character k = χ.values k := by rw [hr]; rfl
  have hK : (Nat.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  obtain ⟨θ, hθ⟩ : ∃ θ : IrreducibleCharacter K, (∑ k : K, χ.values k * θ.values k⁻¹) ≠ 0 := by
    by_contra! h
    have h1 := character_expansion σ 1
    simp only [hv, Subgroup.coe_one, value_one, h, zero_mul, Finset.sum_const_zero] at h1
    exact (mul_ne_zero hK (Nat.cast_ne_zero.mpr χ.positive.ne')) h1
  obtain ⟨τ, _, ht⟩ := θ.realized
  have := invertibleOfNonzero hK
  have hc := Representation.card_inv_mul_sum_char_mul_char_eq_finrank τ σ
  simp only [hv, ← ht] at hc
  have hmc := congrArg ((Nat.card K : ℂ) * ·) hc
  simp only [← mul_assoc, mul_inv_cancel₀ hK, one_mul] at hmc
  refine ⟨θ, _, ?_, hmc⟩
  apply Nat.pos_of_ne_zero
  intro he
  rw [he, Nat.cast_zero, mul_zero] at hmc
  exact hθ hmc

lemma restriction_bound {G : Type} [Group G] [Finite G]
    (K : Subgroup G) [Fintype K] (χ : IrreducibleCharacter G)
    (s : Finset (IrreducibleCharacter K)) (m : ℕ)
    (hr : ∀ k : K, χ.values k = (m : ℂ) * ∑ θ ∈ s, θ.values k) :
    m ^ 2 * s.card ≤ K.index := by
  classical
  let := Fintype.ofFinite G
  have hgram := norm_formula K χ s m hr
  have hle : (∑ k : K, (χ.values k * χ.values (k : G)⁻¹).re) ≤
      ∑ g : G, (χ.values g * χ.values g⁻¹).re := by
    let f : G → ℝ := fun g => (χ.values g * χ.values g⁻¹).re
    have hpos (g : G) : 0 ≤ f g := by
      unfold f
      rw [values_inv_conj, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    let t := Finset.univ.filter (fun x : G => x ∈ K)
    have h := Finset.sum_le_univ_sum_of_nonneg (s := t) hpos
    rw [Finset.sum_subtype (p := fun x : G => x ∈ K) t (fun x => by simp [t]) f] at h
    exact h
  rw [← Complex.re_sum, ← Complex.re_sum, hgram, ← Nat.cast_mul, sum_values_self,
    Complex.natCast_re, Complex.natCast_re] at hle
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := K))
  rw [Subgroup.index_mul_card]
  exact_mod_cast hle

lemma clifford_scalar {G : Type} [Group G] (K : Subgroup G) [K.Normal] [Fintype K]
    (χ : IrreducibleCharacter G) (s : Finset (IrreducibleCharacter K))
    (hs : ∀ (g : G) (k : K),
      (∑ θ ∈ s, θ.values (MulAut.conjNormal g k)) = ∑ θ ∈ s, θ.values k)
    (n m : ℕ) (hn : ∀ θ ∈ s, θ.degree = n)
    (hm : ∀ θ ∈ s, (∑ k : K, χ.values k * θ.values k⁻¹) = (Nat.card K : ℂ) * m) :
    ∃ a : ℂ, ∀ k : K, a * χ.values k =
      ((Nat.card K : ℂ) * m) * ∑ θ ∈ s, θ.values k := by
  classical
  obtain ⟨a, ha⟩ := schur_convolution K.subtype χ (fun x : K => ∑ θ ∈ s, θ.values x⁻¹) (by
    intro g
    refine ⟨MulAut.conjNormal g⁻¹, fun x => ?_, fun x => ?_⟩
    · rw [Subgroup.subtype_apply, Subgroup.subtype_apply, MulAut.conjNormal_apply,
        inv_inv, ← mul_assoc g, mul_inv_cancel_left]
    · rw [← map_inv, hs])
  refine ⟨(n : ℂ) * a, fun k => ?_⟩
  rw [mul_assoc]
  change (n : ℂ) * (a * χ.values (K.subtype k)) = _
  rw [← ha]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ hθ => ?_
  rw [← Finset.mul_sum, ← hn θ hθ, ← hm θ hθ]
  exact restriction_convolution K χ θ k

lemma clifford_formula {G : Type} [Group G] (K : Subgroup G) [K.Normal] [Fintype K]
    (χ : IrreducibleCharacter G) (s : Finset (IrreducibleCharacter K))
    (h₀ : s.Nonempty)
    (hs : ∀ (g : G) (k : K),
      (∑ θ ∈ s, θ.values (MulAut.conjNormal g k)) = ∑ θ ∈ s, θ.values k)
    (n m : ℕ) (hmpos : 0 < m) (hn : ∀ θ ∈ s, θ.degree = n)
    (hm : ∀ θ ∈ s, (∑ k : K, χ.values k * θ.values k⁻¹) = (Nat.card K : ℂ) * m) :
    ∀ k : K, χ.values k = (m : ℂ) * ∑ θ ∈ s, θ.values k := by
  classical
  obtain ⟨θ, hθ⟩ := h₀
  obtain ⟨a, ha⟩ := clifford_scalar K χ s hs n m hn hm
  have hK : (Nat.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have haK : a = (Nat.card K : ℂ) := by
    apply mul_right_cancel₀ (mul_ne_zero hK (Nat.cast_ne_zero.mpr hmpos.ne') : (Nat.card K : ℂ) * m ≠ 0)
    calc
      _ = ∑ k : K, a * χ.values k * θ.values k⁻¹ := by
        rw [← hm θ hθ, Finset.mul_sum]
        simp only [mul_assoc]
      _ = (Nat.card K : ℂ) * m * ∑ η ∈ s, ∑ k : K, η.values k * θ.values k⁻¹ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ha, mul_assoc, Finset.sum_mul]
      _ = _ := by
        rw [Finset.sum_eq_single_of_mem θ hθ (fun η _ hne => irr_orthogonal η θ hne),
          sum_values_self, mul_comm]
  intro k
  apply mul_left_cancel₀ hK
  rw [← mul_assoc, ← ha, haK]

/-- Clifford's restriction theorem. We choose one constituent, sum its orbit and
    use Schur's lemma twice to show that this accounts for the whole restriction. -/
lemma clifford_restriction {G : Type} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (χ : IrreducibleCharacter G) :
    ∃ (s : Finset (IrreducibleCharacter K)) (m n : ℕ), 0 < m ∧ 0 < n ∧
      (∀ θ ∈ s, θ.degree = n) ∧
      (∀ k : K, χ.values k = (m : ℂ) * ∑ θ ∈ s, θ.values k) ∧
      χ.degree = m * s.card * n ∧ m ^ 2 * s.card ≤ K.index ∧ s.card ∣ K.index ∧
      (∀ θ ∈ s, ∀ g : G, ∃ η ∈ s, ∀ k : K, η.values k = θ.values (MulAut.conjNormal g k)) ∧
      (∀ θ ∈ s, ∀ η ∈ s, ∃ g : G, ∀ k : K, η.values k = θ.values (MulAut.conjNormal g k)) := by
  classical
  let := Fintype.ofFinite K
  obtain ⟨θ, m, hmpos, hθ⟩ := restriction_constituent K χ
  obtain ⟨act, hact⟩ := irr_action K
  have hv (g : G) (η : IrreducibleCharacter K) (k : K) :
      (g • η).values k = η.values (MulAut.conjNormal g⁻¹ k) := (hact g η).2 k
  have := irr_finite K
  let := Fintype.ofFinite (MulAction.orbit G θ)
  let s := (MulAction.orbit G θ).toFinset
  have hmem (η : IrreducibleCharacter K) : η ∈ s ↔ η ∈ MulAction.orbit G θ :=
    Set.mem_toFinset
  have hclosed (g : G) (η : IrreducibleCharacter K) (hη : η ∈ s) : g • η ∈ s :=
    (hmem _).mpr (MulAction.mem_orbit_of_mem_orbit g ((hmem η).mp hη))
  have hs (g : G) (k : K) :
      (∑ η ∈ s, η.values (MulAut.conjNormal g k)) = ∑ η ∈ s, η.values k := by
    refine Finset.sum_bij (fun η _ => g⁻¹ • η) (hclosed g⁻¹) ?_ ?_ ?_
    · exact fun _ _ _ _ h => MulAction.injective g⁻¹ h
    · exact fun η hη => ⟨g • η, hclosed g η hη, inv_smul_smul g η⟩
    · intro η _
      rw [hv, inv_inv]
  have hdeg (η : IrreducibleCharacter K) (hη : η ∈ s) : η.degree = θ.degree := by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp ((hmem η).mp hη)
    exact (hact g θ).1
  have hm (η : IrreducibleCharacter K) (hη : η ∈ s) :
      (∑ k : K, χ.values k * η.values k⁻¹) = (Nat.card K : ℂ) * m := by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp ((hmem η).mp hη)
    refine Eq.trans ?_ hθ
    refine Fintype.sum_equiv (MulAut.conjNormal (H := K) g⁻¹).toEquiv _ _ fun k => ?_
    change χ.values k * (g • θ).values k⁻¹ =
      χ.values (MulAut.conjNormal g⁻¹ k : K) * θ.values (MulAut.conjNormal g⁻¹ k)⁻¹
    rw [hv, map_inv]
    congr 1
    exact irr_class χ (isConj_iff.mpr ⟨g⁻¹, rfl⟩)
  have hne : s.Nonempty := ⟨θ, (hmem θ).mpr (MulAction.mem_orbit_self θ)⟩
  have hr := clifford_formula K χ s hne hs θ.degree m hmpos hdeg hm
  refine ⟨s, m, θ.degree, hmpos, θ.positive, hdeg, hr, ?_,
    restriction_bound K χ s m hr, ?_, ?_, ?_⟩
  · have he := hr 1
    simp only [Subgroup.coe_one, value_one] at he
    rw [Finset.sum_congr rfl (show ∀ η ∈ s, (η.degree : ℂ) = (θ.degree : ℂ) from
      fun η hη => congrArg Nat.cast (hdeg η hη)), Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc] at he
    exact_mod_cast he
  · rw [← Set.ncard_coe_finset, show (s : Set _) = MulAction.orbit G θ by simp [s],
        ← MulAction.index_stabilizer]
    exact Subgroup.index_dvd_of_le (irr_inner_stabilizer K hv θ)
  · intro η hη g
    refine ⟨g⁻¹ • η, hclosed _ _ hη, fun k => ?_⟩
    rw [hv, inv_inv]
  · intro η hη ψ hψ
    have hψ' := (hmem ψ).mp hψ
    rw [← MulAction.orbit_eq_iff.mpr ((hmem η).mp hη)] at hψ'
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hψ'
    exact ⟨g⁻¹, hv g η⟩

end

/-! Counting fixed constituents on each coset -/

section

/-- Averaging a commutator over one coset pairs each constituent with its conjugate. -/
lemma trace_row {G : Type} [Group G] (K : Subgroup G) [K.Normal] [Fintype K]
    (χ : IrreducibleCharacter G) (s : Finset (IrreducibleCharacter K)) (m n : ℕ)
    (hn : ∀ θ ∈ s, θ.degree = n)
    (hr : ∀ k : K, χ.values k = (m : ℂ) * ∑ θ ∈ s, θ.values k)
    (hd : χ.degree = m * s.card * n) (g : G) (x : K) :
    (χ.degree : ℂ) * (∑ l : K, χ.values ((x : G) * (l * g) * (x : G)⁻¹ * (l * g)⁻¹)) =
      ((m ^ 2 * s.card : ℕ) : ℂ) * (Nat.card K : ℂ) *
        ∑ θ ∈ s, θ.values x * θ.values (MulAut.conjNormal g x⁻¹) := by
  classical
  let y := MulAut.conjNormal g x⁻¹
  have he : (∑ l : K, χ.values ((x : G) * (l * g) * (x : G)⁻¹ * (l * g)⁻¹)) =
      (m : ℂ) * ∑ θ ∈ s, ∑ l : K, θ.values (l * y * l⁻¹ * x) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hr]
    apply irr_class
    refine isConj_iff.mpr ⟨(x : G)⁻¹, ?_⟩
    simp only [y, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
    group
  rw [he, hd]
  calc
    _ = ((m ^ 2 * s.card : ℕ) : ℂ) *
        ∑ θ ∈ s, (n : ℂ) * ∑ l : K, θ.values (l * y * l⁻¹ * x) := by
      rw [← Finset.mul_sum]
      push_cast
      ring
    _ = _ := by
      rw [mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ hθ => ?_
      rw [← hn θ hθ, conjugate_sum]
      dsimp only [y]
      ring

lemma trace_orthogonality {G : Type} [Group G] [Fintype G]
    (s : Finset (IrreducibleCharacter G)) (e : G ≃* G) :
    ∃ r : ℕ, r ≤ s.card ∧
      (∑ x : G, ∑ θ ∈ s, θ.values x * θ.values (e x⁻¹)) = (r : ℂ) * (Nat.card G : ℂ) := by
  classical
  let fixed := fun θ : IrreducibleCharacter G => ∀ x : G, θ.values (e x) = θ.values x
  refine ⟨(s.filter fixed).card, Finset.card_filter_le _ _, ?_⟩
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun θ _ => ?_
  by_cases h : fixed θ
  · rw [if_pos h]
    simp_rw [show ∀ x, θ.values (e x) = θ.values x from h]
    exact sum_values_self θ
  · rw [if_neg h]
    obtain ⟨η, _, hη⟩ := irr_transport e θ
    have hne : θ ≠ η := by
      rintro rfl
      exact h (fun x => (hη x).symm)
    simp_rw [← hη]
    exact irr_orthogonal θ η hne

lemma small_trace {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (K : Subgroup G) [K.Normal] [Fintype K] (hidx : p ∣ K.index)
    (hsmall : K.index < p ^ 2) (χ : IrreducibleCharacter G) (hχ : ¬ p ∣ χ.degree) (g : G) :
    ∃ r : ℕ, r < p ∧
      (χ.degree : ℂ) * (∑ k : K, ∑ l : K,
        χ.values ((k : G) * (l * g) * (k : G)⁻¹ * (l * g)⁻¹)) =
      (r : ℂ) * (Nat.card K : ℂ) * (∑ k : K, χ.values k * χ.values (k : G)⁻¹) := by
  classical
  obtain ⟨s, m, n, _, _, hn, hr, hd, _, hdiv, _, _⟩ := clifford_restriction K χ
  have hs : ¬ p ∣ s.card := by
    intro h
    apply hχ
    rw [hd]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h m) n
  have hlt : s.card < p := by
    have hdvd := (hp.coprime_iff_not_dvd.mpr hs).mul_dvd_of_dvd_of_dvd hidx hdiv
    have h := (Nat.le_of_dvd (show 0 < K.index from Nat.card_pos (α := G ⧸ K)) hdvd).trans_lt hsmall
    rw [pow_two] at h
    exact Nat.lt_of_mul_lt_mul_left h
  obtain ⟨r, hle, he⟩ := trace_orthogonality s (MulAut.conjNormal g)
  refine ⟨r, hle.trans_lt hlt, ?_⟩
  rw [Finset.mul_sum]
  simp_rw [trace_row K χ s m n hn hr hd g]
  rw [← Finset.mul_sum, he, norm_formula K χ s m hr]
  ring

lemma trace_invariant {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (K : Subgroup G) [K.Normal] [Fintype K] (Q : Sylow p G)
    (hn : (K ⊔ (Q : Subgroup G)).Normal) (χ : IrreducibleCharacter G) (hχ : ¬ p ∣ χ.degree)
    (g : Subgroup.normalizer (Q : Set G)) (q : Q) (x y : K)
    (he : (q : G) * (x : G) * (q : G)⁻¹ = (y : G)) :
    (∑ l : K, χ.values ((x : G) * (l * (g : G)) * (x : G)⁻¹ * (l * (g : G))⁻¹)) =
      ∑ l : K, χ.values ((y : G) * (l * (g : G)) * (y : G)⁻¹ * (l * (g : G))⁻¹) := by
  classical
  obtain ⟨s, m, n, _, _, hdeg, hr, hd, _, _, hc, ht⟩ := clifford_restriction K χ
  have hs : ¬ p ∣ s.card := by
    intro h
    apply hχ
    rw [hd]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h m) n
  have hf := clifford_fixed hp K (Q : Subgroup G) Q.isPGroup' hn s hs hc ht
  have hy : MulAut.conjNormal (q : G) x = y := Subtype.ext he
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr χ.positive.ne' : (χ.degree : ℂ) ≠ 0)
  rw [trace_row K χ s m n hdeg hr hd, trace_row K χ s m n hdeg hr hd]
  congr 1
  refine Finset.sum_congr rfl fun θ hθ => ?_
  obtain ⟨η, hη, hηg⟩ := hc θ hθ (g : G)
  rw [← hy, ← hηg, ← hηg, ← map_inv, hf θ hθ q, hf η hη q]

end

/-! The block test on the intersection -/

section

open Subgroup
open scoped Classical

lemma local_prime_to {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hv : padicValNat p (Nat.card G) = 1) (Q : Sylow p G)
    (P : Ideal AlgebraicIntegers) (hP : P.IsMaximal) (hpP : (p : AlgebraicIntegers) ∈ P)
    (φ : IrreducibleCharacter (normalizer (Q : Set G))) : ¬ p ∣ φ.degree :=
  normal_sylow_degree hp (normalizer_valuation hp hv Q) (Q.subtype Q.le_normalizer)
    Subgroup.normal_in_normalizer P hP hpP φ

lemma vanish_zero {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hv : padicValNat p (Nat.card G) = 1)
    (hlen : ∀ C : List (Subgroup G), IsPChain p C → C.length ≤ 1)
    (P : Ideal AlgebraicIntegers) (hP : P.IsMaximal) (hpP : (p : AlgebraicIntegers) ∈ P)
    (χ : IrreducibleCharacter G)
    (hpos : ∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) :
    alternatingCount p 0 P χ = 0 := by
  obtain ⟨ψ, hb, hψ⟩ := hpos
  have hz (Q : Sylow p G) : localCount p 0 P χ (normalizer (Q : Set G)) = 0 := by
    unfold localCount
    refine @Nat.card_of_isEmpty _ ⟨?_⟩
    rintro ⟨φ, hd, _⟩
    have he := (defect_one_iff hp (normalizer_valuation hp hv Q) φ).mpr
      (local_prime_to hp hv Q P hP hpP φ)
    exact zero_ne_one (hd.symm.trans he)
  have ht : localCount p 0 P χ ⊤ = 0 := by
    rw [localCount_top]
    refine @Nat.card_of_isEmpty _ ⟨?_⟩
    rintro ⟨φ, hd, hφ⟩
    exact sameBlock_ne_zero hp hv hP hpP (φ := φ) (fun g => cong_trans (hφ g) (hb g)) hψ hd
  rw [prime_chain_sum hp hv hlen _ _ _ _ hz, ht, sub_self, mul_zero]

lemma cong_nat {P : Ideal AlgebraicIntegers} {x y : ℂ} (d : ℕ)
    (h : Congruent P x y) : Congruent P (d * x) (d * y) :=
  cong_mul h (isIntegral_natCast _)

lemma cong_scaled_iff {P : Ideal AlgebraicIntegers} {p n : ℕ} (hp : p.Prime)
    (hpP : (p : AlgebraicIntegers) ∈ P) (hn : ¬ p ∣ n)
    {x y : ℂ} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) :
    Congruent P x y ↔ Congruent P (n * x) (n * y) :=
  ⟨cong_nat n, cong_cancel_nat hp hpP hn hx hy⟩

-- Clearing degrees moves the block test from class sums to fixed-point values.
lemma cross_centralizer {G : Type} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (Q : Sylow p G) (P : Ideal AlgebraicIntegers) (hpP : (p : AlgebraicIntegers) ∈ P)
    (χ : IrreducibleCharacter G) (φ : IrreducibleCharacter (normalizer (Q : Set G)))
    (hχ : ¬ p ∣ χ.degree) (hφ : ¬ p ∣ φ.degree) :
    InducesToBlock P (normalizer (Q : Set G)) φ χ ↔
      ∀ x : normalizer (Q : Set G), (x : G) ∈ centralizer (Q : Set G) →
        Congruent P (φ.degree * χ.values x) (χ.degree * φ.values x) := by
  let N := normalizer (Q : Set G)
  have e := sum_congr_of_centralizer hp Q P hpP
    (fun x => (φ.degree : ℂ) * χ.values x)
    (fun x => (isIntegral_natCast _).mul (values_isIntegral χ x))
    (fun _ _ h => congrArg ((φ.degree : ℂ) * ·) (irr_class χ h))
    (fun x => (χ.degree : ℂ) * φ.values x)
    (fun x => (isIntegral_natCast _).mul (values_isIntegral φ x))
    (fun _ _ h => congrArg ((χ.degree : ℂ) * ·) (irr_class φ h))
  rw [← e]
  unfold InducesToBlock
  refine forall_congr' fun g => ?_
  have hr : IsIntegral ℤ (restrictedCentralValue N φ g) := by
    rw [restricted_sum]
    refine sum_class_isIntegral φ (fun x : N => IsConj g (x : G)) ?_
    intro x y hxy
    have h := N.subtype.map_isConj hxy
    exact ⟨fun k => k.trans h, fun k => k.trans h.symm⟩
  have hd : ¬ p ∣ φ.degree * χ.degree := hp.not_dvd_mul hφ hχ
  have e1 : ((φ.degree * χ.degree : ℕ) : ℂ) * centralValue χ g =
      ∑ x : G, if IsConj g x then (φ.degree : ℂ) * χ.values x else 0 := by
    rw [central_sum, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr χ.positive.ne'),
      Finset.mul_sum]
    simp only [mul_ite, mul_zero]
  have e2 : ((φ.degree * χ.degree : ℕ) : ℂ) * restrictedCentralValue N φ g =
      ∑ x : N, if IsConj g (x : G) then (χ.degree : ℂ) * φ.values x else 0 := by
    rw [restricted_sum, Nat.cast_mul, mul_comm (φ.degree : ℂ), mul_assoc,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr φ.positive.ne'), Finset.mul_sum]
    simp only [mul_ite, mul_zero]
  rw [cong_scaled_iff hp hpP hd hr (centralValue_isIntegral χ g), e1, e2]
  exact ⟨cong_symm, cong_symm⟩

lemma block_on_intersection {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hv : padicValNat p (Nat.card G) = 1) (Q : Sylow p G)
    (K : Subgroup G) [K.Normal]
    (hi : K ⊓ normalizer (Q : Set G) = K ⊓ centralizer (Q : Set G))
    (hc : centralizer (Q : Set G) = (K ⊓ centralizer (Q : Set G)) ⊔ (Q : Subgroup G))
    (P : Ideal AlgebraicIntegers) (hP : P.IsMaximal) (hpP : (p : AlgebraicIntegers) ∈ P)
    (χ : IrreducibleCharacter G) (hχ : ¬ p ∣ χ.degree)
    (φ : IrreducibleCharacter (normalizer (Q : Set G))) :
    InducesToBlock P (normalizer (Q : Set G)) φ χ ↔
      ∀ x : K.subgroupOf (normalizer (Q : Set G)),
        Congruent P (φ.degree * χ.values x) (χ.degree * φ.values x) := by
  let := Fintype.ofFinite G
  have : Fact p.Prime := ⟨hp⟩
  let N := normalizer (Q : Set G)
  rw [cross_centralizer hp Q P hpP χ φ hχ (local_prime_to hp hv Q P hP hpP φ)]
  have hq : Nat.card Q = p := by
    rw [Q.card_eq_multiplicity, Nat.factorization_def _ hp, hv, pow_one]
  constructor
  · intro h x
    have hx : ((x : N) : G) ∈ K ⊓ N := ⟨x.2, x.val.2⟩
    exact h x (show ((x : N) : G) ∈ K ⊓ centralizer (Q : Set G) from hi ▸ hx).2
  intro h x hx
  have leN : K ⊓ centralizer (Q : Set G) ≤ N :=
    inf_le_right.trans (centralizer_le_normalizer _)
  rw [hc, ← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right _ _ leN] at hx
  obtain ⟨k, hk, q, hq', he⟩ := hx
  let k' : N := ⟨k, leN hk⟩
  let q' : N := ⟨q, Q.le_normalizer hq'⟩
  have hpow : q ^ p = 1 := by
    have hpowQ : (⟨q,hq'⟩ : Q) ^ Nat.card Q = 1 := pow_card_eq_one'
    rw [hq] at hpowQ
    exact congrArg Subtype.val hpowQ
  have hkq : Commute k q := (hk.2 q hq').symm
  have hkq' : Commute k' q' := Subtype.ext hkq
  have e : x = k' * q' := Subtype.ext he.symm
  rw [e]
  exact cong_trans (cong_nat _ (congruent_value_mul hp P hP hpP χ hkq hpow))
    (cong_trans (h ⟨k',hk.1⟩) (cong_symm (cong_nat _
      (congruent_value_mul hp P hP hpP φ hkq' (Subtype.ext hpow)))))

end

/-! Existence of a local character with matching values -/

section

open Subgroup
open scoped Classical

lemma sum_to_intersection {G : Type} [Group G] {p : ℕ} (hp : p.Prime)
    (Q : Sylow p G) (K : Subgroup G) [K.Normal] [Fintype K]
    [Fintype (K.subgroupOf (normalizer (Q : Set G)))]
    (hi : K ⊓ normalizer (Q : Set G) = K ⊓ centralizer (Q : Set G))
    (P : Ideal AlgebraicIntegers) (hpP : (p : AlgebraicIntegers) ∈ P)
    (f : K → ℂ) (hf : ∀ x, IsIntegral ℤ (f x))
    (hc : ∀ (q : Q) (x y : K), (q : G) * (x : G) * (q : G)⁻¹ = (y : G) → f x = f y) :
    Congruent P (∑ k : K, f k)
      (∑ x : K.subgroupOf (normalizer (Q : Set G)), f ⟨x,x.property⟩) := by
  let N := normalizer (Q : Set G)
  have hn : (Q : Subgroup G) ≤ normalizer (K : Set G) := by
    rw [normalizer_eq_top]
    exact le_top
  have hs := sum_congr_centralized hp Q P hpP K hn f hf hc
  have he (k : K) : (k : G) ∈ centralizer (Q : Set G) ↔ (k : G) ∈ N := by
    refine ⟨fun h => centralizer_le_normalizer _ h, fun h => ?_⟩
    have hk : (k : G) ∈ K ⊓ N := ⟨k.property, h⟩
    exact (show (k : G) ∈ K ⊓ centralizer (Q : Set G) from hi ▸ hk).2
  let e : {k : K // (k : G) ∈ N} ≃ K.subgroupOf N :=
    { toFun := fun k => ⟨⟨k.val, k.property⟩, k.val.property⟩
      invFun := fun x => ⟨⟨x.val, x.property⟩, x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp_rw [he] at hs
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun k : K => (k : G) ∈ N)
    (Finset.univ.filter (fun k : K => (k : G) ∈ N)) (fun k => by simp) f] at hs
  rw [← e.symm.sum_comp] at hs
  exact hs

lemma cong_cancel_integral {P : Ideal AlgebraicIntegers} (hP : P.IsMaximal) {a x y : ℂ}
    (ha : IsIntegral ℤ a) (hne : ¬ Congruent P a 0) (hx : IsIntegral ℤ x)
    (hy : IsIntegral ℤ y) (h : Congruent P (a * x) (a * y)) : Congruent P x y := by
  obtain ⟨b, hb, he⟩ := h
  let c : AlgebraicIntegers := ⟨a, ha⟩
  let d : AlgebraicIntegers := ⟨x - y, hx.sub hy⟩
  have hcd : c * d = b := by
    apply Subtype.ext
    change a * (x - y) = (b : ℂ)
    rw [he, mul_sub]
  have hc : c ∉ P := fun h => hne ⟨c, h, by rw [sub_zero]⟩
  exact ⟨d, (hP.isPrime.mem_or_mem (show c * d ∈ P by rwa [hcd])).resolve_left hc, rfl⟩

lemma match_add_zero {P : Ideal AlgebraicIntegers} {x y : ℂ}
    (hx : Congruent P x 0) (hy : Congruent P y 0) : Congruent P (x + y) 0 := by
  obtain ⟨a, ha, he⟩ := hx
  obtain ⟨b, hb, hf⟩ := hy
  exact ⟨_, P.add_mem ha hb, by simp [he, hf]⟩

lemma mixed_nonzero {G : Type} [Group G] (N : Subgroup G) (D : Subgroup N) [Fintype D]
    [Finite N] (P : Ideal AlgebraicIntegers) (χ : IrreducibleCharacter G)
    (hn : ¬ Congruent P (∑ d : D, χ.values d * χ.values (d : G)⁻¹) 0) :
    ∃ φ : IrreducibleCharacter N,
      ¬ Congruent P (∑ d : D, χ.values d * φ.values (d : N)⁻¹) 0 := by
  by_contra! h
  obtain ⟨ρ, _, hv⟩ := χ.realized
  apply hn
  have hres : ∀ d : D, χ.values (d : G)⁻¹ = Representation.character (ρ.comp N.subtype) (d : N)⁻¹ := by
    intro d
    rw [hv]
    rfl
  simp_rw [hres]
  refine character_induction (fun f => Congruent P (∑ d : D, χ.values d * f (d : N)⁻¹) 0)
    ?_ ?_ h (ρ.comp N.subtype)
  · simp
    exact cong_refl _
  · intro f g hf hg
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact match_add_zero hf hg

lemma fusion_weight {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (Q : Sylow p G) (K : Subgroup G)
    (hi : K ⊓ normalizer (Q : Set G) = K ⊓ centralizer (Q : Set G))
    (φ : IrreducibleCharacter (normalizer (Q : Set G))) :
    ∃ F : K → ℂ, (∀ k, IsIntegral ℤ (F k)) ∧
      (∀ x y : K, IsConj (x : G) (y : G) → F x = F y) ∧
      ∀ d : K.subgroupOf (normalizer (Q : Set G)),
        F ⟨d,d.property⟩ = φ.values (d : normalizer (Q : Set G))⁻¹ := by
  let N := normalizer (Q : Set G)
  let D := K.subgroupOf N
  have hcen (d : D) : (d : G) ∈ centralizer (Q : Set G) := by
    have hd : (d : G) ∈ K ⊓ N := ⟨d.property,d.val.property⟩
    exact (show (d : G) ∈ K ⊓ centralizer (Q : Set G) from hi ▸ hd).2
  have hu {x y : D} (h : IsConj (x : G) (y : G)) :
      φ.values (x : N)⁻¹ = φ.values (y : N)⁻¹ :=
    irr_class φ (isConj_inv (fusion_in_normalizer hp Q x y (hcen x) (hcen y) h))
  let E (k : K) := ∃ d : D, IsConj (k : G) (d : G)
  let F (k : K) := if h : E k then φ.values (h.choose : N)⁻¹ else 0
  refine ⟨F, ?_, ?_, ?_⟩
  · intro k
    unfold F
    split
    · exact values_isIntegral φ _
    · exact isIntegral_zero
  · intro x y h
    by_cases hx : E x
    · have hy : E y := ⟨hx.choose, h.symm.trans hx.choose_spec⟩
      rw [show F x = _ from dif_pos hx, show F y = _ from dif_pos hy]
      exact hu (hx.choose_spec.symm.trans (h.trans hy.choose_spec))
    · have hy : ¬ E y := fun t => hx ⟨t.choose, h.trans t.choose_spec⟩
      simp only [F, dif_neg hx, dif_neg hy]
  · intro d
    have hd : E ⟨d,d.property⟩ := ⟨d, IsConj.refl _⟩
    rw [show F _ = _ from dif_pos hd]
    exact hu hd.choose_spec.symm

lemma mixed_scalar_local {G : Type} [Group G] (N : Subgroup G) (D : Subgroup N)
    [D.Normal] [Fintype D] (χ : IrreducibleCharacter G) (φ : IrreducibleCharacter N) (y : D) :
    (φ.degree : ℂ) * (∑ d : D, χ.values ((d : G) * (y : G)) * φ.values (d : N)⁻¹) =
      φ.values y * (∑ d : D, χ.values d * φ.values (d : N)⁻¹) := by
  let f := fun d : D => χ.values (d : G)⁻¹
  have hf (d e : D) (h : IsConj (d : N) (e : N)) : f d = f e :=
    irr_class χ (isConj_inv (N.subtype.map_isConj h))
  have he (z : D) :
      (∑ d : D, χ.values ((d : G) * (z : G)) * φ.values (d : N)⁻¹) =
      ∑ d : D, φ.values ((d : N) * (z : N)) * f d := by
    refine Fintype.sum_equiv ((Equiv.mulRight z).trans (Equiv.inv D)) _ _ fun d => ?_
    change _ = φ.values ((((d * z)⁻¹ : D) : N) * (z : N)) * f (d * z)⁻¹
    simp only [f, Subgroup.coe_inv, Subgroup.coe_mul, inv_inv]
    rw [mul_comm]
    congr 1
    exact irr_class φ (isConj_iff.mpr ⟨(z : N)⁻¹, by rw [inv_inv, mul_inv_rev]⟩)
  have he1 := he 1
  simp only [Subgroup.coe_one, mul_one] at he1
  rw [he, he1, weight_scalar D φ f hf]

lemma mixed_scalar_global {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (Q : Sylow p G) (K : Subgroup G) [K.Normal] [Fintype K]
    [Fintype (K.subgroupOf (normalizer (Q : Set G)))]
    (hi : K ⊓ normalizer (Q : Set G) = K ⊓ centralizer (Q : Set G))
    (P : Ideal AlgebraicIntegers) (hpP : (p : AlgebraicIntegers) ∈ P)
    (χ : IrreducibleCharacter G) (φ : IrreducibleCharacter (normalizer (Q : Set G)))
    (y : K.subgroupOf (normalizer (Q : Set G))) :
    Congruent P ((χ.degree : ℂ) * (∑ d : K.subgroupOf (normalizer (Q : Set G)),
        χ.values ((d : G) * (y : G)) * φ.values (d : normalizer (Q : Set G))⁻¹))
      (χ.values y * (∑ d : K.subgroupOf (normalizer (Q : Set G)),
        χ.values d * φ.values (d : normalizer (Q : Set G))⁻¹)) := by
  let N := normalizer (Q : Set G)
  let D := K.subgroupOf N
  obtain ⟨F, hI, hc, he⟩ := fusion_weight hp Q K hi φ
  have aux (z : D) : Congruent P (∑ k : K, χ.values ((k : G) * (z : G)) * F k)
      (∑ d : D, χ.values ((d : G) * (z : G)) * φ.values (d : N)⁻¹) := by
    have hcen : (z : G) ∈ centralizer (Q : Set G) := by
      have hz : (z : G) ∈ K ⊓ N := ⟨z.property, z.val.property⟩
      exact (show (z : G) ∈ K ⊓ centralizer (Q : Set G) from hi ▸ hz).2
    have hh (q : Q) (x x' : K) (h : (q : G) * (x : G) * (q : G)⁻¹ = (x' : G)) :
        χ.values ((x : G) * (z : G)) * F x = χ.values ((x' : G) * (z : G)) * F x' := by
      have hq : (q : G) * (z : G) * (q : G)⁻¹ = (z : G) :=
        mul_inv_eq_iff_eq_mul.mpr (hcen q q.property)
      have hxy : IsConj ((x : G) * (z : G)) ((x' : G) * (z : G)) :=
        isConj_iff.mpr ⟨q, by rw [← conj_mul, h, hq]⟩
      rw [irr_class χ hxy, hc _ _ (isConj_iff.mpr ⟨q,h⟩)]
    have hs := sum_to_intersection hp Q K hi P hpP
      (fun k => χ.values ((k : G) * (z : G)) * F k)
      (fun k => (values_isIntegral χ _).mul (hI k)) hh
    simp_rw [he] at hs
    exact hs
  have a1 := aux 1
  simp only [Subgroup.coe_one, mul_one] at a1
  have ay := cong_mul (aux y) (isIntegral_natCast χ.degree)
  rw [weight_scalar K χ F hc] at ay
  exact cong_trans (cong_symm ay) (cong_mul a1 (values_isIntegral χ (y : G)))

lemma exists_match {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (Q : Sylow p G) (K : Subgroup G) [K.Normal] [Fintype K]
    (hi : K ⊓ normalizer (Q : Set G) = K ⊓ centralizer (Q : Set G))
    (P : Ideal AlgebraicIntegers) (hP : P.IsMaximal) (hpP : (p : AlgebraicIntegers) ∈ P)
    (χ : IrreducibleCharacter G)
    (hn : ¬ Congruent P (∑ k : K, χ.values k * χ.values (k : G)⁻¹) 0) :
    ∃ φ : IrreducibleCharacter (normalizer (Q : Set G)),
      ∀ x : K.subgroupOf (normalizer (Q : Set G)),
        Congruent P (φ.degree * χ.values x) (χ.degree * φ.values x) := by
  let N := normalizer (Q : Set G)
  let D := K.subgroupOf N
  let : Fintype D := Fintype.ofFinite _
  have hcomp := sum_to_intersection hp Q K hi P hpP
    (fun k => χ.values k * χ.values (k : G)⁻¹)
    (fun k => (values_isIntegral χ _).mul (values_isIntegral χ _))
    (fun q x y he => by
      have hxy : IsConj (x : G) (y : G) := isConj_iff.mpr ⟨q,he⟩
      rw [irr_class χ hxy, irr_class χ (isConj_inv hxy)])
  obtain ⟨φ, ha⟩ := mixed_nonzero N D P χ (fun h => hn (cong_trans hcomp h))
  refine ⟨φ, fun x => ?_⟩
  let A := ∑ d : D, χ.values d * φ.values (d : N)⁻¹
  let B := ∑ d : D, χ.values ((d : G) * (x : G)) * φ.values (d : N)⁻¹
  have hA : IsIntegral ℤ A := IsIntegral.sum _ fun d _ =>
    (values_isIntegral χ _).mul (values_isIntegral φ _)
  have hlocal : (φ.degree : ℂ) * B = φ.values x * A := mixed_scalar_local N D χ φ x
  have hglobal : Congruent P ((χ.degree : ℂ) * B) (χ.values x * A) :=
    mixed_scalar_global hp Q K hi P hpP χ φ x
  refine cong_cancel_integral hP hA ha
    ((isIntegral_natCast _).mul (values_isIntegral χ _))
    ((isIntegral_natCast _).mul (values_isIntegral φ _)) ?_
  have he₁ : A * (φ.degree * χ.values x) = (φ.degree : ℂ) * (χ.values x * A) := by ring
  have he₂ : A * (χ.degree * φ.values x) = (φ.degree : ℂ) * (χ.degree * B) := by
    rw [mul_comm A, mul_assoc, ← hlocal]
    ring
  rw [he₁, he₂]
  exact cong_mul (cong_symm hglobal) (isIntegral_natCast _)

end

/-! Character counts as weighted commutator sums -/

section

open scoped Classical

-- Two irreducible characters which share a constituent on a normal subgroup
-- have proportional restrictions. This follows by applying Schur on both sides.
lemma pair_proportional {G : Type} [Group G] (K : Subgroup G) [K.Normal] [Fintype K]
    (χ τ : IrreducibleCharacter G)
    (h : (∑ k : K, χ.values k * τ.values (k : G)⁻¹) ≠ 0) (z : K) :
    (τ.degree : ℂ) * χ.values z = χ.degree * τ.values z := by
  have hc (σ : IrreducibleCharacter G) (x y : K) (he : IsConj (x : G) (y : G)) :
      σ.values (x : G)⁻¹ = σ.values (y : G)⁻¹ := irr_class σ (isConj_inv he)
  have hχ := weight_scalar K χ (fun k => τ.values (k : G)⁻¹) (hc τ) z
  have hτ := weight_scalar K τ (fun k => χ.values (k : G)⁻¹) (hc χ) z
  have he (y : K) : (∑ k : K, τ.values ((k : G) * y) * χ.values (k : G)⁻¹) =
      ∑ k : K, χ.values ((k : G) * y) * τ.values (k : G)⁻¹ := by
    symm
    refine Fintype.sum_equiv ((Equiv.mulRight y).trans (Equiv.inv K)) _ _ fun k => ?_
    change χ.values ((k : G) * y) * τ.values (k : G)⁻¹ =
      τ.values (((k : G) * y)⁻¹ * y) * χ.values (((k : G) * y)⁻¹)⁻¹
    rw [inv_inv, mul_comm, mul_inv_rev]
    congr 1
    exact irr_class τ (isConj_iff.mpr ⟨(y : G)⁻¹, by rw [inv_inv]⟩)
  have he1 := he 1
  simp only [Subgroup.coe_one, mul_one] at he1
  rw [he z, he1] at hτ
  apply mul_right_cancel₀ h
  rw [mul_assoc, ← hχ, mul_assoc (χ.degree : ℂ) (τ.values z), ← hτ, mul_left_comm]

lemma pair_scaled {G : Type} [Group G] (K : Subgroup G) [K.Normal] [Fintype K]
    (χ τ : IrreducibleCharacter G)
    (h : (∑ k : K, χ.values k * τ.values (k : G)⁻¹) ≠ 0) :
    (χ.degree : ℂ) * (∑ k : K, χ.values k * τ.values (k : G)⁻¹) =
    (τ.degree : ℂ) * (∑ k : K, χ.values k * χ.values (k : G)⁻¹) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, mul_left_comm (τ.degree : ℂ)]
  exact congrArg (χ.values k * ·) (pair_proportional K χ τ h k⁻¹).symm

lemma pair_norm {G : Type} [Group G] (K : Subgroup G) [K.Normal] [Fintype K]
    (χ τ : IrreducibleCharacter G)
    (h : (∑ k : K, χ.values k * τ.values (k : G)⁻¹) ≠ 0) :
    (χ.degree : ℂ) ^ 2 * (∑ k : K, τ.values k * τ.values (k : G)⁻¹) =
    (τ.degree : ℂ) ^ 2 * (∑ k : K, χ.values k * χ.values (k : G)⁻¹) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_two, pow_two, mul_mul_mul_comm, mul_mul_mul_comm (τ.degree : ℂ) (τ.degree : ℂ)]
  exact congrArg₂ (· * ·) (pair_proportional K χ τ h k).symm
    (pair_proportional K χ τ h k⁻¹).symm

-- The sum over all characters of a normalized value is the density of
-- commutators at that element. Pair this with an arbitrary weight supported on K.
lemma frobenius_weight {G : Type} [Group G] [Fintype G]
    [Fintype (IrreducibleCharacter G)] (K : Subgroup G) [Fintype K]
    (f : G → ℂ) (hf : ∀ x, x ∉ K → f x = 0) :
    (∑ x : G, ∑ y : G, f (x*y*x⁻¹*y⁻¹)) =
      (Nat.card G : ℂ) * ∑ τ : IrreducibleCharacter G,
        (∑ k : K, f k * τ.values (k : G)⁻¹) / (τ.degree : ℂ) := by
  calc
    _ = ∑ k : G, f k * (∑ x : G, ∑ y : G,
        if x*y*x⁻¹*y⁻¹ = k⁻¹ then (1 : ℂ) else 0) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f :=
        fun k x : G => ∑ y : G, f k * if x*y*x⁻¹*y⁻¹ = k⁻¹ then (1 : ℂ) else 0)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have he (k : G) : x*y*x⁻¹*y⁻¹ = k⁻¹ ↔ y*x*y⁻¹*x⁻¹ = k := by
        rw [← inv_inj, inv_inv]
        group
      simp only [he, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq]
    _ = ∑ k : K, f k * (∑ τ : IrreducibleCharacter G,
        τ.values (k : G)⁻¹ / (τ.degree : ℂ)) * (Nat.card G : ℂ) := by
      rw [← Finset.sum_filter_of_ne (p := fun k : G => k ∈ K)
        (fun k _ h => by by_contra h'; exact h (by rw [hf k h', zero_mul])),
        Finset.sum_subtype _ (p := fun k : G => k ∈ K) (fun _ => by simp)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, frobenius_commutator]
    _ = _ := by
      rw [← Finset.sum_mul, mul_comm _ (Nat.card G : ℂ)]
      congr 1
      simp only [Finset.mul_sum, Finset.sum_div, mul_div_assoc']
      rw [Finset.sum_comm]

lemma count_formula {G : Type} [Group G] [Fintype G]
    (K : Subgroup G) [K.Normal] [Fintype K] (χ : IrreducibleCharacter G)
    (hχ : (∑ k : K, χ.values k * χ.values (k : G)⁻¹) ≠ 0)
    (A : IrreducibleCharacter G → Prop)
    (hA : ∀ τ, A τ ↔ (∑ k : K, χ.values k * τ.values (k : G)⁻¹) ≠ 0)
    (f : G → ℂ) (hf : ∀ x, x ∉ K → f x = 0)
    (hfk : ∀ k : K, f k = (χ.degree : ℂ) * χ.values k /
      ((Nat.card K : ℂ) * ∑ x : K, χ.values x * χ.values (x : G)⁻¹)) :
    (∑ x : G, ∑ y : G, f (x*y*x⁻¹*y⁻¹)) =
      (K.index : ℂ) * (Nat.card {τ : IrreducibleCharacter G // A τ} : ℂ) := by
  have := irr_finite G
  let := Fintype.ofFinite (IrreducibleCharacter G)
  have hk : (Nat.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hsize : (Nat.card G : ℂ) = K.index * (Nat.card K : ℂ) := by
    exact_mod_cast K.index_mul_card.symm
  rw [frobenius_weight K f hf, Nat.card_eq_fintype_card (α := {τ // A τ}), Fintype.card_subtype A,
    ← Finset.sum_boole A, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hτ : (τ.degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr τ.positive.ne'
  have he : (∑ k : K, f k * τ.values (k : G)⁻¹) =
      (χ.degree : ℂ) * (∑ k : K, χ.values k * τ.values (k : G)⁻¹) /
        ((Nat.card K : ℂ) * ∑ x : K, χ.values x * χ.values (x : G)⁻¹) := by
    simp only [hfk, Finset.mul_sum, Finset.sum_div, div_mul_eq_mul_div, mul_assoc]
  rw [he]
  by_cases h : A τ
  · rw [if_pos h, pair_scaled K χ τ ((hA τ).mp h), hsize]
    field_simp
  · rw [if_neg h, not_ne_iff.mp (mt (hA τ).mpr h)]
    simp

end

/-! Passing from congruent values to nonzero pairings -/

section

open Subgroup
open scoped Classical

lemma cross_trans {P : Ideal AlgebraicIntegers} {p : ℕ} (hp : p.Prime)
    (hpP : (p : AlgebraicIntegers) ∈ P) {a b c : ℕ}
    (hb : ¬ p ∣ b) {x y z : ℂ} (hx : IsIntegral ℤ x) (hz : IsIntegral ℤ z)
    (h : Congruent P (b * x) (a * y)) (k : Congruent P (c * y) (b * z)) :
    Congruent P (c * x) (a * z) := by
  apply cong_cancel_nat hp hpP hb ((isIntegral_natCast _).mul hx) ((isIntegral_natCast _).mul hz)
  have hu := cong_nat c h
  have hv := cong_nat a k
  rw [mul_left_comm (c : ℂ), mul_left_comm (c : ℂ) (a : ℂ)] at hu
  rw [mul_left_comm (a : ℂ) (b : ℂ)] at hv
  exact cong_trans hu hv

lemma cong_of_eq {P : Ideal AlgebraicIntegers} {x y : ℂ} (h : x = y) : Congruent P x y :=
  h ▸ cong_refl _

lemma sum_pair_to_inter {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (Q : Sylow p G) (K : Subgroup G) [K.Normal] [Fintype K]
    [Fintype (K.subgroupOf (normalizer (Q : Set G)))]
    (hi : K ⊓ normalizer (Q : Set G) = K ⊓ centralizer (Q : Set G))
    (P : Ideal AlgebraicIntegers) (hpP : (p : AlgebraicIntegers) ∈ P)
    (χ τ : IrreducibleCharacter G) :
    Congruent P (∑ k : K, χ.values k * τ.values (k : G)⁻¹)
      (∑ x : K.subgroupOf (normalizer (Q : Set G)), χ.values x * τ.values (x : G)⁻¹) := by
  refine sum_to_intersection hp Q K hi P hpP (fun k => χ.values k * τ.values (k : G)⁻¹)
    (fun k => (values_isIntegral _ _).mul (values_isIntegral _ _)) ?_
  intro q x y he
  have h := isConj_iff.mpr ⟨(q : G), he⟩
  rw [irr_class χ h, irr_class τ (isConj_inv h)]

lemma share_of_cross {G T : Type} [Group G] [Finite G] [Fintype T]
    {p : ℕ} (hp : p.Prime) (P : Ideal AlgebraicIntegers)
    (hpP : (p : AlgebraicIntegers) ∈ P) (χ τ : IrreducibleCharacter G) (hτ : ¬ p ∣ τ.degree)
    (K : Subgroup G) [Fintype K] (i : T → G)
    (hunit : ¬ Congruent P (∑ k : K, χ.values k * χ.values (k : G)⁻¹) 0)
    (hs : ∀ σ : IrreducibleCharacter G, Congruent P (∑ k : K, χ.values k * σ.values (k : G)⁻¹)
      (∑ x : T, χ.values (i x) * σ.values (i x)⁻¹))
    (h : ∀ x : T, Congruent P (τ.degree * χ.values (i x)⁻¹) (χ.degree * τ.values (i x)⁻¹)) :
    (∑ k : K, χ.values k * τ.values (k : G)⁻¹) ≠ 0 := by
  intro he
  have e : Congruent P
      (τ.degree * ∑ x : T, χ.values (i x) * χ.values (i x)⁻¹)
      (χ.degree * ∑ x : T, χ.values (i x) * τ.values (i x)⁻¹) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply cong_sum
    intro x
    rw [mul_left_comm, mul_left_comm (χ.degree : ℂ)]
    exact cong_mul (h x) (values_isIntegral χ _)
  have hc := cong_trans e (cong_symm (cong_nat χ.degree (hs τ)))
  rw [he, mul_zero] at hc
  apply hunit
  refine cong_trans (hs χ) (cong_cancel_nat hp hpP hτ ?_ isIntegral_zero ?_)
  · exact IsIntegral.sum _ fun _ _ => (values_isIntegral χ _).mul (values_isIntegral χ _)
  · rwa [mul_zero]

lemma induced_iff_same {G : Type} [Group G] [Finite G] (P : Ideal AlgebraicIntegers)
    (χ τ : IrreducibleCharacter G) (H : Subgroup G) (φ : IrreducibleCharacter H)
    (hm : InducesToBlock P H φ χ) :
    InducesToBlock P H φ τ ↔ SameBlock P τ χ :=
  ⟨fun h g => cong_trans (cong_symm (h g)) (hm g), fun h g => cong_trans (hm g) (cong_symm (h g))⟩

lemma norm_size {G : Type} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] [Fintype K] (χ : IrreducibleCharacter G) :
    ∃ r : ℕ, 0 < r ∧ r ≤ K.index ∧ r ∣ χ.degree ^ 2 ∧
      (∑ k : K, χ.values k * χ.values (k : G)⁻¹) = (r : ℂ) * (Nat.card K : ℂ) := by
  obtain ⟨s, m, n, hm, _, _, hr, hd, hle, _⟩ := clifford_restriction K χ
  have hs : 0 < s.card := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero, zero_mul] at hd
    exact χ.positive.ne' hd
  refine ⟨m ^ 2 * s.card, by positivity, hle, ?_, norm_formula K χ s m hr⟩
  rw [hd]
  exact ⟨s.card * n ^ 2, by ring⟩

/- The two restriction norms give the same quotient after dividing by
the square of the degree. The index bound rules out an extra factor of p. -/
lemma pair_prime_to {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (K : Subgroup G) [K.Normal] [Fintype K] (hsmall : K.index < p ^ 2)
    (χ τ : IrreducibleCharacter G) (hχ : ¬ p ∣ χ.degree)
    (h : (∑ k : K, χ.values k * τ.values (k : G)⁻¹) ≠ 0) : ¬ p ∣ τ.degree := by
  obtain ⟨r, _, _, _, hr⟩ := norm_size K χ
  obtain ⟨s, hs, hle, _, hτ⟩ := norm_size K τ
  have he := pair_norm K χ τ h
  rw [hr, hτ, ← mul_assoc, ← mul_assoc] at he
  have hk : (Nat.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have heq : χ.degree ^ 2 * s = τ.degree ^ 2 * r := by
    exact_mod_cast mul_right_cancel₀ hk he
  intro ht
  have hcop : (p ^ 2).Coprime (χ.degree ^ 2) :=
    (hp.coprime_pow_of_not_dvd (fun h => hχ (hp.dvd_of_dvd_pow h))).symm
  have hdvd : p ^ 2 ∣ s := hcop.dvd_of_dvd_mul_left (by
    rw [heq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ht 2) r)
  exact (not_le.mpr (hle.trans_lt hsmall)) (Nat.le_of_dvd hs hdvd)

lemma norm_unit {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (K : Subgroup G) [K.Normal] [Fintype K] (hk : ¬ p ∣ Nat.card K)
    (P : Ideal AlgebraicIntegers) (hP : P.IsMaximal) (hpP : (p : AlgebraicIntegers) ∈ P)
    (χ : IrreducibleCharacter G) (hχ : ¬ p ∣ χ.degree) :
    ¬ Congruent P (∑ k : K, χ.values k * χ.values (k : G)⁻¹) 0 := by
  obtain ⟨r, _, _, hdvd, hr⟩ := norm_size K χ
  have hn : ¬ p ∣ r * Nat.card K := hp.not_dvd_mul
    (fun h => hχ (hp.dvd_of_dvd_pow (h.trans hdvd))) hk
  rw [hr, ← Nat.cast_mul]
  intro h
  have h1 : Congruent P 1 0 :=
    cong_cancel_nat hp hpP hn isIntegral_one isIntegral_zero (by simpa only [mul_one, mul_zero] using h)
  obtain ⟨a, ha, he⟩ := h1
  have heq : a = 1 := Subtype.ext (by simpa using he)
  exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr (heq ▸ ha))

end

/-! Nielsen transformations on commuting pairs in the quotient -/

section

open scoped Classical

-- Subtract the smaller exponent from the larger one. The elementary
-- Nielsen transformations used below preserve the commutator as a word.
lemma nielsen_vanish {L : Type} [Group L] (F : L → L → ℂ)
    (hl : ∀ a b, F (a * b) b = F a b) (hr : ∀ a b, F a (b * a) = F a b)
    (hzero : ∀ b, F 1 b = 0) (z : L) (m n : ℕ) :
    F (z ^ m) (z ^ n) = 0 := by
  suffices ∀ t m n : ℕ, m + n = t → F (z ^ m) (z ^ n) = 0 from this _ _ _ rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro i j hsum
    by_cases hi : i = 0
    · rw [hi, pow_zero, hzero]
    by_cases hj : j = 0
    · rw [hj, pow_zero, ← hr, one_mul]
      simpa only [one_mul, hzero] using hl 1 (z ^ i)
    rcases le_total i j with h | h
    · have hstep := hr (z ^ i) (z ^ (j - i))
      rw [← pow_add, Nat.sub_add_cancel h] at hstep
      rw [hstep]
      exact ih (i + (j - i)) (by omega) i (j - i) rfl
    · have hstep := hl (z ^ (i - j)) (z ^ j)
      rw [← pow_add, Nat.sub_add_cancel h] at hstep
      rw [hstep]
      exact ih (i - j + j) (by omega) (i - j) j rfl

lemma nielsen_left {G L : Type} [Group G] [Fintype G] [Group L]
    (π : G →* L) (f : G → ℂ) (a b : L) :
    (∑ x : {x // π x = a * b}, ∑ y : {y // π y = b},
      f ((x : G) * y * (x : G)⁻¹ * (y : G)⁻¹)) =
    ∑ x : {x // π x = a}, ∑ y : {y // π y = b},
      f ((x : G) * y * (x : G)⁻¹ * (y : G)⁻¹) := by
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset {x // π x = a}))]
  refine Finset.sum_congr rfl fun y _ => ?_
  symm
  let e : {x // π x = a} ≃ {x // π x = a * b} :=
    Equiv.subtypeEquiv (Equiv.mulRight (y : G)) fun x => by
      change π x = a ↔ π (x * (y : G)) = a * b
      rw [map_mul, y.2, mul_right_cancel_iff]
  refine Fintype.sum_equiv e _ _ fun x => congrArg f ?_
  change (x : G) * y * (x : G)⁻¹ * (y : G)⁻¹ =
    (x : G) * y * y * ((x : G) * y)⁻¹ * (y : G)⁻¹
  group

lemma nielsen_right {G L : Type} [Group G] [Fintype G] [Group L]
    (π : G →* L) (f : G → ℂ) (a b : L) :
    (∑ x : {x // π x = a}, ∑ y : {y // π y = b * a},
      f ((x : G) * y * (x : G)⁻¹ * (y : G)⁻¹)) =
    ∑ x : {x // π x = a}, ∑ y : {y // π y = b},
      f ((x : G) * y * (x : G)⁻¹ * (y : G)⁻¹) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  symm
  let e : {y // π y = b} ≃ {y // π y = b * a} :=
    Equiv.subtypeEquiv (Equiv.mulRight (x : G)) fun y => by
      change π y = b ↔ π (y * (x : G)) = b * a
      rw [map_mul, x.2, mul_right_cancel_iff]
  refine Fintype.sum_equiv e _ _ fun y => congrArg f ?_
  change (x : G) * y * (x : G)⁻¹ * (y : G)⁻¹ =
    (x : G) * ((y : G) * x) * (x : G)⁻¹ * ((y : G) * x)⁻¹
  group

lemma commutator_fiber_one {G L : Type} [Group G] [Fintype G] [Group L]
    (π : G →* L) (K : Subgroup G) [Fintype K] (hk : K = π.ker)
    (f : G → ℂ) (b : L) (g : G) (hg : π g = b) :
    (∑ x : {x // π x = 1}, ∑ y : {y // π y = b},
      f ((x : G) * y * (x : G)⁻¹ * (y : G)⁻¹)) =
    ∑ k : K, ∑ l : K, f ((k : G) * (l * g) * (k : G)⁻¹ * (l * g)⁻¹) := by
  have hmem (x : G) : x ∈ K ↔ π x = 1 := by rw [hk, MonoidHom.mem_ker]
  let e : K ≃ {x // π x = 1} := Equiv.subtypeEquiv (Equiv.refl G) hmem
  let d : K ≃ {y // π y = b} := Equiv.subtypeEquiv (Equiv.mulRight g) fun y => by
    change y ∈ K ↔ π (y * g) = b
    rw [hmem, map_mul, hg, mul_eq_right]
  symm
  refine Fintype.sum_equiv e _ _ fun k => ?_
  exact Fintype.sum_equiv d _ _ fun l => rfl

lemma commutator_fiber_zero {G L : Type} [Group G] [Fintype G] [Group L]
    (π : G →* L) (K : Subgroup G) (hk : K = π.ker)
    (f : G → ℂ) (hf : ∀ x, x ∉ K → f x = 0) (a b : L) (h : ¬ Commute a b) :
    (∑ x : {x // π x = a}, ∑ y : {y // π y = b},
      f ((x : G) * y * (x : G)⁻¹ * (y : G)⁻¹)) = 0 := by
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => hf _ ?_
  rw [hk, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, x.2, y.2]
  exact fun he => h (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp he))

lemma commutator_fibers {G L : Type} [Group G] [Fintype G] [Group L] [Fintype L]
    (π : G →* L) (f : G → ℂ) :
    (∑ x : G, ∑ y : G, f (x * y * x⁻¹ * y⁻¹)) =
      ∑ a : L, ∑ b : L, ∑ x : {x // π x = a}, ∑ y : {y // π y = b},
        f ((x : G) * y * (x : G)⁻¹ * (y : G)⁻¹) := by
  rw [← Fintype.sum_fiberwise π (fun x => ∑ y : G, f (x * y * x⁻¹ * y⁻¹))]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (Fintype.sum_fiberwise π fun y => f ((x : G) * y * (x : G)⁻¹ * y⁻¹)).symm

lemma commutator_transport {G H L : Type} [Group G] [Group H] [Group L] [Fintype G]
    [Fintype H] [Finite L] (π : G →* L) (τ : H →* L) (K : Subgroup G) (D : Subgroup H)
    [Fintype K] [Fintype D] (hk : K = π.ker) (hd : D = τ.ker)
    (hcyc : ∀ a b : L, Commute a b → ∃ z : L, ∃ m n : ℕ, a = z ^ m ∧ b = z ^ n)
    (f : G → ℂ) (u : H → ℂ) (hf : ∀ x, x ∉ K → f x = 0) (hu : ∀ x, x ∉ D → u x = 0)
    (he : ∀ b : L, ∃ g : G, ∃ h : H, π g = b ∧ τ h = b ∧
      (∑ k : K, ∑ l : K, f ((k : G) * (l * g) * (k : G)⁻¹ * (l * g)⁻¹)) =
       ∑ k : D, ∑ l : D, u ((k : H) * (l * h) * (k : H)⁻¹ * (l * h)⁻¹)) :
    (∑ x : G, ∑ y : G, f (x * y * x⁻¹ * y⁻¹)) =
      ∑ x : H, ∑ y : H, u (x * y * x⁻¹ * y⁻¹) := by
  let _ := Fintype.ofFinite L
  let F (a b : L) := ∑ x : {x // π x = a}, ∑ y : {y // π y = b},
    f ((x : G) * y * (x : G)⁻¹ * (y : G)⁻¹)
  let U (a b : L) := ∑ x : {x // τ x = a}, ∑ y : {y // τ y = b},
    u ((x : H) * y * (x : H)⁻¹ * (y : H)⁻¹)
  have hzero (b : L) : F 1 b - U 1 b = 0 := by
    obtain ⟨g, h, hg, hh, hgh⟩ := he b
    exact sub_eq_zero.mpr ((commutator_fiber_one π K hk f b g hg).trans
      (hgh.trans (commutator_fiber_one τ D hd u b h hh).symm))
  rw [commutator_fibers π, commutator_fibers τ]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : Commute a b
  · obtain ⟨z, m, n, rfl, rfl⟩ := hcyc _ _ h
    exact sub_eq_zero.mp (nielsen_vanish (fun a b => F a b - U a b)
      (fun a b => congrArg₂ (· - ·) (nielsen_left π f a b) (nielsen_left τ u a b))
      (fun a b => congrArg₂ (· - ·) (nielsen_right π f a b) (nielsen_right τ u a b))
      hzero z m n)
  · exact (commutator_fiber_zero π K hk f hf a b h).trans
      (commutator_fiber_zero τ D hd u hu a b h).symm

open Subgroup

lemma transport_normalizer {G : Type} [Group G] [Fintype G]
    (K N : Subgroup G) [K.Normal] [Fintype N] [Fintype K] [Fintype (K.subgroupOf N)]
    (hs : K ⊔ N = ⊤)
    (hcyc : ∀ a b : G ⧸ K, Commute a b → ∃ z : G ⧸ K, ∃ m n : ℕ, a = z ^ m ∧ b = z ^ n)
    (f : G → ℂ) (u : N → ℂ) (hf : ∀ x, x ∉ K → f x = 0)
    (hu : ∀ x, x ∉ K.subgroupOf N → u x = 0)
    (he : ∀ h : N, (∑ k : K, ∑ l : K, f ((k : G) * (l * (h : G)) *
       (k : G)⁻¹ * (l * (h : G))⁻¹)) = ∑ k : K.subgroupOf N, ∑ l : K.subgroupOf N,
         u ((k : N) * (l * h) * (k : N)⁻¹ * (l * h)⁻¹)) :
    (∑ x : G, ∑ y : G, f (x * y * x⁻¹ * y⁻¹)) =
      ∑ x : N, ∑ y : N, u (x * y * x⁻¹ * y⁻¹) := by
  refine commutator_transport (QuotientGroup.mk' K) ((QuotientGroup.mk' K).comp N.subtype)
    K (K.subgroupOf N) (QuotientGroup.ker_mk' K).symm ?_ hcyc f u hf hu ?_
  · rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    rfl
  intro b
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K b
  obtain ⟨k, hk, n, hn, rfl⟩ := mem_sup_of_normal_left.mp (show g ∈ K ⊔ N by rw [hs]; trivial)
  have heq : QuotientGroup.mk' K n = QuotientGroup.mk' K (k * n) := by
    have h1 : QuotientGroup.mk' K k = 1 := by
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact hk
    rw [map_mul, h1, one_mul]
  exact ⟨n, ⟨n, hn⟩, heq, heq, he ⟨n, hn⟩⟩

lemma prime_small_index {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hv : padicValNat p (Nat.card G) = 1) (Q : Sylow p G) (K : Subgroup G) [K.Normal]
    (hk : ¬ p ∣ Nat.card K) (hs : K ⊔ normalizer (Q : Set G) = ⊤)
    (hdiv : (K ⊔ (Q : Subgroup G)).index ∣ p - 1) :
    K.index < p ^ 2 ∧ (K.subgroupOf (normalizer (Q : Set G))).index = K.index ∧
      ¬ p ∣ Nat.card (K.subgroupOf (normalizer (Q : Set G))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hQ : Nat.card Q = p := by
    rw [Q.card_eq_multiplicity, Nat.factorization_def _ hp, hv, pow_one]
  refine ⟨?_, ?_, fun h => hk (h.trans (card_comap_dvd_of_injective K _
    (normalizer (Q : Set G)).subtype_injective))⟩
  · have hlt : (K ⊔ (Q : Subgroup G)).index < p :=
      lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdiv)
        (Nat.sub_lt hp.pos Nat.one_pos)
    have hle : K.relIndex (Q : Subgroup G) ≤ p :=
      Nat.le_of_dvd hp.pos ((K.relIndex_dvd_card (Q : Subgroup G)).trans hQ.dvd)
    rw [← relIndex_mul_index (show K ≤ K ⊔ (Q : Subgroup G) from le_sup_left),
      relIndex_sup_left, pow_two]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) (Nat.mul_lt_mul_of_pos_left hlt hp.pos)
  · change K.relIndex (normalizer (Q : Set G)) = K.index
    rw [← relIndex_sup_left, hs, relIndex_top_right]

end

/-! Comparison of the two commutator sums modulo P -/

section

open Subgroup

lemma commutator_conj_row {G : Type} [Group G] {p : ℕ} (Q : Sylow p G)
    (g : normalizer (Q : Set G)) (k : G) (hk : k ∈ centralizer (Q : Set G))
    (q : Q) (l : G) :
    IsConj (k * (l * (g : G)) * k⁻¹ * (l * (g : G))⁻¹)
      (k * ((q : G) * l * (q : G)⁻¹ * (g : G)) * k⁻¹ *
        ((q : G) * l * (q : G)⁻¹ * (g : G))⁻¹) := by
  have hq : (g : G)⁻¹ * (q : G) * g ∈ (Q : Set G) := by
    have h := ((normalizer (Q : Set G)).inv_mem g.2 (q : G)).mp q.2
    simpa only [inv_inv] using h
  have hc : Commute ((g : G)⁻¹ * (q : G) * g) k := hk _ hq
  have hkg : (MulAut.conj (q : G)) ((g : G) * k⁻¹ * (g : G)⁻¹) =
      (g : G) * k⁻¹ * (g : G)⁻¹ := by
    calc
      _ = (g : G) * (((g : G)⁻¹ * (q : G) * g) * k⁻¹ *
          ((g : G)⁻¹ * (q : G) * g)⁻¹) * (g : G)⁻¹ := by
        rw [MulAut.conj_apply]
        group
      _ = _ := by rw [hc.inv_right.mul_inv_cancel]
  have hkq : (MulAut.conj (q : G)) k = k := (show Commute (q : G) k from hk _ q.2).mul_inv_cancel
  have hs (t : G) : k * (t * (g : G)) * k⁻¹ * (t * (g : G))⁻¹ =
      k * t * ((g : G) * k⁻¹ * (g : G)⁻¹) * t⁻¹ := by group
  rw [hs, hs]
  refine isConj_iff.mpr ⟨q, ?_⟩
  change MulAut.conj (q : G) _ = _
  rw [map_mul, map_mul, map_mul, map_inv, hkq, hkg]
  rfl

-- The outer summand is invariant by Clifford theory. After restricting the
-- outer variable to the centralizer the inner summand is invariant as well.
lemma commutator_congr {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (Q : Sylow p G) (K : Subgroup G) [K.Normal] [Fintype K]
    [Fintype (K.subgroupOf (normalizer (Q : Set G)))]
    (hi : K ⊓ normalizer (Q : Set G) = K ⊓ centralizer (Q : Set G))
    (hn : (K ⊔ (Q : Subgroup G)).Normal)
    (P : Ideal AlgebraicIntegers) (hpP : (p : AlgebraicIntegers) ∈ P)
    (χ : IrreducibleCharacter G) (hχ : ¬ p ∣ χ.degree)
    (φ : IrreducibleCharacter (normalizer (Q : Set G)))
    (hm : ∀ x : K.subgroupOf (normalizer (Q : Set G)),
      Congruent P (φ.degree * χ.values x) (χ.degree * φ.values x))
    (g : normalizer (Q : Set G)) :
    Congruent P ((φ.degree : ℂ) * (∑ k : K, ∑ l : K,
      χ.values ((k : G) * (l * (g : G)) * (k : G)⁻¹ * (l * (g : G))⁻¹)))
      ((χ.degree : ℂ) * (∑ k : K.subgroupOf (normalizer (Q : Set G)),
        ∑ l : K.subgroupOf (normalizer (Q : Set G)),
        φ.values ((k : normalizer (Q : Set G)) * (l * g) *
          (k : normalizer (Q : Set G))⁻¹ * (l * g)⁻¹))) := by
  let N := normalizer (Q : Set G)
  let D := K.subgroupOf N
  let F (k l : G) := χ.values (k * (l * (g : G)) * k⁻¹ * (l * (g : G))⁻¹)
  have houter := sum_to_intersection hp Q K hi P hpP (fun k => ∑ l : K, F k l)
    (fun _ => IsIntegral.sum _ fun _ _ => values_isIntegral χ _)
    (trace_invariant hp K Q hn χ hχ g)
  refine cong_trans (cong_mul houter (isIntegral_natCast φ.degree)) ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  apply cong_sum
  intro k
  have hk : (k : G) ∈ centralizer (Q : Set G) := by
    have hkn : (k : G) ∈ K ⊓ N := ⟨k.2, k.val.2⟩
    exact (show (k : G) ∈ K ⊓ centralizer (Q : Set G) from hi ▸ hkn).2
  have hinner := sum_to_intersection hp Q K hi P hpP (fun l => F k l)
    (fun _ => values_isIntegral χ _) (fun q l y hy => by
      rw [← hy]
      exact irr_class χ (commutator_conj_row Q g k hk q l))
  refine cong_trans (cong_mul hinner (isIntegral_natCast φ.degree)) ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  apply cong_sum
  intro l
  have hD : D.Normal := inferInstance
  have hkl : (k : N) * (l * g) * (k : N)⁻¹ * (l * g)⁻¹ ∈ D := by
    rw [mul_assoc, mul_assoc (k : N), ← mul_assoc (l * g)]
    exact D.mul_mem k.2 (hD.conj_mem _ (D.inv_mem k.2) _)
  exact hm ⟨_, hkl⟩

lemma cong_products {P : Ideal AlgebraicIntegers} {a b c d : ℂ}
    (h1 : Congruent P a b) (h2 : Congruent P c d) (ha : IsIntegral ℤ a)
    (hd : IsIntegral ℤ d) : Congruent P (a * c) (b * d) := by
  refine cong_trans (cong_mul h2 ha) ?_
  rw [mul_comm a, mul_comm b]
  exact cong_mul h1 hd

lemma cong_small_nat {p : ℕ} (hp : p.Prime) (P : Ideal AlgebraicIntegers)
    (hP : P.IsMaximal) (hpP : (p : AlgebraicIntegers) ∈ P)
    {r s : ℕ} (hr : r < p) (hs : s < p) (h : Congruent P (r : ℂ) (s : ℂ)) : r = s := by
  have : P.IsPrime := hP.isPrime
  have aux {a b : ℕ} (ha : a < p) (hba : b < a) (hc : Congruent P (a : ℂ) (b : ℂ)) :
      False := by
    obtain ⟨u, hu, he⟩ := hc
    have heq : ((a - b : ℕ) : AlgebraicIntegers) = u := by
      apply Subtype.ext
      change (integralClosure ℤ ℂ).val ((a - b : ℕ) : AlgebraicIntegers) = (u : ℂ)
      rw [map_natCast, Nat.cast_sub hba.le, he]
    have hnd : ¬ p ∣ a - b :=
      Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hba) ((Nat.sub_le a b).trans_lt ha)
    exact Ideal.IsPrime.notMem_of_isCoprime_of_mem
      (hp.coprime_iff_not_dvd.mpr hnd).cast hpP (heq.symm ▸ hu)
  rcases lt_trichotomy r s with hlt | heq | hgt
  · exact (aux hs hlt (cong_symm h)).elim
  · exact heq
  · exact (aux hr hgt h).elim

/-- Clear the common nonzero factors modulo P before lifting the small traces. -/
lemma small_trace_equal {p : ℕ} (hp : p.Prime) (P : Ideal AlgebraicIntegers)
    (hP : P.IsMaximal) (hpP : (p : AlgebraicIntegers) ∈ P) {r s k d X Y : ℕ}
    (hr : r < p) (hs : s < p) (hk : ¬ p ∣ k) (hy : ¬ p ∣ Y) {U V A B : ℂ}
    (hU : IsIntegral ℤ U) (hu : ¬Congruent P U 0) (hv : IsIntegral ℤ V)
    (hkd : Congruent P (k : ℂ) (d : ℂ))
    (hn : Congruent P ((Y : ℂ) ^ 2 * U) ((X : ℂ) ^ 2 * V))
    (hc : Congruent P (Y * A) (X * B))
    (hA : (X : ℂ) * A = (r : ℂ) * k * U) (hB : (Y : ℂ) * B = (s : ℂ) * d * V) :
    r = s := by
  have h1 := cong_mul hc ((isIntegral_natCast X).mul (isIntegral_natCast Y))
  have h2 := cong_products hkd hn (isIntegral_natCast k) (((isIntegral_natCast X).pow 2).mul hv)
  have h3 : (X : ℂ) * Y * (Y * A) = U * (((k * Y ^ 2 : ℕ) : ℂ) * r) := by
    rw [show (X : ℂ) * Y * (Y * A) = (Y : ℂ) ^ 2 * (X * A) by ring, hA]
    push_cast
    ring
  have h4 : (X : ℂ) * Y * (X * B) = s * (d * ((X : ℂ) ^ 2 * V)) := by
    rw [show (X : ℂ) * Y * (X * B) = (X : ℂ) ^ 2 * (Y * B) by ring, hB]
    ring
  rw [h3, h4] at h1
  have h5 := cong_trans h1 (cong_symm (cong_mul h2 (isIntegral_natCast s)))
  rw [show (s : ℂ) * (k * ((Y : ℂ) ^ 2 * U)) = U * (((k * Y ^ 2 : ℕ) : ℂ) * s) by
    push_cast
    ring] at h5
  apply cong_small_nat hp P hP hpP hr hs
  apply cong_cancel_nat hp hpP (hp.not_dvd_mul hk (show ¬ p ∣ Y ^ 2 by
    rw [pow_two]
    exact hp.not_dvd_mul hy hy)) (isIntegral_natCast r) (isIntegral_natCast s)
  exact cong_cancel_integral hP hU hu
    ((isIntegral_natCast _).mul (isIntegral_natCast _))
    ((isIntegral_natCast _).mul (isIntegral_natCast _)) h5

end

/-! Identification of both character sets -/

section

open Subgroup
open scoped Classical

-- For a matched pair, both block tests are now ordinary non-orthogonality
-- tests on the respective normal subgroups, with no congruences left.
lemma global_selection {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hv : padicValNat p (Nat.card G) = 1) (Q : Sylow p G) (K : Subgroup G)
    [K.Normal] [Fintype K] (hk : ¬ p ∣ Nat.card K) (hsmall : K.index < p ^ 2)
    (hi : K ⊓ normalizer (Q : Set G) = K ⊓ centralizer (Q : Set G))
    (hc : centralizer (Q : Set G) = (K ⊓ centralizer (Q : Set G)) ⊔ (Q : Subgroup G))
    (P : Ideal AlgebraicIntegers) (hP : P.IsMaximal) (hpP : (p : AlgebraicIntegers) ∈ P)
    (χ : IrreducibleCharacter G) (hχ : ¬ p ∣ χ.degree)
    (φ : IrreducibleCharacter (normalizer (Q : Set G)))
    (hm : ∀ x : K.subgroupOf (normalizer (Q : Set G)),
      Congruent P (φ.degree * χ.values x) (χ.degree * φ.values x))
    (τ : IrreducibleCharacter G) :
    defect p τ = 1 ∧ SameBlock P τ χ ↔
      (∑ k : K, χ.values k * τ.values (k : G)⁻¹) ≠ 0 := by
  let N := normalizer (Q : Set G)
  let D := K.subgroupOf N
  let : Fintype D := Fintype.ofFinite _
  have hφ := local_prime_to hp hv Q P hP hpP φ
  have hφχ := (block_on_intersection hp hv Q K hi hc P hP hpP χ hχ φ).mpr hm
  rw [defect_one_iff hp hv, ← induced_iff_same P χ τ N φ hφχ]
  constructor
  · rintro ⟨hτ, hφτ⟩
    have he := (block_on_intersection hp hv Q K hi hc P hP hpP τ hτ φ).mp hφτ
    refine share_of_cross hp P hpP χ τ hτ K (fun x : D => (x : G))
      (norm_unit hp K hk P hP hpP χ hχ) (sum_pair_to_inter hp Q K hi P hpP χ) ?_
    intro x
    exact cross_trans hp hpP hφ (values_isIntegral χ _) (values_isIntegral τ _)
      (hm x⁻¹) (cong_symm (he x⁻¹))
  intro h
  have hτ := pair_prime_to hp K hsmall χ τ hχ h
  refine ⟨hτ, (block_on_intersection hp hv Q K hi hc P hP hpP τ hτ φ).mpr ?_⟩
  intro x
  exact cross_trans hp hpP hχ (values_isIntegral τ _) (values_isIntegral φ _)
    (cong_of_eq (pair_proportional K χ τ h ⟨x, x.2⟩).symm) (hm x)

lemma local_selection {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hv : padicValNat p (Nat.card G) = 1) (Q : Sylow p G) (K : Subgroup G)
    [K.Normal] [Fintype (K.subgroupOf (normalizer (Q : Set G)))]
    (hd : ¬ p ∣ Nat.card (K.subgroupOf (normalizer (Q : Set G))))
    (hi : K ⊓ normalizer (Q : Set G) = K ⊓ centralizer (Q : Set G))
    (hc : centralizer (Q : Set G) = (K ⊓ centralizer (Q : Set G)) ⊔ (Q : Subgroup G))
    (P : Ideal AlgebraicIntegers) (hP : P.IsMaximal) (hpP : (p : AlgebraicIntegers) ∈ P)
    (χ : IrreducibleCharacter G) (hχ : ¬ p ∣ χ.degree)
    (φ : IrreducibleCharacter (normalizer (Q : Set G)))
    (hm : ∀ x : K.subgroupOf (normalizer (Q : Set G)),
      Congruent P (φ.degree * χ.values x) (χ.degree * φ.values x))
    (ψ : IrreducibleCharacter (normalizer (Q : Set G))) :
    defect p ψ = 1 ∧ InducesToBlock P (normalizer (Q : Set G)) ψ χ ↔
      (∑ k : K.subgroupOf (normalizer (Q : Set G)),
        φ.values k * ψ.values (k : normalizer (Q : Set G))⁻¹) ≠ 0 := by
  let N := normalizer (Q : Set G)
  let D := K.subgroupOf N
  have hφ := local_prime_to hp hv Q P hP hpP φ
  have hψ := local_prime_to hp hv Q P hP hpP ψ
  rw [defect_one_iff hp (normalizer_valuation hp hv Q), and_iff_right hψ,
    block_on_intersection hp hv Q K hi hc P hP hpP χ hχ ψ]
  constructor
  · intro he
    refine share_of_cross hp P hpP φ ψ hψ D (fun x : D => (x : N))
      (norm_unit hp D hd P hP hpP φ hφ) (fun _ => cong_refl _) ?_
    intro k
    exact cross_trans hp hpP hχ (values_isIntegral φ _) (values_isIntegral ψ _)
      (cong_symm (hm k⁻¹)) (he k⁻¹)
  intro h x
  exact cross_trans hp hpP hφ (values_isIntegral χ _) (values_isIntegral ψ _)
    (hm x) (cong_of_eq (pair_proportional D φ ψ h x))

lemma norm_congr {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (Q : Sylow p G) (K : Subgroup G) [K.Normal] [Fintype K]
    [Fintype (K.subgroupOf (normalizer (Q : Set G)))]
    (hi : K ⊓ normalizer (Q : Set G) = K ⊓ centralizer (Q : Set G))
    (P : Ideal AlgebraicIntegers) (hpP : (p : AlgebraicIntegers) ∈ P)
    (χ : IrreducibleCharacter G) (φ : IrreducibleCharacter (normalizer (Q : Set G)))
    (hm : ∀ x : K.subgroupOf (normalizer (Q : Set G)),
      Congruent P (φ.degree * χ.values x) (χ.degree * φ.values x)) :
    Congruent P ((φ.degree : ℂ) ^ 2 * ∑ k : K, χ.values k * χ.values (k : G)⁻¹)
      ((χ.degree : ℂ) ^ 2 * ∑ x : K.subgroupOf (normalizer (Q : Set G)),
        φ.values x * φ.values (x : normalizer (Q : Set G))⁻¹) := by
  refine cong_trans (cong_mul (sum_pair_to_inter hp Q K hi P hpP χ χ)
    ((isIntegral_natCast _).pow 2)) ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  apply cong_sum
  intro x
  rw [pow_two, pow_two, mul_mul_mul_comm, mul_mul_mul_comm (χ.degree : ℂ) (χ.degree : ℂ)]
  exact cong_products (hm x) (hm x⁻¹) ((isIntegral_natCast _).mul (values_isIntegral χ _))
    ((isIntegral_natCast _).mul (values_isIntegral φ _))

end

/-! Lifting the coset counts and cancelling the chain sum -/

section

open Subgroup
open scoped Classical

-- A single weight on K measures both the whole character count and the
-- number of fixed constituents for each single coset. The latter is below p.
lemma count_evaluator {G : Type} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (K : Subgroup G) [K.Normal] [Fintype K] (hidx : p ∣ K.index)
    (hsmall : K.index < p ^ 2) (χ : IrreducibleCharacter G) (hχ : ¬ p ∣ χ.degree)
    (A : IrreducibleCharacter G → Prop)
    (hA : ∀ τ, A τ ↔ (∑ k : K, χ.values k * τ.values (k : G)⁻¹) ≠ 0) :
    ∃ f : G → ℂ, (∀ x, x ∉ K → f x = 0) ∧
      (∑ x : G, ∑ y : G, f (x * y * x⁻¹ * y⁻¹)) =
        (K.index : ℂ) * (Nat.card {τ : IrreducibleCharacter G // A τ} : ℂ) ∧
      ∀ g : G, ∃ r : ℕ, r < p ∧
        (χ.degree : ℂ) * (∑ k : K, ∑ l : K,
          χ.values ((k : G) * (l * g) * (k : G)⁻¹ * (l * g)⁻¹)) =
          (r : ℂ) * (Nat.card K : ℂ) * (∑ k : K, χ.values k * χ.values (k : G)⁻¹) ∧
        (∑ k : K, ∑ l : K, f ((k : G) * (l * g) * (k : G)⁻¹ * (l * g)⁻¹)) = (r : ℂ) := by
  let U := ∑ k : K, χ.values k * χ.values (k : G)⁻¹
  have hu : U ≠ 0 := by
    obtain ⟨r, hr, _, _, he⟩ := norm_size K χ
    exact he.trans_ne (mul_ne_zero (Nat.cast_ne_zero.mpr hr.ne')
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  let c := (Nat.card K : ℂ) * U
  have hne : c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hu
  let f : G → ℂ := fun x => if x ∈ K then (χ.degree : ℂ) * χ.values x / c else 0
  have hf : ∀ x, x ∉ K → f x = 0 := fun x h => if_neg h
  refine ⟨f, hf, count_formula K χ hu A hA f hf (fun k => if_pos k.2), ?_⟩
  intro g
  obtain ⟨r, hr, he⟩ := small_trace hp K hidx hsmall χ hχ g
  refine ⟨r, hr, he, ?_⟩
  calc
    _ = ((χ.degree : ℂ) * ∑ k : K, ∑ l : K,
        χ.values ((k : G) * (l * g) * (k : G)⁻¹ * (l * g)⁻¹)) / c := by
      simp only [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => if_pos ?_
      rw [mul_assoc, mul_assoc (k : G), ← mul_assoc (l * g)]
      exact K.mul_mem k.2 (Subgroup.Normal.conj_mem inferInstance _ (K.inv_mem k.2) _)
    _ = (r : ℂ) := by rw [div_eq_iff hne, he, mul_assoc]

lemma equal_counts {G : Type} [Group G] [Finite G] (hsol : Group.IsSolvable G)
    {p : ℕ} (hp : p.Prime) (hv : padicValNat p (Nat.card G) = 1) (Q : Sylow p G)
    (P : Ideal AlgebraicIntegers) (hP : P.IsMaximal) (hpP : (p : AlgebraicIntegers) ∈ P)
    (χ : IrreducibleCharacter G) (hχ : ¬ p ∣ χ.degree) :
    localCount p 1 P χ (normalizer (Q : Set G)) = localCount p 1 P χ ⊤ := by
  let := Fintype.ofFinite G
  obtain ⟨K, hK, hk, hs, hi, hc, hcyc, hn, _, hdiv⟩ :=
    prime_structure_commuting hsol hp hv Q
  let N := normalizer (Q : Set G)
  let D := K.subgroupOf N
  obtain ⟨hsmall, heidx, hd⟩ := prime_small_index hp hv Q K hk hs hdiv
  have hidx : p ∣ K.index := by
    have h := prime_dvd_group hv
    rw [← K.index_mul_card] at h
    exact (hp.dvd_mul.mp h).resolve_right hk
  have hun := norm_unit hp K hk P hP hpP χ hχ
  obtain ⟨φ, hm⟩ := exists_match hp Q K hi P hP hpP χ hun
  have hφ := local_prime_to hp hv Q P hP hpP φ
  obtain ⟨f, hf, cf, ef⟩ := count_evaluator hp K hidx hsmall χ hχ
    (fun τ => defect p τ = 1 ∧ SameBlock P τ χ)
    (global_selection hp hv Q K hk hsmall hi hc P hP hpP χ hχ φ hm)
  obtain ⟨u, hu, cu, eu⟩ := count_evaluator hp D (heidx.symm ▸ hidx) (heidx.symm ▸ hsmall) φ hφ
    (fun ψ => defect p ψ = 1 ∧ InducesToBlock P N ψ χ)
    (local_selection hp hv Q K hd hi hc P hP hpP χ hχ φ hm)
  have hkd : Congruent P (Nat.card K : ℂ) (Nat.card D : ℂ) := by
    have h := sum_to_intersection hp Q K hi P hpP (fun _ => (1 : ℂ))
      (fun _ => isIntegral_one) (fun _ _ _ _ => rfl)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_eq_nat_card] using h
  have hmatch := norm_congr hp Q K hi P hpP χ φ hm
  have hpair := commutator_congr hp Q K hi hn P hpP χ hχ φ hm
  have e : (∑ x : G, ∑ y : G, f (x * y * x⁻¹ * y⁻¹)) =
      ∑ x : N, ∑ y : N, u (x * y * x⁻¹ * y⁻¹) := by
    refine transport_normalizer K N hs hcyc f u hf hu ?_
    intro g
    obtain ⟨r, hr, hA, er⟩ := ef g
    obtain ⟨s, hs', hB, es⟩ := eu g
    have hEq := small_trace_equal hp P hP hpP hr hs' hk hφ
      (IsIntegral.sum _ fun k _ => (values_isIntegral χ _).mul (values_isIntegral χ _)) hun
      (IsIntegral.sum _ fun k _ => (values_isIntegral φ _).mul (values_isIntegral φ _))
      hkd hmatch (hpair g) hA hB
    rw [er, es, hEq]
  rw [cf, cu, heidx] at e
  have hne : (K.index : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := G ⧸ K)).ne'
  rw [localCount_top]
  exact Nat.cast_injective (R := ℂ) (mul_left_cancel₀ hne e).symm

end

end DadePrime

open DadePrime

theorem OMA.solution : OMA.R_wp_dade_s_conjecture_R1_H1_R1.H2 := by
  intro G _ _ hsol _ p hp hv _ hlen P hP hpP χ hpos d hd
  rcases Nat.eq_zero_or_pos d with rfl | hd'
  · exact vanish_zero hp hv hlen P hP hpP χ hpos
  obtain rfl : d = 1 := by omega
  obtain ⟨ψ, hblk, hψ⟩ := hpos
  have hne := sameBlock_ne_zero hp hv hP hpP hblk hψ
  have hχ : ¬ p ∣ χ.degree := by
    apply (defect_one_iff hp hv χ).mp
    unfold defect at hne ⊢
    omega
  rw [prime_chain_sum hp hv hlen 1 P χ (localCount p 1 P χ ⊤)
    (fun Q => equal_counts hsol hp hv Q P hP hpP χ hχ), sub_self, mul_zero]
