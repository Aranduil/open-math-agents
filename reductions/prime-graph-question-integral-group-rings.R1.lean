import OMAStatements.S_prime_graph_question_integral_group_rings

-- Reduction prime-graph-question-integral-group-rings.R1 of the Prime Graph Question for integral group rings
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_prime_graph_question_integral_group_rings_R1

open OMA.S_prime_graph_question_integral_group_rings (augmentation normalizedUnits)

-- Settled theorem (Kimmerle 2006): the Prime Graph Question for finite solvable non-nilpotent groups.
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (p q : ℕ),
    Group.IsSolvable G → ¬ Group.IsNilpotent G →
    p.Prime → q.Prime → p < q → p * q ∣ Fintype.card G →
    (∃ u ∈ normalizedUnits G, orderOf u = p * q) →
    ∃ g : G, orderOf g = p * q

-- Settled theorem (Kimmerle-Konovalov 2015, J. Algebra 421, 134-144):
-- Reduction of the Prime Graph Question for non-solvable finite groups to almost simple groups.
def H2 : Prop :=
  (∀ (H : Type) [Group H] [Fintype H] (p q : ℕ),
    (∃ S : Subgroup H, S.Normal ∧ IsSimpleGroup S ∧ (∃ a b : S, a * b ≠ b * a) ∧
      Subgroup.centralizer (S : Set H) = ⊥) →
    p.Prime → q.Prime → p < q → p * q ∣ Fintype.card H →
    (∃ u ∈ normalizedUnits H, orderOf u = p * q) →
    ∃ g : H, orderOf g = p * q) →
  ∀ (G : Type) [Group G] [Fintype G] (p q : ℕ),
    ¬ Group.IsSolvable G →
    p.Prime → q.Prime → p < q → p * q ∣ Fintype.card G →
    (∃ u ∈ normalizedUnits G, orderOf u = p * q) →
    ∃ g : G, orderOf g = p * q

-- Open core (Baechle-Margolis, arXiv:1305.7419; Kimmerle 2006):
-- The Prime Graph Question for finite almost simple groups.
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (p q : ℕ),
    (∃ S : Subgroup G, S.Normal ∧ IsSimpleGroup S ∧ (∃ a b : S, a * b ≠ b * a) ∧
      Subgroup.centralizer (S : Set G) = ⊥) →
    p.Prime → q.Prime → p < q → p * q ∣ Fintype.card G →
    (∃ u ∈ normalizedUnits G, orderOf u = p * q) →
    ∃ g : G, orderOf g = p * q

section Helpers

/-! ### Part 1: Augmentation Homomorphism and Cayley Universe-0 Transport -/

private lemma augmentation_one {G : Type*} [Group G] [Fintype G] :
    augmentation (1 : MonoidAlgebra ℤ G) = 1 := by
  classical
  unfold augmentation
  rw [Finset.sum_eq_single (1 : G)]
  · simp [MonoidAlgebra.one_def]
  · intro g _ hg
    simp [MonoidAlgebra.one_def, Ne.symm hg]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma coeff_mul_eq_sum {G : Type*} [Group G] [Fintype G]
    (x y : MonoidAlgebra ℤ G) (k : G) :
    (x * y).coeff k = ∑ h : G, x.coeff h * y.coeff (h⁻¹ * k) := by
  classical
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    induction y using MonoidAlgebra.induction_on with
    | of b =>
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul]
      rw [Finset.sum_eq_single a]
      · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte, one_mul]
        have hiff : a * b = k ↔ b = a⁻¹ * k :=
          ⟨fun h => by rw [← h, inv_mul_cancel_left], fun h => by rw [h, mul_inv_cancel_left]⟩
        by_cases hab : a * b = k
        · rw [if_pos hab, if_pos (hiff.mp hab)]
        · rw [if_neg hab, if_neg (fun h => hab (hiff.mpr h))]
      · intro h _ hha
        simp [MonoidAlgebra.coeff_single, hha]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    | add y1 y2 ih1 ih2 =>
      rw [mul_add]
      change (MonoidAlgebra.of ℤ G a * y1).coeff k + (MonoidAlgebra.of ℤ G a * y2).coeff k = _
      rw [ih1, ih2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
    | smul r y ih =>
      rw [mul_smul_comm]
      change r * (MonoidAlgebra.of ℤ G a * y).coeff k = _
      rw [ih, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      change r * ((MonoidAlgebra.of ℤ G a).coeff h * y.coeff (h⁻¹ * k)) =
        (MonoidAlgebra.of ℤ G a).coeff h * (r * y.coeff (h⁻¹ * k))
      ring
  | add x1 x2 ih1 ih2 =>
    rw [add_mul]
    change (x1 * y).coeff k + (x2 * y).coeff k = _
    rw [ih1, ih2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
  | smul r x ih =>
    rw [smul_mul_assoc]
    change r * (x * y).coeff k = _
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    change r * (x.coeff h * y.coeff (h⁻¹ * k)) = (r * x.coeff h) * y.coeff (h⁻¹ * k)
    ring

private lemma augmentation_mul {G : Type*} [Group G] [Fintype G]
    (x y : MonoidAlgebra ℤ G) :
    augmentation (x * y) = augmentation x * augmentation y := by
  classical
  unfold augmentation
  simp_rw [coeff_mul_eq_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ (fun _ => rfl)

private lemma augmentation_pow {G : Type*} [Group G] [Fintype G]
    (x : MonoidAlgebra ℤ G) (k : ℕ) :
    augmentation (x ^ k) = (augmentation x) ^ k := by
  induction k with
  | zero => simp [augmentation_one]
  | succ k ih => rw [pow_succ, pow_succ, augmentation_mul, ih]

private lemma augmentation_mapDomainRingEquiv {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (e : G ≃* H) (x : MonoidAlgebra ℤ G) :
    augmentation (MonoidAlgebra.mapDomainRingEquiv ℤ e x) = augmentation x := by
  unfold augmentation
  refine (Fintype.sum_equiv e.toEquiv (fun g => x.coeff g)
    (fun h => (MonoidAlgebra.mapDomainRingEquiv ℤ e x).coeff h) ?_).symm
  intro g
  change x.coeff g = (Finsupp.mapDomain e x.coeff) (e g)
  rw [Finsupp.mapDomain_apply e.injective]

private lemma transport_to_type0 {G : Type*} [Group G] [Fintype G] {p q : ℕ}
    (hu : ∃ u ∈ normalizedUnits G, orderOf u = p * q)
    (h0 : ∀ (K : Type) [Group K] [Fintype K],
      (∃ u ∈ normalizedUnits K, orderOf u = p * q) → ∃ g : K, orderOf g = p * q) :
    ∃ g : G, orderOf g = p * q := by
  classical
  let eFin : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let conjHom : Equiv.Perm G →* Equiv.Perm (Fin (Fintype.card G)) :=
    { toFun := eFin.permCongr
      map_one' := by ext i; simp
      map_mul' := fun σ τ => by ext i; simp }
  let φ : G →* Equiv.Perm (Fin (Fintype.card G)) := conjHom.comp (MulAction.toPermHom G G)
  have hφ_inj : Function.Injective φ := by
    intro g1 g2 h
    have h1 : MulAction.toPermHom G G g1 = MulAction.toPermHom G G g2 :=
      eFin.permCongr.injective h
    have h2 := Equiv.congr_fun h1 (1 : G)
    simpa using h2
  let K : Subgroup (Equiv.Perm (Fin (Fintype.card G))) := φ.range
  let e : G ≃* K := MulEquiv.ofBijective φ.rangeRestrict
    ⟨fun g1 g2 h => hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  obtain ⟨u, hu_mem, hu_ord⟩ := hu
  let rEquiv : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ K := MonoidAlgebra.mapDomainRingEquiv ℤ e
  let uEquiv : (MonoidAlgebra ℤ G)ˣ ≃* (MonoidAlgebra ℤ K)ˣ := Units.mapEquiv rEquiv.toMulEquiv
  have hu'_mem : uEquiv u ∈ normalizedUnits K := by
    change augmentation ((uEquiv u : (MonoidAlgebra ℤ K)ˣ) : MonoidAlgebra ℤ K) = 1
    have hval : ((uEquiv u : (MonoidAlgebra ℤ K)ˣ) : MonoidAlgebra ℤ K) =
        MonoidAlgebra.mapDomainRingEquiv ℤ e (u : MonoidAlgebra ℤ G) := rfl
    rw [hval, augmentation_mapDomainRingEquiv]
    exact hu_mem
  have hu'_ord : orderOf (uEquiv u) = p * q := by
    rw [MulEquiv.orderOf_eq, hu_ord]
  obtain ⟨k, hk⟩ := h0 K ⟨uEquiv u, hu'_mem, hu'_ord⟩
  refine ⟨e.symm k, ?_⟩
  rw [MulEquiv.orderOf_eq, hk]

/-! ### Part 2: Regular Representation, Idempotent Trace, and Berman–Higman Theorem -/

private noncomputable def regL {G : Type} [Group G] [Fintype G]
    (x : MonoidAlgebra ℤ G) : Module.End ℂ (G → ℂ) where
  toFun f g := ∑ h : G, (x.coeff h : ℂ) * f (h⁻¹ * g)
  map_add' f1 f2 := by
    funext g
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext g
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring

private lemma regL_one {G : Type} [Group G] [Fintype G] :
    regL (1 : MonoidAlgebra ℤ G) = 1 := by
  classical
  apply LinearMap.ext
  intro f
  funext g
  change (∑ h : G, ((1 : MonoidAlgebra ℤ G).coeff h : ℂ) * f (h⁻¹ * g)) = f g
  rw [Finset.sum_eq_single (1 : G)]
  · simp [MonoidAlgebra.one_def]
  · intro h _ hh
    simp [MonoidAlgebra.one_def, Ne.symm hh]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma regL_mul {G : Type} [Group G] [Fintype G]
    (x y : MonoidAlgebra ℤ G) :
    regL (x * y) = regL x * regL y := by
  classical
  apply LinearMap.ext
  intro f
  funext g
  change (∑ k : G, ((x * y).coeff k : ℂ) * f (k⁻¹ * g)) =
    ∑ h1 : G, (x.coeff h1 : ℂ) * ∑ h2 : G, (y.coeff h2 : ℂ) * f (h2⁻¹ * (h1⁻¹ * g))
  have hmul : ∀ k : G, ((x * y).coeff k : ℂ) =
      ∑ h1 : G, (x.coeff h1 : ℂ) * (y.coeff (h1⁻¹ * k) : ℂ) := by
    intro k
    rw [coeff_mul_eq_sum]
    push_cast; rfl
  simp_rw [hmul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun h1 _ => ?_)
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h1⁻¹) _ _ (fun k => ?_)
  rw [mul_assoc]
  congr 1
  change (y.coeff (h1⁻¹ * k) : ℂ) * f (k⁻¹ * g) =
    (y.coeff (h1⁻¹ * k) : ℂ) * f ((h1⁻¹ * k)⁻¹ * (h1⁻¹ * g))
  congr 2
  rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

private lemma regL_pow {G : Type} [Group G] [Fintype G]
    (x : MonoidAlgebra ℤ G) (k : ℕ) :
    regL (x ^ k) = (regL x) ^ k := by
  induction k with
  | zero => simp [regL_one]
  | succ k ih => rw [pow_succ, pow_succ, regL_mul, ih]

private lemma trace_regL {G : Type} [Group G] [Fintype G]
    (x : MonoidAlgebra ℤ G) :
    LinearMap.trace ℂ (G → ℂ) (regL x) = (Fintype.card G : ℂ) * (x.coeff 1 : ℂ) := by
  classical
  let b := Pi.basisFun ℂ G
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply]
  have hdiag : ∀ g : G, (LinearMap.toMatrix b b (regL x)) g g = (x.coeff 1 : ℂ) := by
    intro g
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change (∑ h : G, (x.coeff h : ℂ) * (Pi.single g (1 : ℂ) : G → ℂ) (h⁻¹ * g)) = (x.coeff 1 : ℂ)
    rw [Finset.sum_eq_single (1 : G)]
    · simp
    · intro h _ hh
      have hne : h⁻¹ * g ≠ g := by
        intro heq
        have : h⁻¹ = 1 := mul_right_cancel (heq.trans (one_mul g).symm)
        exact hh (inv_eq_one.mp this)
      simp [Pi.single_eq_of_ne hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  simp_rw [hdiag]
  simp

private lemma trace_idempotent {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P : Module.End ℂ V) (hP : P * P = P) :
    LinearMap.trace ℂ V P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  classical
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    constructor
    · rw [disjoint_iff]
      ext v
      simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨w, rfl⟩, hPw⟩
        have hPw' : P (P w) = P w := LinearMap.congr_fun hP w
        rw [← hPw', hPw]
      · rintro rfl
        exact ⟨⟨0, map_zero P⟩, map_zero P⟩
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv : v = P v + (v - P v) := by abel
      rw [hv]
      refine Submodule.add_mem_sup ⟨v, rfl⟩ ?_
      rw [LinearMap.mem_ker, map_sub]
      have hPv : P (P v) = P v := LinearMap.congr_fun hP v
      rw [hPv, sub_self]
  let e : (↥(LinearMap.range P) × ↥(LinearMap.ker P)) ≃ₗ[ℂ] V :=
    Submodule.prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) hcompl
  let b1 := Module.Basis.ofVectorSpace ℂ (LinearMap.range P)
  let b2 := Module.Basis.ofVectorSpace ℂ (LinearMap.ker P)
  let b := (b1.prod b2).map e
  have : Fintype (Module.Basis.ofVectorSpaceIndex ℂ (LinearMap.range P)) :=
    FiniteDimensional.fintypeBasisIndex b1
  have : Fintype (Module.Basis.ofVectorSpaceIndex ℂ (LinearMap.ker P)) :=
    FiniteDimensional.fintypeBasisIndex b2
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sum_type]
  have h1 : ∀ i, (LinearMap.toMatrix b b P) (Sum.inl i) (Sum.inl i) = 1 := by
    intro i
    rw [LinearMap.toMatrix_apply]
    have hb : b (Sum.inl i) = (b1 i : V) := by
      simp [b, e, Module.Basis.prod_apply]
    have hPb : P (b (Sum.inl i)) = b (Sum.inl i) := by
      rw [hb]
      obtain ⟨w, hw⟩ := (b1 i).property
      rw [← hw]
      exact LinearMap.congr_fun hP w
    rw [hPb, b.repr_self, Finsupp.single_eq_same]
  have h2 : ∀ j, (LinearMap.toMatrix b b P) (Sum.inr j) (Sum.inr j) = 0 := by
    intro j
    rw [LinearMap.toMatrix_apply]
    have hb : b (Sum.inr j) = (b2 j : V) := by
      simp [b, e, Module.Basis.prod_apply]
    have hPb : P (b (Sum.inr j)) = 0 := by
      rw [hb]
      exact (b2 j).property
    rw [hPb, map_zero, Finsupp.zero_apply]
  simp_rw [h1, h2]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_zero, add_zero]
  rw [Module.finrank_eq_card_basis b1]

private lemma rootOfUnity_sum {m k : ℕ} (hm : 0 < m) (hk : k < m) :
    (∑ j : Fin m, Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (m : ℂ)))) =
      if k = 0 then (m : ℂ) else 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · rw [if_neg hk0]
    let ζ : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)))
    have hterm : ∀ j : Fin m,
        Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (m : ℂ))) = ζ ^ (j : ℕ) := by
      intro j
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun j => ζ ^ j)]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hne0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
      have hrat : -((k : ℂ) / (m : ℂ)) = (n : ℂ) := by
        apply mul_right_cancel₀ hne0
        have : -((k : ℂ) / (m : ℂ)) * (2 * Real.pi * Complex.I) =
            -(2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) := by ring
        rw [this, hn]
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul : -(k : ℂ) = (n : ℂ) * (m : ℂ) := by
        have := congrArg (· * (m : ℂ)) hrat
        field_simp [hm_ne] at this
        rw [mul_comm] at this
        exact this
      have hre := congrArg Complex.re hmul
      simp only [Complex.neg_re, Complex.natCast_re, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, Complex.natCast_im, mul_zero, sub_zero] at hre
      have hint : -(k : ℤ) = n * (m : ℤ) := by
        have : ((-(k : ℤ) : ℤ) : ℝ) = ((n * (m : ℤ) : ℤ) : ℝ) := by push_cast; exact hre
        exact_mod_cast this
      have hdvd : (m : ℤ) ∣ (k : ℤ) := ⟨-n, by linarith⟩
      have hdvdN : m ∣ k := Int.ofNat_dvd.mp hdvd
      have hk_ge : m ≤ k := Nat.le_of_dvd (by omega) hdvdN
      omega
    rw [geom_sum_eq hζ_ne]
    have hζm : ζ ^ m = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (m : ℂ) * -(2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) =
          ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hm_ne]
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    rw [hζm, sub_self, zero_div]

private lemma berman_higman {G : Type} [Group G] [Fintype G]
    {u : (MonoidAlgebra ℤ G)ˣ} (hu : u ∈ normalizedUnits G) (hord : 1 < orderOf u) :
    (u : MonoidAlgebra ℤ G).coeff 1 = 0 := by
  classical
  set m := orderOf u
  have hm_pos : 0 < m := by omega
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let T : Module.End ℂ (G → ℂ) := regL (u : MonoidAlgebra ℤ G)
  have hTm : T ^ m = 1 := by
    rw [← regL_pow]
    have hum : (u : MonoidAlgebra ℤ G) ^ m = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    rw [hum, regL_one]
  let ω : Fin m → ℂ := fun j => Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ))
  have hω_pow_m : ∀ j : Fin m, (ω j) ^ m = 1 := by
    intro j
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have heq : (m : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) =
        (j : ℕ) * (2 * Real.pi * Complex.I) := by field_simp [hm_ne]
    rw [heq, Complex.exp_nat_mul_two_pi_mul_I]
  have hω_inv_pow : ∀ (j : Fin m) (k : ℕ),
      (ω j)⁻¹ ^ k = Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (m : ℂ))) := by
    intro j k
    dsimp only [ω]
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1; ring
  have hω_ne : ∀ j : Fin m, ω j ≠ 0 := fun j => Complex.exp_ne_zero _
  let P : Fin m → Module.End ℂ (G → ℂ) := fun j =>
    (m : ℂ)⁻¹ • ∑ k ∈ Finset.range m, ((ω j)⁻¹ ^ k) • (T ^ k)
  have hsum_P : ∑ j : Fin m, P j = 1 := by
    dsimp only [P]
    rw [← Finset.smul_sum, Finset.sum_comm]
    have hinner : ∀ k ∈ Finset.range m,
        (∑ j : Fin m, ((ω j)⁻¹ ^ k) • (T ^ k)) =
          (if k = 0 then (m : ℂ) else 0) • (T ^ k) := by
      intro k hk
      rw [← Finset.sum_smul]
      congr 1
      simp_rw [hω_inv_pow]
      exact rootOfUnity_sum hm_pos (Finset.mem_range.mp hk)
    rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single 0]
    · simp [hm_ne]
    · intro k _ hk0; simp [hk0]
    · intro hnot; exact absurd (Finset.mem_range.mpr hm_pos) hnot
  have hT_mul_P : ∀ j : Fin m, T * P j = (ω j) • P j := by
    intro j
    dsimp only [P]
    rw [mul_smul_comm, smul_comm]
    congr 1
    rw [Finset.mul_sum, Finset.smul_sum]
    have hshift : ∑ k ∈ Finset.range m, T * (((ω j)⁻¹ ^ k) • T ^ k) =
        ∑ k ∈ Finset.range m, ((ω j)⁻¹ ^ k) • T ^ (k + 1) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [mul_smul_comm, ← pow_succ']
    rw [hshift]
    have hsplit : ∑ k ∈ Finset.range m, ((ω j)⁻¹ ^ k) • T ^ (k + 1) =
        (∑ k ∈ Finset.range (m - 1), ((ω j)⁻¹ ^ k) • T ^ (k + 1)) +
        ((ω j)⁻¹ ^ (m - 1)) • T ^ m := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
      rw [show m - 1 + 1 = m by omega]
    have hrhs : ∑ k ∈ Finset.range m, ω j • (((ω j)⁻¹ ^ k) • T ^ k) =
        (ω j) • (1 : Module.End ℂ (G → ℂ)) +
        ∑ k ∈ Finset.range (m - 1), ω j • (((ω j)⁻¹ ^ (k + 1)) • T ^ (k + 1)) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ']
      simp [add_comm]
    rw [hsplit, hrhs, hTm, add_comm]
    congr 1
    · congr 1
      rw [inv_pow, inv_eq_iff_eq_inv]
      have hmul : (ω j) ^ (m - 1) * ω j = 1 := by
        rw [← pow_succ, show m - 1 + 1 = m by omega, hω_pow_m]
      exact eq_inv_of_mul_eq_one_left hmul
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [smul_smul]
      congr 1
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ (hω_ne j), one_mul]
  have hT_pow_mul_P : ∀ (j : Fin m) (k : ℕ), T ^ k * P j = (ω j ^ k) • P j := by
    intro j k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, hT_mul_P, smul_smul, ← pow_succ]
  have hP_idem : ∀ j : Fin m, P j * P j = P j := by
    intro j
    conv_lhs => unfold P
    rw [smul_mul_assoc, Finset.sum_mul]
    have hterm : ∀ k ∈ Finset.range m, (((ω j)⁻¹ ^ k) • T ^ k) * P j = P j := by
      intro k _
      rw [smul_mul_assoc, hT_pow_mul_P, smul_smul, ← mul_pow, inv_mul_cancel₀ (hω_ne j), one_pow, one_smul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℂ m (P j), smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
  -- Decompose T = ∑ j, ω j • P j and take trace
  have hT_decomp : T = ∑ j : Fin m, (ω j) • P j := by
    calc T = T * 1 := (mul_one T).symm
      _ = T * ∑ j : Fin m, P j := by rw [hsum_P]
      _ = ∑ j : Fin m, T * P j := Finset.mul_sum _ _ _
      _ = ∑ j : Fin m, (ω j) • P j := Finset.sum_congr rfl (fun j _ => hT_mul_P j)
  let d : Fin m → ℕ := fun j => Module.finrank ℂ (LinearMap.range (P j))
  have hsum_d : ∑ j : Fin m, d j = Fintype.card G := by
    have htr := congrArg (LinearMap.trace ℂ (G → ℂ)) hsum_P
    rw [map_sum, LinearMap.trace_one, Module.finrank_pi] at htr
    simp_rw [trace_idempotent _ (hP_idem _)] at htr
    exact_mod_cast htr
  have htr_T : (Fintype.card G : ℂ) * ((u : MonoidAlgebra ℤ G).coeff 1 : ℂ) =
      ∑ j : Fin m, (d j : ℂ) * ω j := by
    have h1 := trace_regL (u : MonoidAlgebra ℤ G)
    change LinearMap.trace ℂ (G → ℂ) T = _ at h1
    rw [← h1, hT_decomp, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, trace_idempotent _ (hP_idem j), smul_eq_mul, mul_comm]
  have hre_T : (Fintype.card G : ℝ) * ((u : MonoidAlgebra ℤ G).coeff 1 : ℝ) =
      ∑ j : Fin m, (d j : ℝ) * (ω j).re := by
    have := congrArg Complex.re htr_T
    simpa [Complex.mul_re] using this
  have hω_re : ∀ j : Fin m, (ω j).re = Real.cos (2 * Real.pi * (j : ℝ) / (m : ℝ)) := by
    intro j
    dsimp only [ω]
    have heq : 2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ) =
        ((2 * Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.exp_ofReal_mul_I_re]
  have hcard_pos : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Bound |u.coeff 1| ≤ 1
  have habs_le : |((u : MonoidAlgebra ℤ G).coeff 1 : ℝ)| ≤ 1 := by
    have h1 : |(Fintype.card G : ℝ) * ((u : MonoidAlgebra ℤ G).coeff 1 : ℝ)| ≤ (Fintype.card G : ℝ) := by
      rw [hre_T]
      calc |∑ j : Fin m, (d j : ℝ) * (ω j).re|
          ≤ ∑ j : Fin m, |(d j : ℝ) * (ω j).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m, (d j : ℝ) * 1 := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hω_re]
              exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Nat.cast_nonneg _)
        _ = (Fintype.card G : ℝ) := by
              simp only [mul_one]
              exact_mod_cast hsum_d
    rw [abs_mul, abs_of_pos hcard_pos] at h1
    nlinarith
  have hc_cases : (u : MonoidAlgebra ℤ G).coeff 1 = -1 ∨
      (u : MonoidAlgebra ℤ G).coeff 1 = 0 ∨
      (u : MonoidAlgebra ℤ G).coeff 1 = 1 := by
    have hle1 : |(u : MonoidAlgebra ℤ G).coeff 1| ≤ 1 := by exact_mod_cast habs_le
    rw [abs_le] at hle1
    omega
  rcases hc_cases with hc_neg | hc_zero | hc_pos
  · -- Case u.coeff 1 = -1: forces T = -1, so u = -1, contradicting augmentation u = 1
    exfalso
    have hsum0 : ∑ j : Fin m, (d j : ℝ) * (1 + (ω j).re) = 0 := by
      have hd_real : ∑ j : Fin m, (d j : ℝ) = (Fintype.card G : ℝ) := by exact_mod_cast hsum_d
      calc ∑ j : Fin m, (d j : ℝ) * (1 + (ω j).re)
          = (∑ j : Fin m, (d j : ℝ)) + ∑ j : Fin m, (d j : ℝ) * (ω j).re := by
              simp only [mul_add, mul_one, Finset.sum_add_distrib]
        _ = (Fintype.card G : ℝ) + (Fintype.card G : ℝ) * ((u : MonoidAlgebra ℤ G).coeff 1 : ℝ) := by
              rw [hd_real, ← hre_T]
        _ = 0 := by rw [hc_neg]; push_cast; ring
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ (d j : ℝ) * (1 + (ω j).re) := by
      intro j _
      apply mul_nonneg (Nat.cast_nonneg _)
      rw [hω_re]; linarith [Real.neg_one_le_cos (2 * Real.pi * (j : ℝ) / (m : ℝ))]
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0
    have hT_neg : T = -1 := by
      have hPj : ∀ j : Fin m, (ω j) • P j = -P j := by
        intro j
        by_cases hdj : d j = 0
        · have hbot : LinearMap.range (P j) = ⊥ :=
            Submodule.finrank_eq_zero.mp hdj
          have hP0 : P j = 0 := LinearMap.range_eq_bot.mp hbot
          simp [hP0]
        · have hzero := hall0 j (Finset.mem_univ j)
          have hre_neg : (ω j).re = -1 := by
            have hdj_pos : (0 : ℝ) < (d j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdj)
            nlinarith
          have hnorm : ‖ω j‖ = 1 := by
            dsimp only [ω]
            have heq : 2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ) =
                ((2 * Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [heq, Complex.norm_exp_ofReal_mul_I]
          have him0 : (ω j).im = 0 := by
            have hsq := Complex.normSq_eq_norm_sq (ω j)
            rw [Complex.normSq_apply, hnorm, hre_neg] at hsq
            nlinarith
          have hω_neg : ω j = -1 := Complex.ext hre_neg (by simpa using him0)
          rw [hω_neg]
          module
      rw [hT_decomp]
      simp_rw [hPj]
      rw [Finset.sum_neg_distrib, hsum_P]
    have hu_coeff : ∀ g : G, (u : MonoidAlgebra ℤ G).coeff g = if g = 1 then -1 else 0 := by
      intro g
      have hfun := congrArg (fun L : Module.End ℂ (G → ℂ) => L (Pi.single 1 (1 : ℂ) : G → ℂ) g) hT_neg
      have hlhs : T (Pi.single 1 (1 : ℂ) : G → ℂ) g = ((u : MonoidAlgebra ℤ G).coeff g : ℂ) := by
        change (∑ h : G, ((u : MonoidAlgebra ℤ G).coeff h : ℂ) * (Pi.single 1 (1 : ℂ) : G → ℂ) (h⁻¹ * g)) = _
        rw [Finset.sum_eq_single g]
        · simp
        · intro h _ hhg
          have hne : h⁻¹ * g ≠ 1 := by
            intro heq
            exact hhg (inv_mul_eq_one.mp heq)
          simp [Pi.single_eq_of_ne hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hlhs] at hfun
      change ((u : MonoidAlgebra ℤ G).coeff g : ℂ) = -((Pi.single 1 (1 : ℂ) : G → ℂ) g) at hfun
      by_cases hg1 : g = 1
      · subst hg1; simp at hfun; rw [if_pos rfl]; exact_mod_cast hfun
      · simp [hg1] at hfun; rw [if_neg hg1]; exact_mod_cast hfun
    have haug : augmentation (u : MonoidAlgebra ℤ G) = -1 := by
      unfold augmentation
      simp_rw [hu_coeff]
      rw [Finset.sum_eq_single (1 : G)]
      · simp
      · intro g _ hg; simp [hg]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have haug1 : augmentation (u : MonoidAlgebra ℤ G) = 1 := hu
    omega
  · exact hc_zero
  · -- Case u.coeff 1 = 1: forces T = 1, so u = 1, contradicting 1 < orderOf u
    exfalso
    have hsum0 : ∑ j : Fin m, (d j : ℝ) * (1 - (ω j).re) = 0 := by
      have hd_real : ∑ j : Fin m, (d j : ℝ) = (Fintype.card G : ℝ) := by exact_mod_cast hsum_d
      calc ∑ j : Fin m, (d j : ℝ) * (1 - (ω j).re)
          = (∑ j : Fin m, (d j : ℝ)) - ∑ j : Fin m, (d j : ℝ) * (ω j).re := by
              simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        _ = (Fintype.card G : ℝ) - (Fintype.card G : ℝ) * ((u : MonoidAlgebra ℤ G).coeff 1 : ℝ) := by
              rw [hd_real, ← hre_T]
        _ = 0 := by rw [hc_pos]; push_cast; ring
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ (d j : ℝ) * (1 - (ω j).re) := by
      intro j _
      apply mul_nonneg (Nat.cast_nonneg _)
      rw [hω_re]; linarith [Real.cos_le_one (2 * Real.pi * (j : ℝ) / (m : ℝ))]
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0
    have hT_one : T = 1 := by
      have hPj : ∀ j : Fin m, (ω j) • P j = P j := by
        intro j
        by_cases hdj : d j = 0
        · have hbot : LinearMap.range (P j) = ⊥ := Submodule.finrank_eq_zero.mp hdj
          have hP0 : P j = 0 := LinearMap.range_eq_bot.mp hbot
          simp [hP0]
        · have hzero := hall0 j (Finset.mem_univ j)
          have hre_one : (ω j).re = 1 := by
            have hdj_pos : (0 : ℝ) < (d j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdj)
            nlinarith
          have hnorm : ‖ω j‖ = 1 := by
            dsimp only [ω]
            have heq : 2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ) =
                ((2 * Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [heq, Complex.norm_exp_ofReal_mul_I]
          have him0 : (ω j).im = 0 := by
            have hsq := Complex.normSq_eq_norm_sq (ω j)
            rw [Complex.normSq_apply, hnorm, hre_one] at hsq
            nlinarith
          have hω_one : ω j = 1 := Complex.ext hre_one him0
          rw [hω_one, one_smul]
      rw [hT_decomp]
      simp_rw [hPj]
      exact hsum_P
    have hu_one : (u : MonoidAlgebra ℤ G) = 1 := by
      ext g
      have hfun := congrArg (fun L : Module.End ℂ (G → ℂ) => L (Pi.single 1 (1 : ℂ) : G → ℂ) g) hT_one
      have hlhs : T (Pi.single 1 (1 : ℂ) : G → ℂ) g = ((u : MonoidAlgebra ℤ G).coeff g : ℂ) := by
        change (∑ h : G, ((u : MonoidAlgebra ℤ G).coeff h : ℂ) * (Pi.single 1 (1 : ℂ) : G → ℂ) (h⁻¹ * g)) = _
        rw [Finset.sum_eq_single g]
        · simp
        · intro h _ hhg
          have hne : h⁻¹ * g ≠ 1 := fun heq => hhg (inv_mul_eq_one.mp heq)
          simp [Pi.single_eq_of_ne hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hlhs] at hfun
      change ((u : MonoidAlgebra ℤ G).coeff g : ℂ) = (Pi.single 1 (1 : ℂ) : G → ℂ) g at hfun
      by_cases hg1 : g = 1
      · subst hg1
        simp only [Pi.single_eq_same] at hfun
        have h1 : (u : MonoidAlgebra ℤ G).coeff 1 = 1 := by exact_mod_cast hfun
        simpa [MonoidAlgebra.one_def] using h1
      · simp only [Pi.single_eq_of_ne hg1] at hfun
        have h0 : (u : MonoidAlgebra ℤ G).coeff g = 0 := by exact_mod_cast hfun
        simpa [MonoidAlgebra.one_def, Ne.symm hg1] using h0
    have hu_eq1 : u = 1 := Units.ext hu_one
    have hm1 : m = 1 := by
      change orderOf u = 1
      rw [hu_eq1, orderOf_one]
    omega

/-! ### Part 3: Higman's Order Divisibility Theorem (`orderOf u ∣ Fintype.card G`) -/

private lemma higman_order_dvd_card {G : Type} [Group G] [Fintype G]
    {u : (MonoidAlgebra ℤ G)ˣ} (hu : u ∈ normalizedUnits G) (hord : 0 < orderOf u) :
    orderOf u ∣ Fintype.card G := by
  classical
  set m := orderOf u
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let T : Module.End ℂ (G → ℂ) := regL (u : MonoidAlgebra ℤ G)
  have hTm : T ^ m = 1 := by
    rw [← regL_pow]
    have hum : (u : MonoidAlgebra ℤ G) ^ m = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    rw [hum, regL_one]
  let P0 : Module.End ℂ (G → ℂ) := (m : ℂ)⁻¹ • ∑ k ∈ Finset.range m, T ^ k
  have hT_P0 : T * P0 = P0 := by
    dsimp only [P0]
    rw [mul_smul_comm, Finset.mul_sum]
    congr 1
    have hshift : ∑ k ∈ Finset.range m, T * T ^ k = ∑ k ∈ Finset.range m, T ^ (k + 1) :=
      Finset.sum_congr rfl (fun k _ => (pow_succ' T k).symm)
    rw [hshift]
    conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ, show m - 1 + 1 = m by omega, hTm]
    conv_rhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ']
    simp [add_comm]
  have hTk_P0 : ∀ k : ℕ, T ^ k * P0 = P0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, ih, hT_P0]
  have hP0_idem : P0 * P0 = P0 := by
    change ((m : ℂ)⁻¹ • ∑ k ∈ Finset.range m, T ^ k) * P0 = P0
    rw [smul_mul_assoc, Finset.sum_mul]
    simp_rw [hTk_P0]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ m P0,
        smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
  have htr1 : LinearMap.trace ℂ (G → ℂ) P0 = (Module.finrank ℂ (LinearMap.range P0) : ℂ) :=
    trace_idempotent P0 hP0_idem
  have htr2 : LinearMap.trace ℂ (G → ℂ) P0 = (m : ℂ)⁻¹ * (Fintype.card G : ℂ) := by
    dsimp only [P0]
    rw [map_smul, map_sum, smul_eq_mul]
    congr 1
    rw [Finset.sum_eq_single 0]
    · simp only [pow_zero, LinearMap.trace_one, Module.finrank_pi]
    · intro k hk hk0
      have hk_lt : k < m := Finset.mem_range.mp hk
      rw [← regL_pow, trace_regL]
      have huk_mem : u ^ k ∈ normalizedUnits G := by
        change augmentation ((u ^ k : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) = 1
        have hval : ((u ^ k : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) =
            (u : MonoidAlgebra ℤ G) ^ k := Units.val_pow_eq_pow_val u k
        rw [hval, augmentation_pow, hu, one_pow]
      have huk_ord : 1 < orderOf (u ^ k) := by
        have hne1 : u ^ k ≠ 1 := by
          intro h1
          have hdvd : m ∣ k := orderOf_dvd_iff_pow_eq_one.mpr h1
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        have hpos : 0 < orderOf (u ^ k) := by
          rw [orderOf_pos_iff]
          exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hord, by rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]⟩
        have hne_ord1 : orderOf (u ^ k) ≠ 1 := fun h1 => hne1 (orderOf_eq_one_iff.mp h1)
        omega
      have hbh := berman_higman huk_mem huk_ord
      have hval : ((u ^ k : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) =
          (u : MonoidAlgebra ℤ G) ^ k := Units.val_pow_eq_pow_val u k
      rw [hval] at hbh
      simp [hbh]
    · intro hnot; exact absurd (Finset.mem_range.mpr hord) hnot
  have heqC : (m : ℂ) * (Module.finrank ℂ (LinearMap.range P0) : ℂ) = (Fintype.card G : ℂ) := by
    rw [← htr1, htr2, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
  have heqN : m * Module.finrank ℂ (LinearMap.range P0) = Fintype.card G := by
    exact_mod_cast heqC
  exact ⟨Module.finrank ℂ (LinearMap.range P0), heqN.symm⟩

/-! ### Part 4: Complete Unconditional Proof for Finite Nilpotent Groups -/

private lemma pq_of_isNilpotent {G : Type} [Group G] [Fintype G] [Group.IsNilpotent G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hdvd : p * q ∣ Fintype.card G) :
    ∃ g : G, orderOf g = p * q := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp_dvd : p ∣ Fintype.card G := dvd_trans (dvd_mul_right p q) hdvd
  have hq_dvd : q ∣ Fintype.card G := dvd_trans (dvd_mul_left q p) hdvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hp_dvd
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card q hq_dvd
  -- Embed x in a Sylow p-subgroup P and y in a Sylow q-subgroup Q; both are normal in nilpotent G
  have hx_pg : IsPGroup p (Subgroup.zpowers x) := by
    rw [IsPGroup.iff_card]
    refine ⟨1, ?_⟩
    rw [Nat.card_zpowers, hx, pow_one]
  have hy_qg : IsPGroup q (Subgroup.zpowers y) := by
    rw [IsPGroup.iff_card]
    refine ⟨1, ?_⟩
    rw [Nat.card_zpowers, hy, pow_one]
  obtain ⟨P, hP⟩ := hx_pg.exists_le_sylow
  obtain ⟨Q, hQ⟩ := hy_qg.exists_le_sylow
  have hP_norm : (P : Subgroup G).Normal := inferInstance
  have hQ_norm : (Q : Subgroup G).Normal := inferInstance
  have hxP : x ∈ (P : Subgroup G) := hP (Subgroup.mem_zpowers x)
  have hyQ : y ∈ (Q : Subgroup G) := hQ (Subgroup.mem_zpowers y)
  have hcomm : Commute x y := by
    have hcomm_mem_P : x * y * x⁻¹ * y⁻¹ ∈ (P : Subgroup G) := by
      have h1 : y * x⁻¹ * y⁻¹ ∈ (P : Subgroup G) := hP_norm.conj_mem x⁻¹ (P.inv_mem hxP) y
      have h2 := P.mul_mem hxP h1
      simpa [mul_assoc] using h2
    have hcomm_mem_Q : x * y * x⁻¹ * y⁻¹ ∈ (Q : Subgroup G) := by
      have h1 : x * y * x⁻¹ ∈ (Q : Subgroup G) := hQ_norm.conj_mem y hyQ x
      exact Q.mul_mem h1 (Q.inv_mem hyQ)
    set z := x * y * x⁻¹ * y⁻¹
    obtain ⟨a, ha⟩ := P.isPGroup' ⟨z, hcomm_mem_P⟩
    obtain ⟨b, hb⟩ := Q.isPGroup' ⟨z, hcomm_mem_Q⟩
    have hza : z ^ p ^ a = 1 := congrArg Subtype.val ha
    have hzb : z ^ q ^ b = 1 := congrArg Subtype.val hb
    have hd1 : orderOf z ∣ p ^ a := orderOf_dvd_iff_pow_eq_one.mpr hza
    have hd2 : orderOf z ∣ q ^ b := orderOf_dvd_iff_pow_eq_one.mpr hzb
    have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
      ((Nat.coprime_primes hp hq).mpr hpq).pow a b
    have hord1 : orderOf z = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
    have hz1 : z = 1 := orderOf_eq_one_iff.mp hord1
    change x * y = y * x
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = 1 * (y * x) := by rw [show x * y * x⁻¹ * y⁻¹ = 1 from hz1]
      _ = y * x := one_mul _
  refine ⟨x * y, ?_⟩
  have hcop : Nat.Coprime (orderOf x) (orderOf y) := by
    rw [hx, hy]
    exact (Nat.coprime_primes hp hq).mpr hpq
  rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hx, hy]

end Helpers

theorem main : H1 → H2 → H3 → type_of% @OMA.S_prime_graph_question_integral_group_rings.main := by
  intro h1 h2 h3 G _ _ p q hp hq hpq hu
  refine transport_to_type0 hu (fun K _ _ huK => ?_)
  obtain ⟨u, hu_mem, hu_ord⟩ := huK
  have hdvd : p * q ∣ Fintype.card K := by
    have hpos : 0 < orderOf u := by rw [hu_ord]; exact Nat.mul_pos hp.pos hq.pos
    simpa [hu_ord] using higman_order_dvd_card hu_mem hpos
  by_cases hnil : Group.IsNilpotent K
  · exact pq_of_isNilpotent hp hq hpq hdvd
  by_cases hlt : p < q
  · by_cases hsol : Group.IsSolvable K
    · exact h1 K p q hsol hnil hp hq hlt hdvd ⟨u, hu_mem, hu_ord⟩
    · exact h2 h3 K p q hsol hp hq hlt hdvd ⟨u, hu_mem, hu_ord⟩
  · have hqlt : q < p := by omega
    have hu_ord' : orderOf u = q * p := by rw [hu_ord, mul_comm]
    have hdvd' : q * p ∣ Fintype.card K := by rwa [mul_comm]
    by_cases hsol : Group.IsSolvable K
    · obtain ⟨g, hg⟩ := h1 K q p hsol hnil hq hp hqlt hdvd' ⟨u, hu_mem, hu_ord'⟩
      exact ⟨g, by rw [hg, mul_comm]⟩
    · obtain ⟨g, hg⟩ := h2 h3 K q p hsol hq hp hqlt hdvd' ⟨u, hu_mem, hu_ord'⟩
      exact ⟨g, by rw [hg, mul_comm]⟩

end OMA.R_prime_graph_question_integral_group_rings_R1
