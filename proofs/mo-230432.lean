import OMAStatements.S_mo_230432
-- Earlier partial proof by: gemini-4-neon-xhigh, muse-wonder-full-1.0

open CategoryTheory AlgebraicGeometry Polynomial

namespace OMA.Disproof_mo_230432

universe u

section Henselization

private lemma isUnit_of_isUnit_mk {B : Type u} [CommRing B] {J : Ideal B}
    [hB : HenselianRing B J] {x : B} (hx : IsUnit (Ideal.Quotient.mk J x)) : IsUnit x := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective u.inv
  have h1 : x * y - 1 ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hy, ← hu, u.val_inv, sub_self]
  have h2 : x * y - 1 ∈ Ideal.jacobson (⊥ : Ideal B) := hB.jac h1
  rw [Ideal.mem_jacobson_bot] at h2
  have h3 : IsUnit ((x * y - 1) * 1 + 1) := h2 1
  have h4 : (x * y - 1) * 1 + 1 = x * y := by ring
  rw [h4] at h3
  exact isUnit_of_mul_isUnit_left h3

private lemma pow_sub_pow_eq_deriv {B : Type u} [CommRing B] (a b : B) :
    ∀ n : ℕ, ∃ q : B, b ^ n - a ^ n = (b - a) * (↑n * a ^ (n - 1) + (b - a) * q)
  | 0 => ⟨0, by simp⟩
  | 1 => ⟨0, by simp⟩
  | n + 2 => by
    obtain ⟨q, hq⟩ := pow_sub_pow_eq_deriv a b (n + 1)
    refine ⟨(↑(n + 1) : B) * a ^ n + b * q, ?_⟩
    simp only [Nat.add_sub_cancel] at hq ⊢
    have hstep : b ^ (n + 2) - a ^ (n + 2) = b * (b ^ (n + 1) - a ^ (n + 1)) + (b - a) * a ^ (n + 1) := by
      ring
    rw [hstep, hq]
    push_cast
    ring

private lemma eval_sub_eq_mul_deriv {B : Type u} [CommRing B] (f : B[X]) (a b : B) :
    ∃ q : B, f.eval b - f.eval a = (b - a) * (f.derivative.eval a + (b - a) * q) := by
  induction f using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁
    obtain ⟨q₂, hq₂⟩ := ih₂
    refine ⟨q₁ + q₂, ?_⟩
    simp only [eval_add, derivative_add]
    linear_combination hq₁ + hq₂
  | monomial n c =>
    cases n with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ m =>
      obtain ⟨q, hq⟩ := pow_sub_pow_eq_deriv a b (m + 1)
      refine ⟨c * q, ?_⟩
      simp only [eval_monomial, derivative_monomial, Nat.add_sub_cancel] at hq ⊢
      push_cast at hq ⊢
      linear_combination c * hq

private lemma henselian_root_unique {B : Type u} [CommRing B] {J : Ideal B}
    [hB : HenselianRing B J] {f : B[X]} {a b : B}
    (ha : f.IsRoot a) (hb : f.IsRoot b) (hab : b - a ∈ J)
    (hderiv : IsUnit (Ideal.Quotient.mk J (f.derivative.eval a))) : b = a := by
  obtain ⟨q, hq⟩ := eval_sub_eq_mul_deriv f a b
  rw [hb.eq_zero, ha.eq_zero, sub_self] at hq
  have hu : IsUnit (f.derivative.eval a + (b - a) * q) := by
    apply isUnit_of_isUnit_mk (J := J)
    have h0 : Ideal.Quotient.mk J (b - a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hab
    rw [map_add, map_mul, h0, zero_mul, add_zero]
    exact hderiv
  have hba : b - a = 0 := by
    obtain ⟨u, hu'⟩ := hu
    have hmul : (b - a) * (u : B) = 0 := by rw [hu']; exact hq.symm
    have hmul' := congr_arg (· * (↑u⁻¹ : B)) hmul
    simp only [mul_assoc, Units.mul_inv, mul_one, zero_mul] at hmul'
    exact hmul'
  exact sub_eq_zero.mp hba

private lemma eval₂_hom_eq {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (p : R[X]) (a : R) :
    p.eval₂ φ (φ a) = φ (p.eval a) := by
  rw [← Polynomial.eval_map_apply]
  exact (Polynomial.eval_map_apply φ a).symm ▸ (Polynomial.hom_eval₂ p (RingHom.id R) φ a).symm

private structure HenselData (R : Type u) [CommRing R] (I : Ideal R) : Type u where
  f : R[X]
  a₀ : R
  monic : f.Monic
  eval_mem : f.eval a₀ ∈ I
  deriv_unit : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))

private noncomputable def shiftedPoly {R : Type u} [CommRing R] {I : Ideal R}
    (d : HenselData R I) : R[X] :=
  d.f.comp (Polynomial.X + Polynomial.C d.a₀)

private lemma shiftedPoly_eval_zero {R : Type u} [CommRing R] {I : Ideal R}
    (d : HenselData R I) : (shiftedPoly d).eval 0 = d.f.eval d.a₀ := by
  simp [shiftedPoly, Polynomial.eval_comp]

private lemma shiftedPoly_coeff_one {R : Type u} [CommRing R] {I : Ideal R}
    (d : HenselData R I) : (shiftedPoly d).coeff 1 = d.f.derivative.eval d.a₀ := by
  have h1 : (shiftedPoly d).derivative.eval 0 = (shiftedPoly d).coeff 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  rw [← h1]
  simp [shiftedPoly, Polynomial.derivative_comp, Polynomial.eval_comp]

private lemma shiftedPoly_eq_add_mul {R : Type u} [CommRing R] {I : Ideal R}
    (d : HenselData R I) :
    shiftedPoly d = Polynomial.C (d.f.eval d.a₀) + Polynomial.X * (shiftedPoly d).divX := by
  rw [← shiftedPoly_eval_zero d, ← Polynomial.coeff_zero_eq_eval_zero]
  exact (Polynomial.X_mul_divX_add (shiftedPoly d)).symm.trans (add_comm _ _)

private lemma divX_eval_zero {R : Type u} [CommRing R] (p : R[X]) :
    p.divX.eval 0 = p.coeff 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]

private noncomputable def HenselStepK (R : Type u) [CommRing R] (I : Ideal R) :
    Ideal (MvPolynomial (HenselData R I) R) :=
  Ideal.span (Set.range fun d : HenselData R I =>
    Polynomial.aeval (MvPolynomial.X d) (shiftedPoly d))

private noncomputable abbrev HenselStepQ (R : Type u) [CommRing R] (I : Ideal R) : Type u :=
  MvPolynomial (HenselData R I) R ⧸ HenselStepK R I

private noncomputable def HenselStepAug (R : Type u) [CommRing R] (I : Ideal R) :
    HenselStepQ R I →+* R ⧸ I :=
  Ideal.Quotient.lift (HenselStepK R I)
    (MvPolynomial.eval₂Hom (Ideal.Quotient.mk I) (fun _ => 0))
    (by
      intro p hp
      have hle : HenselStepK R I ≤
          RingHom.ker (MvPolynomial.eval₂Hom (Ideal.Quotient.mk I) (fun _ => 0)) := by
        rw [HenselStepK, Ideal.span_le]
        rintro _ ⟨d, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        have hcomp : (MvPolynomial.eval₂Hom (Ideal.Quotient.mk I) (fun _ => (0 : R ⧸ I))).comp
            (Polynomial.aeval (MvPolynomial.X d)).toRingHom =
            Polynomial.eval₂RingHom (Ideal.Quotient.mk I) 0 := by
          apply Polynomial.ringHom_ext
          · intro r; simp
          · simp
        have hval := RingHom.congr_fun hcomp (shiftedPoly d)
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hval
        rw [hval]
        change (shiftedPoly d).eval₂ (Ideal.Quotient.mk I) ((Ideal.Quotient.mk I) 0) = 0
        rw [eval₂_hom_eq, shiftedPoly_eval_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr d.eval_mem
      exact RingHom.mem_ker.mp (hle hp))

private noncomputable def HenselStepS (R : Type u) [CommRing R] (I : Ideal R) :
    Submonoid (HenselStepQ R I) :=
  Submonoid.comap (HenselStepAug R I) (IsUnit.submonoid (R ⧸ I))

private noncomputable abbrev HenselStep (R : Type u) [CommRing R] (I : Ideal R) : Type u :=
  Localization (HenselStepS R I)

private noncomputable def stepToQ (R : Type u) [CommRing R] (I : Ideal R) :
    R →+* HenselStepQ R I :=
  (Ideal.Quotient.mk (HenselStepK R I)).comp MvPolynomial.C

private noncomputable def stepHom (R : Type u) [CommRing R] (I : Ideal R) :
    R →+* HenselStep R I :=
  (algebraMap (HenselStepQ R I) (HenselStep R I)).comp (stepToQ R I)

private noncomputable def stepVar {R : Type u} [CommRing R] {I : Ideal R}
    (d : HenselData R I) : HenselStep R I :=
  algebraMap (HenselStepQ R I) (HenselStep R I)
    (Ideal.Quotient.mk (HenselStepK R I) (MvPolynomial.X d))

private lemma stepVar_mem {R : Type u} [CommRing R] {I : Ideal R} (d : HenselData R I) :
    stepVar d ∈ I.map (stepHom R I) := by
  let q := Ideal.Quotient.mk (HenselStepK R I)
  let t : HenselStepQ R I := q (Polynomial.aeval (MvPolynomial.X d) (shiftedPoly d).divX)
  have hrel : q (Polynomial.aeval (MvPolynomial.X d) (shiftedPoly d)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨d, rfl⟩
  have hdecomp : q (Polynomial.aeval (MvPolynomial.X d) (shiftedPoly d)) =
      stepToQ R I (d.f.eval d.a₀) + q (MvPolynomial.X d) * t := by
    conv_lhs => rw [shiftedPoly_eq_add_mul d]
    simp [map_add, map_mul, stepToQ, q, t]
  have htS : t ∈ HenselStepS R I := by
    show IsUnit (HenselStepAug R I t)
    have haug : HenselStepAug R I t =
        (shiftedPoly d).divX.eval₂ (Ideal.Quotient.mk I) 0 := by
      change (MvPolynomial.eval₂Hom (Ideal.Quotient.mk I) (fun _ => (0 : R ⧸ I)))
        (Polynomial.aeval (MvPolynomial.X d) (shiftedPoly d).divX) = _
      have hcomp : (MvPolynomial.eval₂Hom (Ideal.Quotient.mk I) (fun _ => (0 : R ⧸ I))).comp
          (Polynomial.aeval (MvPolynomial.X d)).toRingHom =
          Polynomial.eval₂RingHom (Ideal.Quotient.mk I) 0 := by
        apply Polynomial.ringHom_ext
        · intro r; simp
        · simp
      exact RingHom.congr_fun hcomp (shiftedPoly d).divX
    rw [haug]
    change IsUnit ((shiftedPoly d).divX.eval₂ (Ideal.Quotient.mk I) ((Ideal.Quotient.mk I) 0))
    rw [eval₂_hom_eq, divX_eval_zero, shiftedPoly_coeff_one]
    exact d.deriv_unit
  have hu : IsUnit (algebraMap (HenselStepQ R I) (HenselStep R I) t) :=
    IsLocalization.map_units (HenselStep R I) ⟨t, htS⟩
  obtain ⟨u, hu'⟩ := hu
  have heq : stepHom R I (d.f.eval d.a₀) + stepVar d * (u : HenselStep R I) = 0 := by
    rw [hu']
    have h0 := congr_arg (algebraMap (HenselStepQ R I) (HenselStep R I))
      (hdecomp.symm.trans hrel)
    simpa [stepHom, stepVar, q] using h0
  have hvar : stepVar d = (↑u⁻¹ : HenselStep R I) * (- stepHom R I (d.f.eval d.a₀)) := by
    have h1 : stepVar d * (u : HenselStep R I) = - stepHom R I (d.f.eval d.a₀) :=
      eq_neg_of_add_eq_zero_right heq
    have h2 : stepVar d * (u : HenselStep R I) * (↑u⁻¹ : HenselStep R I) =
        (- stepHom R I (d.f.eval d.a₀)) * (↑u⁻¹ : HenselStep R I) :=
      congr_arg (· * (↑u⁻¹ : HenselStep R I)) h1
    rw [mul_assoc, Units.mul_inv, mul_one] at h2
    rw [h2]
    ring
  rw [hvar]
  exact Ideal.mul_mem_left _ _ (neg_mem (Ideal.mem_map_of_mem _ d.eval_mem))

private lemma stepVar_isRoot {R : Type u} [CommRing R] {I : Ideal R} (d : HenselData R I) :
    (d.f.map (stepHom R I)).IsRoot (stepVar d + stepHom R I d.a₀) := by
  rw [Polynomial.IsRoot.def, Polynomial.eval_map]
  have hrel : Ideal.Quotient.mk (HenselStepK R I)
      (Polynomial.aeval (MvPolynomial.X d) (shiftedPoly d)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨d, rfl⟩
  have h0 := congr_arg (algebraMap (HenselStepQ R I) (HenselStep R I)) hrel
  rw [map_zero] at h0
  have hcomp : ((algebraMap (HenselStepQ R I) (HenselStep R I)).comp
      (Ideal.Quotient.mk (HenselStepK R I))).comp (Polynomial.aeval (MvPolynomial.X d)).toRingHom =
      Polynomial.eval₂RingHom (stepHom R I) (stepVar d) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [stepHom, stepToQ]
    · simp [stepVar]
  have hval := RingHom.congr_fun hcomp (shiftedPoly d)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hval
  have hev : ((shiftedPoly d).map (stepHom R I)).eval (stepVar d) = 0 := by
    rw [Polynomial.eval_map]
    change Polynomial.eval₂RingHom (stepHom R I) (stepVar d) (shiftedPoly d) = 0
    rw [← hval]
    exact h0
  rw [shiftedPoly, Polynomial.map_comp] at hev
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C] at hev
  have hcomp_ev := Polynomial.eval_comp (p := d.f.map (stepHom R I))
    (q := Polynomial.X + Polynomial.C (stepHom R I d.a₀)) (x := stepVar d)
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hcomp_ev
  rw [← Polynomial.eval_map]
  exact hcomp_ev.symm.trans hev

private lemma step_one_add_isUnit {R : Type u} [CommRing R] {I : Ideal R}
    {x : R} (hx : x ∈ I) : IsUnit (1 + stepHom R I x) := by
  have hmem : (1 + stepToQ R I x) ∈ HenselStepS R I := by
    show IsUnit (HenselStepAug R I (1 + stepToQ R I x))
    rw [map_add, map_one]
    have h0 : HenselStepAug R I (stepToQ R I x) = Ideal.Quotient.mk I x := by
      simp [HenselStepAug, stepToQ]
    rw [h0, Ideal.Quotient.eq_zero_iff_mem.mpr hx, add_zero]
    exact isUnit_one
  have hu := IsLocalization.map_units (HenselStep R I) ⟨1 + stepToQ R I x, hmem⟩
  simpa [stepHom] using hu

private lemma step_lift_exists_unique {R B : Type u} [CommRing R] [CommRing B]
    {I : Ideal R} {J : Ideal B} [hB : HenselianRing B J]
    (φ : R →+* B) (hφ : I.map φ ≤ J) :
    ∃! ψ : HenselStep R I →+* B, ψ.comp (stepHom R I) = φ ∧ (I.map (stepHom R I)).map ψ ≤ J := by
  have hroot : ∀ d : HenselData R I, ∃ x : B, x ∈ J ∧ (d.f.map φ).IsRoot (x + φ d.a₀) := by
    intro d
    have hmonic : (d.f.map φ).Monic := d.monic.map φ
    have hev : (d.f.map φ).eval (φ d.a₀) ∈ J := by
      rw [Polynomial.eval_map, eval₂_hom_eq]
      exact hφ (Ideal.mem_map_of_mem φ d.eval_mem)
    have hderiv : IsUnit (Ideal.Quotient.mk J ((d.f.map φ).derivative.eval (φ d.a₀))) := by
      rw [Polynomial.derivative_map, Polynomial.eval_map, eval₂_hom_eq]
      let qmap : R ⧸ I →+* B ⧸ J := Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp φ)
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hφ (Ideal.mem_map_of_mem φ ha)))
      have hq : Ideal.Quotient.mk J (φ (d.f.derivative.eval d.a₀)) =
          qmap (Ideal.Quotient.mk I (d.f.derivative.eval d.a₀)) := rfl
      rw [hq]
      exact d.deriv_unit.map qmap
    obtain ⟨b, hb1, hb2⟩ := hB.is_henselian (d.f.map φ) hmonic (φ d.a₀) hev hderiv
    exact ⟨b - φ d.a₀, hb2, by simpa [sub_add_cancel] using hb1⟩
  choose x hxJ hxroot using hroot
  let evP : MvPolynomial (HenselData R I) R →+* B := MvPolynomial.eval₂Hom φ x
  let evQ : HenselStepQ R I →+* B := Ideal.Quotient.lift (HenselStepK R I) evP (by
    intro p hp
    have hle : HenselStepK R I ≤ RingHom.ker evP := by
      rw [HenselStepK, Ideal.span_le]
      rintro _ ⟨d, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      have hcomp : evP.comp (Polynomial.aeval (MvPolynomial.X d)).toRingHom =
          Polynomial.eval₂RingHom φ (x d) := by
        apply Polynomial.ringHom_ext
        · intro r; simp [evP]
        · simp [evP]
      have hval := RingHom.congr_fun hcomp (shiftedPoly d)
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hval
      rw [hval]
      change (shiftedPoly d).eval₂ φ (x d) = 0
      rw [← Polynomial.eval_map, shiftedPoly, Polynomial.map_comp]
      simp only [Polynomial.eval_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      exact (hxroot d).eq_zero
    exact RingHom.mem_ker.mp (hle hp))
  have hqcomm : (Ideal.Quotient.mk J).comp evQ =
      (Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp φ)
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hφ (Ideal.mem_map_of_mem φ ha)))).comp
        (HenselStepAug R I) := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [evQ, evP, HenselStepAug]
    · intro d
      simp only [RingHom.comp_apply, evQ, evP, HenselStepAug, Ideal.Quotient.lift_mk,
        MvPolynomial.eval₂Hom_X']
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hxJ d), map_zero]
  have hSunit : ∀ s : HenselStepS R I, IsUnit (evQ s.1) := by
    intro s
    apply isUnit_of_isUnit_mk (J := J)
    have h1 := RingHom.congr_fun hqcomm s.1
    simp only [RingHom.comp_apply] at h1
    rw [h1]
    exact s.2.map _
  let ψ : HenselStep R I →+* B := IsLocalization.lift (S := HenselStep R I) hSunit
  have hψcomp : ψ.comp (stepHom R I) = φ := by
    ext r
    simp [ψ, stepHom, stepToQ, evQ, evP]
  refine ⟨ψ, ⟨hψcomp, by rw [Ideal.map_map, hψcomp]; exact hφ⟩, ?_⟩
  rintro ψ' ⟨hψ'1, hψ'2⟩
  refine IsLocalization.ringHom_ext (HenselStepS R I) (S := HenselStep R I) ?_
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    have h1 := RingHom.congr_fun hψ'1 r
    have h2 := RingHom.congr_fun hψcomp r
    exact h1.trans h2.symm
  · intro d
    change ψ' (stepVar d) = ψ (stepVar d)
    have hψvar : ψ (stepVar d) = x d := by
      simp [ψ, stepVar, evQ, evP]
    rw [hψvar]
    have hyJ : ψ' (stepVar d) ∈ J := hψ'2 (Ideal.mem_map_of_mem ψ' (stepVar_mem d))
    have hyroot : (d.f.map φ).IsRoot (ψ' (stepVar d) + φ d.a₀) := by
      have hr := stepVar_isRoot d
      rw [Polynomial.IsRoot.def] at hr ⊢
      have h1 := congr_arg ψ' hr
      rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂, hψ'1, map_add] at h1
      have h2 : ψ' (stepHom R I d.a₀) = φ d.a₀ := RingHom.congr_fun hψ'1 d.a₀
      rw [h2] at h1
      rwa [Polynomial.eval_map]
    have hderiv : IsUnit (Ideal.Quotient.mk J ((d.f.map φ).derivative.eval (x d + φ d.a₀))) := by
      have h0 : Ideal.Quotient.mk J (x d) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hxJ d)
      have harg : Ideal.Quotient.mk J ((d.f.map φ).derivative.eval (x d + φ d.a₀)) =
          Ideal.Quotient.mk J ((d.f.map φ).derivative.eval (φ d.a₀)) := by
        rw [← eval₂_hom_eq (Ideal.Quotient.mk J), ← eval₂_hom_eq (Ideal.Quotient.mk J),
          map_add, h0, zero_add]
      rw [harg, Polynomial.derivative_map, Polynomial.eval_map, eval₂_hom_eq]
      let qmap : R ⧸ I →+* B ⧸ J := Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp φ)
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hφ (Ideal.mem_map_of_mem φ ha)))
      exact d.deriv_unit.map qmap
    have heq := henselian_root_unique (J := J) (hxroot d) hyroot
      (by
        have : (ψ' (stepVar d) + φ d.a₀) - (x d + φ d.a₀) = ψ' (stepVar d) - x d := by ring
        rw [this]
        exact J.sub_mem hyJ (hxJ d))
      hderiv
    exact add_right_cancel heq

private structure RingPair : Type (u + 1) where
  R : Type u
  inst : CommRing R
  I : Ideal R

private noncomputable def henselChain (A : Type u) [CommRing A] (I : Ideal A) : ℕ → RingPair.{u}
  | 0 => ⟨A, ‹_›, I⟩
  | n + 1 =>
    let p := henselChain A I n
    letI := p.inst
    ⟨HenselStep p.R p.I, inferInstance, p.I.map (stepHom p.R p.I)⟩

private noncomputable instance henselChainInst (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) :
    CommRing (henselChain A I n).R :=
  (henselChain A I n).inst

private noncomputable def henselStepMap (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) :
    (henselChain A I n).R →+* (henselChain A I (n + 1)).R :=
  stepHom (henselChain A I n).R (henselChain A I n).I

private noncomputable def henselTrans (A : Type u) [CommRing A] (I : Ideal A) :
    ∀ {i j : ℕ}, i ≤ j → (henselChain A I i).R →+* (henselChain A I j).R
  | i, 0, hij => by
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi
    exact RingHom.id _
  | i, j + 1, hij =>
    if h : i = j + 1 then
      h ▸ RingHom.id _
    else
      (henselStepMap A I j).comp (henselTrans A I (Nat.le_of_lt_succ (lt_of_le_of_ne hij h)))

private lemma henselTrans_refl (A : Type u) [CommRing A] (I : Ideal A) (i : ℕ) :
    henselTrans A I (le_refl i) = RingHom.id _ := by
  cases i with
  | zero => rfl
  | succ j => simp [henselTrans]

private lemma henselTrans_succ (A : Type u) [CommRing A] (I : Ideal A) {i j : ℕ} (hij : i ≤ j) :
    henselTrans A I (Nat.le_succ_of_le hij) = (henselStepMap A I j).comp (henselTrans A I hij) := by
  have hne : i ≠ j + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hij)
  simp [henselTrans, hne]

private lemma henselTrans_comp (A : Type u) [CommRing A] (I : Ideal A)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (henselTrans A I hjk).comp (henselTrans A I hij) = henselTrans A I (hij.trans hjk) := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi
    rfl
  | succ k ih =>
    by_cases h : j = k + 1
    · subst h
      rw [henselTrans_refl, RingHom.id_comp]
    · have hjk' : j ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hjk h)
      rw [henselTrans_succ A I hjk', henselTrans_succ A I (hij.trans hjk'),
        RingHom.comp_assoc, ih hjk']

private lemma henselTrans_apply_apply (A : Type u) [CommRing A] (I : Ideal A)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : (henselChain A I i).R) :
    henselTrans A I hjk (henselTrans A I hij x) = henselTrans A I (hij.trans hjk) x :=
  RingHom.congr_fun (henselTrans_comp A I hij hjk) x

private instance henselDirected (A : Type u) [CommRing A] (I : Ideal A) :
    DirectedSystem (fun n => (henselChain A I n).R) (fun _ _ h => henselTrans A I h) where
  map_self i x := by simp [henselTrans_refl]
  map_map i j k hij hjk x := henselTrans_apply_apply A I hij hjk x

private lemma henselChain_ideal_map (A : Type u) [CommRing A] (I : Ideal A) {i j : ℕ} (hij : i ≤ j) :
    (henselChain A I i).I.map (henselTrans A I hij) = (henselChain A I j).I := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi
    rw [henselTrans_refl, Ideal.map_id]
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h
      rw [henselTrans_refl, Ideal.map_id]
    · have hij' : i ≤ j := Nat.le_of_lt_succ (lt_of_le_of_ne hij h)
      rw [henselTrans_succ A I hij', ← Ideal.map_map, ih hij']
      rfl

private noncomputable def HenselizationRing (A : Type u) [CommRing A] (I : Ideal A) : Type u :=
  Ring.DirectLimit (fun n => (henselChain A I n).R) (fun _ _ h => henselTrans A I h)

private noncomputable instance (A : Type u) [CommRing A] (I : Ideal A) :
    CommRing (HenselizationRing A I) :=
  inferInstanceAs (CommRing (Ring.DirectLimit _ _))

private noncomputable def henselOf (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) :
    (henselChain A I n).R →+* HenselizationRing A I :=
  Ring.DirectLimit.of (fun n => (henselChain A I n).R) (fun _ _ h => henselTrans A I h) n

private noncomputable def henselU0 (A : Type u) [CommRing A] (I : Ideal A) :
    A →+* HenselizationRing A I :=
  henselOf A I 0

private lemma henselOf_trans (A : Type u) [CommRing A] (I : Ideal A) {i j : ℕ} (hij : i ≤ j)
    (x : (henselChain A I i).R) :
    henselOf A I j (henselTrans A I hij x) = henselOf A I i x :=
  Ring.DirectLimit.of_f (G := fun n => (henselChain A I n).R)
    (f := fun _ _ h => henselTrans A I h) hij x

private lemma henselOf_step (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ)
    (x : (henselChain A I n).R) :
    henselOf A I (n + 1) (henselStepMap A I n x) = henselOf A I n x := by
  have h1 : henselStepMap A I n x = henselTrans A I (Nat.le_succ n) x := by
    rw [henselTrans_succ A I (le_refl n), henselTrans_refl, RingHom.comp_id]
  rw [h1]
  exact henselOf_trans A I (Nat.le_succ n) x

private lemma hensel_exists_of (A : Type u) [CommRing A] (I : Ideal A)
    (z : HenselizationRing A I) : ∃ (n : ℕ) (x : (henselChain A I n).R), henselOf A I n x = z :=
  Ring.DirectLimit.exists_of (G := fun n => (henselChain A I n).R)
    (f := fun _ _ h => henselTrans A I h) z

private lemma hensel_of_zero_exact {A : Type u} [CommRing A] {I : Ideal A}
    {n : ℕ} {x : (henselChain A I n).R} (hx : henselOf A I n x = 0) :
    ∃ (k : ℕ) (hnk : n ≤ k), henselTrans A I hnk x = 0 :=
  Ring.DirectLimit.of.zero_exact (G := fun n => (henselChain A I n).R)
    (f' := fun _ _ h => henselTrans A I h) hx

private lemma exists_mem_chain_ideal {A : Type u} [CommRing A] {I : Ideal A}
    {x : HenselizationRing A I} (hx : x ∈ I.map (henselU0 A I)) :
    ∃ (n : ℕ) (y : (henselChain A I n).R), y ∈ (henselChain A I n).I ∧ henselOf A I n y = x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨0, a, ha, rfl⟩
  · exact ⟨0, 0, Submodule.zero_mem _, map_zero _⟩
  · rintro _ _ _ _ ⟨n₁, y₁, hy₁, rfl⟩ ⟨n₂, y₂, hy₂, rfl⟩
    let n := max n₁ n₂
    refine ⟨n, henselTrans A I (le_max_left _ _) y₁ + henselTrans A I (le_max_right _ _) y₂, ?_, ?_⟩
    · refine Ideal.add_mem _ ?_ ?_
      · rw [← henselChain_ideal_map A I (le_max_left n₁ n₂)]
        exact Ideal.mem_map_of_mem _ hy₁
      · rw [← henselChain_ideal_map A I (le_max_right n₁ n₂)]
        exact Ideal.mem_map_of_mem _ hy₂
    · rw [map_add, henselOf_trans, henselOf_trans]
  · rintro c _ _ ⟨n₁, y₁, hy₁, rfl⟩
    obtain ⟨n₂, c₂, rfl⟩ := hensel_exists_of A I c
    let n := max n₁ n₂
    refine ⟨n, henselTrans A I (le_max_right _ _) c₂ * henselTrans A I (le_max_left _ _) y₁, ?_, ?_⟩
    · refine Ideal.mul_mem_left _ _ ?_
      rw [← henselChain_ideal_map A I (le_max_left n₁ n₂)]
      exact Ideal.mem_map_of_mem _ hy₁
    · rw [map_mul, henselOf_trans, henselOf_trans]
      rfl

private lemma degree_sum_range_lt {R : Type u} [CommRing R] (c : ℕ → R) :
    ∀ d : ℕ, (∑ k ∈ Finset.range d, Polynomial.C (c k) * Polynomial.X ^ k).degree < (d : WithBot ℕ)
  | 0 => by simp
  | d + 1 => by
    rw [Finset.sum_range_succ]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_trans (degree_sum_range_lt c d) (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
    · calc (Polynomial.C (c d) * Polynomial.X ^ d).degree
          ≤ (Polynomial.C (c d)).degree + (Polynomial.X ^ d).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (d : WithBot ℕ) := add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le d)
        _ = (d : WithBot ℕ) := zero_add _
        _ < ((d + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d)

private lemma exists_monic_lift {A : Type u} [CommRing A] {I : Ideal A}
    {f : (HenselizationRing A I)[X]} (hf : f.Monic) :
    ∃ (n : ℕ) (fn : ((henselChain A I n).R)[X]),
      fn.Monic ∧ fn.map (henselOf A I n) = f := by
  obtain ⟨n₀, p, hp⟩ :=
    Ring.DirectLimit.Polynomial.exists_of (G := fun n => (henselChain A I n).R)
      (f' := fun _ _ h => henselTrans A I h) f
  let d := f.natDegree
  let fn : ((henselChain A I n₀).R)[X] :=
    Polynomial.X ^ d + ∑ k ∈ Finset.range d, Polynomial.C (p.coeff k) * Polynomial.X ^ k
  refine ⟨n₀, fn, ?_, ?_⟩
  · by_cases hnt : Nontrivial (henselChain A I n₀).R
    · have : ((Polynomial.X ^ d : ((henselChain A I n₀).R)[X])).degree = (d : WithBot ℕ) :=
        Polynomial.degree_X_pow d
      refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow d) ?_
      rw [this]
      exact degree_sum_range_lt (fun k => p.coeff k) d
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact Subsingleton.elim _ _
  · ext k
    rw [Polynomial.coeff_map]
    simp only [fn, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < d
    · have hsum : ∑ x ∈ Finset.range d, (if k = x then p.coeff x else 0) = p.coeff k := by
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hk)]
      have hp' : p.map (henselOf A I n₀) = f := hp
      rw [if_neg (ne_of_lt hk), zero_add, hsum, ← Polynomial.coeff_map, hp']
    · by_cases hkd : k = d
      · have hsum : ∑ x ∈ Finset.range d, (if k = x then p.coeff x else 0) = 0 := by
          rw [Finset.sum_ite_eq, if_neg (by simp [hkd])]
        rw [if_pos hkd, hsum, add_zero, map_one, hkd]
        exact hf.coeff_natDegree.symm
      · have hgt : d < k := lt_of_le_of_ne (not_lt.mp hk) (Ne.symm hkd)
        have hsum : ∑ x ∈ Finset.range d, (if k = x then p.coeff x else 0) = 0 := by
          rw [Finset.sum_ite_eq, if_neg (by simp; omega)]
        rw [if_neg (ne_of_gt hgt), zero_add, hsum, map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm

private lemma isHenselization_henselizationRing (A : Type u) [CommRing A] (I : Ideal A) :
    OMA.S_mo_230432.IsHenselization I (henselU0 A I) := by
  constructor
  · refine ⟨?_, ?_⟩
    · intro x hx
      rw [Ideal.mem_jacobson_bot]
      intro y
      have hxy : x * y ∈ I.map (henselU0 A I) := Ideal.mul_mem_right y _ hx
      obtain ⟨n, z, hz, hzeq⟩ := exists_mem_chain_ideal hxy
      have hu : IsUnit (1 + henselStepMap A I n z) := step_one_add_isUnit hz
      have hmap := hu.map (henselOf A I (n + 1))
      rw [map_add, map_one, henselOf_step, hzeq, add_comm] at hmap
      exact hmap
    · intro f hf a₀ ha₀ hderiv
      obtain ⟨n₁, f₁, hf₁monic, hf₁eq⟩ := exists_monic_lift hf
      obtain ⟨n₂, a₂, ha₂⟩ := hensel_exists_of A I a₀
      obtain ⟨n₃, e₃, he₃I, he₃eq⟩ := exists_mem_chain_ideal ha₀
      obtain ⟨u, hu⟩ := hderiv
      obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective u.inv
      have huv_mem : f.derivative.eval a₀ * v - 1 ∈ I.map (henselU0 A I) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hv, ← hu, u.val_inv, sub_self]
      obtain ⟨n₄, v₄, hv₄⟩ := hensel_exists_of A I v
      obtain ⟨n₅, w₅, hw₅I, hw₅eq⟩ := exists_mem_chain_ideal huv_mem
      let m := max (max (max n₁ n₂) (max n₃ n₄)) n₅
      have h1m : n₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
      have h2m : n₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
      have h3m : n₃ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
      have h4m : n₄ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
      have h5m : n₅ ≤ m := le_max_right _ _
      let fm := f₁.map (henselTrans A I h1m)
      let am := henselTrans A I h2m a₂
      let em := henselTrans A I h3m e₃
      let vm := henselTrans A I h4m v₄
      let wm := henselTrans A I h5m w₅
      have hfm_map : fm.map (henselOf A I m) = f := by
        have hc : (henselOf A I m).comp (henselTrans A I h1m) = henselOf A I n₁ := by
          ext z; exact henselOf_trans A I h1m z
        calc fm.map (henselOf A I m) = f₁.map ((henselOf A I m).comp (henselTrans A I h1m)) :=
              Polynomial.map_map _ _ _
          _ = f₁.map (henselOf A I n₁) := by rw [hc]
          _ = f := hf₁eq
      have ham_eq : henselOf A I m am = a₀ := (henselOf_trans A I h2m a₂).trans ha₂
      have hem_eq : henselOf A I m em = f.eval a₀ := (henselOf_trans A I h3m e₃).trans he₃eq
      have hvm_eq : henselOf A I m vm = v := (henselOf_trans A I h4m v₄).trans hv₄
      have hwm_eq : henselOf A I m wm = f.derivative.eval a₀ * v - 1 :=
        (henselOf_trans A I h5m w₅).trans hw₅eq
      have hdiff1 : henselOf A I m (fm.eval am - em) = 0 := by
        rw [map_sub, ← eval₂_hom_eq, ← Polynomial.eval_map, hfm_map, ham_eq, hem_eq, sub_self]
      have hdiff2 : henselOf A I m (fm.derivative.eval am * vm - 1 - wm) = 0 := by
        rw [map_sub, map_sub, map_mul, map_one, ← eval₂_hom_eq, ← Polynomial.eval_map,
          ← Polynomial.derivative_map, hfm_map, ham_eq, hvm_eq, hwm_eq, sub_self]
      obtain ⟨k₁, hmk₁, hk₁⟩ := hensel_of_zero_exact hdiff1
      obtain ⟨k₂, hmk₂, hk₂⟩ := hensel_of_zero_exact hdiff2
      let k := max k₁ k₂
      have hmk : m ≤ k := le_trans hmk₁ (le_max_left _ _)
      let fk := fm.map (henselTrans A I hmk)
      let ak := henselTrans A I hmk am
      let ek := henselTrans A I hmk em
      let vk := henselTrans A I hmk vm
      let wk := henselTrans A I hmk wm
      have hfk_ev : fk.eval ak = ek := by
        have h0 := congr_arg (henselTrans A I (le_max_left k₁ k₂)) hk₁
        rw [map_zero, henselTrans_apply_apply A I hmk₁ (le_max_left k₁ k₂), map_sub] at h0
        have h1 : henselTrans A I hmk (fm.eval am) = fk.eval ak := by
          rw [← eval₂_hom_eq, ← Polynomial.eval_map]
        exact sub_eq_zero.mp (h1 ▸ h0)
      have hfk_der : fk.derivative.eval ak * vk - 1 = wk := by
        have h0 := congr_arg (henselTrans A I (le_max_right k₁ k₂)) hk₂
        rw [map_zero, henselTrans_apply_apply A I hmk₂ (le_max_right k₁ k₂),
          map_sub, map_sub, map_mul, map_one] at h0
        have h1 : henselTrans A I hmk (fm.derivative.eval am) = fk.derivative.eval ak := by
          rw [← eval₂_hom_eq, ← Polynomial.eval_map, ← Polynomial.derivative_map]
        exact sub_eq_zero.mp (h1 ▸ h0)
      have hekI : ek ∈ (henselChain A I k).I := by
        rw [← henselChain_ideal_map A I (h3m.trans hmk)]
        have : ek = henselTrans A I (h3m.trans hmk) e₃ :=
          henselTrans_apply_apply A I h3m hmk e₃
        rw [this]
        exact Ideal.mem_map_of_mem _ he₃I
      have hwkI : wk ∈ (henselChain A I k).I := by
        rw [← henselChain_ideal_map A I (h5m.trans hmk)]
        have : wk = henselTrans A I (h5m.trans hmk) w₅ :=
          henselTrans_apply_apply A I h5m hmk w₅
        rw [this]
        exact Ideal.mem_map_of_mem _ hw₅I
      have hder_unit : IsUnit (Ideal.Quotient.mk (henselChain A I k).I (fk.derivative.eval ak)) := by
        have hmul : Ideal.Quotient.mk (henselChain A I k).I (fk.derivative.eval ak) *
            Ideal.Quotient.mk (henselChain A I k).I vk = 1 := by
          rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
            Ideal.Quotient.eq_zero_iff_mem, hfk_der]
          exact hwkI
        exact isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk _ vk, hmul⟩
      let d : HenselData (henselChain A I k).R (henselChain A I k).I :=
        ⟨fk, ak, (hf₁monic.map _).map _, hfk_ev ▸ hekI, hder_unit⟩
      let rootStep : HenselStep (henselChain A I k).R (henselChain A I k).I :=
        stepVar d + stepHom (henselChain A I k).R (henselChain A I k).I d.a₀
      let ofK1 : HenselStep (henselChain A I k).R (henselChain A I k).I →+* HenselizationRing A I :=
        henselOf A I (k + 1)
      refine ⟨ofK1 rootStep, ?_, ?_⟩
      · have hr : (d.f.map (stepHom (henselChain A I k).R (henselChain A I k).I)).eval rootStep = 0 :=
          (stepVar_isRoot d).eq_zero
        have h1 := congr_arg ofK1 hr
        rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂] at h1
        have hcomp : ofK1.comp (stepHom (henselChain A I k).R (henselChain A I k).I) =
            henselOf A I k := by
          ext z; exact henselOf_step A I k z
        have hfk_map : fk.map (henselOf A I k) = f := by
          have hc : (henselOf A I k).comp (henselTrans A I hmk) = henselOf A I m := by
            ext z; exact henselOf_trans A I hmk z
          calc fk.map (henselOf A I k) = fm.map ((henselOf A I k).comp (henselTrans A I hmk)) :=
                Polynomial.map_map _ _ _
            _ = fm.map (henselOf A I m) := by rw [hc]
            _ = f := hfm_map
        rw [Polynomial.IsRoot.def, ← hfk_map, Polynomial.eval_map, ← hcomp]
        exact h1
      · have hak_eq : ofK1 (stepHom (henselChain A I k).R (henselChain A I k).I ak) = a₀ :=
          (henselOf_step A I k ak).trans ((henselOf_trans A I hmk am).trans ham_eq)
        change ofK1 (stepVar d + stepHom (henselChain A I k).R (henselChain A I k).I ak) - a₀ ∈ _
        rw [map_add, hak_eq, add_sub_cancel_right]
        have hmem : stepVar d ∈ (henselChain A I (k + 1)).I := stepVar_mem d
        rw [← henselChain_ideal_map A I (Nat.zero_le (k + 1))] at hmem
        have hmem' : henselOf A I (k + 1) (stepVar d) ∈
            ((henselChain A I 0).I.map (henselTrans A I (Nat.zero_le (k + 1)))).map
              (henselOf A I (k + 1)) :=
          Ideal.mem_map_of_mem _ hmem
        rw [Ideal.map_map] at hmem'
        have hc : (henselOf A I (k + 1)).comp (henselTrans A I (Nat.zero_le (k + 1))) =
            henselU0 A I := by
          ext z
          exact henselOf_trans A I (Nat.zero_le (k + 1)) z
        rwa [hc] at hmem'
  · intro B _ J hB f hf
    let f0 : (henselChain A I 0).R →+* B := f
    have hf0 : (henselChain A I 0).I.map f0 ≤ J := hf
    have hex : ∀ n : ℕ, ∃! gn : (henselChain A I n).R →+* B,
        gn.comp (henselTrans A I (Nat.zero_le n)) = f0 ∧ (henselChain A I n).I.map gn ≤ J := by
      intro n
      induction n with
      | zero =>
        refine ⟨f0, ⟨by rw [henselTrans_refl, RingHom.comp_id], hf0⟩, ?_⟩
        rintro g ⟨hg, -⟩
        rw [henselTrans_refl, RingHom.comp_id] at hg
        exact hg
      | succ n ih =>
        obtain ⟨gn, ⟨hgn1, hgn2⟩, hgn_uniq⟩ := ih
        obtain ⟨gn1, ⟨hgn1_1, hgn1_2⟩, hgn1_uniq⟩ := step_lift_exists_unique gn hgn2
        let gn1' : (henselChain A I (n + 1)).R →+* B := gn1
        refine ⟨gn1', ⟨?_, hgn1_2⟩, ?_⟩
        · ext a
          have hstep := RingHom.congr_fun (henselTrans_succ A I (Nat.zero_le n)) a
          change gn1' (henselTrans A I (Nat.zero_le (n + 1)) a) = f0 a
          rw [hstep]
          have h1 := RingHom.congr_fun hgn1_1 (henselTrans A I (Nat.zero_le n) a)
          have h2 := RingHom.congr_fun hgn1 a
          exact h1.trans h2
        · rintro g' ⟨hg'1, hg'2⟩
          have hcomp : g'.comp (henselStepMap A I n) = gn := by
            apply hgn_uniq
            refine ⟨?_, ?_⟩
            · rw [RingHom.comp_assoc, ← henselTrans_succ, hg'1]
            · rw [← Ideal.map_map]
              exact hg'2
          exact hgn1_uniq g' ⟨hcomp, hg'2⟩
    choose g hg hg_uniq using hex
    have hcompat : ∀ (i j : ℕ) (hij : i ≤ j) (x : (henselChain A I i).R),
        g j (henselTrans A I hij x) = g i x := by
      intro i j hij x
      have hmap : (g j).comp (henselTrans A I hij) = g i := by
        apply hg_uniq i
        refine ⟨?_, ?_⟩
        · rw [RingHom.comp_assoc, henselTrans_comp, (hg j).1]
        · rw [← Ideal.map_map, henselChain_ideal_map A I hij]
          exact (hg j).2
      exact RingHom.congr_fun hmap x
    let G : HenselizationRing A I →+* B :=
      Ring.DirectLimit.lift (fun n => (henselChain A I n).R)
        (fun _ _ h => henselTrans A I h) B g hcompat
    have hG_of : ∀ n x, G (henselOf A I n x) = g n x := fun n x =>
      Ring.DirectLimit.lift_of (G := fun n => (henselChain A I n).R)
        (f := fun _ _ h => henselTrans A I h) B g hcompat n x
    have hG0 : G.comp (henselU0 A I) = f := by
      ext a
      have h1 : G (henselOf A I 0 a) = g 0 a := hG_of 0 a
      have h0 := (hg 0).1
      rw [henselTrans_refl, RingHom.comp_id] at h0
      exact h1.trans (RingHom.congr_fun h0 a)
    refine ⟨G, ⟨hG0, by rw [Ideal.map_map, hG0]; exact hf⟩, ?_⟩
    rintro G' ⟨hG'1, hG'2⟩
    apply Ring.DirectLimit.hom_ext
    intro n
    have hGn : G'.comp (henselOf A I n) = g n := by
      apply hg_uniq n
      refine ⟨?_, ?_⟩
      · ext a
        change G' (henselOf A I n (henselTrans A I (Nat.zero_le n) a)) = f0 a
        rw [henselOf_trans]
        exact RingHom.congr_fun hG'1 a
      · rw [← henselChain_ideal_map A I (Nat.zero_le n), Ideal.map_map]
        have hof : (G'.comp (henselOf A I n)).comp (henselTrans A I (Nat.zero_le n)) =
            G'.comp (henselOf A I 0) := by
          ext a
          exact congr_arg G' (henselOf_trans A I (Nat.zero_le n) a)
        rw [hof, ← Ideal.map_map]
        exact hG'2
    ext x
    change G' (henselOf A I n x) = G (henselOf A I n x)
    rw [← RingHom.comp_apply, hGn, hG_of]

end Henselization
section CounterexampleBase

private def K5 : Type u := AlgebraicClosure (ULift.{u} ℚ)

private noncomputable instance : Field K5.{u} := inferInstanceAs (Field (AlgebraicClosure (ULift.{u} ℚ)))
private instance : IsAlgClosed K5.{u} := inferInstanceAs (IsAlgClosed (AlgebraicClosure (ULift.{u} ℚ)))

private noncomputable instance : CharZero (ULift.{u} ℚ) :=
  charZero_of_injective_ringHom (f := (ULift.ringEquiv (R := ℚ)).symm.toRingHom)
    (ULift.ringEquiv (R := ℚ)).symm.injective

private noncomputable instance charZero_K5 : CharZero K5.{u} :=
  show CharZero (AlgebraicClosure (ULift.{u} ℚ)) from
  charZero_of_injective_algebraMap (algebraMap (ULift.{u} ℚ) (AlgebraicClosure (ULift.{u} ℚ))).injective

private lemma three_ne_ringChar_K5 : (3 : ℕ) ≠ ringChar K5.{u} := by
  rw [ringChar.eq_zero]; decide

private lemma two_ne_zero_K5 : (2 : K5.{u}) ≠ 0 := two_ne_zero

private lemma three_ne_zero_K5 : (3 : K5.{u}) ≠ 0 := three_ne_zero

private lemma exists_prim_cube_root_K5 : ∃ w : K5.{u}, w ^ 3 = 1 ∧ w ≠ 1 := by
  let p : (K5.{u})[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hdeg : p.degree ≠ 0 := by
    have hp : p.natDegree = 2 := by
      dsimp [p]
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (by intro h; simp [h] at hp), hp]
    decide
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root p hdeg
  rw [Polynomial.IsRoot.def] at hw
  have hw' : w ^ 2 + w + 1 = 0 := by simpa [p] using hw
  refine ⟨w, ?_, ?_⟩
  · have hcube : w ^ 3 - 1 = (w - 1) * (w ^ 2 + w + 1) := by ring
    rw [hw', mul_zero] at hcube
    exact sub_eq_zero.mp hcube
  · intro h1
    rw [h1] at hw'
    have h3 : (3 : K5.{u}) = 0 := by linear_combination hw'
    exact three_ne_zero_K5 h3

private noncomputable def zeta1 : K5.{u} := Classical.choose exists_prim_cube_root_K5

private lemma zeta1_cube : zeta1.{u} ^ 3 = 1 := (Classical.choose_spec exists_prim_cube_root_K5).1

private lemma zeta1_ne_one : zeta1.{u} ≠ 1 := (Classical.choose_spec exists_prim_cube_root_K5).2

private lemma exists_cube_root_K5 (a : K5.{u}) : ∃ b : K5.{u}, b ^ 3 = a := by
  let p : (K5.{u})[X] := Polynomial.X ^ 3 - Polynomial.C a
  have hdeg : p.degree ≠ 0 := by
    have hp : p.natDegree = 3 := by
      dsimp [p]
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (by intro h; simp [h] at hp), hp]
    decide
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root p hdeg
  rw [Polynomial.IsRoot.def] at hb
  have hb' : b ^ 3 - a = 0 := by simpa [p] using hb
  exact ⟨b, sub_eq_zero.mp hb'⟩

private noncomputable def zeta : ℕ → K5.{u}
  | 0 => 1
  | 1 => zeta1
  | n + 2 => Classical.choose (exists_cube_root_K5 (zeta (n + 1)))

private lemma zeta_succ_cube (n : ℕ) : (zeta.{u} (n + 1)) ^ 3 = zeta.{u} n := by
  cases n with
  | zero => exact zeta1_cube
  | succ m => exact Classical.choose_spec (exists_cube_root_K5 (zeta (m + 1)))

private lemma zeta_pow_three_pow (n : ℕ) : (zeta.{u} n) ^ (3 ^ n) = 1 := by
  induction n with
  | zero => simp [zeta]
  | succ n ih =>
    rw [pow_succ', pow_mul, zeta_succ_cube, ih]

private lemma zeta_succ_pow_three_pow (n : ℕ) : (zeta.{u} (n + 1)) ^ (3 ^ n) = zeta1.{u} := by
  induction n with
  | zero => simp [zeta]
  | succ n ih =>
    rw [pow_succ', pow_mul, zeta_succ_cube, ih]

private lemma zeta_ne_zero (n : ℕ) : zeta.{u} n ≠ 0 := by
  intro h
  have h1 := zeta_pow_three_pow.{u} n
  rw [h, zero_pow (pow_ne_zero n (by decide))] at h1
  exact zero_ne_one h1

private noncomputable def zetaUnit (n : ℕ) : (K5.{u})ˣ :=
  Units.mk0 (zeta n) (zeta_ne_zero n)

private abbrev A2 : Type u := MvPolynomial (Fin 2) K5.{u}

private noncomputable def xA : A2.{u} := MvPolynomial.X (0 : Fin 2)

private noncomputable def yA : A2.{u} := MvPolynomial.X (1 : Fin 2)

private noncomputable def fS : A2.{u} := yA * (yA * (1 + xA) - xA ^ 2)

private noncomputable def I_S : Ideal A2.{u} := Ideal.span {fS}

private abbrev R_S : Type u := A2.{u} ⧸ I_S

private abbrev H_S : Type u := HenselizationRing A2.{u} I_S

private noncomputable def u0_S : A2.{u} →+* H_S.{u} := henselU0 A2.{u} I_S

private lemma isHenselization_S : OMA.S_mo_230432.IsHenselization I_S u0_S.{u} :=
  isHenselization_henselizationRing A2.{u} I_S

private instance instHenselianRing_H_S : HenselianRing H_S.{u} (I_S.map u0_S.{u}) :=
  isHenselization_S.1

private lemma instHenselianRing_bot (R : Type u) [CommRing R] : HenselianRing R ⊥ where
  jac := bot_le
  is_henselian f _ a₀ ha₀ _ := ⟨a₀, by simpa using ha₀, by simp⟩

private noncomputable def r_S : H_S.{u} →+* R_S.{u} :=
  Classical.choose (isHenselization_S.2 R_S ⊥ (instHenselianRing_bot R_S)
    (Ideal.Quotient.mk I_S) (by simp))

private lemma r_S_comp_u0 : r_S.{u}.comp u0_S.{u} = Ideal.Quotient.mk I_S :=
  (Classical.choose_spec (isHenselization_S.2 R_S ⊥ (instHenselianRing_bot R_S)
    (Ideal.Quotient.mk I_S) (by simp))).1.1

private lemma r_S_ker_ge : (I_S.map u0_S.{u}).map r_S.{u} ≤ ⊥ :=
  (Classical.choose_spec (isHenselization_S.2 R_S ⊥ (instHenselianRing_bot R_S)
    (Ideal.Quotient.mk I_S) (by simp))).1.2

private lemma r_S_eq_zero_of_mem {z : H_S.{u}} (hz : z ∈ I_S.map u0_S.{u}) : r_S.{u} z = 0 :=
  Ideal.mem_bot.mp (r_S_ker_ge (Ideal.mem_map_of_mem r_S.{u} hz))

private noncomputable def kToH : K5.{u} →+* H_S.{u} := u0_S.comp MvPolynomial.C

private noncomputable def xH : H_S.{u} := u0_S xA

private noncomputable def yH : H_S.{u} := u0_S yA

private noncomputable def fH : H_S.{u} := u0_S fS

private lemma fH_mem : fH.{u} ∈ I_S.map u0_S.{u} :=
  Ideal.mem_map_of_mem u0_S (Ideal.subset_span (Set.mem_singleton fS))

private lemma fH_eq : fH.{u} = yH * (yH * (1 + xH) - xH ^ 2) := by
  simp [fH, fS, yH, xH]

private lemma two_isUnit_H : IsUnit (2 : H_S.{u}) := by
  have hu : IsUnit (2 : K5.{u}) := Ne.isUnit two_ne_zero_K5
  simpa only [map_ofNat] using hu.map kToH.{u}

private lemma three_isUnit_H : IsUnit (3 : H_S.{u}) := by
  have hu : IsUnit (3 : K5.{u}) := Ne.isUnit three_ne_zero_K5
  simpa only [map_ofNat] using hu.map kToH.{u}

private lemma exists_sqrt_one_add {z : H_S.{u}} (hz : z ∈ I_S.map u0_S.{u}) :
    ∃ s : H_S.{u}, s ^ 2 = 1 + z ∧ s - 1 ∈ I_S.map u0_S.{u} ∧ IsUnit s := by
  let f : (H_S.{u})[X] := Polynomial.X ^ 2 - Polynomial.C (1 + z)
  have hf : f.Monic := by
    dsimp [f]
    exact Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2)
      (by
        have h2 : ((Polynomial.X ^ 2 : (H_S.{u})[X])).degree = 2 := by
          have : Nontrivial H_S.{u} := by
            have hnt : Nontrivial R_S.{u} := by
              let ev0 : A2.{u} →+* K5.{u} := MvPolynomial.eval₂Hom (RingHom.id K5.{u}) (fun _ => 0)
              have hker : I_S ≤ RingHom.ker ev0 := by
                rw [I_S, Ideal.span_le]
                rintro _ rfl
                simp [ev0, fS, yA, xA]
              let ev0q : R_S.{u} →+* K5.{u} := Ideal.Quotient.lift I_S ev0 (fun a ha => RingHom.mem_ker.mp (hker ha))
              exact RingHom.domain_nontrivial ev0q
            exact RingHom.domain_nontrivial r_S.{u}
          exact Polynomial.degree_X_pow 2
        rw [h2]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by decide))
  have hev : f.eval 1 ∈ I_S.map u0_S.{u} := by
    have : f.eval 1 = -z := by simp [f]
    rw [this]
    exact neg_mem hz
  have hder : IsUnit (Ideal.Quotient.mk (I_S.map u0_S.{u}) (f.derivative.eval 1)) := by
    have : f.derivative.eval 1 = 2 := by simp [f]; ring
    rw [this]
    exact two_isUnit_H.map _
  obtain ⟨s, hs1, hs2⟩ := instHenselianRing_H_S.is_henselian f hf 1 hev hder
  have hsq : s ^ 2 = 1 + z := by
    rw [Polynomial.IsRoot.def] at hs1
    have : s ^ 2 - (1 + z) = 0 := by simpa [f] using hs1
    exact sub_eq_zero.mp this
  have hsu : IsUnit s := by
    apply isUnit_of_isUnit_mk (J := I_S.map u0_S.{u})
    have hmk : Ideal.Quotient.mk (I_S.map u0_S.{u}) s = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hs2
    rw [hmk]
    exact isUnit_one
  exact ⟨s, hsq, hs2, hsu⟩
private noncomputable def tn (n : ℕ) : K5.{u} := ((3 : K5.{u}) ^ n)⁻¹

private lemma tn_succ (n : ℕ) : 3 * tn.{u} (n + 1) = tn.{u} n := by
  have := three_ne_zero_K5.{u}
  simp only [tn, pow_succ]; field_simp

private lemma tn_zero : tn.{u} 0 = 1 := by simp [tn]

private lemma tn_mul (n : ℕ) : (3 : K5.{u}) ^ n * tn.{u} n = 1 :=
  mul_inv_cancel₀ (pow_ne_zero n three_ne_zero_K5)

private noncomputable def alK (lam : K5.{u}) : K5.{u} := lam ^ 2 / 2

private lemma alK_two (lam : K5.{u}) : 2 * alK lam = lam ^ 2 := by simp [alK]; ring

private noncomputable def dLam (lam : K5.{u}) : H_S.{u} :=
  -(kToH (alK lam) ^ 2 * kToH lam ^ 2 * yH * (1 + xH) ^ 2)

private noncomputable def E0Mat (lam : K5.{u}) : Matrix (Fin 2) (Fin 2) H_S.{u} :=
  let l := kToH lam
  let a := kToH (alK lam)
  let w := yH * (1 + xH)
  !![1 + a ^ 2 * w ^ 2, w + l * xH * w + a * w ^ 2;
     -(a ^ 2 * (w - l * xH * w + a * w ^ 2)), -(a ^ 2 * w ^ 2)]

private lemma E0Mat_sq_sub (lam : K5.{u}) :
    E0Mat lam * E0Mat lam - E0Mat lam =
      (dLam lam * fH) • (1 : Matrix (Fin 2) (Fin 2) H_S.{u}) := by
  have h : 2 * kToH (alK lam) = kToH lam ^ 2 := by
    rw [← map_pow, ← alK_two, map_mul, map_ofNat]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [E0Mat, fH_eq, dLam]
    linear_combination (-(kToH (alK lam) ^ 2) * (yH * (1 + xH)) ^ 3) * h
  · simp [E0Mat]
    ring
  · simp [E0Mat]
    ring
  · simp [E0Mat, fH_eq, dLam]
    linear_combination (-(kToH (alK lam) ^ 2) * (yH * (1 + xH)) ^ 3) * h

private noncomputable def sLam (lam : K5.{u}) : H_S.{u} :=
  Classical.choose (exists_sqrt_one_add
    (Ideal.mul_mem_left _ (4 * dLam lam) fH_mem))

private lemma sLam_sq (lam : K5.{u}) :
    (sLam lam) ^ 2 = 1 + 4 * dLam lam * fH :=
  (Classical.choose_spec (exists_sqrt_one_add
    (Ideal.mul_mem_left _ (4 * dLam lam) fH_mem))).1

private lemma sLam_sub_one_mem (lam : K5.{u}) :
    sLam lam - 1 ∈ I_S.map u0_S.{u} :=
  (Classical.choose_spec (exists_sqrt_one_add
    (Ideal.mul_mem_left _ (4 * dLam lam) fH_mem))).2.1

private lemma sLam_isUnit (lam : K5.{u}) : IsUnit (sLam lam) :=
  (Classical.choose_spec (exists_sqrt_one_add
    (Ideal.mul_mem_left _ (4 * dLam lam) fH_mem))).2.2

private noncomputable def sLamInv (lam : K5.{u}) : H_S.{u} :=
  ↑((sLam_isUnit lam).unit⁻¹)

private lemma sLam_mul_inv (lam : K5.{u}) : sLam lam * sLamInv lam = 1 := by
  have hu := (sLam_isUnit lam).unit_spec
  calc sLam lam * sLamInv lam = ↑(sLam_isUnit lam).unit * ↑((sLam_isUnit lam).unit⁻¹) := by
        rw [hu]; rfl
    _ = 1 := Units.mul_inv (sLam_isUnit lam).unit

private lemma ELam_aux {R : Type u} [CommRing R] {h s d f : R} (h1 : s ^ 2 * (1 + 4 * d * f) = 1)
    (h2 : 4 * h ^ 2 = 1) : s * s * (d * f + h ^ 2) = h ^ 2 := by
  linear_combination h ^ 2 * h1 - s ^ 2 * d * f * h2

private noncomputable def halfH : H_S.{u} := kToH (2 : K5.{u})⁻¹

private lemma two_mul_halfH : (2 : H_S.{u}) * halfH.{u} = 1 := by
  have h : (2 : K5.{u}) * (2 : K5.{u})⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero_K5
  have hm := congr_arg kToH.{u} h
  simpa only [halfH, map_mul, map_ofNat, map_one] using hm
private noncomputable def ELam (lam : K5.{u}) : Matrix (Fin 2) (Fin 2) H_S.{u} :=
  halfH • (1 : Matrix (Fin 2) (Fin 2) H_S.{u}) +
    sLamInv lam • (E0Mat lam - halfH • (1 : Matrix (Fin 2) (Fin 2) H_S.{u}))

private lemma ELam_idemp (lam : K5.{u}) : ELam lam * ELam lam = ELam lam := by
  have hE0 := E0Mat_sq_sub lam
  have h2 := two_mul_halfH.{u}
  have hs := sLam_sq lam
  have hsi := sLam_mul_inv lam
  have h24 : (4 : H_S.{u}) * halfH ^ 2 = 1 := by linear_combination (2 * halfH + 1) * h2
  have hsi2 : sLamInv lam ^ 2 * (1 + 4 * dLam lam * fH) = 1 := by
    rw [← hs]
    linear_combination (sLam lam * sLamInv lam + 1) * hsi
  have hB : (E0Mat lam - halfH • (1 : Matrix (Fin 2) (Fin 2) H_S.{u})) *
      (E0Mat lam - halfH • (1 : Matrix (Fin 2) (Fin 2) H_S.{u})) =
      (dLam lam * fH + halfH ^ 2) • (1 : Matrix (Fin 2) (Fin 2) H_S.{u}) := by
    have hmul : (E0Mat lam - halfH • (1 : Matrix (Fin 2) (Fin 2) H_S.{u})) *
        (E0Mat lam - halfH • (1 : Matrix (Fin 2) (Fin 2) H_S.{u})) =
        E0Mat lam * E0Mat lam - (2 * halfH) • E0Mat lam + halfH ^ 2 • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring
    rw [hmul, h2, one_smul, hE0, add_smul]
  have hC : (sLamInv lam • (E0Mat lam - halfH • (1 : Matrix (Fin 2) (Fin 2) H_S.{u}))) *
      (sLamInv lam • (E0Mat lam - halfH • (1 : Matrix (Fin 2) (Fin 2) H_S.{u}))) =
      halfH ^ 2 • (1 : Matrix (Fin 2) (Fin 2) H_S.{u}) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hB, smul_smul, ELam_aux hsi2 h24]
  let M := sLamInv lam • (E0Mat lam - halfH • (1 : Matrix (Fin 2) (Fin 2) H_S.{u}))
  have hcalc : ELam lam * ELam lam - ELam lam = M * M - halfH ^ 2 • 1 := by
    change (halfH • 1 + M) * (halfH • 1 + M) - (halfH • 1 + M) = M * M - halfH ^ 2 • 1
    ext i j
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      smul_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · linear_combination (M i j + halfH) * h2
    · linear_combination M i j * h2
  rw [← sub_eq_zero, hcalc, hC, sub_self]

private lemma ELam_trace (lam : K5.{u}) : ELam lam 0 0 + ELam lam 1 1 = 1 := by
  have h2 := two_mul_halfH.{u}
  simp only [ELam, E0Mat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, smul_eq_mul, mul_one]
  linear_combination (1 - sLamInv lam) * h2

private lemma ELam_det (lam : K5.{u}) :
    ELam lam 0 0 * ELam lam 1 1 - ELam lam 0 1 * ELam lam 1 0 = 0 := by
  have hid := ELam_idemp lam
  have htr := ELam_trace lam
  have h00 := congr_fun (congr_fun hid 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00
  linear_combination ELam lam 0 0 * htr - h00

private lemma r_S_ELam (lam : K5.{u}) (i j : Fin 2) :
    r_S (ELam lam i j) = r_S (E0Mat lam i j) := by
  have hs1 : r_S (sLam lam) = 1 := by
    have h0 := r_S_eq_zero_of_mem (sLam_sub_one_mem lam)
    rw [map_sub, map_one] at h0
    exact sub_eq_zero.mp h0
  have hsi1 : r_S (sLamInv lam) = 1 := by
    have h := congr_arg r_S.{u} (sLam_mul_inv lam)
    rw [map_mul, map_one, hs1, one_mul] at h
    exact h
  simp only [ELam, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    map_add, map_sub, map_mul, hsi1, one_mul]
  ring

end CounterexampleBase

section LocalSystemConstruction

private abbrev P2H : Type u := MvPolynomial (Fin 2) H_S.{u}

private noncomputable def uP : P2H.{u} := MvPolynomial.X (0 : Fin 2)

private noncomputable def vP : P2H.{u} := MvPolynomial.X (1 : Fin 2)
private noncomputable def eH (n : ℕ) (i j : Fin 2) : H_S.{u} := ELam (tn n) i j

private noncomputable def w0P (n : ℕ) : P2H.{u} :=
  MvPolynomial.C (eH n 0 0) * uP + MvPolynomial.C (eH n 1 0) * vP

private noncomputable def w1P (n : ℕ) : P2H.{u} :=
  MvPolynomial.C (eH n 0 1) * uP + MvPolynomial.C (eH n 1 1) * vP

private lemma w0_w1_rel0 (n : ℕ) :
    MvPolynomial.C (eH.{u} n 0 1) * w0P.{u} n = MvPolynomial.C (eH.{u} n 0 0) * w1P.{u} n := by
  have hdet := ELam_det (tn.{u} n)
  dsimp [w0P, w1P, eH]
  have hC : MvPolynomial.C (ELam (tn.{u} n) 0 0 * ELam (tn.{u} n) 1 1 -
      ELam (tn.{u} n) 0 1 * ELam (tn.{u} n) 1 0) = (0 : P2H.{u}) := by
    rw [hdet, map_zero]
  simp only [map_sub, map_mul] at hC
  linear_combination -vP.{u} * hC

private lemma w0_w1_rel1 (n : ℕ) :
    MvPolynomial.C (eH.{u} n 1 1) * w0P.{u} n = MvPolynomial.C (eH.{u} n 1 0) * w1P.{u} n := by
  have hdet := ELam_det (tn.{u} n)
  dsimp [w0P, w1P, eH]
  have hC : MvPolynomial.C (ELam (tn.{u} n) 0 0 * ELam (tn.{u} n) 1 1 -
      ELam (tn.{u} n) 0 1 * ELam (tn.{u} n) 1 0) = (0 : P2H.{u}) := by
    rw [hdet, map_zero]
  simp only [map_sub, map_mul] at hC
  linear_combination uP.{u} * hC

private noncomputable def S_alg (n : ℕ) : Subalgebra H_S.{u} P2H.{u} :=
  Algebra.adjoin H_S.{u} ({w0P.{u} n, w1P.{u} n} : Set P2H.{u})

private lemma w0P_mem (n : ℕ) : w0P.{u} n ∈ S_alg.{u} n :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

private lemma w1P_mem (n : ℕ) : w1P.{u} n ∈ S_alg.{u} n :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
private noncomputable def aH (n : ℕ) : H_S.{u} :=
  let m := kToH (tn.{u} (n + 1))
  1 + 2 * m * xH + 2 * m ^ 2 * xH ^ 2 + m ^ 3 * xH ^ 3

private noncomputable def bH (n : ℕ) : H_S.{u} :=
  let m := kToH (tn.{u} (n + 1))
  0 - m ^ 4 * halfH ^ 2 - m ^ 5 * halfH * xH + m ^ 6 * halfH * xH ^ 2 - m ^ 7 * halfH ^ 2 * xH ^ 3

private noncomputable def sH (n : ℕ) : H_S.{u} :=
  let m := kToH (tn.{u} (n + 1))
  4 * m ^ 3 * xH - 9 * halfH ^ 2 * m ^ 4 * xH ^ 2 + 3 * halfH ^ 2 * m ^ 5 * xH ^ 3
    - halfH ^ 3 * m ^ 6 * xH ^ 4

private noncomputable def p1P (n : ℕ) : P2H.{u} :=
  MvPolynomial.C (aH.{u} n) * (w0P.{u} (n + 1) ^ 2 * w1P.{u} (n + 1)) +
    MvPolynomial.C (bH.{u} n) * w1P.{u} (n + 1) ^ 3

private noncomputable def p0P (n : ℕ) : P2H.{u} :=
  w0P.{u} (n + 1) ^ 3 + MvPolynomial.C (sH.{u} n) * p1P.{u} n

private lemma p1P_mem (n : ℕ) : p1P.{u} n ∈ S_alg.{u} (n + 1) :=
  add_mem (mul_mem (Subalgebra.algebraMap_mem _ _)
      (mul_mem (pow_mem (w0P_mem (n + 1)) 2) (w1P_mem (n + 1))))
    (mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem (w1P_mem (n + 1)) 3))

private lemma p0P_mem (n : ℕ) : p0P.{u} n ∈ S_alg.{u} (n + 1) :=
  add_mem (pow_mem (w0P_mem (n + 1)) 3)
    (mul_mem (Subalgebra.algebraMap_mem _ _) (p1P_mem n))

private noncomputable def h0H : H_S.{u} := halfH + yH - xH

private noncomputable def phiP (n : ℕ) : P2H.{u} →ₐ[H_S.{u}] P2H.{u} :=
  MvPolynomial.aeval ![p0P.{u} n, p1P.{u} n]

private lemma phiP_mem_S_alg (n : ℕ) {F : P2H.{u}} (hF : F ∈ S_alg.{u} n) :
    phiP.{u} n F ∈ S_alg.{u} (n + 1) := by
  have hle : S_alg.{u} n ≤ (S_alg.{u} (n + 1)).comap (phiP.{u} n) := by
    rw [S_alg, Algebra.adjoin_le_iff]
    rintro z (rfl | rfl)
    · show phiP.{u} n (w0P.{u} n) ∈ S_alg.{u} (n + 1)
      have hval : phiP.{u} n (w0P.{u} n) =
          MvPolynomial.C (eH.{u} n 0 0) * p0P.{u} n + MvPolynomial.C (eH.{u} n 1 0) * p1P.{u} n := by
        simp [phiP, w0P, uP, vP]
      rw [hval]
      exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) (p0P_mem n))
        (mul_mem (Subalgebra.algebraMap_mem _ _) (p1P_mem n))
    · show phiP.{u} n (w1P.{u} n) ∈ S_alg.{u} (n + 1)
      have hval : phiP.{u} n (w1P.{u} n) =
          MvPolynomial.C (eH.{u} n 0 1) * p0P.{u} n + MvPolynomial.C (eH.{u} n 1 1) * p1P.{u} n := by
        simp [phiP, w1P, uP, vP]
      rw [hval]
      exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) (p0P_mem n))
        (mul_mem (Subalgebra.algebraMap_mem _ _) (p1P_mem n))
  exact hle hF

private noncomputable def phiS (n : ℕ) : S_alg.{u} n →ₐ[H_S.{u}] S_alg.{u} (n + 1) :=
  ((phiP.{u} n).comp (S_alg.{u} n).val).codRestrict (S_alg.{u} (n + 1))
    (fun x => phiP_mem_S_alg n x.2)

private noncomputable def hP : ℕ → P2H.{u}
  | 0 => w0P.{u} 0 + MvPolynomial.C h0H.{u} * w1P.{u} 0
  | n + 1 => phiP.{u} n (hP n)

private lemma hP_mem : ∀ n : ℕ, hP.{u} n ∈ S_alg.{u} n
  | 0 => add_mem (w0P_mem 0) (mul_mem (Subalgebra.algebraMap_mem _ _) (w1P_mem 0))
  | n + 1 => phiP_mem_S_alg n (hP_mem n)

private noncomputable def hS (n : ℕ) : S_alg.{u} n := ⟨hP.{u} n, hP_mem n⟩

private lemma phiS_hS (n : ℕ) : phiS.{u} n (hS.{u} n) = hS.{u} (n + 1) := rfl

private noncomputable def scaleP (c : K5.{u}) : P2H.{u} →ₐ[H_S.{u}] P2H.{u} :=
  MvPolynomial.aeval ![MvPolynomial.C (kToH c) * uP.{u}, MvPolynomial.C (kToH c) * vP.{u}]

private lemma scaleP_C (c : K5.{u}) (r : H_S.{u}) : scaleP c (MvPolynomial.C r) = MvPolynomial.C r :=
  MvPolynomial.aeval_C _ r

private lemma scaleP_w0 (c : K5.{u}) (n : ℕ) :
    scaleP c (w0P.{u} n) = MvPolynomial.C (kToH c) * w0P.{u} n := by
  simp [scaleP, w0P, uP, vP]; ring

private lemma scaleP_w1 (c : K5.{u}) (n : ℕ) :
    scaleP c (w1P.{u} n) = MvPolynomial.C (kToH c) * w1P.{u} n := by
  simp [scaleP, w1P, uP, vP]; ring

private lemma scaleP_mem_S_alg (c : K5.{u}) (n : ℕ) {F : P2H.{u}} (hF : F ∈ S_alg.{u} n) :
    scaleP c F ∈ S_alg.{u} n := by
  have hle : S_alg.{u} n ≤ (S_alg.{u} n).comap (scaleP c) := by
    rw [S_alg, Algebra.adjoin_le_iff]
    rintro z (rfl | rfl)
    · show scaleP c (w0P.{u} n) ∈ S_alg.{u} n
      rw [scaleP_w0]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) (w0P_mem n)
    · show scaleP c (w1P.{u} n) ∈ S_alg.{u} n
      rw [scaleP_w1]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) (w1P_mem n)
  exact hle hF

private lemma scaleP_comp (c₁ c₂ : K5.{u}) :
    (scaleP c₁).comp (scaleP c₂) = scaleP (c₁ * c₂) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [scaleP, uP, vP] <;> ring

private lemma scaleP_one : scaleP (1 : K5.{u}) = AlgHom.id H_S.{u} P2H.{u} := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [scaleP, uP, vP]

private lemma scaleP_phiP_general (c : K5.{u}) (n : ℕ) :
    (scaleP c).comp (phiP.{u} n) = (phiP.{u} n).comp (scaleP (c ^ 3)) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp only [AlgHom.comp_apply, phiP, scaleP, MvPolynomial.aeval_X]
    change scaleP c (p0P.{u} n) = phiP.{u} n (MvPolynomial.C (kToH (c ^ 3)) * uP.{u})
    have hrhs : phiP.{u} n (MvPolynomial.C (kToH (c ^ 3)) * uP.{u}) =
        MvPolynomial.C (kToH c ^ 3) * p0P.{u} n := by
      simp [phiP, uP, map_pow]
    rw [hrhs]
    simp only [p0P, map_add, map_pow, map_mul, scaleP_C, scaleP_w0, scaleP_w1, p1P]
    ring
  · simp only [AlgHom.comp_apply, phiP, scaleP, MvPolynomial.aeval_X]
    change scaleP c (p1P.{u} n) = phiP.{u} n (MvPolynomial.C (kToH (c ^ 3)) * vP.{u})
    have hrhs : phiP.{u} n (MvPolynomial.C (kToH (c ^ 3)) * vP.{u}) =
        MvPolynomial.C (kToH c ^ 3) * p1P.{u} n := by
      simp [phiP, vP, map_pow]
    rw [hrhs]
    simp only [p1P, map_add, map_pow, map_mul, scaleP_C, scaleP_w0, scaleP_w1, p1P]
    ring

private lemma scaleP_phiP (n : ℕ) :
    (scaleP (zeta.{u} (n + 1))).comp (phiP.{u} n) = (phiP.{u} n).comp (scaleP (zeta.{u} n)) := by
  rw [scaleP_phiP_general, zeta_succ_cube]

private lemma scaleP_hP_general (c : K5.{u}) :
    ∀ n : ℕ, scaleP c (hP.{u} n) = MvPolynomial.C (kToH c ^ (3 ^ n)) * hP.{u} n
  | 0 => by simp [hP, scaleP_w0, scaleP_w1, scaleP_C]; ring
  | n + 1 => by
    change scaleP c (phiP.{u} n (hP.{u} n)) = _
    have hc1 := AlgHom.congr_fun (scaleP_phiP_general c n) (hP.{u} n)
    simp only [AlgHom.comp_apply] at hc1
    rw [hc1, scaleP_hP_general (c ^ 3) n, map_mul]
    have hC : phiP.{u} n (MvPolynomial.C (kToH (c ^ 3) ^ 3 ^ n)) =
        MvPolynomial.C (kToH c ^ 3 ^ (n + 1)) := by
      rw [phiP, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow, map_pow, ← map_pow,
        ← pow_mul, ← pow_succ']
    rw [hC]
    rfl

private noncomputable def I_cov (n : ℕ) : Ideal (S_alg.{u} n) :=
  Ideal.span ({hS.{u} n - 1} : Set (S_alg.{u} n))

private noncomputable def A_cov (n : ℕ) : Type u :=
  S_alg.{u} n ⧸ I_cov.{u} n

private noncomputable instance (n : ℕ) : CommRing (A_cov.{u} n) :=
  inferInstanceAs (CommRing (S_alg.{u} n ⧸ I_cov.{u} n))

private noncomputable instance (n : ℕ) : Algebra H_S.{u} (A_cov.{u} n) :=
  inferInstanceAs (Algebra H_S.{u} (S_alg.{u} n ⧸ I_cov.{u} n))

private noncomputable def mkA (n : ℕ) : S_alg.{u} n →ₐ[H_S.{u}] A_cov.{u} n :=
  Ideal.Quotient.mkₐ H_S.{u} (I_cov.{u} n)

private lemma mkA_hS (n : ℕ) : mkA.{u} n (hS.{u} n) = 1 := by
  rw [← sub_eq_zero, ← map_one (mkA.{u} n), ← map_sub]
  change Ideal.Quotient.mk (I_cov.{u} n) (hS.{u} n - 1) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

private noncomputable def liftA (n : ℕ) {B : Type u} [CommRing B] [Algebra H_S.{u} B]
    (f : S_alg.{u} n →ₐ[H_S.{u}] B) (hf : f (hS.{u} n) = 1) : A_cov.{u} n →ₐ[H_S.{u}] B :=
  Ideal.Quotient.liftₐ (I_cov.{u} n) f (by
    intro x hx
    have hle : I_cov.{u} n ≤ RingHom.ker f.toRingHom := by
      rw [I_cov, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change f (hS.{u} n - 1) = 0
      rw [map_sub, map_one, hf, sub_self]
    exact RingHom.mem_ker.mp (hle hx))

private lemma liftA_mkA (n : ℕ) {B : Type u} [CommRing B] [Algebra H_S.{u} B]
    (f : S_alg.{u} n →ₐ[H_S.{u}] B) (hf : f (hS.{u} n) = 1) (x : S_alg.{u} n) :
    liftA n f hf (mkA n x) = f x := rfl

private lemma algHom_ext_A (n : ℕ) {B : Type u} [CommRing B] [Algebra H_S.{u} B]
    {f g : A_cov.{u} n →ₐ[H_S.{u}] B} (h : ∀ x, f (mkA n x) = g (mkA n x)) : f = g :=
  Ideal.Quotient.algHom_ext H_S.{u} (AlgHom.ext h)

private noncomputable def iotaA (n : ℕ) : A_cov.{u} n →ₐ[H_S.{u}] A_cov.{u} (n + 1) :=
  liftA n ((mkA.{u} (n + 1)).comp (phiS.{u} n)) (by
    simp only [AlgHom.comp_apply, phiS_hS, mkA_hS])

private noncomputable def sigmaS (c : K5.{u}) (n : ℕ) : S_alg.{u} n →ₐ[H_S.{u}] S_alg.{u} n :=
  ((scaleP c).comp (S_alg.{u} n).val).codRestrict (S_alg.{u} n)
    (fun x => scaleP_mem_S_alg c n x.2)

private noncomputable def sigmaA_hom (n : ℕ) (c : K5.{u}) (hc : c ^ (3 ^ n) = 1) :
    A_cov.{u} n →ₐ[H_S.{u}] A_cov.{u} n :=
  liftA n ((mkA.{u} n).comp (sigmaS c n)) (by
    have hfix : sigmaS c n (hS.{u} n) = hS.{u} n := by
      apply Subtype.ext
      change scaleP c (hP.{u} n) = hP.{u} n
      rw [scaleP_hP_general c n, ← map_pow, hc, map_one, map_one, one_mul]
    simp only [AlgHom.comp_apply, hfix, mkA_hS])

private noncomputable def sigmaA (n : ℕ) : A_cov.{u} n ≃ₐ[H_S.{u}] A_cov.{u} n :=
  AlgEquiv.ofAlgHom
    (sigmaA_hom n (zeta.{u} n) (zeta_pow_three_pow n))
    (sigmaA_hom n (↑((zetaUnit.{u} n)⁻¹)) (by
      have h := zeta_pow_three_pow.{u} n
      have hu : (zetaUnit.{u} n) ^ (3 ^ n) = 1 := Units.ext (by simpa [zetaUnit] using h)
      have hi : ((zetaUnit.{u} n)⁻¹) ^ (3 ^ n) = 1 := by rw [inv_pow, hu, inv_one]
      exact congr_arg Units.val hi))
    (algHom_ext_A n fun ⟨F, hF⟩ => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, sigmaA_hom, liftA_mkA]
      congr 1
      apply Subtype.ext
      change scaleP (zeta.{u} n) (scaleP (↑((zetaUnit.{u} n)⁻¹)) F) = F
      have hc := AlgHom.congr_fun (scaleP_comp (zeta.{u} n) (↑((zetaUnit.{u} n)⁻¹))) F
      simp only [AlgHom.comp_apply] at hc
      have hmul : zeta.{u} n * (↑((zetaUnit.{u} n)⁻¹) : K5.{u}) = 1 := (zetaUnit.{u} n).mul_inv
      rw [hc, hmul, scaleP_one, AlgHom.id_apply])
    (algHom_ext_A n fun ⟨F, hF⟩ => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, sigmaA_hom, liftA_mkA]
      congr 1
      apply Subtype.ext
      change scaleP (↑((zetaUnit.{u} n)⁻¹)) (scaleP (zeta.{u} n) F) = F
      have hc := AlgHom.congr_fun (scaleP_comp (↑((zetaUnit.{u} n)⁻¹)) (zeta.{u} n)) F
      simp only [AlgHom.comp_apply] at hc
      have hmul : (↑((zetaUnit.{u} n)⁻¹) : K5.{u}) * zeta.{u} n = 1 := (zetaUnit.{u} n).inv_mul
      rw [hc, hmul, scaleP_one, AlgHom.id_apply])

private lemma sigmaA_mkA (n : ℕ) (y : S_alg.{u} n) :
    sigmaA.{u} n (mkA.{u} n y) = mkA.{u} n (sigmaS (zeta.{u} n) n y) := by
  change sigmaA_hom n (zeta.{u} n) (zeta_pow_three_pow n) (mkA.{u} n y) = _
  exact liftA_mkA n _ _ y

private lemma iotaA_mkA (n : ℕ) (y : S_alg.{u} n) :
    iotaA.{u} n (mkA.{u} n y) = mkA.{u} (n + 1) (phiS.{u} n y) :=
  liftA_mkA n _ _ y

private lemma sigmaA_iotaA (n : ℕ) (x : A_cov.{u} n) :
    sigmaA.{u} (n + 1) (iotaA.{u} n x) = iotaA.{u} n (sigmaA.{u} n x) := by
  have h : ((sigmaA.{u} (n + 1)).toAlgHom.comp (iotaA.{u} n)) =
      (iotaA.{u} n).comp (sigmaA.{u} n).toAlgHom := by
    apply algHom_ext_A
    intro y
    change sigmaA.{u} (n + 1) (iotaA.{u} n (mkA.{u} n y)) =
      iotaA.{u} n (sigmaA.{u} n (mkA.{u} n y))
    rw [iotaA_mkA, sigmaA_mkA, sigmaA_mkA, iotaA_mkA]
    exact congr_arg (mkA.{u} (n + 1)) (Subtype.ext (AlgHom.congr_fun (scaleP_phiP n) y.1))
  exact AlgHom.congr_fun h x
private noncomputable def aToL1 : A2.{u} →+* (K5.{u})[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0]

private noncomputable def J2 : PowerSeries K5.{u} := (1 + PowerSeries.X)⁻¹

private lemma J2_mul : (1 + PowerSeries.X) * J2.{u} = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

private noncomputable def aToL2 : A2.{u} →+* PowerSeries K5.{u} :=
  MvPolynomial.eval₂Hom PowerSeries.C ![PowerSeries.X, PowerSeries.X ^ 2 * J2]

private lemma aToL1_x : aToL1.{u} xA = Polynomial.X := by simp [aToL1, xA]
private lemma aToL1_y : aToL1.{u} yA = 0 := by simp [aToL1, yA]
private lemma aToL1_C (c : K5.{u}) : aToL1.{u} (MvPolynomial.C c) = Polynomial.C c := by simp [aToL1]
private lemma aToL2_x : aToL2.{u} xA = PowerSeries.X := by simp [aToL2, xA]
private lemma aToL2_y : aToL2.{u} yA = PowerSeries.X ^ 2 * J2 := by simp [aToL2, yA]
private lemma aToL2_C (c : K5.{u}) : aToL2.{u} (MvPolynomial.C c) = PowerSeries.C c := by simp [aToL2]

private lemma aToL1_fS : aToL1.{u} fS = 0 := by simp [fS, aToL1_y]
private lemma aToL2_fS : aToL2.{u} fS = 0 := by
  simp only [fS, map_mul, map_sub, map_add, map_pow, map_one, aToL2_x, aToL2_y]
  linear_combination (PowerSeries.X ^ 4 * J2) * J2_mul.{u}

private noncomputable def rToL1 : R_S.{u} →+* (K5.{u})[X] :=
  Ideal.Quotient.lift I_S aToL1 (by
    intro p hp
    have hle : I_S ≤ RingHom.ker aToL1.{u} := by
      rw [I_S, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact aToL1_fS
    exact RingHom.mem_ker.mp (hle hp))

private noncomputable def rToL2 : R_S.{u} →+* PowerSeries K5.{u} :=
  Ideal.Quotient.lift I_S aToL2 (by
    intro p hp
    have hle : I_S ≤ RingHom.ker aToL2.{u} := by
      rw [I_S, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact aToL2_fS
    exact RingHom.mem_ker.mp (hle hp))

private noncomputable def toL1 : H_S.{u} →+* (K5.{u})[X] := rToL1.comp r_S
private noncomputable def toL2 : H_S.{u} →+* PowerSeries K5.{u} := rToL2.comp r_S

private lemma toL1_u0 (p : A2.{u}) : toL1.{u} (u0_S p) = aToL1 p := by
  have hru := RingHom.congr_fun r_S_comp_u0.{u} p
  change rToL1 (r_S (u0_S p)) = _
  rw [show r_S (u0_S p) = Ideal.Quotient.mk I_S p from hru]
  simp [rToL1]

private lemma toL2_u0 (p : A2.{u}) : toL2.{u} (u0_S p) = aToL2 p := by
  have hru := RingHom.congr_fun r_S_comp_u0.{u} p
  change rToL2 (r_S (u0_S p)) = _
  rw [show r_S (u0_S p) = Ideal.Quotient.mk I_S p from hru]
  simp [rToL2]

private lemma toL1_kToH (c : K5.{u}) : toL1.{u} (kToH c) = Polynomial.C c :=
  (toL1_u0 _).trans (aToL1_C c)
private lemma toL2_kToH (c : K5.{u}) : toL2.{u} (kToH c) = PowerSeries.C c :=
  (toL2_u0 _).trans (aToL2_C c)
private lemma toL1_xH : toL1.{u} xH = Polynomial.X := (toL1_u0 _).trans aToL1_x
private lemma toL1_yH : toL1.{u} yH = 0 := (toL1_u0 _).trans aToL1_y
private lemma toL2_xH : toL2.{u} xH = PowerSeries.X := (toL2_u0 _).trans aToL2_x
private lemma toL2_yH : toL2.{u} yH = PowerSeries.X ^ 2 * J2 := (toL2_u0 _).trans aToL2_y

private noncomputable def gS : A2.{u} := yA * (1 + xA) - xA ^ 2

private lemma aToL2_gS : aToL2.{u} gS = 0 := by
  simp only [gS, map_mul, map_sub, map_add, map_pow, map_one, aToL2_x, aToL2_y]
  linear_combination (PowerSeries.X ^ 2) * J2_mul.{u}

private lemma ker_aToL2 {p : A2.{u}} (h : aToL2 p = 0) : p ∈ Ideal.span {gS.{u}} := by
  have hg : gS.{u} ∈ Ideal.span {gS.{u}} := Ideal.subset_span rfl
  have hdec : ∀ F : A2.{u}, ∃ (d : ℕ) (a : (K5.{u})[X]),
      (1 + xA) ^ d * F - Polynomial.eval₂ MvPolynomial.C xA a ∈ Ideal.span {gS.{u}} := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C c => exact ⟨0, Polynomial.C c, by simp⟩
    | add p q ihp ihq =>
      obtain ⟨d, a, hp⟩ := ihp
      obtain ⟨e, b, hq⟩ := ihq
      refine ⟨d + e, (1 + Polynomial.X) ^ e * a + (1 + Polynomial.X) ^ d * b, ?_⟩
      have := (Ideal.span {gS.{u}}).add_mem (Ideal.mul_mem_left _ ((1 + xA) ^ e) hp)
        (Ideal.mul_mem_left _ ((1 + xA) ^ d) hq)
      convert this using 1
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_one, Polynomial.eval₂_X]
      ring
    | mul_X p i ih =>
      obtain ⟨d, a, hp⟩ := ih
      fin_cases i
      · refine ⟨d, a * Polynomial.X, ?_⟩
        have := Ideal.mul_mem_right xA _ hp
        convert this using 1
        simp only [Polynomial.eval₂_mul, Polynomial.eval₂_X]
        change _ * (p * xA) - _ = _
        ring
      · refine ⟨d + 1, a * Polynomial.X ^ 2, ?_⟩
        have := (Ideal.span {gS.{u}}).add_mem (Ideal.mul_mem_right (yA * (1 + xA)) _ hp)
          (Ideal.mul_mem_left _ (Polynomial.eval₂ MvPolynomial.C xA a) hg)
        convert this using 1
        simp only [Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_pow, gS]
        change _ * (p * yA) - _ = _
        ring
  obtain ⟨d, a, hd⟩ := hdec p
  have hkill : ∀ z ∈ Ideal.span {gS.{u}}, aToL2 z = 0 := by
    intro z hz
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [map_mul, aToL2_gS, mul_zero]
  have hev : ∀ q : (K5.{u})[X], aToL2 (Polynomial.eval₂ MvPolynomial.C xA q) = (q : PowerSeries K5.{u}) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => simp [Polynomial.eval₂_add, ih₁, ih₂]
    | monomial n c =>
      rw [Polynomial.eval₂_monomial, map_mul, map_pow, aToL2_C, aToL2_x,
        ← Polynomial.C_mul_X_pow_eq_monomial]
      simp
  have ha : a = 0 := by
    have := hkill _ hd
    rw [map_sub, map_mul, h, mul_zero, zero_sub, neg_eq_zero, hev] at this
    exact_mod_cast this
  rw [ha] at hd
  simp only [Polynomial.eval₂_zero, sub_zero] at hd
  have hu : ∀ d : ℕ, ∀ q : A2.{u}, (1 + xA) ^ d * q ∈ Ideal.span {gS.{u}} → q ∈ Ideal.span {gS.{u}} := by
    intro d
    induction d with
    | zero => intro q hq; simpa using hq
    | succ d ih =>
      intro q hq
      apply ih
      have := (Ideal.span {gS.{u}}).sub_mem (Ideal.mul_mem_left _ (1 + yA - xA) hq)
        (Ideal.mul_mem_left _ ((1 + xA) ^ d * q) hg)
      convert this using 1
      simp only [gS]
      ring
  exact hu d p hd

private lemma rToL1_rToL2_injective {z : R_S.{u}} (h1 : rToL1 z = 0) (h2 : rToL2 z = 0) : z = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  have h1' : aToL1 p = 0 := h1
  have h2' : aToL2 p = 0 := h2
  have hy : ∀ F : A2.{u}, ∃ (q : A2.{u}) (a : (K5.{u})[X]),
      F = yA * q + Polynomial.eval₂ MvPolynomial.C xA a := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C c => exact ⟨0, Polynomial.C c, by simp⟩
    | add p q ihp ihq =>
      obtain ⟨a, b, hp⟩ := ihp
      obtain ⟨c, d, hq⟩ := ihq
      exact ⟨a + c, b + d, by rw [hp, hq, Polynomial.eval₂_add]; ring⟩
    | mul_X p i ih =>
      obtain ⟨a, b, hp⟩ := ih
      fin_cases i
      · refine ⟨a * xA, b * Polynomial.X, ?_⟩
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_X]
        change p * xA = _
        rw [hp]; ring
      · refine ⟨p, 0, ?_⟩
        change p * yA = _
        simp; ring
  obtain ⟨q, a, hq⟩ := hy p
  have hev : ∀ q : (K5.{u})[X], aToL1 (Polynomial.eval₂ MvPolynomial.C xA q) = q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => simp [Polynomial.eval₂_add, ih₁, ih₂]
    | monomial n c => rw [Polynomial.eval₂_monomial, map_mul, map_pow, aToL1_C, aToL1_x,
        Polynomial.C_mul_X_pow_eq_monomial]
  have ha : a = 0 := by
    rw [hq, map_add, map_mul, aToL1_y, zero_mul, zero_add, hev] at h1'
    exact h1'
  rw [ha, Polynomial.eval₂_zero, add_zero] at hq
  have hq2 : aToL2 q = 0 := by
    rw [hq, map_mul, aToL2_y] at h2'
    have hJ : J2.{u} ≠ 0 := by
      intro h; have := J2_mul.{u}; rw [h, mul_zero] at this; exact zero_ne_one this
    exact (mul_eq_zero.mp h2').resolve_left (mul_ne_zero (pow_ne_zero 2 PowerSeries.X_ne_zero) hJ)
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (ker_aToL2 hq2)
  rw [Ideal.Quotient.eq_zero_iff_mem, I_S, Ideal.mem_span_singleton']
  exact ⟨t, by rw [hq, ← ht, fS, gS]; ring⟩

private lemma isUnit_of_toL1_toL2 {z : H_S.{u}} (h1 : toL1 z = 1) (h2 : toL2 z = 1) : IsUnit z := by
  have hr1 : r_S.{u} z = 1 := by
    rw [← sub_eq_zero]
    apply rToL1_rToL2_injective
    · rw [map_sub, map_one]; exact sub_eq_zero.mpr h1
    · rw [map_sub, map_one]; exact sub_eq_zero.mpr h2
  have hmk : Ideal.Quotient.mk (I_S.map u0_S.{u}) z = 1 := by
    let Q := H_S.{u} ⧸ (I_S.map u0_S.{u})
    let liftR : R_S.{u} →+* Q := Ideal.Quotient.lift I_S
      ((Ideal.Quotient.mk (I_S.map u0_S.{u})).comp u0_S.{u}) (by
        intro a ha
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem u0_S ha)
    have huniq := isHenselization_S.2 Q ⊥ (instHenselianRing_bot Q)
      ((Ideal.Quotient.mk (I_S.map u0_S.{u})).comp u0_S.{u})
      (by
        rw [← Ideal.map_map, le_bot_iff, Ideal.map_eq_bot_iff_le_ker]
        intro x hx
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx)
    have h1_map : (Ideal.Quotient.mk (I_S.map u0_S.{u})).comp u0_S.{u} =
        (Ideal.Quotient.mk (I_S.map u0_S.{u})).comp u0_S.{u} := rfl
    have h2_map : (liftR.comp r_S.{u}).comp u0_S.{u} =
        (Ideal.Quotient.mk (I_S.map u0_S.{u})).comp u0_S.{u} := by
      rw [RingHom.comp_assoc, r_S_comp_u0]
      exact RingHom.ext fun a => rfl
    have heq : liftR.comp r_S.{u} = Ideal.Quotient.mk (I_S.map u0_S.{u}) := by
      have hA : liftR.comp r_S.{u} = huniq.choose :=
        huniq.choose_spec.2 _ ⟨h2_map, by
          rw [← Ideal.map_map]
          exact (Ideal.map_mono r_S_ker_ge).trans (by simp)⟩
      have hB : Ideal.Quotient.mk (I_S.map u0_S.{u}) = huniq.choose :=
        huniq.choose_spec.2 _ ⟨h1_map, by
          rw [le_bot_iff, Ideal.map_eq_bot_iff_le_ker]
          intro x hx; exact Ideal.Quotient.eq_zero_iff_mem.mpr hx⟩
      exact hA.trans hB.symm
    have hz := RingHom.congr_fun heq z
    simp only [RingHom.comp_apply, hr1, map_one] at hz
    exact hz.symm
  apply isUnit_of_isUnit_mk (J := I_S.map u0_S.{u})
  rw [hmk]
  exact isUnit_one

private lemma exists_polyQ (n : ℕ) :
    ∃ q : (K5.{u})[X], (1 + Polynomial.X) -
      (1 + Polynomial.C (tn.{u} n) * Polynomial.X + Polynomial.C (alK (tn.{u} n)) * Polynomial.X ^ 2) ^ (3 ^ n)
        = Polynomial.X ^ 2 * q := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro d hd
  interval_cases d
  · rw [Polynomial.coeff_zero_eq_eval_zero]; simp
  · have h : ∀ p : (K5.{u})[X], p.coeff 1 = p.derivative.eval 0 := by
      intro p; rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
    rw [h]
    have := tn_mul.{u} n
    simp [Polynomial.derivative_pow, this]

private noncomputable def polyQ (n : ℕ) : (K5.{u})[X] := Classical.choose (exists_polyQ n)

private lemma polyQ_spec (n : ℕ) :
    (1 + Polynomial.X) - (1 + Polynomial.C (tn.{u} n) * Polynomial.X +
      Polynomial.C (alK (tn.{u} n)) * Polynomial.X ^ 2) ^ (3 ^ n) = Polynomial.X ^ 2 * polyQ.{u} n :=
  Classical.choose_spec (exists_polyQ n)

private noncomputable def mapL1 : P2H.{u} →+* MvPolynomial (Fin 2) ((K5.{u})[X]) :=
  MvPolynomial.map toL1.{u}

private noncomputable def mapL2 : P2H.{u} →+* MvPolynomial (Fin 2) (PowerSeries K5.{u}) :=
  MvPolynomial.map toL2.{u}

private lemma toL1_eH (n : ℕ) (i j : Fin 2) :
    toL1.{u} (eH.{u} n i j) = toL1.{u} (E0Mat (tn.{u} n) i j) := by
  change rToL1 (r_S (ELam (tn n) i j)) = rToL1 (r_S (E0Mat (tn n) i j))
  rw [r_S_ELam]

private lemma toL2_eH (n : ℕ) (i j : Fin 2) :
    toL2.{u} (eH.{u} n i j) = toL2.{u} (E0Mat (tn.{u} n) i j) := by
  change rToL2 (r_S (ELam (tn n) i j)) = rToL2 (r_S (E0Mat (tn n) i j))
  rw [r_S_ELam]

private lemma mapL1_w0P (n : ℕ) : mapL1.{u} (w0P.{u} n) = MvPolynomial.X (0 : Fin 2) := by
  simp [mapL1, w0P, uP, vP, toL1_eH, E0Mat, toL1_yH]

private lemma mapL1_w1P (n : ℕ) : mapL1.{u} (w1P.{u} n) = 0 := by
  simp [mapL1, w1P, uP, vP, toL1_eH, E0Mat, toL1_yH]

private lemma mapL1_C (r : H_S.{u}) : mapL1.{u} (MvPolynomial.C r) = MvPolynomial.C (toL1 r) := by
  simp [mapL1]

private lemma mapL2_C (r : H_S.{u}) : mapL2.{u} (MvPolynomial.C r) = MvPolynomial.C (toL2 r) := by
  simp [mapL2]

private lemma mapL1_hP : ∀ n : ℕ, mapL1.{u} (hP.{u} n) = (MvPolynomial.X (0 : Fin 2)) ^ (3 ^ n)
  | 0 => by simp [hP, mapL1_w0P, mapL1_w1P]
  | n + 1 => by
    change mapL1 (phiP.{u} n (hP.{u} n)) = _
    have hcomp : mapL1.{u}.comp (phiP.{u} n).toRingHom =
        (MvPolynomial.eval₂Hom MvPolynomial.C
          ![mapL1.{u} (p0P.{u} n), mapL1.{u} (p1P.{u} n)]).comp mapL1.{u} := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [mapL1, phiP]
      · intro i
        fin_cases i <;> simp [mapL1, phiP]
    have hval := RingHom.congr_fun hcomp (hP.{u} n)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hval
    rw [hval, mapL1_hP n, map_pow]
    simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
    have hp0 : mapL1.{u} (p0P.{u} n) = (MvPolynomial.X (0 : Fin 2)) ^ 3 := by
      simp [p0P, p1P, mapL1_w0P, mapL1_w1P]
    rw [hp0, ← pow_mul, ← pow_succ']

private noncomputable def tPS (lam : K5.{u}) : PowerSeries K5.{u} := PowerSeries.C lam
private noncomputable def pp0 (n : ℕ) : PowerSeries K5.{u} :=
  1 + tPS (tn n) * PowerSeries.X + tPS (alK (tn n)) * PowerSeries.X ^ 2
private noncomputable def pp1 (n : ℕ) : PowerSeries K5.{u} := -(tPS (alK (tn n)) ^ 2 * PowerSeries.X ^ 2)
private noncomputable def qq0 (n : ℕ) : PowerSeries K5.{u} :=
  1 - tPS (tn n) * PowerSeries.X + tPS (alK (tn n)) * PowerSeries.X ^ 2

private lemma tPS_al (n : ℕ) : 2 * tPS.{u} (alK (tn n)) = tPS (tn n) ^ 2 := by
  rw [tPS, tPS, ← map_pow, ← alK_two, map_mul, map_ofNat]

private lemma pp_qq (n : ℕ) : pp0.{u} n * qq0 n + pp1 n * PowerSeries.X ^ 2 = 1 := by
  simp only [pp0, pp1, qq0]
  linear_combination PowerSeries.X ^ 2 * tPS_al.{u} n

private noncomputable def etaL2 (n : ℕ) : MvPolynomial (Fin 2) (PowerSeries K5.{u}) :=
  MvPolynomial.C (pp0 n) * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (pp1 n) * MvPolynomial.X (1 : Fin 2)

private lemma toL2_w : toL2.{u} (yH * (1 + xH)) = PowerSeries.X ^ 2 := by
  rw [map_mul, map_add, map_one, toL2_xH, toL2_yH]
  linear_combination PowerSeries.X ^ 2 * J2_mul.{u}

private lemma mapL2_w0P (n : ℕ) :
    mapL2.{u} (w0P.{u} n) = MvPolynomial.C (qq0 n) * etaL2.{u} n := by
  have h00 : toL2.{u} (eH.{u} n 0 0) = pp0 n * qq0 n := by
    rw [toL2_eH]
    simp only [E0Mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_one,
      map_mul (toL2.{u}) (kToH _ ^ 2), map_pow, toL2_w, toL2_kToH]
    have := pp_qq.{u} n
    simp only [pp1, tPS] at this
    linear_combination -this
  have h10 : toL2.{u} (eH.{u} n 1 0) = pp1 n * qq0 n := by
    rw [toL2_eH]
    simp only [E0Mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_neg, map_sub,
      map_mul (toL2.{u}) (kToH _ ^ 2), map_mul (toL2.{u}) (kToH _), map_mul (toL2.{u}) (kToH _ * _), map_pow,
      toL2_w, toL2_kToH, toL2_xH, pp1, qq0, tPS]
    ring
  simp only [mapL2, w0P, uP, vP, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
    h00, h10, etaL2]
  ring

private lemma mapL2_w1P (n : ℕ) :
    mapL2.{u} (w1P.{u} n) = MvPolynomial.C (PowerSeries.X ^ 2) * etaL2.{u} n := by
  have h01 : toL2.{u} (eH.{u} n 0 1) = pp0 n * PowerSeries.X ^ 2 := by
    rw [toL2_eH]
    simp only [E0Mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_neg, map_sub,
      map_mul (toL2.{u}) (kToH _ ^ 2), map_mul (toL2.{u}) (kToH _), map_mul (toL2.{u}) (kToH _ * _), map_pow,
      toL2_w, toL2_kToH, toL2_xH, pp0, tPS]
    ring
  have h11 : toL2.{u} (eH.{u} n 1 1) = pp1 n * PowerSeries.X ^ 2 := by
    rw [toL2_eH]
    simp only [E0Mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg,
      map_mul (toL2.{u}) (kToH _ ^ 2), map_pow, toL2_w, toL2_kToH, pp1, tPS]
    ring
  simp only [mapL2, w1P, uP, vP, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
    h01, h11, etaL2]
  ring

private lemma toL2_halfH : 2 * toL2.{u} halfH = 1 := by
  have := congr_arg toL2.{u} two_mul_halfH
  rwa [map_mul, map_ofNat, map_one] at this

private lemma mapL2_hP : ∀ n : ℕ, mapL2.{u} (hP.{u} n) = MvPolynomial.C J2 * (etaL2.{u} n) ^ (3 ^ n)
  | 0 => by
    have hc : qq0.{u} 0 + toL2.{u} h0H * PowerSeries.X ^ 2 = J2 := by
      have h1 : tPS.{u} (alK (tn 0)) = toL2.{u} halfH := by
        rw [halfH, toL2_kToH, tPS]; simp [alK, tn_zero]
      have h2 := toL2_halfH.{u}
      simp only [qq0, h0H, map_add, map_sub, toL2_xH, toL2_yH, h1, tn_zero]
      rw [tn_zero] at h1
      rw [show tPS (1 : K5.{u}) = 1 by simp [tPS], h1]
      linear_combination PowerSeries.X ^ 2 * h2 + (PowerSeries.X ^ 3 - PowerSeries.X ^ 2 + PowerSeries.X - 1) * J2_mul.{u}
    rw [hP, map_add, map_mul, mapL2_C, mapL2_w0P, mapL2_w1P, ← hc, map_add, map_mul]
    ring
  | n + 1 => by
    change mapL2 (phiP.{u} n (hP.{u} n)) = _
    have hcomp : mapL2.{u}.comp (phiP.{u} n).toRingHom =
        (MvPolynomial.eval₂Hom MvPolynomial.C
          ![mapL2.{u} (p0P.{u} n), mapL2.{u} (p1P.{u} n)]).comp mapL2.{u} := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [mapL2, phiP]
      · intro i; fin_cases i <;> simp [mapL2, phiP]
    have hval := RingHom.congr_fun hcomp (hP.{u} n)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hval
    have h2 := toL2_halfH.{u}
    have hal : tPS.{u} (alK (tn (n + 1))) = toL2.{u} halfH * tPS (tn (n + 1)) ^ 2 := by
      linear_combination (toL2.{u} halfH) * tPS_al.{u} (n + 1) - tPS (alK (tn (n + 1))) * h2
    have hal' : tPS.{u} (alK (tn n)) = 9 * tPS (alK (tn (n + 1))) := by
      rw [show (9 : PowerSeries K5.{u}) = tPS 9 from (map_ofNat PowerSeries.C 9).symm, tPS, tPS, tPS, ← map_mul]
      congr 1
      rw [← tn_succ]; simp only [alK]; ring
    have htn : tPS.{u} (tn n) = 3 * tPS (tn (n + 1)) := by
      rw [show (3 : PowerSeries K5.{u}) = tPS 3 from (map_ofNat PowerSeries.C 3).symm, tPS, tPS, tPS, ← map_mul, tn_succ]
    have hp1 : mapL2.{u} (p1P.{u} n) = MvPolynomial.C (PowerSeries.X ^ 2) * (etaL2.{u} (n + 1)) ^ 3 := by
      have hc : toL2.{u} (aH n) * qq0 (n + 1) ^ 2 * PowerSeries.X ^ 2 + toL2.{u} (bH n) * PowerSeries.X ^ 6
          = PowerSeries.X ^ 2 := by
        simp only [aH, bH, qq0, map_zero, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat, toL2_kToH,
          toL2_xH, hal]
        simp only [tPS]
        generalize toL2.{u} halfH = z at *
        generalize PowerSeries.C (tn.{u} (n + 1)) = m
        generalize PowerSeries.X (R := K5.{u}) = x
        linear_combination (m^2*x^4*(m^4*x^4*z + m^3*x^3*z - m^3*x^3 + m*x + 1)) * h2
      simp only [p1P, map_add, map_mul, map_pow, mapL2_C, mapL2_w0P, mapL2_w1P]
      have hc' := congr_arg (MvPolynomial.C (σ := Fin 2)) hc
      simp only [map_add, map_mul, map_pow] at hc'
      linear_combination (etaL2.{u} (n + 1)) ^ 3 * hc'
    have hp0 : mapL2.{u} (p0P.{u} n) = MvPolynomial.C (qq0 n) * (etaL2.{u} (n + 1)) ^ 3 := by
      have hc : qq0.{u} (n + 1) ^ 3 + toL2.{u} (sH n) * PowerSeries.X ^ 2 = qq0 n := by
        simp only [sH, qq0, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, toL2_kToH,
          toL2_xH, hal', htn, hal]
        simp only [tPS]
        generalize toL2.{u} halfH = z at *
        generalize PowerSeries.C (tn.{u} (n + 1)) = m
        generalize PowerSeries.X (R := K5.{u}) = x
        linear_combination (-3*m^2*x^2*(m^2*x^2*z + m*x + 1)) * h2
      rw [p0P, map_add, map_mul, map_pow, mapL2_C, mapL2_w0P, hp1]
      have hc' := congr_arg (MvPolynomial.C (σ := Fin 2)) hc
      simp only [map_add, map_mul, map_pow] at hc' ⊢
      linear_combination (etaL2.{u} (n + 1)) ^ 3 * hc'
    have hev_eta : MvPolynomial.eval₂Hom MvPolynomial.C
        ![mapL2.{u} (p0P.{u} n), mapL2.{u} (p1P.{u} n)] (etaL2.{u} n) = (etaL2.{u} (n + 1)) ^ 3 := by
      have hC1 := congr_arg (MvPolynomial.C (σ := Fin 2)) (pp_qq.{u} n)
      simp only [map_add, map_mul, map_one] at hC1
      rw [etaL2, map_add, map_mul, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, hp0, hp1]
      linear_combination (etaL2.{u} (n + 1)) ^ 3 * hC1
    rw [hval, mapL2_hP n, map_mul, map_pow, hev_eta, MvPolynomial.eval₂Hom_C, ← pow_mul, ← pow_succ']

private noncomputable def q0x (n : ℕ) : H_S.{u} :=
  1 - kToH (tn.{u} n) * xH + kToH (alK (tn.{u} n)) * xH ^ 2

private lemma toL2_q0x (n : ℕ) : toL2.{u} (q0x n) = qq0 n := by
  simp [q0x, qq0, tPS, toL2_kToH, toL2_xH]

private noncomputable def dH (n : ℕ) : H_S.{u} :=
  yH * (1 + xH) * Polynomial.eval₂ kToH xH (polyQ.{u} n)

private noncomputable def ev1P : P2H.{u} →ₐ[H_S.{u}] H_S.{u} :=
  MvPolynomial.aeval ![1, 0]

private noncomputable def ev2P (n : ℕ) : P2H.{u} →ₐ[H_S.{u}] H_S.{u} :=
  MvPolynomial.aeval ![q0x.{u} n, xH ^ 2]

private noncomputable def psiH (n : ℕ) : P2H.{u} →ₗ[H_S.{u}] H_S.{u} :=
  ev1P.toLinearMap + (dH.{u} n) • (ev2P n).toLinearMap

private lemma psiH_hP_isUnit (n : ℕ) : IsUnit (psiH.{u} n (hP.{u} n)) := by
  have hev1_L1 : toL1.{u} (ev1P (hP.{u} n)) = 1 := by
    have hc : toL1.{u}.comp ev1P.toRingHom =
        (MvPolynomial.eval₂Hom (RingHom.id _) ![1, 0]).comp mapL1.{u} := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ev1P, mapL1]
      · intro i; fin_cases i <;> simp [ev1P, mapL1]
    have hv := RingHom.congr_fun hc (hP.{u} n)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hv
    rw [hv, mapL1_hP, map_pow]
    simp
  have hev1_L2 : toL2.{u} (ev1P (hP.{u} n)) = J2 * (pp0 n) ^ (3 ^ n) := by
    have hc : toL2.{u}.comp ev1P.toRingHom =
        (MvPolynomial.eval₂Hom (RingHom.id _) ![1, 0]).comp mapL2.{u} := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ev1P, mapL2]
      · intro i; fin_cases i <;> simp [ev1P, mapL2]
    have hv := RingHom.congr_fun hc (hP.{u} n)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hv
    rw [hv, mapL2_hP, map_mul, map_pow]
    simp [etaL2]
  have hev2_L2 : toL2.{u} (ev2P n (hP.{u} n)) = J2 := by
    have hc : toL2.{u}.comp (ev2P n).toRingHom =
        (MvPolynomial.eval₂Hom (RingHom.id _)
          ![qq0 n, PowerSeries.X ^ 2]).comp mapL2.{u} := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ev2P, mapL2]
      · intro i; fin_cases i <;> simp [ev2P, mapL2, toL2_q0x, toL2_xH]
    have hv := RingHom.congr_fun hc (hP.{u} n)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hv
    rw [hv, mapL2_hP, map_mul, map_pow]
    simp only [etaL2, map_add, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      RingHom.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [pp_qq, one_pow, mul_one]
  have hpolyQ_L2 : toL2.{u} (Polynomial.eval₂ kToH xH (polyQ.{u} n)) = (polyQ.{u} n : PowerSeries K5.{u}) := by
    have hq : ∀ q : (K5.{u})[X], toL2.{u} (Polynomial.eval₂ kToH xH q) = (q : PowerSeries K5.{u}) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ => simp [Polynomial.eval₂_add, ih₁, ih₂]
      | monomial k c =>
        rw [Polynomial.eval₂_monomial, map_mul, map_pow, toL2_kToH, toL2_xH,
          ← Polynomial.C_mul_X_pow_eq_monomial]
        simp
    exact hq (polyQ n)
  apply isUnit_of_toL1_toL2
  · simp only [psiH, LinearMap.add_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
      smul_eq_mul, map_add, map_mul, hev1_L1, dH, toL1_yH, zero_mul, add_zero]
  · have hspec := congr_arg (fun p : (K5.{u})[X] => (p : PowerSeries K5.{u})) (polyQ_spec.{u} n)
    simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
      Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C] at hspec
    simp only [psiH, LinearMap.add_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
      smul_eq_mul, map_add, map_mul, hev1_L2, hev2_L2, dH, toL2_yH, hpolyQ_L2, map_pow, map_one, toL2_xH]
    simp only [pp0, tPS]
    linear_combination (-J2.{u}) * hspec + (1 + PowerSeries.X ^ 2 * (polyQ.{u} n : PowerSeries K5.{u}) * J2) * J2_mul.{u}

private noncomputable def w0S (n : ℕ) : S_alg.{u} n := ⟨w0P.{u} n, w0P_mem n⟩
private noncomputable def w1S (n : ℕ) : S_alg.{u} n := ⟨w1P.{u} n, w1P_mem n⟩

private lemma S_alg_hom_ext (n : ℕ) {B : Type u} [CommRing B] [Algebra H_S.{u} B]
    {f g : S_alg.{u} n →ₐ[H_S.{u}] B}
    (h0 : f (w0S.{u} n) = g (w0S.{u} n)) (h1 : f (w1S.{u} n) = g (w1S.{u} n)) : f = g := by
  apply AlgHom.ext
  intro ⟨x, hx⟩
  have hle : S_alg.{u} n ≤ (AlgHom.equalizer f g).map (S_alg.{u} n).val := by
    dsimp only [S_alg]
    rw [Algebra.adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact ⟨w0S n, h0, rfl⟩
    · exact ⟨w1S n, h1, rfl⟩
  obtain ⟨⟨y, hy⟩, heq, hyx⟩ := hle hx
  have hsub : (⟨y, hy⟩ : S_alg.{u} n) = ⟨x, hx⟩ := Subtype.ext hyx
  rwa [← hsub]

private lemma A_cov_hom_ext (n : ℕ) {B : Type u} [CommRing B] [Algebra H_S.{u} B]
    {f g : A_cov.{u} n →ₐ[H_S.{u}] B}
    (h0 : f (mkA.{u} n (w0S.{u} n)) = g (mkA.{u} n (w0S.{u} n)))
    (h1 : f (mkA.{u} n (w1S.{u} n)) = g (mkA.{u} n (w1S.{u} n))) : f = g := by
  have hc : f.comp (mkA.{u} n) = g.comp (mkA.{u} n) := S_alg_hom_ext n h0 h1
  exact algHom_ext_A n fun x => AlgHom.congr_fun hc x

private lemma sigmaA_w0 (n : ℕ) :
    sigmaA.{u} n (mkA.{u} n (w0S.{u} n)) = kToH (zeta.{u} n) • mkA.{u} n (w0S.{u} n) := by
  rw [sigmaA_mkA]
  have hs : sigmaS (zeta.{u} n) n (w0S.{u} n) = kToH (zeta.{u} n) • w0S.{u} n := by
    apply Subtype.ext
    rw [Subalgebra.coe_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact scaleP_w0 (zeta.{u} n) n
  rw [hs, map_smul]

private lemma sigmaA_w1 (n : ℕ) :
    sigmaA.{u} n (mkA.{u} n (w1S.{u} n)) = kToH (zeta.{u} n) • mkA.{u} n (w1S.{u} n) := by
  rw [sigmaA_mkA]
  have hs : sigmaS (zeta.{u} n) n (w1S.{u} n) = kToH (zeta.{u} n) • w1S.{u} n := by
    apply Subtype.ext
    rw [Subalgebra.coe_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact scaleP_w1 (zeta.{u} n) n
  rw [hs, map_smul]

private lemma sigmaA_pow_w0 (n k : ℕ) :
    ((sigmaA.{u} n) ^ k) (mkA.{u} n (w0S.{u} n)) =
      (kToH (zeta.{u} n) ^ k) • mkA.{u} n (w0S.{u} n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_smul, sigmaA_w0, smul_smul, ← pow_succ]

private lemma sigmaA_pow_w1 (n k : ℕ) :
    ((sigmaA.{u} n) ^ k) (mkA.{u} n (w1S.{u} n)) =
      (kToH (zeta.{u} n) ^ k) • mkA.{u} n (w1S.{u} n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_smul, sigmaA_w1, smul_smul, ← pow_succ]

private lemma sigmaA_pow_three_pow (n : ℕ) : (sigmaA.{u} n) ^ (3 ^ n) = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply A_cov_hom_ext n
  · change ((sigmaA.{u} n) ^ (3 ^ n)) (mkA.{u} n (w0S.{u} n)) = mkA.{u} n (w0S.{u} n)
    rw [sigmaA_pow_w0, ← map_pow, zeta_pow_three_pow, map_one, one_smul]
  · change ((sigmaA.{u} n) ^ (3 ^ n)) (mkA.{u} n (w1S.{u} n)) = mkA.{u} n (w1S.{u} n)
    rw [sigmaA_pow_w1, ← map_pow, zeta_pow_three_pow, map_one, one_smul]

private lemma eval₂_hP_scale {R : Type u} [CommRing R] (g : H_S.{u} →+* R) (a b t : R) :
    ∀ n : ℕ, MvPolynomial.eval₂ g ![a * t, b * t] (hP.{u} n) =
      MvPolynomial.eval₂ g ![a, b] (hP.{u} n) * t ^ (3 ^ n)
  | 0 => by
    simp only [hP, w0P, w1P, uP, vP, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      pow_zero, pow_one]
    ring
  | n + 1 => by
    change MvPolynomial.eval₂ g ![a * t, b * t] (phiP.{u} n (hP.{u} n)) = _
    have hcomp : ∀ u v : R,
        (MvPolynomial.eval₂Hom g ![u, v]).comp (phiP.{u} n).toRingHom =
        MvPolynomial.eval₂Hom g ![MvPolynomial.eval₂ g ![u, v] (p0P.{u} n),
          MvPolynomial.eval₂ g ![u, v] (p1P.{u} n)] := by
      intro u v
      apply MvPolynomial.ringHom_ext
      · intro r; simp [phiP]
      · intro i; fin_cases i <;> simp [phiP]
    have hw0 : ∀ m, MvPolynomial.eval₂ g ![a * t, b * t] (w0P.{u} m) =
        MvPolynomial.eval₂ g ![a, b] (w0P.{u} m) * t := by
      intro m; simp [w0P, uP, vP]; ring
    have hw1 : ∀ m, MvPolynomial.eval₂ g ![a * t, b * t] (w1P.{u} m) =
        MvPolynomial.eval₂ g ![a, b] (w1P.{u} m) * t := by
      intro m; simp [w1P, uP, vP]; ring
    have hp0 : MvPolynomial.eval₂ g ![a * t, b * t] (p0P.{u} n) =
        MvPolynomial.eval₂ g ![a, b] (p0P.{u} n) * t ^ 3 := by
      simp only [p0P, MvPolynomial.eval₂_add, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_C, hw0, hw1, p1P]
      ring
    have hp1 : MvPolynomial.eval₂ g ![a * t, b * t] (p1P.{u} n) =
        MvPolynomial.eval₂ g ![a, b] (p1P.{u} n) * t ^ 3 := by
      simp only [p1P, MvPolynomial.eval₂_add, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_C, hw0, hw1, p1P]
      ring
    have hL := RingHom.congr_fun (hcomp (a * t) (b * t)) (hP.{u} n)
    have hR := RingHom.congr_fun (hcomp a b) (hP.{u} n)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.coe_eval₂Hom] at hL hR
    rw [hL, hp0, hp1, eval₂_hP_scale g _ _ (t ^ 3) n, ← hR, ← pow_mul, ← pow_succ']
    rfl

private lemma eval₂_hP_eq_of_isUnit_e00 (n : ℕ) {R : Type u} [CommRing R] [Algebra H_S.{u} R]
    (hu : IsUnit (algebraMap H_S.{u} R (eH.{u} n 0 0))) (a b : R) :
    let u0 : R := ↑hu.unit⁻¹
    MvPolynomial.eval₂ (algebraMap H_S.{u} R) ![a, b] (hP.{u} n) =
      MvPolynomial.eval₂ (algebraMap H_S.{u} R) ![u0, 0] (hP.{u} n) *
        (MvPolynomial.eval₂ (algebraMap H_S.{u} R) ![a, b] (w0P.{u} n)) ^ (3 ^ n) := by
  intro u0
  set g := algebraMap H_S.{u} R
  set α := MvPolynomial.eval₂ g ![a, b] (w0P.{u} n)
  have hu0 : u0 * g (eH.{u} n 0 0) = 1 := by
    change (↑hu.unit⁻¹ : R) * (hu.unit : R) = 1
    exact Units.inv_mul hu.unit
  have heq_S : ((MvPolynomial.aeval ![a, b] : P2H.{u} →ₐ[H_S.{u}] R).comp (S_alg.{u} n).val) =
      ((MvPolynomial.aeval ![u0 * α, 0] : P2H.{u} →ₐ[H_S.{u}] R).comp (S_alg.{u} n).val) := by
    apply S_alg_hom_ext n
    · simp only [AlgHom.comp_apply, Subalgebra.val_apply, MvPolynomial.aeval_def]
      change α = MvPolynomial.eval₂ g ![u0 * α, 0] (w0P.{u} n)
      simp only [w0P, uP, vP, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, add_zero]
      linear_combination -α * hu0
    · simp only [AlgHom.comp_apply, Subalgebra.val_apply, MvPolynomial.aeval_def]
      change MvPolynomial.eval₂ g ![a, b] (w1P.{u} n) = MvPolynomial.eval₂ g ![u0 * α, 0] (w1P.{u} n)
      have hrel := congr_arg (MvPolynomial.eval₂ g ![a, b]) (w0_w1_rel0.{u} n)
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C] at hrel
      have hrhs : MvPolynomial.eval₂ g ![u0 * α, 0] (w1P.{u} n) = g (eH.{u} n 0 1) * (u0 * α) := by
        simp [w1P, uP, vP]
      rw [hrhs]
      change g (eH.{u} n 0 1) * α = g (eH.{u} n 0 0) * MvPolynomial.eval₂ g ![a, b] (w1P.{u} n) at hrel
      linear_combination -(MvPolynomial.eval₂ g ![a, b] (w1P.{u} n)) * hu0 - u0 * hrel
  have hval := AlgHom.congr_fun heq_S (hS.{u} n)
  simp only [AlgHom.comp_apply, Subalgebra.val_apply, hS, MvPolynomial.aeval_def] at hval
  rw [hval]
  have h0 : (0 : R) = 0 * α := (zero_mul α).symm
  rw [show ![u0 * α, (0 : R)] = ![u0 * α, 0 * α] by simp]
  exact eval₂_hP_scale g u0 0 α n

private lemma eval₂_hP_eq_of_isUnit_e11 (n : ℕ) {R : Type u} [CommRing R] [Algebra H_S.{u} R]
    (hu : IsUnit (algebraMap H_S.{u} R (eH.{u} n 1 1))) (a b : R) :
    let u1 : R := ↑hu.unit⁻¹
    MvPolynomial.eval₂ (algebraMap H_S.{u} R) ![a, b] (hP.{u} n) =
      MvPolynomial.eval₂ (algebraMap H_S.{u} R) ![0, u1] (hP.{u} n) *
        (MvPolynomial.eval₂ (algebraMap H_S.{u} R) ![a, b] (w1P.{u} n)) ^ (3 ^ n) := by
  intro u1
  set g := algebraMap H_S.{u} R
  set β := MvPolynomial.eval₂ g ![a, b] (w1P.{u} n)
  have hu1 : u1 * g (eH.{u} n 1 1) = 1 := by
    change (↑hu.unit⁻¹ : R) * (hu.unit : R) = 1
    exact Units.inv_mul hu.unit
  have heq_S : ((MvPolynomial.aeval ![a, b] : P2H.{u} →ₐ[H_S.{u}] R).comp (S_alg.{u} n).val) =
      ((MvPolynomial.aeval ![0, u1 * β] : P2H.{u} →ₐ[H_S.{u}] R).comp (S_alg.{u} n).val) := by
    apply S_alg_hom_ext n
    · simp only [AlgHom.comp_apply, Subalgebra.val_apply, MvPolynomial.aeval_def]
      change MvPolynomial.eval₂ g ![a, b] (w0P.{u} n) = MvPolynomial.eval₂ g ![0, u1 * β] (w0P.{u} n)
      have hrel := congr_arg (MvPolynomial.eval₂ g ![a, b]) (w0_w1_rel1.{u} n)
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C] at hrel
      have hrhs : MvPolynomial.eval₂ g ![0, u1 * β] (w0P.{u} n) = g (eH.{u} n 1 0) * (u1 * β) := by
        simp [w0P, uP, vP]
      rw [hrhs]
      change g (eH.{u} n 1 1) * MvPolynomial.eval₂ g ![a, b] (w0P.{u} n) = g (eH.{u} n 1 0) * β at hrel
      linear_combination -(MvPolynomial.eval₂ g ![a, b] (w0P.{u} n)) * hu1 + u1 * hrel
    · simp only [AlgHom.comp_apply, Subalgebra.val_apply, MvPolynomial.aeval_def]
      change β = MvPolynomial.eval₂ g ![0, u1 * β] (w1P.{u} n)
      simp only [w1P, uP, vP, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_add]
      linear_combination -β * hu1
  have hval := AlgHom.congr_fun heq_S (hS.{u} n)
  simp only [AlgHom.comp_apply, Subalgebra.val_apply, hS, MvPolynomial.aeval_def] at hval
  rw [hval]
  rw [show ![(0 : R), u1 * β] = ![0 * β, u1 * β] by simp]
  exact eval₂_hP_scale g 0 u1 β n

private noncomputable def d0R (n : ℕ) {R : Type u} [CommRing R] [Algebra H_S.{u} R]
    (hu : IsUnit (algebraMap H_S.{u} R (eH.{u} n 0 0))) : R :=
  MvPolynomial.eval₂ (algebraMap H_S.{u} R) ![↑hu.unit⁻¹, 0] (hP.{u} n)

private lemma d0R_isUnit (n : ℕ) {R : Type u} [CommRing R] [Algebra H_S.{u} R]
    (hu : IsUnit (algebraMap H_S.{u} R (eH.{u} n 0 0))) : IsUnit (d0R n hu) := by
  set g := algebraMap H_S.{u} R
  have h1 : g (ev1P (hP.{u} n)) = MvPolynomial.eval₂ g ![1, 0] (hP.{u} n) := by
    have hc : g.comp ev1P.toRingHom = MvPolynomial.eval₂Hom g ![1, 0] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ev1P]
      · intro i; fin_cases i <;> simp [ev1P]
    simpa using RingHom.congr_fun hc (hP.{u} n)
  let b2 : R := g (q0x.{u} n)
  let c2 : R := g (xH.{u} ^ 2)
  have h2 : g (ev2P n (hP.{u} n)) = MvPolynomial.eval₂ g ![b2, c2] (hP.{u} n) := by
    have hc : g.comp (ev2P n).toRingHom = MvPolynomial.eval₂Hom g ![b2, c2] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ev2P]
      · intro i; fin_cases i <;> simp [ev2P, b2, c2]
    simpa using RingHom.congr_fun hc (hP.{u} n)
  have hpsi : g (psiH.{u} n (hP.{u} n)) = d0R n hu *
      ((MvPolynomial.eval₂ g ![1, 0] (w0P.{u} n)) ^ (3 ^ n) +
        g (dH.{u} n) *
          (MvPolynomial.eval₂ g ![b2, c2] (w0P.{u} n)) ^ (3 ^ n)) := by
    have he1 := eval₂_hP_eq_of_isUnit_e00 n hu 1 0
    have he2 := eval₂_hP_eq_of_isUnit_e00 n hu b2 c2
    simp only [psiH, LinearMap.add_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
      smul_eq_mul, map_add, map_mul, h1, h2]
    dsimp [g, d0R]
    rw [he1, he2]
    ring
  have hunit : IsUnit (g (psiH.{u} n (hP.{u} n))) := (psiH_hP_isUnit.{u} n).map g
  rw [hpsi] at hunit
  exact isUnit_of_mul_isUnit_left hunit

private noncomputable def d1R (n : ℕ) {R : Type u} [CommRing R] [Algebra H_S.{u} R]
    (hu : IsUnit (algebraMap H_S.{u} R (eH.{u} n 1 1))) : R :=
  MvPolynomial.eval₂ (algebraMap H_S.{u} R) ![0, ↑hu.unit⁻¹] (hP.{u} n)

private lemma d1R_isUnit (n : ℕ) {R : Type u} [CommRing R] [Algebra H_S.{u} R]
    (hu : IsUnit (algebraMap H_S.{u} R (eH.{u} n 1 1))) : IsUnit (d1R n hu) := by
  set g := algebraMap H_S.{u} R
  have h1 : g (ev1P (hP.{u} n)) = MvPolynomial.eval₂ g ![1, 0] (hP.{u} n) := by
    have hc : g.comp ev1P.toRingHom = MvPolynomial.eval₂Hom g ![1, 0] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ev1P]
      · intro i; fin_cases i <;> simp [ev1P]
    simpa using RingHom.congr_fun hc (hP.{u} n)
  let b2 : R := g (q0x.{u} n)
  let c2 : R := g (xH.{u} ^ 2)
  have h2 : g (ev2P n (hP.{u} n)) = MvPolynomial.eval₂ g ![b2, c2] (hP.{u} n) := by
    have hc : g.comp (ev2P n).toRingHom = MvPolynomial.eval₂Hom g ![b2, c2] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ev2P]
      · intro i; fin_cases i <;> simp [ev2P, b2, c2]
    simpa using RingHom.congr_fun hc (hP.{u} n)
  have hpsi : g (psiH.{u} n (hP.{u} n)) = d1R n hu *
      ((MvPolynomial.eval₂ g ![1, 0] (w1P.{u} n)) ^ (3 ^ n) +
        g (dH.{u} n) *
          (MvPolynomial.eval₂ g ![b2, c2] (w1P.{u} n)) ^ (3 ^ n)) := by
    have he1 := eval₂_hP_eq_of_isUnit_e11 n hu 1 0
    have he2 := eval₂_hP_eq_of_isUnit_e11 n hu b2 c2
    simp only [psiH, LinearMap.add_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
      smul_eq_mul, map_add, map_mul, h1, h2]
    dsimp [g, d1R]
    rw [he1, he2]
    ring
  have hunit : IsUnit (g (psiH.{u} n (hP.{u} n))) := (psiH_hP_isUnit.{u} n).map g
  rw [hpsi] at hunit
  exact isUnit_of_mul_isUnit_left hunit

private noncomputable def v0R (n : ℕ) {R : Type u} [CommRing R] [Algebra H_S.{u} R]
    (hu : IsUnit (algebraMap H_S.{u} R (eH.{u} n 0 0))) : Rˣ :=
  ((d0R_isUnit n hu).unit)⁻¹

private noncomputable def v1R (n : ℕ) {R : Type u} [CommRing R] [Algebra H_S.{u} R]
    (hu : IsUnit (algebraMap H_S.{u} R (eH.{u} n 1 1))) : Rˣ :=
  ((d1R_isUnit n hu).unit)⁻¹

open scoped TensorProduct

private noncomputable def A_cov_baseChange0 (n : ℕ) (R : Type u) [CommRing R] [Algebra H_S.{u} R]
    (hu : IsUnit (algebraMap H_S.{u} R (eH.{u} n 0 0))) :
    R ⊗[H_S.{u}] A_cov.{u} n ≃ₐ[R]
      AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v0R n hu : R)) := by
  set g := algebraMap H_S.{u} R
  set u0 : R := ↑hu.unit⁻¹
  set v0 : R := (v0R n hu : R)
  set fP : R[X] := Polynomial.X ^ (3 ^ n) - Polynomial.C v0
  have hu0 : g (eH.{u} n 0 0) * u0 = 1 := Units.mul_inv hu.unit
  have hdv : d0R n hu * v0 = 1 := Units.mul_inv (d0R_isUnit n hu).unit
  let polyMap : P2H.{u} →ₐ[H_S.{u}] R[X] :=
    MvPolynomial.aeval ![Polynomial.C u0 * Polynomial.X, (0 : R[X])]
  have hpoly_w0 : polyMap (w0P.{u} n) = Polynomial.X := by
    simp only [polyMap, w0P, uP, vP, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
    change Polynomial.C (g (eH.{u} n 0 0)) * (Polynomial.C u0 * Polynomial.X) = Polynomial.X
    rw [← mul_assoc, ← map_mul, hu0, map_one, one_mul]
  have hpoly_w1 : polyMap (w1P.{u} n) = Polynomial.C (g (eH.{u} n 0 1) * u0) * Polynomial.X := by
    simp only [polyMap, w1P, uP, vP, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
    change Polynomial.C (g (eH.{u} n 0 1)) * (Polynomial.C u0 * Polynomial.X) = _
    rw [← mul_assoc, ← map_mul]
  have hpoly_hP : polyMap (hP.{u} n) = Polynomial.C (d0R n hu) * Polynomial.X ^ (3 ^ n) := by
    change MvPolynomial.eval₂ (Polynomial.C.comp g) ![Polynomial.C u0 * Polynomial.X, 0] (hP.{u} n) = _
    rw [show ![Polynomial.C u0 * Polynomial.X, (0 : R[X])] =
        ![Polynomial.C u0 * Polynomial.X, 0 * Polynomial.X] by simp]
    rw [eval₂_hP_scale (Polynomial.C.comp g) (Polynomial.C u0) 0 Polynomial.X n]
    congr 1
    have hc : (Polynomial.C.comp g) = Polynomial.C.comp g := rfl
    have hmap : MvPolynomial.eval₂ (Polynomial.C.comp g) ![Polynomial.C u0, 0] (hP.{u} n) =
        Polynomial.C (d0R n hu) := by
      have hring : Polynomial.C.comp (MvPolynomial.eval₂Hom g ![u0, 0]) =
          MvPolynomial.eval₂Hom (Polynomial.C.comp g) ![Polynomial.C u0, 0] := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro i; fin_cases i <;> simp
      have hv := (RingHom.congr_fun hring (hP.{u} n)).symm
      simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom] at hv
      exact hv
    exact hmap
  let fwdA : A_cov.{u} n →ₐ[H_S.{u}] AdjoinRoot fP :=
    liftA n (((AdjoinRoot.mkₐ fP).restrictScalars H_S.{u}).comp
      (polyMap.comp (S_alg.{u} n).val)) (by
      change AdjoinRoot.mk fP (polyMap (hP.{u} n)) = 1
      rw [hpoly_hP, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      have hroot : (AdjoinRoot.root fP) ^ (3 ^ n) = AdjoinRoot.of fP v0 := by
        have hz := AdjoinRoot.eval₂_root fP
        simp only [fP, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hz
        exact sub_eq_zero.mp hz
      rw [hroot, ← map_mul, hdv, map_one])
  let fwd : R ⊗[H_S.{u}] A_cov.{u} n →ₐ[R] AdjoinRoot fP :=
    Algebra.TensorProduct.lift (Algebra.ofId R (AdjoinRoot fP)) fwdA (fun _ _ => mul_comm _ _)
  let t0 : R ⊗[H_S.{u}] A_cov.{u} n := 1 ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n)
  have hrel_tens : ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n)) = (g (eH.{u} n 0 1) * u0) • t0 := by
    have hr := congr_arg (mkA.{u} n) (Subtype.ext (by
      rw [Subalgebra.coe_smul, Subalgebra.coe_smul, Algebra.smul_def, Algebra.smul_def]
      exact w0_w1_rel0.{u} n) :
      (eH.{u} n 0 1) • w0S.{u} n = (eH.{u} n 0 0) • w1S.{u} n)
    rw [map_smul, map_smul] at hr
    have h1 : (g (eH.{u} n 0 0)) • ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n)) =
        (g (eH.{u} n 0 1)) • t0 := by
      calc (g (eH.{u} n 0 0)) • ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n))
          = (1 * g (eH.{u} n 0 0)) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm]
        _ = (1 : R) ⊗ₜ[H_S.{u}] ((eH.{u} n 0 0) • mkA.{u} n (w1S.{u} n)) := by
              rw [one_mul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        _ = (1 : R) ⊗ₜ[H_S.{u}] ((eH.{u} n 0 1) • mkA.{u} n (w0S.{u} n)) := by rw [hr]
        _ = (g (eH.{u} n 0 1)) • t0 := by
              rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
                TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    calc ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n))
        = (u0 * g (eH.{u} n 0 0)) • ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n)) := by
            rw [mul_comm, hu0, one_smul]
      _ = u0 • ((g (eH.{u} n 0 0)) • ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n))) := by
            rw [mul_smul]
      _ = u0 • ((g (eH.{u} n 0 1)) • t0) := by rw [h1]
      _ = (g (eH.{u} n 0 1) * u0) • t0 := by rw [smul_smul, mul_comm]
  have hev_eq : ((Polynomial.aeval t0).restrictScalars H_S.{u}).comp
      (polyMap.comp (S_alg.{u} n).val) =
      (Algebra.TensorProduct.includeRight (R := H_S.{u}) (A := R) (B := A_cov.{u} n)).comp
        (mkA.{u} n) := by
    apply S_alg_hom_ext n
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Subalgebra.val_apply,
        w0S, hpoly_w0, Polynomial.aeval_X]
      rfl
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Subalgebra.val_apply,
        w1S, hpoly_w1, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.TensorProduct.includeRight_apply]
      rw [← map_mul, ← Algebra.smul_def]
      exact hrel_tens.symm
  have ht0_pow : t0 ^ (3 ^ n) = algebraMap R (R ⊗[H_S.{u}] A_cov.{u} n) v0 := by
    have hv := AlgHom.congr_fun hev_eq (hS.{u} n)
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Subalgebra.val_apply, hS,
      hpoly_hP, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.TensorProduct.includeRight_apply] at hv
    change algebraMap R _ (d0R n hu) * t0 ^ (3 ^ n) = (1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (hS.{u} n) at hv
    rw [mkA_hS] at hv
    have hv1 : algebraMap R (R ⊗[H_S.{u}] A_cov.{u} n) (d0R n hu) * t0 ^ (3 ^ n) = 1 := hv
    calc t0 ^ (3 ^ n)
        = algebraMap R _ (v0 * d0R n hu) * t0 ^ (3 ^ n) := by
            rw [mul_comm v0 (d0R n hu), hdv, map_one, one_mul]
      _ = algebraMap R _ v0 * (algebraMap R _ (d0R n hu) * t0 ^ (3 ^ n)) := by
            rw [map_mul, mul_assoc]
      _ = algebraMap R _ v0 := by rw [hv1, mul_one]
  let bwd : AdjoinRoot fP →ₐ[R] R ⊗[H_S.{u}] A_cov.{u} n :=
    AdjoinRoot.liftAlgHom fP (Algebra.ofId R _) t0 (by
      simp only [fP, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
        AlgHom.coe_toRingHom, Algebra.ofId_apply, ht0_pow, sub_self])
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AdjoinRoot.algHom_ext'
    · ext
    · change fwd (bwd (AdjoinRoot.root fP)) = AdjoinRoot.root fP
      rw [show bwd (AdjoinRoot.root fP) = t0 from AdjoinRoot.liftAlgHom_root _ _ _ _]
      change (Algebra.ofId R (AdjoinRoot fP) 1) * fwdA (mkA.{u} n (w0S.{u} n)) = AdjoinRoot.root fP
      rw [map_one, one_mul]
      change AdjoinRoot.mk fP (polyMap (w0P.{u} n)) = AdjoinRoot.root fP
      rw [hpoly_w0]
      exact AdjoinRoot.mk_X
  · apply Algebra.TensorProduct.ext'
    intro r a
    have ha : ∀ x : A_cov.{u} n,
        bwd (fwd ((1 : R) ⊗ₜ[H_S.{u}] x)) = (1 : R) ⊗ₜ[H_S.{u}] x := by
      have hcomp_eq : ((bwd.restrictScalars H_S.{u}).comp fwdA) =
          Algebra.TensorProduct.includeRight (R := H_S.{u}) (A := R) (B := A_cov.{u} n) := by
        apply A_cov_hom_ext n
        · change bwd (AdjoinRoot.mk fP (polyMap (w0P.{u} n))) = t0
          rw [hpoly_w0, AdjoinRoot.mk_X]
          exact AdjoinRoot.liftAlgHom_root _ _ _ _
        · change bwd (AdjoinRoot.mk fP (polyMap (w1P.{u} n))) = (1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n)
          rw [hpoly_w1, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul]
          rw [AdjoinRoot.liftAlgHom_of, AdjoinRoot.liftAlgHom_root, Algebra.ofId_apply,
            ← Algebra.smul_def]
          exact hrel_tens.symm
      intro x
      have hx := AlgHom.congr_fun hcomp_eq x
      change bwd (Algebra.ofId R (AdjoinRoot fP) 1 * fwdA x) = (1 : R) ⊗ₜ[H_S.{u}] x
      rw [map_one, one_mul]
      exact hx
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    have hsm : r ⊗ₜ[H_S.{u}] a = r • ((1 : R) ⊗ₜ[H_S.{u}] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsm, map_smul, map_smul, ha a]

private noncomputable def A_cov_baseChange1 (n : ℕ) (R : Type u) [CommRing R] [Algebra H_S.{u} R]
    (hu : IsUnit (algebraMap H_S.{u} R (eH.{u} n 1 1))) :
    R ⊗[H_S.{u}] A_cov.{u} n ≃ₐ[R]
      AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v1R n hu : R)) := by
  set g := algebraMap H_S.{u} R
  set u1 : R := ↑hu.unit⁻¹
  set v1 : R := (v1R n hu : R)
  set fP : R[X] := Polynomial.X ^ (3 ^ n) - Polynomial.C v1
  have hu1 : g (eH.{u} n 1 1) * u1 = 1 := Units.mul_inv hu.unit
  have hdv : d1R n hu * v1 = 1 := Units.mul_inv (d1R_isUnit n hu).unit
  let polyMap : P2H.{u} →ₐ[H_S.{u}] R[X] :=
    MvPolynomial.aeval ![(0 : R[X]), Polynomial.C u1 * Polynomial.X]
  have hpoly_w1 : polyMap (w1P.{u} n) = Polynomial.X := by
    simp only [polyMap, w1P, uP, vP, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
    change Polynomial.C (g (eH.{u} n 1 1)) * (Polynomial.C u1 * Polynomial.X) = Polynomial.X
    rw [← mul_assoc, ← map_mul, hu1, map_one, one_mul]
  have hpoly_w0 : polyMap (w0P.{u} n) = Polynomial.C (g (eH.{u} n 1 0) * u1) * Polynomial.X := by
    simp only [polyMap, w0P, uP, vP, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
    change Polynomial.C (g (eH.{u} n 1 0)) * (Polynomial.C u1 * Polynomial.X) = _
    rw [← mul_assoc, ← map_mul]
  have hpoly_hP : polyMap (hP.{u} n) = Polynomial.C (d1R n hu) * Polynomial.X ^ (3 ^ n) := by
    change MvPolynomial.eval₂ (Polynomial.C.comp g) ![0, Polynomial.C u1 * Polynomial.X] (hP.{u} n) = _
    rw [show ![(0 : R[X]), Polynomial.C u1 * Polynomial.X] =
        ![0 * Polynomial.X, Polynomial.C u1 * Polynomial.X] by simp]
    rw [eval₂_hP_scale (Polynomial.C.comp g) 0 (Polynomial.C u1) Polynomial.X n]
    congr 1
    have hring : Polynomial.C.comp (MvPolynomial.eval₂Hom g ![0, u1]) =
        MvPolynomial.eval₂Hom (Polynomial.C.comp g) ![0, Polynomial.C u1] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; fin_cases i <;> simp
    have hv := (RingHom.congr_fun hring (hP.{u} n)).symm
    simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom] at hv
    exact hv
  let fwdA : A_cov.{u} n →ₐ[H_S.{u}] AdjoinRoot fP :=
    liftA n (((AdjoinRoot.mkₐ fP).restrictScalars H_S.{u}).comp
      (polyMap.comp (S_alg.{u} n).val)) (by
      change AdjoinRoot.mk fP (polyMap (hP.{u} n)) = 1
      rw [hpoly_hP, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      have hroot : (AdjoinRoot.root fP) ^ (3 ^ n) = AdjoinRoot.of fP v1 := by
        have hz := AdjoinRoot.eval₂_root fP
        simp only [fP, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hz
        exact sub_eq_zero.mp hz
      rw [hroot, ← map_mul, hdv, map_one])
  let fwd : R ⊗[H_S.{u}] A_cov.{u} n →ₐ[R] AdjoinRoot fP :=
    Algebra.TensorProduct.lift (Algebra.ofId R (AdjoinRoot fP)) fwdA (fun _ _ => mul_comm _ _)
  let t1 : R ⊗[H_S.{u}] A_cov.{u} n := 1 ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n)
  have hrel_tens : ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n)) = (g (eH.{u} n 1 0) * u1) • t1 := by
    have hr := congr_arg (mkA.{u} n) (Subtype.ext (by
      rw [Subalgebra.coe_smul, Subalgebra.coe_smul, Algebra.smul_def, Algebra.smul_def]
      exact w0_w1_rel1.{u} n) :
      (eH.{u} n 1 1) • w0S.{u} n = (eH.{u} n 1 0) • w1S.{u} n)
    rw [map_smul, map_smul] at hr
    have h1 : (g (eH.{u} n 1 1)) • ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n)) =
        (g (eH.{u} n 1 0)) • t1 := by
      calc (g (eH.{u} n 1 1)) • ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n))
          = (1 * g (eH.{u} n 1 1)) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm]
        _ = (1 : R) ⊗ₜ[H_S.{u}] ((eH.{u} n 1 1) • mkA.{u} n (w0S.{u} n)) := by
              rw [one_mul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        _ = (1 : R) ⊗ₜ[H_S.{u}] ((eH.{u} n 1 0) • mkA.{u} n (w1S.{u} n)) := by rw [hr]
        _ = (g (eH.{u} n 1 0)) • t1 := by
              rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
                TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    calc ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n))
        = (u1 * g (eH.{u} n 1 1)) • ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n)) := by
            rw [mul_comm, hu1, one_smul]
      _ = u1 • ((g (eH.{u} n 1 1)) • ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n))) := by
            rw [mul_smul]
      _ = u1 • ((g (eH.{u} n 1 0)) • t1) := by rw [h1]
      _ = (g (eH.{u} n 1 0) * u1) • t1 := by rw [smul_smul, mul_comm]
  have hev_eq : ((Polynomial.aeval t1).restrictScalars H_S.{u}).comp
      (polyMap.comp (S_alg.{u} n).val) =
      (Algebra.TensorProduct.includeRight (R := H_S.{u}) (A := R) (B := A_cov.{u} n)).comp
        (mkA.{u} n) := by
    apply S_alg_hom_ext n
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Subalgebra.val_apply,
        w0S, hpoly_w0, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.TensorProduct.includeRight_apply]
      rw [← map_mul, ← Algebra.smul_def]
      exact hrel_tens.symm
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Subalgebra.val_apply,
        w1S, hpoly_w1, Polynomial.aeval_X]
      rfl
  have ht1_pow : t1 ^ (3 ^ n) = algebraMap R (R ⊗[H_S.{u}] A_cov.{u} n) v1 := by
    have hv := AlgHom.congr_fun hev_eq (hS.{u} n)
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Subalgebra.val_apply, hS,
      hpoly_hP, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.TensorProduct.includeRight_apply] at hv
    change algebraMap R _ (d1R n hu) * t1 ^ (3 ^ n) = (1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (hS.{u} n) at hv
    rw [mkA_hS] at hv
    have hv1 : algebraMap R (R ⊗[H_S.{u}] A_cov.{u} n) (d1R n hu) * t1 ^ (3 ^ n) = 1 := hv
    calc t1 ^ (3 ^ n)
        = algebraMap R _ (v1 * d1R n hu) * t1 ^ (3 ^ n) := by
            rw [mul_comm v1 (d1R n hu), hdv, map_one, one_mul]
      _ = algebraMap R _ v1 * (algebraMap R _ (d1R n hu) * t1 ^ (3 ^ n)) := by
            rw [map_mul, mul_assoc]
      _ = algebraMap R _ v1 := by rw [hv1, mul_one]
  let bwd : AdjoinRoot fP →ₐ[R] R ⊗[H_S.{u}] A_cov.{u} n :=
    AdjoinRoot.liftAlgHom fP (Algebra.ofId R _) t1 (by
      simp only [fP, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
        AlgHom.coe_toRingHom, Algebra.ofId_apply, ht1_pow, sub_self])
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AdjoinRoot.algHom_ext'
    · ext
    · change fwd (bwd (AdjoinRoot.root fP)) = AdjoinRoot.root fP
      rw [show bwd (AdjoinRoot.root fP) = t1 from AdjoinRoot.liftAlgHom_root _ _ _ _]
      change (Algebra.ofId R (AdjoinRoot fP) 1) * fwdA (mkA.{u} n (w1S.{u} n)) = AdjoinRoot.root fP
      rw [map_one, one_mul]
      change AdjoinRoot.mk fP (polyMap (w1P.{u} n)) = AdjoinRoot.root fP
      rw [hpoly_w1]
      exact AdjoinRoot.mk_X
  · apply Algebra.TensorProduct.ext'
    intro r a
    have ha : ∀ x : A_cov.{u} n,
        bwd (fwd ((1 : R) ⊗ₜ[H_S.{u}] x)) = (1 : R) ⊗ₜ[H_S.{u}] x := by
      have hcomp_eq : ((bwd.restrictScalars H_S.{u}).comp fwdA) =
          Algebra.TensorProduct.includeRight (R := H_S.{u}) (A := R) (B := A_cov.{u} n) := by
        apply A_cov_hom_ext n
        · change bwd (AdjoinRoot.mk fP (polyMap (w0P.{u} n))) = (1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n)
          rw [hpoly_w0, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul]
          rw [AdjoinRoot.liftAlgHom_of, AdjoinRoot.liftAlgHom_root, Algebra.ofId_apply,
            ← Algebra.smul_def]
          exact hrel_tens.symm
        · change bwd (AdjoinRoot.mk fP (polyMap (w1P.{u} n))) = t1
          rw [hpoly_w1, AdjoinRoot.mk_X]
          exact AdjoinRoot.liftAlgHom_root _ _ _ _
      intro x
      have hx := AlgHom.congr_fun hcomp_eq x
      change bwd (Algebra.ofId R (AdjoinRoot fP) 1 * fwdA x) = (1 : R) ⊗ₜ[H_S.{u}] x
      rw [map_one, one_mul]
      exact hx
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    have hsm : r ⊗ₜ[H_S.{u}] a = r • ((1 : R) ⊗ₜ[H_S.{u}] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsm, map_smul, map_smul, ha a]

private noncomputable def sigmaAdjoin (n : ℕ) {R : Type u} [CommRing R] [Algebra H_S.{u} R]
    (v : Rˣ) :
    AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R)) ≃ₐ[R]
      AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R)) := by
  set fP : R[X] := Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R)
  set z : R := algebraMap H_S.{u} R (kToH (zeta.{u} n))
  set zi : R := algebraMap H_S.{u} R (kToH (↑((zetaUnit.{u} n)⁻¹) : K5.{u}))
  have hzz : z * zi = 1 := by
    dsimp [z, zi]
    rw [← map_mul, ← map_mul]
    have hm : zeta.{u} n * (↑((zetaUnit.{u} n)⁻¹) : K5.{u}) = 1 := (zetaUnit.{u} n).mul_inv
    rw [hm, map_one, map_one]
  have hzpow : z ^ (3 ^ n) = 1 := by
    dsimp [z]
    rw [← map_pow, ← map_pow, zeta_pow_three_pow, map_one, map_one]
  have hzipow : zi ^ (3 ^ n) = 1 := by
    have h1 : (z * zi) ^ (3 ^ n) = 1 := by rw [hzz, one_pow]
    rw [mul_pow, hzpow, one_mul] at h1
    exact h1
  have hroot : (AdjoinRoot.root fP) ^ (3 ^ n) = algebraMap R (AdjoinRoot fP) (v : R) := by
    have hz := AdjoinRoot.eval₂_root fP
    simp only [fP, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hz
    exact sub_eq_zero.mp hz
  let fwd : AdjoinRoot fP →ₐ[R] AdjoinRoot fP :=
    AdjoinRoot.liftAlgHom fP (Algebra.ofId R _) (z • AdjoinRoot.root fP) (by
      simp only [fP, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
        AlgHom.coe_toRingHom, Algebra.ofId_apply, _root_.smul_pow, hzpow, one_smul, hroot, sub_self])
  let bwd : AdjoinRoot fP →ₐ[R] AdjoinRoot fP :=
    AdjoinRoot.liftAlgHom fP (Algebra.ofId R _) (zi • AdjoinRoot.root fP) (by
      simp only [fP, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
        AlgHom.coe_toRingHom, Algebra.ofId_apply, _root_.smul_pow, hzipow, one_smul, hroot, sub_self])
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AdjoinRoot.algHom_ext'
    · ext
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, bwd, fwd, AdjoinRoot.liftAlgHom_root,
        map_smul, smul_smul, mul_comm zi z, hzz, one_smul]
  · apply AdjoinRoot.algHom_ext'
    · ext
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, bwd, fwd, AdjoinRoot.liftAlgHom_root,
        map_smul, smul_smul, hzz, one_smul]

private lemma sigmaAdjoin_root (n : ℕ) {R : Type u} [CommRing R] [Algebra H_S.{u} R] (v : Rˣ) :
    sigmaAdjoin n v (AdjoinRoot.root (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R))) =
      algebraMap H_S.{u} R (kToH (zeta.{u} n)) •
        AdjoinRoot.root (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R)) := by
  simp [sigmaAdjoin]

private lemma A_cov_baseChange0_sigma (n : ℕ) (R : Type u) [CommRing R] [Algebra H_S.{u} R]
    (hu : IsUnit (algebraMap H_S.{u} R (eH.{u} n 0 0))) (z : R ⊗[H_S.{u}] A_cov.{u} n) :
    A_cov_baseChange0 n R hu (Algebra.TensorProduct.map ((AlgHom.id R R).restrictScalars H_S.{u})
      (sigmaA.{u} n).toAlgHom z) =
      sigmaAdjoin n (v0R n hu) (A_cov_baseChange0 n R hu z) := by
  have h1 : ∀ x : A_cov.{u} n,
      A_cov_baseChange0 n R hu ((1 : R) ⊗ₜ[H_S.{u}] sigmaA.{u} n x) =
        sigmaAdjoin n (v0R n hu) (A_cov_baseChange0 n R hu ((1 : R) ⊗ₜ[H_S.{u}] x)) := by
    have hc : (((A_cov_baseChange0 n R hu).toAlgHom.restrictScalars H_S.{u}).comp
        ((Algebra.TensorProduct.includeRight (R := H_S.{u}) (A := R) (B := A_cov.{u} n)).comp
          (sigmaA.{u} n).toAlgHom)) =
        (((sigmaAdjoin n (v0R n hu)).toAlgHom.restrictScalars H_S.{u}).comp
          (((A_cov_baseChange0 n R hu).toAlgHom.restrictScalars H_S.{u}).comp
            (Algebra.TensorProduct.includeRight (R := H_S.{u}) (A := R) (B := A_cov.{u} n)))) := by
      have hrt0 : A_cov_baseChange0 n R hu ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n)) =
          AdjoinRoot.root (Polynomial.X ^ (3 ^ n) - Polynomial.C (v0R n hu : R)) := by
        have hsymm : (A_cov_baseChange0 n R hu).symm
            (AdjoinRoot.root (Polynomial.X ^ (3 ^ n) - Polynomial.C (v0R n hu : R))) =
            (1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n) := by
          simp [A_cov_baseChange0]
        exact (Equiv.eq_symm_apply (A_cov_baseChange0 n R hu).toEquiv).mp hsymm.symm
      have hrt1 : A_cov_baseChange0 n R hu ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n)) =
          (algebraMap H_S.{u} R (eH.{u} n 0 1) * ↑hu.unit⁻¹) •
            AdjoinRoot.root (Polynomial.X ^ (3 ^ n) - Polynomial.C (v0R n hu : R)) := by
        have hr := congr_arg (mkA.{u} n) (Subtype.ext (by
          rw [Subalgebra.coe_smul, Subalgebra.coe_smul, Algebra.smul_def, Algebra.smul_def]
          exact w0_w1_rel0.{u} n) :
          (eH.{u} n 0 1) • w0S.{u} n = (eH.{u} n 0 0) • w1S.{u} n)
        rw [map_smul, map_smul] at hr
        have hmul : algebraMap H_S.{u} R (eH.{u} n 0 0) •
            A_cov_baseChange0 n R hu ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n)) =
            algebraMap H_S.{u} R (eH.{u} n 0 1) •
              AdjoinRoot.root (Polynomial.X ^ (3 ^ n) - Polynomial.C (v0R n hu : R)) := by
          rw [← hrt0, ← map_smul, ← map_smul]
          congr 1
          rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
            mul_one, mul_one,
            show algebraMap H_S.{u} R (eH.{u} n 0 0) = (eH.{u} n 0 0) • (1 : R) by
              rw [Algebra.smul_def, mul_one],
            show algebraMap H_S.{u} R (eH.{u} n 0 1) = (eH.{u} n 0 1) • (1 : R) by
              rw [Algebra.smul_def, mul_one],
            TensorProduct.smul_tmul, TensorProduct.smul_tmul, hr]
        have hinv : (↑hu.unit⁻¹ : R) * algebraMap H_S.{u} R (eH.{u} n 0 0) = 1 :=
          Units.inv_mul hu.unit
        calc A_cov_baseChange0 n R hu ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n))
            = ((↑hu.unit⁻¹ : R) * algebraMap H_S.{u} R (eH.{u} n 0 0)) •
                A_cov_baseChange0 n R hu ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n)) := by
                rw [hinv, one_smul]
          _ = (↑hu.unit⁻¹ : R) • (algebraMap H_S.{u} R (eH.{u} n 0 0) •
                A_cov_baseChange0 n R hu ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n))) := by
                rw [mul_smul]
          _ = (↑hu.unit⁻¹ : R) • (algebraMap H_S.{u} R (eH.{u} n 0 1) •
                AdjoinRoot.root (Polynomial.X ^ (3 ^ n) - Polynomial.C (v0R n hu : R))) := by
                rw [hmul]
          _ = (algebraMap H_S.{u} R (eH.{u} n 0 1) * ↑hu.unit⁻¹) •
                AdjoinRoot.root (Polynomial.X ^ (3 ^ n) - Polynomial.C (v0R n hu : R)) := by
                rw [smul_smul, mul_comm]
      apply A_cov_hom_ext n
      · change A_cov_baseChange0 n R hu ((1 : R) ⊗ₜ[H_S.{u}] sigmaA.{u} n (mkA.{u} n (w0S.{u} n))) =
          sigmaAdjoin n (v0R n hu) (A_cov_baseChange0 n R hu ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n)))
        rw [sigmaA_w0, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          show algebraMap H_S.{u} R (kToH (zeta.{u} n)) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n) =
            algebraMap H_S.{u} R (kToH (zeta.{u} n)) • ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n)) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          map_smul, hrt0, sigmaAdjoin_root]
      · change A_cov_baseChange0 n R hu ((1 : R) ⊗ₜ[H_S.{u}] sigmaA.{u} n (mkA.{u} n (w1S.{u} n))) =
          sigmaAdjoin n (v0R n hu) (A_cov_baseChange0 n R hu ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n)))
        rw [sigmaA_w1, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          show algebraMap H_S.{u} R (kToH (zeta.{u} n)) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n) =
            algebraMap H_S.{u} R (kToH (zeta.{u} n)) • ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n)) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          map_smul, hrt1, map_smul, sigmaAdjoin_root, smul_comm]
    intro x
    exact AlgHom.congr_fun hc x
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y ihx ihy => simp only [map_add, ihx, ihy]
  | tmul r a =>
    rw [Algebra.TensorProduct.map_tmul]
    change A_cov_baseChange0 n R hu (r ⊗ₜ[H_S.{u}] sigmaA.{u} n a) =
      sigmaAdjoin n (v0R n hu) (A_cov_baseChange0 n R hu (r ⊗ₜ[H_S.{u}] a))
    have hsm1 : r ⊗ₜ[H_S.{u}] sigmaA.{u} n a = r • ((1 : R) ⊗ₜ[H_S.{u}] sigmaA.{u} n a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hsm2 : r ⊗ₜ[H_S.{u}] a = r • ((1 : R) ⊗ₜ[H_S.{u}] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsm1, hsm2, map_smul, map_smul, map_smul, h1 a]

private lemma A_cov_baseChange1_sigma (n : ℕ) (R : Type u) [CommRing R] [Algebra H_S.{u} R]
    (hu : IsUnit (algebraMap H_S.{u} R (eH.{u} n 1 1))) (z : R ⊗[H_S.{u}] A_cov.{u} n) :
    A_cov_baseChange1 n R hu (Algebra.TensorProduct.map ((AlgHom.id R R).restrictScalars H_S.{u})
      (sigmaA.{u} n).toAlgHom z) =
      sigmaAdjoin n (v1R n hu) (A_cov_baseChange1 n R hu z) := by
  have h1 : ∀ x : A_cov.{u} n,
      A_cov_baseChange1 n R hu ((1 : R) ⊗ₜ[H_S.{u}] sigmaA.{u} n x) =
        sigmaAdjoin n (v1R n hu) (A_cov_baseChange1 n R hu ((1 : R) ⊗ₜ[H_S.{u}] x)) := by
    have hc : (((A_cov_baseChange1 n R hu).toAlgHom.restrictScalars H_S.{u}).comp
        ((Algebra.TensorProduct.includeRight (R := H_S.{u}) (A := R) (B := A_cov.{u} n)).comp
          (sigmaA.{u} n).toAlgHom)) =
        (((sigmaAdjoin n (v1R n hu)).toAlgHom.restrictScalars H_S.{u}).comp
          (((A_cov_baseChange1 n R hu).toAlgHom.restrictScalars H_S.{u}).comp
            (Algebra.TensorProduct.includeRight (R := H_S.{u}) (A := R) (B := A_cov.{u} n)))) := by
      have hrt1 : A_cov_baseChange1 n R hu ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n)) =
          AdjoinRoot.root (Polynomial.X ^ (3 ^ n) - Polynomial.C (v1R n hu : R)) := by
        have hsymm : (A_cov_baseChange1 n R hu).symm
            (AdjoinRoot.root (Polynomial.X ^ (3 ^ n) - Polynomial.C (v1R n hu : R))) =
            (1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n) := by
          simp [A_cov_baseChange1]
        exact (Equiv.eq_symm_apply (A_cov_baseChange1 n R hu).toEquiv).mp hsymm.symm
      have hrt0 : A_cov_baseChange1 n R hu ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n)) =
          (algebraMap H_S.{u} R (eH.{u} n 1 0) * ↑hu.unit⁻¹) •
            AdjoinRoot.root (Polynomial.X ^ (3 ^ n) - Polynomial.C (v1R n hu : R)) := by
        have hr := congr_arg (mkA.{u} n) (Subtype.ext (by
          rw [Subalgebra.coe_smul, Subalgebra.coe_smul, Algebra.smul_def, Algebra.smul_def]
          exact w0_w1_rel1.{u} n) :
          (eH.{u} n 1 1) • w0S.{u} n = (eH.{u} n 1 0) • w1S.{u} n)
        rw [map_smul, map_smul] at hr
        have hmul : algebraMap H_S.{u} R (eH.{u} n 1 1) •
            A_cov_baseChange1 n R hu ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n)) =
            algebraMap H_S.{u} R (eH.{u} n 1 0) •
              AdjoinRoot.root (Polynomial.X ^ (3 ^ n) - Polynomial.C (v1R n hu : R)) := by
          rw [← hrt1, ← map_smul, ← map_smul]
          congr 1
          rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
            mul_one, mul_one,
            show algebraMap H_S.{u} R (eH.{u} n 1 1) = (eH.{u} n 1 1) • (1 : R) by
              rw [Algebra.smul_def, mul_one],
            show algebraMap H_S.{u} R (eH.{u} n 1 0) = (eH.{u} n 1 0) • (1 : R) by
              rw [Algebra.smul_def, mul_one],
            TensorProduct.smul_tmul, TensorProduct.smul_tmul, hr]
        have hinv : (↑hu.unit⁻¹ : R) * algebraMap H_S.{u} R (eH.{u} n 1 1) = 1 :=
          Units.inv_mul hu.unit
        calc A_cov_baseChange1 n R hu ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n))
            = ((↑hu.unit⁻¹ : R) * algebraMap H_S.{u} R (eH.{u} n 1 1)) •
                A_cov_baseChange1 n R hu ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n)) := by
                rw [hinv, one_smul]
          _ = (↑hu.unit⁻¹ : R) • (algebraMap H_S.{u} R (eH.{u} n 1 1) •
                A_cov_baseChange1 n R hu ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n))) := by
                rw [mul_smul]
          _ = (↑hu.unit⁻¹ : R) • (algebraMap H_S.{u} R (eH.{u} n 1 0) •
                AdjoinRoot.root (Polynomial.X ^ (3 ^ n) - Polynomial.C (v1R n hu : R))) := by
                rw [hmul]
          _ = (algebraMap H_S.{u} R (eH.{u} n 1 0) * ↑hu.unit⁻¹) •
                AdjoinRoot.root (Polynomial.X ^ (3 ^ n) - Polynomial.C (v1R n hu : R)) := by
                rw [smul_smul, mul_comm]
      apply A_cov_hom_ext n
      · change A_cov_baseChange1 n R hu ((1 : R) ⊗ₜ[H_S.{u}] sigmaA.{u} n (mkA.{u} n (w0S.{u} n))) =
          sigmaAdjoin n (v1R n hu) (A_cov_baseChange1 n R hu ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n)))
        rw [sigmaA_w0, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          show algebraMap H_S.{u} R (kToH (zeta.{u} n)) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n) =
            algebraMap H_S.{u} R (kToH (zeta.{u} n)) • ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w0S.{u} n)) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          map_smul, hrt0, map_smul, sigmaAdjoin_root, smul_comm]
      · change A_cov_baseChange1 n R hu ((1 : R) ⊗ₜ[H_S.{u}] sigmaA.{u} n (mkA.{u} n (w1S.{u} n))) =
          sigmaAdjoin n (v1R n hu) (A_cov_baseChange1 n R hu ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n)))
        rw [sigmaA_w1, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          show algebraMap H_S.{u} R (kToH (zeta.{u} n)) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n) =
            algebraMap H_S.{u} R (kToH (zeta.{u} n)) • ((1 : R) ⊗ₜ[H_S.{u}] mkA.{u} n (w1S.{u} n)) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          map_smul, hrt1, sigmaAdjoin_root]
    intro x
    exact AlgHom.congr_fun hc x
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y ihx ihy => simp only [map_add, ihx, ihy]
  | tmul r a =>
    rw [Algebra.TensorProduct.map_tmul]
    change A_cov_baseChange1 n R hu (r ⊗ₜ[H_S.{u}] sigmaA.{u} n a) =
      sigmaAdjoin n (v1R n hu) (A_cov_baseChange1 n R hu (r ⊗ₜ[H_S.{u}] a))
    have hsm1 : r ⊗ₜ[H_S.{u}] sigmaA.{u} n a = r • ((1 : R) ⊗ₜ[H_S.{u}] sigmaA.{u} n a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hsm2 : r ⊗ₜ[H_S.{u}] a = r • ((1 : R) ⊗ₜ[H_S.{u}] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsm1, hsm2, map_smul, map_smul, map_smul, h1 a]

private lemma adjoinRoot_finite (n : ℕ) {R : Type u} [CommRing R] (v : Rˣ) :
    Module.Finite R (AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R))) := by
  have hm : (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R)).Monic :=
    Polynomial.monic_X_pow_sub_C (v : R) (by positivity)
  exact Module.Finite.of_basis (AdjoinRoot.powerBasis' hm).basis

private lemma adjoinRoot_faithfullyFlat (n : ℕ) {R : Type u} [CommRing R] (v : Rˣ) :
    Module.FaithfullyFlat R (AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R))) := by
  by_cases hR : Nontrivial R
  · have hm : (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R)).Monic :=
      Polynomial.monic_X_pow_sub_C (v : R) (by positivity)
    let pb := AdjoinRoot.powerBasis' hm
    have hpos : 0 < pb.dim := by
      have hdeg : (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R)).natDegree = 3 ^ n :=
        Polynomial.natDegree_X_pow_sub_C
      change 0 < (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R)).natDegree
      rw [hdeg]
      positivity
    have : Nonempty (Fin pb.dim) := ⟨⟨0, hpos⟩⟩
    exact Module.FaithfullyFlat.of_linearEquiv (R := R) (M := Fin pb.dim →₀ R) pb.basis.repr
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    have : Subsingleton (AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R))) :=
      Module.subsingleton R _
    let e : AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R)) ≃ₗ[R] R :=
      { toFun := fun _ => 0, invFun := fun _ => 0,
        map_add' := fun _ _ => Subsingleton.elim _ _,
        map_smul' := fun _ _ => Subsingleton.elim _ _,
        left_inv := fun _ => Subsingleton.elim _ _,
        right_inv := fun _ => Subsingleton.elim _ _ }
    exact Module.FaithfullyFlat.of_linearEquiv (R := R) (M := R) e

private lemma four_pow_three_pow : ∀ n : ℕ, (4 : ZMod (3 ^ (n + 1))) ^ (3 ^ n) = 1
  | 0 => by decide
  | n + 1 => by
    have ih := four_pow_three_pow n
    have hmod : (3 ^ (n + 1)) ∣ (4 ^ (3 ^ n) - 1) := by
      have h0 : ((4 ^ (3 ^ n) - 1 : ℕ) : ZMod (3 ^ (n + 1))) = 0 := by
        have h1 : 1 ≤ 4 ^ (3 ^ n) := Nat.one_le_pow _ _ (by norm_num)
        rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ih, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ _).mp h0
    obtain ⟨k, hk⟩ := hmod
    have h4 : 4 ^ (3 ^ n) = 1 + 3 ^ (n + 1) * k := by
      have h1 : 1 ≤ 4 ^ (3 ^ n) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hpow : 4 ^ (3 ^ (n + 1)) = (1 + 3 ^ (n + 1) * k) ^ 3 := by
      calc 4 ^ (3 ^ (n + 1)) = (4 ^ (3 ^ n)) ^ 3 := by rw [pow_succ 3 n, pow_mul]
        _ = (1 + 3 ^ (n + 1) * k) ^ 3 := by rw [h4]
    have hdvd : 3 ^ (n + 2) ∣ 4 ^ (3 ^ (n + 1)) - 1 := by
      refine ⟨k + 3 ^ (n + 1) * k ^ 2 + 3 ^ (2 * n + 1) * k ^ 3, ?_⟩
      have h3 : (1 + 3 ^ (n + 1) * k) ^ 3 =
          1 + 3 ^ (n + 2) * (k + 3 ^ (n + 1) * k ^ 2 + 3 ^ (2 * n + 1) * k ^ 3) := by
        have hp1 : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := by rw [pow_succ']
        have hp2 : 3 ^ (2 * n + 1) * 3 ^ (n + 2) = (3 ^ (n + 1)) ^ 3 := by
          rw [← pow_add, ← pow_mul]
          congr 1; omega
        zify at hp1 hp2 ⊢
        linear_combination -(k : ℤ) ^ 3 * hp2 - (k : ℤ) * (1 + 3 ^ (n + 1) * k) * hp1
      rw [hpow, h3, Nat.add_sub_cancel_left]
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have h1 : 1 ≤ 4 ^ (3 ^ (n + 1)) := Nat.one_le_pow _ _ (by norm_num)
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at h0
    exact h0

private noncomputable def fourUnit (n : ℕ) : (ZMod (3 ^ (n + 1)))ˣ :=
  Units.ofPowEqOne (4 : ZMod (3 ^ (n + 1))) (3 ^ n) (four_pow_three_pow n) (by positivity)

private lemma fourUnit_val (n : ℕ) : (fourUnit n : ZMod (3 ^ (n + 1))) = 4 := rfl

private lemma fourUnit_pow (n : ℕ) : (fourUnit n) ^ (3 ^ n) = 1 :=
  Units.ext (by simp [fourUnit])

private lemma threePow_ne_zero_K5 (n : ℕ) : ((3 ^ n : ℕ) : K5.{u}) ≠ 0 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact pow_ne_zero n three_ne_zero_K5

private noncomputable def threePowUnit (n : ℕ) : (K5.{u})ˣ :=
  Units.mk0 ((3 ^ n : ℕ) : K5.{u}) (threePow_ne_zero_K5 n)

private noncomputable def invThreePowH (n : ℕ) : H_S.{u} :=
  kToH (↑((threePowUnit.{u} n)⁻¹) : K5.{u})

private lemma invThreePowH_mul (n : ℕ) :
    invThreePowH.{u} n * ((3 ^ n : ℕ) : H_S.{u}) = 1 := by
  dsimp [invThreePowH]
  rw [show ((3 ^ n : ℕ) : H_S.{u}) = kToH ((3 ^ n : ℕ) : K5.{u}) by rw [map_natCast]]
  rw [← map_mul]
  have h : (↑((threePowUnit.{u} n)⁻¹) : K5.{u}) * ((3 ^ n : ℕ) : K5.{u}) = 1 :=
    (threePowUnit.{u} n).inv_mul
  rw [h, map_one]

private noncomputable def B_covSubalg (n : ℕ) :
    Subalgebra H_S.{u} (ZMod (3 ^ (n + 1)) → A_cov.{u} n) where
  carrier := { f | ∀ x, sigmaA.{u} n (f x) = f (4 * x) }
  mul_mem' hf hg x := by simp [hf x, hg x]
  one_mem' x := by simp
  add_mem' hf hg x := by simp [hf x, hg x]
  zero_mem' x := by simp
  algebraMap_mem' r x := by
    change sigmaA.{u} n (algebraMap H_S.{u} (A_cov.{u} n) r) =
      algebraMap H_S.{u} (A_cov.{u} n) r
    exact (sigmaA.{u} n).commutes r

private noncomputable def B_cov (n : ℕ) : Type u := B_covSubalg.{u} n

private noncomputable instance (n : ℕ) : CommRing (B_cov.{u} n) :=
  inferInstanceAs (CommRing (B_covSubalg.{u} n))

private noncomputable instance (n : ℕ) : Algebra H_S.{u} (B_cov.{u} n) :=
  inferInstanceAs (Algebra H_S.{u} (B_covSubalg.{u} n))

private noncomputable def valB (n : ℕ) :
    B_cov.{u} n →ₐ[H_S.{u}] (ZMod (3 ^ (n + 1)) → A_cov.{u} n) :=
  (B_covSubalg.{u} n).val

private lemma valB_injective (n : ℕ) : Function.Injective (valB.{u} n) :=
  Subtype.val_injective

private lemma valB_sigma (n : ℕ) (f : B_cov.{u} n) (x : ZMod (3 ^ (n + 1))) :
    sigmaA.{u} n (valB.{u} n f x) = valB.{u} n f (4 * x) :=
  f.2 x

private lemma valB_sigma_pow (n : ℕ) (f : B_cov.{u} n) (c : ℕ) (x : ZMod (3 ^ (n + 1))) :
    ((sigmaA.{u} n) ^ c) (valB.{u} n f x) = valB.{u} n f ((4 : ZMod (3 ^ (n + 1))) ^ c * x) := by
  induction c generalizing x with
  | zero => simp
  | succ c ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, valB_sigma, ← mul_assoc, ← pow_succ']

private noncomputable def projB (n : ℕ) :
    (ZMod (3 ^ (n + 1)) → A_cov.{u} n) →ₗ[H_S.{u}] B_cov.{u} n where
  toFun h := ⟨fun x => invThreePowH.{u} n •
      ∑ c : Fin (3 ^ n), ((sigmaA.{u} n) ^ (c : ℕ)) (h (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x)), by
    intro x
    rw [map_smul, map_sum]
    congr 1
    let shift : Fin (3 ^ n) ≃ Fin (3 ^ n) :=
      { toFun := fun c => ⟨(c.1 + 1) % (3 ^ n), Nat.mod_lt _ (by positivity)⟩
        invFun := fun c => ⟨(c.1 + (3 ^ n - 1)) % (3 ^ n), Nat.mod_lt _ (by positivity)⟩
        left_inv := fun ⟨c, hc⟩ => by
          ext; dsimp
          have hpos : 0 < 3 ^ n := by positivity
          have : (c + 1) % 3 ^ n + (3 ^ n - 1) ≡ c + 3 ^ n [MOD 3 ^ n] := by
            have hmod : (c + 1) % 3 ^ n ≡ c + 1 [MOD 3 ^ n] := Nat.mod_modEq _ _
            have hadd := hmod.add_right (3 ^ n - 1)
            rwa [show c + 1 + (3 ^ n - 1) = c + 3 ^ n by omega] at hadd
          rw [Nat.ModEq] at this
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
        right_inv := fun ⟨c, hc⟩ => by
          ext; dsimp
          have hpos : 0 < 3 ^ n := by positivity
          have : (c + (3 ^ n - 1)) % 3 ^ n + 1 ≡ c + 3 ^ n [MOD 3 ^ n] := by
            have hmod : (c + (3 ^ n - 1)) % 3 ^ n ≡ c + (3 ^ n - 1) [MOD 3 ^ n] := Nat.mod_modEq _ _
            have hadd := hmod.add_right 1
            rwa [show c + (3 ^ n - 1) + 1 = c + 3 ^ n by omega] at hadd
          rw [Nat.ModEq] at this
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc] }
    refine Fintype.sum_equiv shift _ _ fun c => ?_
    have hpowS : ∀ m : ℕ, (sigmaA.{u} n) ^ (m % 3 ^ n) = (sigmaA.{u} n) ^ m := by
      intro m
      conv_rhs => rw [← Nat.div_add_mod m (3 ^ n), pow_add, pow_mul, sigmaA_pow_three_pow,
        one_pow, one_mul]
    have hpow4 : ∀ m : ℕ, ((fourUnit n)⁻¹) ^ (m % 3 ^ n) = ((fourUnit n)⁻¹) ^ m := by
      intro m
      have hi : ((fourUnit n)⁻¹) ^ (3 ^ n) = 1 := by rw [inv_pow, fourUnit_pow, inv_one]
      conv_rhs => rw [← Nat.div_add_mod m (3 ^ n), pow_add, pow_mul, hi, one_pow, one_mul]
    change sigmaA.{u} n (((sigmaA.{u} n) ^ (c : ℕ)) (h (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x))) =
      ((sigmaA.{u} n) ^ ((c.1 + 1) % 3 ^ n)) (h (↑((fourUnit n)⁻¹ ^ ((c.1 + 1) % 3 ^ n)) * (4 * x)))
    rw [hpowS (c.1 + 1), hpow4 (c.1 + 1), pow_succ' (sigmaA.{u} n) c.1, AlgEquiv.mul_apply]
    congr 2
    rw [pow_succ' ((fourUnit n)⁻¹) c.1, Units.val_mul]
    have h4i : (↑(fourUnit n)⁻¹ : ZMod (3 ^ (n + 1))) * 4 = 1 := (fourUnit n).inv_mul
    rw [show (↑(fourUnit n)⁻¹ : ZMod (3 ^ (n + 1))) * ↑((fourUnit n)⁻¹ ^ (c : ℕ)) * (4 * x) =
        ((↑(fourUnit n)⁻¹ : ZMod (3 ^ (n + 1))) * 4) * (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x) by ring,
      h4i, one_mul]⟩
  map_add' h₁ h₂ := by
    apply Subtype.ext; funext x
    change invThreePowH.{u} n • ∑ c : Fin (3 ^ n),
        ((sigmaA.{u} n) ^ (c : ℕ)) (h₁ (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x) +
          h₂ (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x)) =
      (invThreePowH.{u} n • ∑ c : Fin (3 ^ n),
        ((sigmaA.{u} n) ^ (c : ℕ)) (h₁ (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x))) +
      (invThreePowH.{u} n • ∑ c : Fin (3 ^ n),
        ((sigmaA.{u} n) ^ (c : ℕ)) (h₂ (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x)))
    simp only [map_add, Finset.sum_add_distrib, smul_add]
  map_smul' r h := by
    apply Subtype.ext; funext x
    change invThreePowH.{u} n • ∑ c : Fin (3 ^ n),
        ((sigmaA.{u} n) ^ (c : ℕ)) (r • h (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x)) =
      r • (invThreePowH.{u} n • ∑ c : Fin (3 ^ n),
        ((sigmaA.{u} n) ^ (c : ℕ)) (h (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x)))
    rw [smul_comm r (invThreePowH.{u} n)]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact map_smul ((sigmaA.{u} n) ^ (c : ℕ)) r _

private lemma projB_valB (n : ℕ) (f : B_cov.{u} n) : projB.{u} n (valB.{u} n f) = f := by
  apply Subtype.ext
  funext x
  change invThreePowH.{u} n • ∑ c : Fin (3 ^ n),
      ((sigmaA.{u} n) ^ (c : ℕ)) (valB.{u} n f (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x)) = valB.{u} n f x
  have hterm : ∀ c : Fin (3 ^ n),
      ((sigmaA.{u} n) ^ (c : ℕ)) (valB.{u} n f (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x)) =
        valB.{u} n f x := by
    intro c
    rw [valB_sigma_pow, ← mul_assoc]
    have hmul : (4 : ZMod (3 ^ (n + 1))) ^ (c : ℕ) * ↑((fourUnit n)⁻¹ ^ (c : ℕ)) = 1 := by
      have : (fourUnit n) ^ (c : ℕ) * (fourUnit n)⁻¹ ^ (c : ℕ) = 1 := by
        rw [← mul_pow, mul_inv_cancel, one_pow]
      exact congr_arg Units.val this
    rw [hmul, one_mul]
  rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Algebra.smul_def, ← mul_assoc,
    ← map_natCast (algebraMap H_S.{u} (A_cov.{u} n)), ← map_mul, invThreePowH_mul,
    map_one, one_mul]

private lemma projB_surjective (n : ℕ) : Function.Surjective (projB.{u} n) :=
  fun f => ⟨valB.{u} n f, projB_valB n f⟩

private noncomputable def localizationAwayTensorEquiv {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (r : R) :
    letI : Algebra (Localization.Away r) (Localization.Away (algebraMap R S r)) :=
      (Localization.awayMap (algebraMap R S) r).toAlgebra
    Localization.Away r ⊗[R] S ≃ₐ[Localization.Away r]
      Localization.Away (algebraMap R S r) := by
  letI : Algebra (Localization.Away r) (Localization.Away (algebraMap R S r)) :=
    (Localization.awayMap (algebraMap R S) r).toAlgebra
  haveI : IsScalarTower R (Localization.Away r) (Localization.Away (algebraMap R S r)) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext x
      change algebraMap S (Localization.Away (algebraMap R S r)) (algebraMap R S x) =
        Localization.awayMap (algebraMap R S) r (algebraMap R (Localization.Away r) x)
      exact (IsLocalization.map_eq _ x).symm)
  let fwd : Localization.Away r ⊗[R] S →ₐ[Localization.Away r]
      Localization.Away (algebraMap R S r) :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _)
      (IsScalarTower.toAlgHom R S (Localization.Away (algebraMap R S r)))
      (fun _ _ => Commute.all _ _)
  let incR : S →+* Localization.Away r ⊗[R] S :=
    (Algebra.TensorProduct.includeRight (R := R) (A := Localization.Away r) (B := S)).toRingHom
  have hu : IsUnit (incR (algebraMap R S r)) := by
    change IsUnit ((1 : Localization.Away r) ⊗ₜ[R] (algebraMap R S r))
    have htm : (1 : Localization.Away r) ⊗ₜ[R] (algebraMap R S r) =
        (algebraMap R (Localization.Away r) r) ⊗ₜ[R] (1 : S) := by
      have h1 : algebraMap R S r = r • (1 : S) := by rw [Algebra.smul_def, mul_one]
      have h2 : algebraMap R (Localization.Away r) r = r • (1 : Localization.Away r) := by
        rw [Algebra.smul_def, mul_one]
      rw [h1, h2, TensorProduct.smul_tmul]
    rw [htm]
    have hr : IsUnit (algebraMap R (Localization.Away r) r) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r
    exact hr.map (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := Localization.Away r) (B := S))
  let bwdRing : Localization.Away (algebraMap R S r) →+* Localization.Away r ⊗[R] S :=
    IsLocalization.Away.lift (algebraMap R S r) (g := incR) hu
  let bwd : Localization.Away (algebraMap R S r) →ₐ[Localization.Away r]
      Localization.Away r ⊗[R] S :=
    { bwdRing with
      commutes' := fun x => by
        have hcomp : bwdRing.comp (Localization.awayMap (algebraMap R S) r) =
            Algebra.TensorProduct.includeLeftRingHom (R := R) (A := Localization.Away r) (B := S) := by
          apply IsLocalization.ringHom_ext (Submonoid.powers r)
          ext a
          simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
          change bwdRing (Localization.awayMap (algebraMap R S) r (algebraMap R (Localization.Away r) a)) = _
          dsimp only [Localization.awayMap, IsLocalization.Away.map]
          rw [IsLocalization.map_eq]
          change bwdRing (algebraMap S (Localization.Away (algebraMap R S r)) (algebraMap R S a)) = _
          dsimp [bwdRing]
          rw [IsLocalization.Away.lift_eq]
          change (1 : Localization.Away r) ⊗ₜ[R] (algebraMap R S a) = _
          have h1 : algebraMap R S a = a • (1 : S) := by rw [Algebra.smul_def, mul_one]
          have h2 : algebraMap R (Localization.Away r) a = a • (1 : Localization.Away r) := by
            rw [Algebra.smul_def, mul_one]
          rw [h1, h2, TensorProduct.smul_tmul]
        have hx := RingHom.congr_fun hcomp x
        simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply] at hx
        exact hx }
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.ext
    intro y
    have hcomp : (fwd.toRingHom.comp bwdRing) = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R S r))
      ext s
      simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      change fwd (bwdRing (algebraMap S _ s)) = algebraMap S _ s
      dsimp [bwdRing]
      rw [IsLocalization.Away.lift_eq]
      change fwd ((1 : Localization.Away r) ⊗ₜ[R] s) = algebraMap S _ s
      dsimp only [fwd]
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    exact RingHom.congr_fun hcomp y
  · apply Algebra.TensorProduct.ext'
    intro a s
    simp only [AlgHom.comp_apply, AlgHom.id_apply, fwd]
    change bwd (algebraMap (Localization.Away r) _ a * algebraMap S _ s) = a ⊗ₜ[R] s
    rw [map_mul, AlgHom.commutes]
    change (a ⊗ₜ[R] (1 : S)) * bwdRing (algebraMap S _ s) = a ⊗ₜ[R] s
    dsimp [bwdRing]
    rw [IsLocalization.Away.lift_eq]
    simp [incR, Algebra.TensorProduct.tmul_mul_tmul]

private lemma span_e00_e11 (n : ℕ) :
    Ideal.span ({eH.{u} n 0 0, eH.{u} n 1 1} : Set H_S.{u}) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have htr : eH.{u} n 0 0 + eH.{u} n 1 1 = 1 := ELam_trace (tn.{u} n)
  rw [← htr]
  exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert _ _))
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private lemma A_cov_finite (n : ℕ) : Module.Finite H_S.{u} (A_cov.{u} n) := by
  rw [← RingHom.finite_algebraMap]
  refine RingHom.finite_ofLocalizationSpan (algebraMap H_S.{u} (A_cov.{u} n))
    {eH.{u} n 0 0, eH.{u} n 1 1} (span_e00_e11 n) ?_
  rintro ⟨r, hr⟩
  let _ : Algebra (Localization.Away r) (Localization.Away (algebraMap H_S.{u} (A_cov.{u} n) r)) :=
    (Localization.awayMap (algebraMap H_S.{u} (A_cov.{u} n)) r).toAlgebra
  change RingHom.Finite (algebraMap (Localization.Away r) _)
  rw [RingHom.finite_algebraMap]
  let hloc := localizationAwayTensorEquiv (R := H_S.{u}) (S := A_cov.{u} n) r
  rcases hr with rfl | rfl
  · have hu : IsUnit (algebraMap H_S.{u} (Localization.Away (eH.{u} n 0 0)) (eH.{u} n 0 0)) :=
      IsLocalization.Away.algebraMap_isUnit (eH.{u} n 0 0)
    have hfin := adjoinRoot_finite n (v0R n hu)
    let e := hloc.symm.trans (A_cov_baseChange0 n (Localization.Away (eH.{u} n 0 0)) hu)
    exact Module.Finite.equiv e.symm.toLinearEquiv
  · have hu : IsUnit (algebraMap H_S.{u} (Localization.Away (eH.{u} n 1 1)) (eH.{u} n 1 1)) :=
      IsLocalization.Away.algebraMap_isUnit (eH.{u} n 1 1)
    have hfin := adjoinRoot_finite n (v1R n hu)
    let e := hloc.symm.trans (A_cov_baseChange1 n (Localization.Away (eH.{u} n 1 1)) hu)
    exact Module.Finite.equiv e.symm.toLinearEquiv

private lemma B_cov_finite (n : ℕ) : Module.Finite H_S.{u} (B_cov.{u} n) := by
  have : Module.Finite H_S.{u} (A_cov.{u} n) := A_cov_finite n
  exact Module.Finite.of_surjective (projB.{u} n) (projB_surjective n)

private lemma zeta_pow_three_pow_pred : ∀ n : ℕ, (zeta.{u} (n + 1)) ^ (3 ^ n) = zeta.{u} 1
  | 0 => by simp
  | n + 1 => by
    calc (zeta.{u} (n + 2)) ^ (3 ^ (n + 1))
        = ((zeta.{u} (n + 2)) ^ 3) ^ (3 ^ n) := by rw [← pow_mul, ← pow_succ']
      _ = (zeta.{u} (n + 1)) ^ (3 ^ n) := by rw [zeta_succ_cube]
      _ = zeta.{u} 1 := zeta_pow_three_pow_pred n

private lemma zeta_pow_ne_one (n k : ℕ) (hk0 : 0 < k) (hk : k < 3 ^ n) :
    (zeta.{u} n) ^ k ≠ 1 := by
  intro h1
  set a := k.factorization 3
  set m := k / 3 ^ a
  have h3a_dvd : 3 ^ a ∣ k := Nat.ordProj_dvd k 3
  have hkm : 3 ^ a * m = k := Nat.mul_div_cancel' h3a_dvd
  have h3_ndvd : ¬ 3 ∣ m := Nat.not_dvd_ordCompl (by decide) (Nat.ne_of_gt hk0)
  have hm_coprime : ∀ t : ℕ, Nat.Coprime m (3 ^ t) := fun t =>
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3_ndvd).symm.pow_right t
  have ha_lt : a < n := by
    by_contra hge
    have hge' : n ≤ a := Nat.le_of_not_lt hge
    have hle : 3 ^ n ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) hge'
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · rw [hm0, mul_zero] at hkm; omega
      · exact hmpos
    have : 3 ^ n ≤ k := by nlinarith
    omega
  set w : K5.{u} := (zeta.{u} n) ^ (3 ^ a)
  have hwm : w ^ m = 1 := by
    rw [← pow_mul, hkm, h1]
  have hw3 : w ^ (3 ^ (n - a)) = 1 := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_of_le (le_of_lt ha_lt)]
    exact zeta_pow_three_pow n
  have hw1 : w = 1 := by
    have hcop := hm_coprime (n - a)
    have hd1 : orderOf w ∣ m := orderOf_dvd_of_pow_eq_one hwm
    have hd2 : orderOf w ∣ 3 ^ (n - a) := orderOf_dvd_of_pow_eq_one hw3
    have hd : orderOf w ∣ Nat.gcd m (3 ^ (n - a)) := Nat.dvd_gcd hd1 hd2
    rw [hcop.gcd_eq_one, Nat.dvd_one] at hd
    exact orderOf_eq_one_iff.mp hd
  have hpred : (zeta.{u} n) ^ (3 ^ (n - 1)) = 1 := by
    have hsub : a + (n - 1 - a) = n - 1 := by omega
    calc (zeta.{u} n) ^ (3 ^ (n - 1))
        = (zeta.{u} n) ^ (3 ^ a * 3 ^ (n - 1 - a)) := by rw [← pow_add, hsub]
      _ = w ^ (3 ^ (n - 1 - a)) := by rw [pow_mul]
      _ = 1 := by rw [hw1, one_pow]
  cases n with
  | zero => simp at hk; omega
  | succ n' =>
    simp only [Nat.add_sub_cancel] at hpred
    rw [zeta_succ_pow_three_pow] at hpred
    exact zeta1_ne_one hpred

private lemma sum_zeta_pow (n k : ℕ) (hk0 : 0 < k) (hk : k < 3 ^ n) :
    ∑ c : Fin (3 ^ n), ((zeta.{u} n) ^ k) ^ (c : ℕ) = 0 := by
  set w : K5.{u} := (zeta.{u} n) ^ k
  have hne : w - 1 ≠ 0 := sub_ne_zero.mpr (zeta_pow_ne_one n k hk0 hk)
  have hmul : (w - 1) * ∑ c : Fin (3 ^ n), w ^ (c : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun c => w ^ c), mul_comm, geom_sum_mul]
    have hpow : w ^ (3 ^ n) = 1 := by
      dsimp [w]
      rw [← pow_mul, mul_comm, pow_mul, zeta_pow_three_pow, one_pow]
    rw [hpow, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left hne

private lemma sigmaAdjoin_pow_root (n k : ℕ) {R : Type u} [CommRing R] [Algebra H_S.{u} R] (v : Rˣ) :
    ((sigmaAdjoin n v) ^ k) (AdjoinRoot.root (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R))) =
      ((algebraMap H_S.{u} R (kToH (zeta.{u} n))) ^ k) •
        AdjoinRoot.root (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_smul, sigmaAdjoin_root, smul_smul, ← pow_succ]

private lemma sigmaAdjoin_pow_three_pow (n : ℕ) {R : Type u} [CommRing R] [Algebra H_S.{u} R]
    (v : Rˣ) : (sigmaAdjoin n v) ^ (3 ^ n) = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AdjoinRoot.algHom_ext'
  · ext
  · change ((sigmaAdjoin n v) ^ (3 ^ n)) (AdjoinRoot.root _) = AdjoinRoot.root _
    rw [sigmaAdjoin_pow_root, ← map_pow, ← map_pow, zeta_pow_three_pow, map_one, map_one, one_smul]

private noncomputable def BAdSubalg (n : ℕ) {R : Type u} [CommRing R] [Algebra H_S.{u} R]
    (v : Rˣ) :
    Subalgebra R (ZMod (3 ^ (n + 1)) → AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R))) where
  carrier := { f | ∀ x, sigmaAdjoin n v (f x) = f (4 * x) }
  mul_mem' hf hg x := by simp [hf x, hg x]
  one_mem' x := by simp
  add_mem' hf hg x := by simp [hf x, hg x]
  zero_mem' x := by simp
  algebraMap_mem' r x := (sigmaAdjoin n v).commutes r

private noncomputable def alphaAdEquiv (n : ℕ) {R : Type u} [CommRing R] [Algebra H_S.{u} R]
    (v : Rˣ) :
    let Ad := AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R))
    Ad ⊗[R] BAdSubalg n v ≃ₐ[Ad] (ZMod (3 ^ (n + 1)) → Ad) := by
  set fP : R[X] := Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R)
  set Ad := AdjoinRoot fP
  set σ := sigmaAdjoin n v
  set t : Ad := AdjoinRoot.root fP
  set zR : R := algebraMap H_S.{u} R (kToH (zeta.{u} n))
  set inv3n : R := algebraMap H_S.{u} R (invThreePowH.{u} n)
  have hinv3n : inv3n * ((3 ^ n : ℕ) : R) = 1 := by
    dsimp [inv3n]
    rw [← map_natCast (algebraMap H_S.{u} R), ← map_mul, invThreePowH_mul, map_one]
  have htpow : t ^ (3 ^ n) = algebraMap R Ad (v : R) := by
    have hz := AdjoinRoot.eval₂_root fP
    simp only [fP, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hz
    exact sub_eq_zero.mp hz
  have hσ_pow_t : ∀ (c m : ℕ), (σ ^ c) (t ^ m) = (zR ^ (c * m)) • (t ^ m) := by
    intro c m
    rw [map_pow, sigmaAdjoin_pow_root, _root_.smul_pow, ← pow_mul]
  have hσ_pow_mod : ∀ m : ℕ, σ ^ (m % 3 ^ n) = σ ^ m := by
    intro m
    conv_rhs => rw [← Nat.div_add_mod m (3 ^ n), pow_add, pow_mul, sigmaAdjoin_pow_three_pow,
      one_pow, one_mul]
  have h4_pow_mod : ∀ m : ℕ, ((fourUnit n)⁻¹) ^ (m % 3 ^ n) = ((fourUnit n)⁻¹) ^ m := by
    intro m
    have hi : ((fourUnit n)⁻¹) ^ (3 ^ n) = 1 := by rw [inv_pow, fourUnit_pow, inv_one]
    conv_rhs => rw [← Nat.div_add_mod m (3 ^ n), pow_add, pow_mul, hi, one_pow, one_mul]
  have hsum_zR : ∀ k : ℕ, 0 < k → k < 3 ^ n →
      ∑ c : Fin (3 ^ n), (zR ^ k) ^ (c : ℕ) = 0 := by
    intro k hk0 hk
    have hK := sum_zeta_pow.{u} n k hk0 hk
    have hmap := congr_arg (fun a => algebraMap H_S.{u} R (kToH a)) hK
    simp only [map_sum, map_pow, map_zero] at hmap
    exact hmap
  let fwd : Ad ⊗[R] BAdSubalg n v →ₐ[Ad] (ZMod (3 ^ (n + 1)) → Ad) :=
    Algebra.TensorProduct.lift (Algebra.ofId Ad _)
      ((BAdSubalg n v).val) (fun _ _ => Commute.all _ _)
  let mkB (k : ℕ) (h : ZMod (3 ^ (n + 1)) → Ad) : BAdSubalg n v :=
    ⟨fun x => inv3n • ∑ c : Fin (3 ^ n),
        (σ ^ (c : ℕ)) (t ^ k * h (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x)), by
      intro x
      rw [map_smul, map_sum]
      congr 1
      let shift : Fin (3 ^ n) ≃ Fin (3 ^ n) :=
        { toFun := fun c => ⟨(c.1 + 1) % (3 ^ n), Nat.mod_lt _ (by positivity)⟩
          invFun := fun c => ⟨(c.1 + (3 ^ n - 1)) % (3 ^ n), Nat.mod_lt _ (by positivity)⟩
          left_inv := fun ⟨c, hc⟩ => by
            ext; dsimp
            have hpos : 0 < 3 ^ n := by positivity
            have : (c + 1) % 3 ^ n + (3 ^ n - 1) ≡ c + 3 ^ n [MOD 3 ^ n] := by
              have hadd := (Nat.mod_modEq (c + 1) (3 ^ n)).add_right (3 ^ n - 1)
              rwa [show c + 1 + (3 ^ n - 1) = c + 3 ^ n by omega] at hadd
            rw [Nat.ModEq] at this
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
          right_inv := fun ⟨c, hc⟩ => by
            ext; dsimp
            have hpos : 0 < 3 ^ n := by positivity
            have : (c + (3 ^ n - 1)) % 3 ^ n + 1 ≡ c + 3 ^ n [MOD 3 ^ n] := by
              have hadd := (Nat.mod_modEq (c + (3 ^ n - 1)) (3 ^ n)).add_right 1
              rwa [show c + (3 ^ n - 1) + 1 = c + 3 ^ n by omega] at hadd
            rw [Nat.ModEq] at this
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc] }
      refine Fintype.sum_equiv shift _ _ fun c => ?_
      change σ ((σ ^ (c : ℕ)) (t ^ k * h (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x))) =
        (σ ^ ((c.1 + 1) % 3 ^ n)) (t ^ k * h (↑((fourUnit n)⁻¹ ^ ((c.1 + 1) % 3 ^ n)) * (4 * x)))
      rw [hσ_pow_mod (c.1 + 1), h4_pow_mod (c.1 + 1), pow_succ' σ c.1, AlgEquiv.mul_apply]
      congr 2
      rw [pow_succ' ((fourUnit n)⁻¹) c.1, Units.val_mul]
      have h4i : (↑(fourUnit n)⁻¹ : ZMod (3 ^ (n + 1))) * 4 = 1 := (fourUnit n).inv_mul
      rw [show (↑(fourUnit n)⁻¹ : ZMod (3 ^ (n + 1))) * ↑((fourUnit n)⁻¹ ^ (c : ℕ)) * (4 * x) =
          ((↑(fourUnit n)⁻¹ : ZMod (3 ^ (n + 1))) * 4) * (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x) by ring,
        h4i, one_mul]⟩
  let bwdFun (h : ZMod (3 ^ (n + 1)) → Ad) : Ad ⊗[R] BAdSubalg n v :=
    ∑ k : Fin (3 ^ n), ((↑v⁻¹ : R) • t ^ (3 ^ n - (k : ℕ))) ⊗ₜ[R] mkB (k : ℕ) h
  have hright : ∀ h : ZMod (3 ^ (n + 1)) → Ad, fwd (bwdFun h) = h := by
    intro h
    funext x
    have hfwd_bwd : fwd (bwdFun h) x = ∑ k : Fin (3 ^ n),
        ((↑v⁻¹ : R) • t ^ (3 ^ n - (k : ℕ))) * (mkB (k : ℕ) h).1 x := by
      dsimp only [bwdFun]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [fwd]
      rw [Algebra.TensorProduct.lift_tmul]
      rfl
    rw [hfwd_bwd]
    have hterm : ∀ k : Fin (3 ^ n),
        ((↑v⁻¹ : R) • t ^ (3 ^ n - (k : ℕ))) * (mkB (k : ℕ) h).1 x =
          ∑ c : Fin (3 ^ n), (inv3n * (zR ^ (c : ℕ)) ^ (k : ℕ)) •
            (σ ^ (c : ℕ)) (h (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x)) := by
      intro k
      change ((↑v⁻¹ : R) • t ^ (3 ^ n - (k : ℕ))) * (inv3n • ∑ c : Fin (3 ^ n),
          (σ ^ (c : ℕ)) (t ^ (k : ℕ) * h (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x))) = _
      rw [mul_smul_comm, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, hσ_pow_t, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        smul_smul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_lt k.2), htpow]
      have hscal : (inv3n * (↑v⁻¹ : R)) • ((zR ^ ((c : ℕ) * (k : ℕ))) •
          (algebraMap R Ad (v : R) * (σ ^ (c : ℕ)) (h (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x)))) =
          (inv3n * (zR ^ (c : ℕ)) ^ (k : ℕ)) • (σ ^ (c : ℕ)) (h (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x)) := by
        rw [← Algebra.smul_def (R := R), smul_smul, smul_smul]
        congr 1
        have hv1 : (↑v⁻¹ : R) * (v : R) = 1 := v.inv_mul
        calc inv3n * (↑v⁻¹ : R) * zR ^ ((c : ℕ) * (k : ℕ)) * (v : R)
            = inv3n * (((↑v⁻¹ : R) * (v : R)) * zR ^ ((c : ℕ) * (k : ℕ))) := by ring
          _ = inv3n * (zR ^ (c : ℕ)) ^ (k : ℕ) := by rw [hv1, one_mul, pow_mul]
      exact hscal
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_comm]
    have hc_sum : ∀ c : Fin (3 ^ n),
        ∑ k : Fin (3 ^ n), (inv3n * (zR ^ (c : ℕ)) ^ (k : ℕ)) •
            (σ ^ (c : ℕ)) (h (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x)) =
          if (c : ℕ) = 0 then h x else 0 := by
      intro c
      rw [← Finset.sum_smul, ← Finset.mul_sum]
      by_cases hc0 : (c : ℕ) = 0
      · rw [if_pos hc0, hc0]
        simp only [pow_zero, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, hinv3n, one_smul, AlgEquiv.one_apply, Units.val_one, one_mul]
      · rw [if_neg hc0]
        rw [hsum_zR (c : ℕ) (Nat.pos_of_ne_zero hc0) c.2, mul_zero, zero_smul]
    rw [Finset.sum_congr rfl fun c _ => hc_sum c]
    have h0 : (⟨0, by positivity⟩ : Fin (3 ^ n)) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, by positivity⟩]
    · simp
    · intro c _ hc; exact if_neg (fun h => hc (Fin.ext h))
    · intro h; exact absurd h0 h
  have hleft : ∀ z : Ad ⊗[R] BAdSubalg n v, bwdFun (fwd z) = z := by
    have hm : fP.Monic := Polynomial.monic_X_pow_sub_C (v : R) (by positivity)
    have hspan : ∀ a : Ad, a ∈ Submodule.span R (Set.range fun m : Fin (3 ^ n) => t ^ (m : ℕ)) := by
      intro a
      let pb := AdjoinRoot.powerBasis' hm
      have ha := pb.basis.sum_repr a
      rw [← ha]
      refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
      have hm_lt : (m : ℕ) < 3 ^ n := by
        have hlt := m.2
        have hdeg : fP.natDegree ≤ 3 ^ n := by
          dsimp [fP]
          calc (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R)).natDegree
              ≤ max (Polynomial.X ^ (3 ^ n) : R[X]).natDegree (Polynomial.C (v : R)).natDegree :=
                Polynomial.natDegree_sub_le _ _
            _ ≤ 3 ^ n := by simp [Polynomial.natDegree_X_pow_le]
        exact lt_of_lt_of_le hlt hdeg
      exact Submodule.subset_span ⟨⟨m.1, hm_lt⟩, by
        change t ^ (m : ℕ) = pb.basis m
        rw [pb.basis_eq_pow]
        rfl⟩
    have htmul_pow : ∀ (m : Fin (3 ^ n)) (f : BAdSubalg n v),
        bwdFun (fwd ((t ^ (m : ℕ)) ⊗ₜ[R] f)) = (t ^ (m : ℕ)) ⊗ₜ[R] f := by
      intro m f
      have hmkB : ∀ k : Fin (3 ^ n),
          mkB (k : ℕ) (fwd ((t ^ (m : ℕ)) ⊗ₜ[R] f)) =
            if ((k : ℕ) + (m : ℕ)) % 3 ^ n = 0 then
              if (m : ℕ) = 0 then f else (v : R) • f
            else 0 := by
        intro k
        apply Subtype.ext; funext x
        have hf_sigma : ∀ (c : ℕ) (y : ZMod (3 ^ (n + 1))),
            (σ ^ c) (f.1 y) = f.1 ((4 : ZMod (3 ^ (n + 1))) ^ c * y) := by
          intro c y
          induction c generalizing y with
          | zero => simp
          | succ c ih => rw [pow_succ', AlgEquiv.mul_apply, ih, f.2, ← mul_assoc, ← pow_succ']
        have hterm : ∀ c : Fin (3 ^ n),
            (σ ^ (c : ℕ)) (t ^ (k : ℕ) * fwd ((t ^ (m : ℕ)) ⊗ₜ[R] f) (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x)) =
              ((zR ^ ((k : ℕ) + (m : ℕ))) ^ (c : ℕ)) • (t ^ ((k : ℕ) + (m : ℕ)) * f.1 x) := by
          intro c
          have hfwd : fwd ((t ^ (m : ℕ)) ⊗ₜ[R] f) (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x) =
              t ^ (m : ℕ) * f.1 (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x) := by
            simp [fwd, Algebra.TensorProduct.lift_tmul]
          rw [hfwd, ← mul_assoc, ← pow_add, map_mul, hσ_pow_t, hf_sigma, ← mul_assoc]
          have hmul4 : (4 : ZMod (3 ^ (n + 1))) ^ (c : ℕ) * ↑((fourUnit n)⁻¹ ^ (c : ℕ)) = 1 := by
            have : (fourUnit n) ^ (c : ℕ) * (fourUnit n)⁻¹ ^ (c : ℕ) = 1 := by
              rw [← mul_pow, mul_inv_cancel, one_pow]
            exact congr_arg Units.val this
          rw [hmul4, one_mul, smul_mul_assoc, mul_comm (c : ℕ) ((k : ℕ) + (m : ℕ)), pow_mul]
        change inv3n • ∑ c : Fin (3 ^ n), _ = _
        rw [Finset.sum_congr rfl fun c _ => hterm c, ← Finset.sum_smul, smul_smul]
        by_cases hmod : ((k : ℕ) + (m : ℕ)) % 3 ^ n = 0
        · rw [if_pos hmod]
          have hz1 : zR ^ ((k : ℕ) + (m : ℕ)) = 1 := by
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
            rw [hq, pow_mul]
            have hz3 : zR ^ (3 ^ n) = 1 := by
              dsimp [zR]; rw [← map_pow, ← map_pow, zeta_pow_three_pow, map_one, map_one]
            rw [hz3, one_pow]
          rw [hz1]
          simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, hinv3n, one_smul]
          by_cases hm0 : (m : ℕ) = 0
          · rw [if_pos hm0]
            have hk0 : (k : ℕ) = 0 := by
              have hklt := k.2; rw [hm0, add_zero, Nat.mod_eq_of_lt hklt] at hmod; exact hmod
            rw [hk0, hm0, zero_add, pow_zero, one_mul]
          · rw [if_neg hm0]
            have hkm : (k : ℕ) + (m : ℕ) = 3 ^ n := by
              have hklt := k.2; have hmlt := m.2
              have hlt : (k : ℕ) + (m : ℕ) < 2 * 3 ^ n := by omega
              have hpos : 0 < (k : ℕ) + (m : ℕ) := by omega
              obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
              have hq1 : q = 1 := by nlinarith
              rw [hq, hq1, mul_one]
            rw [hkm, htpow, ← Algebra.smul_def]
            rfl
        · rw [if_neg hmod]
          have hr_pos : 0 < ((k : ℕ) + (m : ℕ)) % 3 ^ n := Nat.pos_of_ne_zero hmod
          have hr_lt : ((k : ℕ) + (m : ℕ)) % 3 ^ n < 3 ^ n := Nat.mod_lt _ (by positivity)
          have hzr : zR ^ ((k : ℕ) + (m : ℕ)) = zR ^ (((k : ℕ) + (m : ℕ)) % 3 ^ n) := by
            conv_lhs => rw [← Nat.div_add_mod ((k : ℕ) + (m : ℕ)) (3 ^ n), pow_add, pow_mul]
            have hz3 : zR ^ (3 ^ n) = 1 := by
              dsimp [zR]; rw [← map_pow, ← map_pow, zeta_pow_three_pow, map_one, map_one]
            rw [hz3, one_pow, one_mul]
          rw [hzr, hsum_zR _ hr_pos hr_lt, mul_zero, zero_smul]
          rfl
      dsimp only [bwdFun]
      rw [Finset.sum_congr rfl fun k _ => by rw [hmkB k]]
      by_cases hm0 : (m : ℕ) = 0
      · have hm_eq : m = ⟨0, by positivity⟩ := Fin.ext hm0
        rw [Finset.sum_eq_single ⟨0, by positivity⟩]
        · rw [if_pos (by simp [hm0]), if_pos hm0, hm0, Nat.sub_zero, htpow,
            Algebra.smul_def, ← map_mul, v.inv_mul, map_one, pow_zero]
        · intro k _ hk
          have hk0 : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
          rw [if_neg (by rw [hm0, add_zero, Nat.mod_eq_of_lt k.2]; exact hk0), TensorProduct.tmul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · let k0 : Fin (3 ^ n) := ⟨3 ^ n - (m : ℕ), by omega⟩
        rw [Finset.sum_eq_single k0]
        · rw [if_pos (by dsimp [k0]; rw [Nat.sub_add_cancel (le_of_lt m.2), Nat.mod_self]),
            if_neg hm0]
          dsimp [k0]
          rw [Nat.sub_sub_self (le_of_lt m.2), TensorProduct.tmul_smul,
            ← TensorProduct.smul_tmul', smul_smul, mul_comm (v : R), v.inv_mul, one_smul]
        · intro k _ hk
          have hne : ((k : ℕ) + (m : ℕ)) % 3 ^ n ≠ 0 := by
            intro hmod
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
            have hklt := k.2; have hmlt := m.2
            have hpos : 0 < (k : ℕ) + (m : ℕ) := by omega
            have hq1 : q = 1 := by nlinarith
            rw [hq1, mul_one] at hq
            have hkeq : (k : ℕ) = 3 ^ n - (m : ℕ) := by omega
            exact hk (Fin.ext hkeq)
          rw [if_neg hne, TensorProduct.tmul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hbwd_add : ∀ h₁ h₂, bwdFun (h₁ + h₂) = bwdFun h₁ + bwdFun h₂ := by
      intro h₁ h₂
      dsimp only [bwdFun]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← TensorProduct.tmul_add]
      congr 1
      apply Subtype.ext; funext x
      change inv3n • ∑ c : Fin (3 ^ n), (σ ^ (c : ℕ)) (t ^ (k : ℕ) * (h₁ _ + h₂ _)) =
        (inv3n • ∑ c : Fin (3 ^ n), (σ ^ (c : ℕ)) (t ^ (k : ℕ) * h₁ _)) +
        (inv3n • ∑ c : Fin (3 ^ n), (σ ^ (c : ℕ)) (t ^ (k : ℕ) * h₂ _))
      simp only [mul_add, map_add, Finset.sum_add_distrib, smul_add]
    have hbwd_zero : bwdFun 0 = 0 := by
      dsimp only [bwdFun]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hz : mkB (k : ℕ) 0 = 0 := by
        apply Subtype.ext; funext x
        change inv3n • ∑ c : Fin (3 ^ n), (σ ^ (c : ℕ)) (t ^ (k : ℕ) * 0) = 0
        simp
      rw [hz, TensorProduct.tmul_zero]
    have hbwd_smul : ∀ (r : R) (h : ZMod (3 ^ (n + 1)) → Ad), bwdFun (r • h) = r • bwdFun h := by
      intro r h
      dsimp only [bwdFun]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmk : mkB (k : ℕ) (r • h) = r • mkB (k : ℕ) h := by
        apply Subtype.ext; funext x
        change inv3n • ∑ c : Fin (3 ^ n), (σ ^ (c : ℕ)) (t ^ (k : ℕ) * (r • h _)) =
          r • (inv3n • ∑ c : Fin (3 ^ n), (σ ^ (c : ℕ)) (t ^ (k : ℕ) * h _))
        rw [smul_comm r inv3n]
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [mul_smul_comm, map_smul]
      rw [hmk, TensorProduct.tmul_smul]
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, hbwd_zero]
    | add x y ihx ihy => rw [map_add, hbwd_add, ihx, ihy]
    | tmul a f =>
      have ha := hspan a
      refine Submodule.span_induction (p := fun a _ => bwdFun (fwd (a ⊗ₜ[R] f)) = a ⊗ₜ[R] f)
        ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨m, rfl⟩; exact htmul_pow m f
      · rw [TensorProduct.zero_tmul, map_zero, hbwd_zero]
      · intro x y _ _ ihx ihy
        rw [TensorProduct.add_tmul, map_add, hbwd_add, ihx, ihy]
      · intro r x _ ihx
        have hfwd_smul : fwd ((r • x) ⊗ₜ[R] f) = r • fwd (x ⊗ₜ[R] f) := by
          rw [← TensorProduct.smul_tmul',
            show r • (x ⊗ₜ[R] f) = (algebraMap R Ad r) • (x ⊗ₜ[R] f) from
              (IsScalarTower.algebraMap_smul Ad r _).symm,
            map_smul, IsScalarTower.algebraMap_smul]
        rw [hfwd_smul, hbwd_smul, ihx, TensorProduct.smul_tmul']
  exact AlgEquiv.ofBijective fwd ⟨Function.LeftInverse.injective hleft,
    Function.RightInverse.surjective hright⟩

private lemma valB_projB (n : ℕ) (h : ZMod (3 ^ (n + 1)) → A_cov.{u} n)
    (x : ZMod (3 ^ (n + 1))) :
    valB.{u} n (projB.{u} n h) x = invThreePowH.{u} n •
      ∑ c : Fin (3 ^ n), ((sigmaA.{u} n) ^ (c : ℕ)) (h (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x)) :=
  rfl

private noncomputable def B_cov_baseChange_of_equiv (n : ℕ) {R : Type u} [CommRing R]
    [Algebra H_S.{u} R] (v : Rˣ)
    (eA : R ⊗[H_S.{u}] A_cov.{u} n ≃ₐ[R]
      AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R)))
    (heσ : ∀ z, eA (Algebra.TensorProduct.map ((AlgHom.id R R).restrictScalars H_S.{u})
      (sigmaA.{u} n).toAlgHom z) = sigmaAdjoin n v (eA z)) :
    R ⊗[H_S.{u}] B_cov.{u} n ≃ₐ[R] BAdSubalg n v := by
  set Ad := AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R))
  set σ := sigmaAdjoin n v
  have heσ_pow : ∀ (c : ℕ) (r : R) (a : A_cov.{u} n),
      eA (r ⊗ₜ[H_S.{u}] ((sigmaA.{u} n) ^ c) a) = (σ ^ c) (eA (r ⊗ₜ[H_S.{u}] a)) := by
    intro c
    induction c with
    | zero => intro r a; simp
    | succ c ih =>
      intro r a
      rw [pow_succ', AlgEquiv.mul_apply, pow_succ', AlgEquiv.mul_apply, ← ih]
      have h := heσ (r ⊗ₜ[H_S.{u}] ((sigmaA.{u} n) ^ c) a)
      rw [Algebra.TensorProduct.map_tmul] at h
      exact h
  let fwdB : B_cov.{u} n →ₐ[H_S.{u}] BAdSubalg n v :=
    { toFun := fun f => ⟨fun x => eA ((1 : R) ⊗ₜ[H_S.{u}] valB.{u} n f x), by
        intro x
        have h1 := heσ ((1 : R) ⊗ₜ[H_S.{u}] valB.{u} n f x)
        rw [Algebra.TensorProduct.map_tmul] at h1
        change σ (eA ((1 : R) ⊗ₜ[H_S.{u}] valB.{u} n f x)) = _
        rw [← h1]
        change eA ((1 : R) ⊗ₜ[H_S.{u}] sigmaA.{u} n (valB.{u} n f x)) = _
        rw [valB_sigma]⟩
      map_one' := by
        apply Subtype.ext; funext x
        change eA ((1 : R) ⊗ₜ[H_S.{u}] 1) = 1
        exact map_one eA
      map_mul' := fun f g => by
        apply Subtype.ext; funext x
        change eA ((1 : R) ⊗ₜ[H_S.{u}] (valB.{u} n f x * valB.{u} n g x)) =
          eA ((1 : R) ⊗ₜ[H_S.{u}] valB.{u} n f x) * eA ((1 : R) ⊗ₜ[H_S.{u}] valB.{u} n g x)
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      map_zero' := by
        apply Subtype.ext; funext x
        change eA ((1 : R) ⊗ₜ[H_S.{u}] 0) = 0
        rw [TensorProduct.tmul_zero, map_zero]
      map_add' := fun f g => by
        apply Subtype.ext; funext x
        change eA ((1 : R) ⊗ₜ[H_S.{u}] (valB.{u} n f x + valB.{u} n g x)) =
          eA ((1 : R) ⊗ₜ[H_S.{u}] valB.{u} n f x) + eA ((1 : R) ⊗ₜ[H_S.{u}] valB.{u} n g x)
        rw [TensorProduct.tmul_add, map_add]
      commutes' := fun r => by
        apply Subtype.ext; funext x
        change eA ((1 : R) ⊗ₜ[H_S.{u}] algebraMap H_S.{u} (A_cov.{u} n) r) =
          algebraMap R Ad (algebraMap H_S.{u} R r)
        rw [show algebraMap H_S.{u} (A_cov.{u} n) r = r • (1 : A_cov.{u} n) by
              rw [Algebra.smul_def, mul_one],
          ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        exact eA.commutes (algebraMap H_S.{u} R r) }
  let fwd : R ⊗[H_S.{u}] B_cov.{u} n →ₐ[R] BAdSubalg n v :=
    Algebra.TensorProduct.lift (Algebra.ofId R (BAdSubalg n v)) fwdB (fun _ _ => Commute.all _ _)
  let singleMap (y : ZMod (3 ^ (n + 1))) :
      A_cov.{u} n →ₗ[H_S.{u}] (ZMod (3 ^ (n + 1)) → A_cov.{u} n) :=
    LinearMap.single H_S.{u} (fun _ : ZMod (3 ^ (n + 1)) => A_cov.{u} n) y
  let piInv (h : ZMod (3 ^ (n + 1)) → R ⊗[H_S.{u}] A_cov.{u} n) :
      R ⊗[H_S.{u}] (ZMod (3 ^ (n + 1)) → A_cov.{u} n) :=
    ∑ y : ZMod (3 ^ (n + 1)), LinearMap.lTensor R (singleMap y) (h y)
  let bwdFun (g : BAdSubalg n v) : R ⊗[H_S.{u}] B_cov.{u} n :=
    LinearMap.lTensor R (projB.{u} n) (piInv (fun y => eA.symm (g.1 y)))
  have hleft : ∀ z : R ⊗[H_S.{u}] B_cov.{u} n, bwdFun (fwd z) = z := by
    have hpi_tmul : ∀ (r : R) (h : ZMod (3 ^ (n + 1)) → A_cov.{u} n),
        piInv (fun y => r ⊗ₜ[H_S.{u}] h y) = r ⊗ₜ[H_S.{u}] h := by
      intro r h
      dsimp only [piInv]
      have hterm : ∀ y : ZMod (3 ^ (n + 1)),
          LinearMap.lTensor R (singleMap y) (r ⊗ₜ[H_S.{u}] h y) =
            r ⊗ₜ[H_S.{u}] Pi.single y (h y) := fun y => rfl
      rw [Finset.sum_congr rfl fun y _ => hterm y, ← TensorProduct.tmul_sum]
      congr 1
      funext x
      rw [Finset.sum_apply, Finset.sum_eq_single x]
      · simp
      · intro y _ hy; exact Pi.single_eq_of_ne (Ne.symm hy) _
      · intro hx; exact absurd (Finset.mem_univ x) hx
    have hfwd_tmul : ∀ (r : R) (f : B_cov.{u} n) (y : ZMod (3 ^ (n + 1))),
        (fwd (r ⊗ₜ[H_S.{u}] f)).1 y = eA (r ⊗ₜ[H_S.{u}] valB.{u} n f y) := by
      intro r f y
      change (algebraMap R Ad r) * eA ((1 : R) ⊗ₜ[H_S.{u}] valB.{u} n f y) = _
      rw [← Algebra.smul_def, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hbwd_add : ∀ g₁ g₂ : BAdSubalg n v, bwdFun (g₁ + g₂) = bwdFun g₁ + bwdFun g₂ := by
      intro g₁ g₂
      dsimp only [bwdFun, piInv]
      rw [← map_add]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      change LinearMap.lTensor R (singleMap y) (eA.symm (g₁.1 y + g₂.1 y)) = _
      rw [map_add, map_add]
    have hbwd_zero : bwdFun 0 = 0 := by
      change LinearMap.lTensor R (projB.{u} n)
        (∑ y : ZMod (3 ^ (n + 1)), LinearMap.lTensor R (singleMap y) (eA.symm 0)) = 0
      have h0 : ∑ y : ZMod (3 ^ (n + 1)), LinearMap.lTensor R (singleMap y) (eA.symm 0) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [map_zero, map_zero]
      rw [h0, map_zero]
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, hbwd_zero]
    | add x y ihx ihy => rw [map_add, hbwd_add, ihx, ihy]
    | tmul r f =>
      dsimp only [bwdFun]
      have harg : (fun y => eA.symm ((fwd (r ⊗ₜ[H_S.{u}] f)).1 y)) =
          (fun y => r ⊗ₜ[H_S.{u}] valB.{u} n f y) := by
        funext y
        rw [hfwd_tmul, eA.symm_apply_apply]
      rw [harg, hpi_tmul, LinearMap.lTensor_tmul, projB_valB]
  have hright : ∀ g : BAdSubalg n v, fwd (bwdFun g) = g := by
    intro g
    set inv3n : R := algebraMap H_S.{u} R (invThreePowH.{u} n)
    have hinv3n : inv3n * ((3 ^ n : ℕ) : R) = 1 := by
      dsimp [inv3n]
      rw [← map_natCast (algebraMap H_S.{u} R), ← map_mul, invThreePowH_mul, map_one]
    have hsingle : ∀ (y : ZMod (3 ^ (n + 1))) (z : R ⊗[H_S.{u}] A_cov.{u} n)
        (x : ZMod (3 ^ (n + 1))),
        (fwd (LinearMap.lTensor R (projB.{u} n) (LinearMap.lTensor R (singleMap y) z))).1 x =
          inv3n • ∑ c : Fin (3 ^ n),
            if ↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x = y then (σ ^ (c : ℕ)) (eA z) else 0 := by
      intro y z x
      induction z using TensorProduct.induction_on with
      | zero =>
        rw [map_zero, map_zero, map_zero, map_zero]
        change (0 : Ad) = inv3n • ∑ c : Fin (3 ^ n),
          if ↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x = y then (σ ^ (c : ℕ)) 0 else 0
        have hz : ∀ c : Fin (3 ^ n),
            (if ↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x = y then (σ ^ (c : ℕ)) 0 else 0) = 0 := by
          intro c; split_ifs <;> simp
        rw [Finset.sum_congr rfl fun c _ => hz c, Finset.sum_const_zero, smul_zero]
      | add z₁ z₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, map_add]
        change (fwd (LinearMap.lTensor R (projB.{u} n) (LinearMap.lTensor R (singleMap y) z₁))).1 x +
          (fwd (LinearMap.lTensor R (projB.{u} n) (LinearMap.lTensor R (singleMap y) z₂))).1 x = _
        rw [ih₁, ih₂, ← smul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hxy : ↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x = y
        · rw [if_pos hxy, if_pos hxy, if_pos hxy, map_add]
        · rw [if_neg hxy, if_neg hxy, if_neg hxy, add_zero]
      | tmul r a =>
        rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
        have hf : (fwd (r ⊗ₜ[H_S.{u}] projB.{u} n (singleMap y a))).1 x =
            eA (r ⊗ₜ[H_S.{u}] valB.{u} n (projB.{u} n (singleMap y a)) x) := by
          change (algebraMap R Ad r) *
            eA ((1 : R) ⊗ₜ[H_S.{u}] valB.{u} n (projB.{u} n (singleMap y a)) x) = _
          rw [← Algebra.smul_def, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hf, valB_projB]
        have hsmul_inv : ∀ (a' : A_cov.{u} n),
            r ⊗ₜ[H_S.{u}] (invThreePowH.{u} n • a') = inv3n • (r ⊗ₜ[H_S.{u}] a') := fun a' => by
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, TensorProduct.smul_tmul', smul_eq_mul]
        rw [hsmul_inv, map_smul, TensorProduct.tmul_sum, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        have hsing : singleMap y a (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x) =
            Pi.single (M := fun _ : ZMod (3 ^ (n + 1)) => A_cov.{u} n) y a
              (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x) := by
          simp only [singleMap, LinearMap.single_apply]
        rw [hsing]
        by_cases hxy : ↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x = y
        · rw [if_pos hxy, hxy, Pi.single_eq_same, heσ_pow]
        · rw [if_neg hxy, Pi.single_eq_of_ne hxy, map_zero, TensorProduct.tmul_zero, map_zero]
    apply Subtype.ext; funext x
    dsimp only [bwdFun, piInv]
    rw [map_sum (LinearMap.lTensor R (projB.{u} n)), map_sum fwd]
    have hsum_eval : ∀ (s : Finset (ZMod (3 ^ (n + 1)))) (F : ZMod (3 ^ (n + 1)) → BAdSubalg n v),
        (∑ y ∈ s, F y).1 x = ∑ y ∈ s, (F y).1 x := by
      intro s F
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact congr_arg ((F a).1 x + ·) ih
    rw [hsum_eval, Finset.sum_congr rfl fun y _ => hsingle y (eA.symm (g.1 y)) x]
    rw [← Finset.smul_sum, Finset.sum_comm]
    have hg_sigma : ∀ (c : ℕ) (y : ZMod (3 ^ (n + 1))),
        (σ ^ c) (g.1 y) = g.1 ((4 : ZMod (3 ^ (n + 1))) ^ c * y) := by
      intro c y
      induction c generalizing y with
      | zero => simp
      | succ c ih => rw [pow_succ', AlgEquiv.mul_apply, ih, g.2, ← mul_assoc, ← pow_succ']
    have hinner : ∀ c : Fin (3 ^ n),
        (∑ y : ZMod (3 ^ (n + 1)),
          if ↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x = y then (σ ^ (c : ℕ)) (eA (eA.symm (g.1 y))) else 0) =
          g.1 x := by
      intro c
      rw [Finset.sum_ite_eq Finset.univ (↑((fourUnit n)⁻¹ ^ (c : ℕ)) * x),
        if_pos (Finset.mem_univ _), eA.apply_symm_apply, hg_sigma, ← mul_assoc]
      have hmul4 : (4 : ZMod (3 ^ (n + 1))) ^ (c : ℕ) * ↑((fourUnit n)⁻¹ ^ (c : ℕ)) = 1 := by
        have : (fourUnit n) ^ (c : ℕ) * (fourUnit n)⁻¹ ^ (c : ℕ) = 1 := by
          rw [← mul_pow, mul_inv_cancel, one_pow]
        exact congr_arg Units.val this
      rw [hmul4, one_mul]
    rw [Finset.sum_congr rfl fun c _ => hinner c, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Algebra.smul_def, ← mul_assoc,
      ← map_natCast (algebraMap R Ad), ← map_mul, hinv3n, map_one, one_mul]
  exact AlgEquiv.ofBijective fwd ⟨Function.LeftInverse.injective hleft,
    Function.RightInverse.surjective hright⟩

private lemma B_cov_etale_of_equiv (n : ℕ) {R : Type u} [CommRing R] [Algebra H_S.{u} R]
    (v : Rˣ)
    (eA : R ⊗[H_S.{u}] A_cov.{u} n ≃ₐ[R]
      AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R)))
    (heσ : ∀ z, eA (Algebra.TensorProduct.map ((AlgHom.id R R).restrictScalars H_S.{u})
      (sigmaA.{u} n).toAlgHom z) = sigmaAdjoin n v (eA z)) :
    Algebra.Etale R (R ⊗[H_S.{u}] B_cov.{u} n) := by
  set Ad := AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R))
  have : Module.FaithfullyFlat R Ad := adjoinRoot_faithfullyFlat n v
  let eB : R ⊗[H_S.{u}] B_cov.{u} n ≃ₐ[R] BAdSubalg n v :=
    B_cov_baseChange_of_equiv n v eA heσ
  let eTens : Ad ⊗[R] (R ⊗[H_S.{u}] B_cov.{u} n) ≃ₐ[Ad] (ZMod (3 ^ (n + 1)) → Ad) :=
    (Algebra.TensorProduct.congr AlgEquiv.refl eB).trans (alphaAdEquiv n v)
  have : Algebra.Etale Ad (ZMod (3 ^ (n + 1)) → Ad) := inferInstance
  have : Algebra.Etale Ad (Ad ⊗[R] (R ⊗[H_S.{u}] B_cov.{u} n)) :=
    Algebra.Etale.of_equiv eTens.symm
  exact Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat Ad

private lemma B_cov_etale (n : ℕ) : RingHom.Etale (algebraMap H_S.{u} (B_cov.{u} n)) := by
  refine RingHom.Etale.propertyIsLocal.ofLocalizationSpan (algebraMap H_S.{u} (B_cov.{u} n))
    {eH.{u} n 0 0, eH.{u} n 1 1} (span_e00_e11 n) ?_
  rintro ⟨r, hr⟩
  let _ : Algebra (Localization.Away r) (Localization.Away (algebraMap H_S.{u} (B_cov.{u} n) r)) :=
    (Localization.awayMap (algebraMap H_S.{u} (B_cov.{u} n)) r).toAlgebra
  change RingHom.Etale (algebraMap (Localization.Away r) _)
  rw [RingHom.etale_algebraMap]
  let hloc := localizationAwayTensorEquiv (R := H_S.{u}) (S := B_cov.{u} n) r
  rcases hr with rfl | rfl
  · have hu : IsUnit (algebraMap H_S.{u} (Localization.Away (eH.{u} n 0 0)) (eH.{u} n 0 0)) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (eH.{u} n 0 0)) (eH.{u} n 0 0)
    have : Algebra.Etale (Localization.Away (eH.{u} n 0 0))
        (Localization.Away (eH.{u} n 0 0) ⊗[H_S.{u}] B_cov.{u} n) :=
      B_cov_etale_of_equiv n (v0R n hu) (A_cov_baseChange0 n _ hu) (A_cov_baseChange0_sigma n _ hu)
    exact Algebra.Etale.of_equiv hloc
  · have hu : IsUnit (algebraMap H_S.{u} (Localization.Away (eH.{u} n 1 1)) (eH.{u} n 1 1)) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (eH.{u} n 1 1)) (eH.{u} n 1 1)
    have : Algebra.Etale (Localization.Away (eH.{u} n 1 1))
        (Localization.Away (eH.{u} n 1 1) ⊗[H_S.{u}] B_cov.{u} n) :=
      B_cov_etale_of_equiv n (v1R n hu) (A_cov_baseChange1 n _ hu) (A_cov_baseChange1_sigma n _ hu)
    exact Algebra.Etale.of_equiv hloc

private lemma pow_span_top {e0 e1 : H_S.{u}} (hsum : e0 + e1 = 1) (k l : ℕ) :
    ∃ a b : H_S.{u}, a * e0 ^ k + b * e1 ^ l = 1 := by
  have h1 : (1 : H_S.{u}) ∈ Ideal.span ({e0 ^ k, e1 ^ l} : Set H_S.{u}) := by
    have hrad : (1 : H_S.{u}) ∈ (Ideal.span ({e0 ^ k, e1 ^ l} : Set H_S.{u})).radical := by
      have h0 : e0 ∈ (Ideal.span ({e0 ^ k, e1 ^ l} : Set H_S.{u})).radical :=
        ⟨k, Ideal.subset_span (Set.mem_insert _ _)⟩
      have h1' : e1 ∈ (Ideal.span ({e0 ^ k, e1 ^ l} : Set H_S.{u})).radical :=
        ⟨l, Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
      rw [← hsum]
      exact Ideal.add_mem _ h0 h1'
    obtain ⟨m, hm⟩ := hrad
    simpa using hm
  rw [Ideal.mem_span_pair] at h1
  exact h1

private lemma bijective_of_away_add_eq_one {M N : Type u} [AddCommGroup M] [Module H_S.{u} M]
    [AddCommGroup N] [Module H_S.{u} N] (f : M →ₗ[H_S.{u}] N) (e0 e1 : H_S.{u})
    (hsum : e0 + e1 = 1)
    (h0 : Function.Bijective (LinearMap.lTensor (Localization.Away e0) f))
    (h1 : Function.Bijective (LinearMap.lTensor (Localization.Away e1) f)) :
    Function.Bijective f := by
  have heq0 : ∀ (e : H_S.{u}) (m : M),
      ((1 : Localization.Away e) ⊗ₜ[H_S.{u}] m) = 0 → ∃ k : ℕ, e ^ k • m = 0 := by
    intro e m hm
    have hmk := congr_arg (LocalizedModule.equivTensorProduct (Submonoid.powers e) M).symm hm
    rw [LocalizedModule.equivTensorProduct_symm_apply_tmul_one, map_zero,
      ← LocalizedModule.zero_mk (1 : Submonoid.powers e),
      LocalizedModule.mk_eq] at hmk
    obtain ⟨s, hs⟩ := hmk
    obtain ⟨k, hk⟩ := s.2
    refine ⟨k, ?_⟩
    have hs' : s.1 • m = 0 := by simpa [Submonoid.smul_def] using hs
    rwa [← hk] at hs'
  have hsurj_e : ∀ (e : H_S.{u}),
      Function.Surjective (LinearMap.lTensor (Localization.Away e) f) →
      ∀ y : N, ∃ (k : ℕ) (m : M), f m = e ^ k • y := by
    intro e hsurj y
    obtain ⟨z, hz⟩ := hsurj ((1 : Localization.Away e) ⊗ₜ[H_S.{u}] y)
    generalize hu : (LocalizedModule.equivTensorProduct (Submonoid.powers e) M).symm z = u
    induction u using LocalizedModule.induction_on with
    | h m s =>
      obtain ⟨k, hk⟩ := s.2
      have hzk : (LocalizedModule.equivTensorProduct (Submonoid.powers e) M) (LocalizedModule.mk m s) = z := by
        rw [← hu]; exact LinearEquiv.apply_symm_apply _ z
      have htmul : z = Localization.mk (1 : H_S.{u}) s ⊗ₜ[H_S.{u}] m := by
        rw [← hzk, LocalizedModule.equivTensorProduct_apply_mk]
      rw [htmul, LinearMap.lTensor_tmul] at hz
      have hmk := congr_arg (LocalizedModule.equivTensorProduct (Submonoid.powers e) N).symm hz
      rw [LocalizedModule.equivTensorProduct_symm_apply_tmul,
        LocalizedModule.equivTensorProduct_symm_apply_tmul_one, one_smul,
        LocalizedModule.mk_eq] at hmk
      obtain ⟨t, heqj⟩ := hmk
      obtain ⟨j, hj⟩ := t.2
      refine ⟨j + k, (e ^ j) • m, ?_⟩
      have heqj' : t.1 • f m = t.1 • (s.1 • y) := by simpa [Submonoid.smul_def] using heqj
      rw [← hj, ← hk] at heqj'
      rw [map_smul, heqj', ← mul_smul, ← pow_add]
  constructor
  · intro m₁ m₂ hfm
    rw [← sub_eq_zero]
    have hsub : f (m₁ - m₂) = 0 := by rw [map_sub, hfm, sub_self]
    have hm0 : (1 : Localization.Away e0) ⊗ₜ[H_S.{u}] (m₁ - m₂) = 0 := by
      apply h0.1
      rw [LinearMap.lTensor_tmul, hsub, TensorProduct.tmul_zero, map_zero]
    have hm1 : (1 : Localization.Away e1) ⊗ₜ[H_S.{u}] (m₁ - m₂) = 0 := by
      apply h1.1
      rw [LinearMap.lTensor_tmul, hsub, TensorProduct.tmul_zero, map_zero]
    obtain ⟨k, hk⟩ := heq0 e0 (m₁ - m₂) hm0
    obtain ⟨l, hl⟩ := heq0 e1 (m₁ - m₂) hm1
    obtain ⟨a, b, hab⟩ := pow_span_top hsum k l
    calc m₁ - m₂ = (a * e0 ^ k + b * e1 ^ l) • (m₁ - m₂) := by rw [hab, one_smul]
      _ = a • (e0 ^ k • (m₁ - m₂)) + b • (e1 ^ l • (m₁ - m₂)) := by rw [add_smul, mul_smul, mul_smul]
      _ = 0 := by rw [hk, hl, smul_zero, smul_zero, add_zero]
  · intro y
    obtain ⟨k, m0, hm0⟩ := hsurj_e e0 h0.2 y
    obtain ⟨l, m1, hm1⟩ := hsurj_e e1 h1.2 y
    obtain ⟨a, b, hab⟩ := pow_span_top hsum k l
    refine ⟨a • m0 + b • m1, ?_⟩
    rw [map_add, map_smul, map_smul, hm0, hm1, ← mul_smul, ← mul_smul, ← add_smul, hab, one_smul]

private noncomputable def tensorBaseChangeEquiv (R A B : Type u) [CommRing R] [CommRing A]
    [CommRing B] [Algebra H_S.{u} R] [Algebra H_S.{u} A] [Algebra H_S.{u} B] :
    R ⊗[H_S.{u}] (A ⊗[H_S.{u}] B) ≃ₐ[R] (R ⊗[H_S.{u}] A) ⊗[R] (R ⊗[H_S.{u}] B) := by
  let incA : A →ₐ[H_S.{u}] (R ⊗[H_S.{u}] A) ⊗[R] (R ⊗[H_S.{u}] B) :=
    { toFun := fun a => ((1 : R) ⊗ₜ[H_S.{u}] a) ⊗ₜ[R] (1 : R ⊗[H_S.{u}] B)
      map_one' := rfl
      map_mul' := fun a₁ a₂ => by
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
      map_zero' := by rw [TensorProduct.tmul_zero, TensorProduct.zero_tmul]
      map_add' := fun a₁ a₂ => by rw [TensorProduct.tmul_add, TensorProduct.add_tmul]
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          IsScalarTower.algebraMap_apply H_S.{u} R, Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.algebraMap_apply]
        rfl }
  let incB : B →ₐ[H_S.{u}] (R ⊗[H_S.{u}] A) ⊗[R] (R ⊗[H_S.{u}] B) :=
    { toFun := fun b => (1 : R ⊗[H_S.{u}] A) ⊗ₜ[R] ((1 : R) ⊗ₜ[H_S.{u}] b)
      map_one' := rfl
      map_mul' := fun b₁ b₂ => by
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
      map_zero' := by rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero]
      map_add' := fun b₁ b₂ => by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        have h2 : (algebraMap H_S.{u} R r) ⊗ₜ[H_S.{u}] (1 : B) =
            algebraMap H_S.{u} R r • ((1 : R) ⊗ₜ[H_S.{u}] (1 : B)) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h2, ← TensorProduct.smul_tmul, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one, IsScalarTower.algebraMap_apply H_S.{u} R,
          Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply]
        rfl }
  let f1 : A ⊗[H_S.{u}] B →ₐ[H_S.{u}] (R ⊗[H_S.{u}] A) ⊗[R] (R ⊗[H_S.{u}] B) :=
    Algebra.TensorProduct.lift incA incB (fun _ _ => Commute.all _ _)
  let fwdH : R ⊗[H_S.{u}] (A ⊗[H_S.{u}] B) →ₐ[H_S.{u}] (R ⊗[H_S.{u}] A) ⊗[R] (R ⊗[H_S.{u}] B) :=
    Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom H_S.{u} R ((R ⊗[H_S.{u}] A) ⊗[R] (R ⊗[H_S.{u}] B)))
      f1 (fun _ _ => Commute.all _ _)
  let fwd : R ⊗[H_S.{u}] (A ⊗[H_S.{u}] B) →ₐ[R] (R ⊗[H_S.{u}] A) ⊗[R] (R ⊗[H_S.{u}] B) :=
    { fwdH with
      commutes' := fun r => by
        change fwdH (r ⊗ₜ[H_S.{u}] (1 : A ⊗[H_S.{u}] B)) = _
        simp [fwdH] }
  let gA : R ⊗[H_S.{u}] A →ₐ[R] R ⊗[H_S.{u}] (A ⊗[H_S.{u}] B) :=
    Algebra.TensorProduct.lift (Algebra.ofId R _)
      ((Algebra.TensorProduct.includeRight (R := H_S.{u}) (A := R) (B := A ⊗[H_S.{u}] B)).comp
        (Algebra.TensorProduct.includeLeft (R := H_S.{u}) (A := A) (B := B)))
      (fun _ _ => Commute.all _ _)
  let gB : R ⊗[H_S.{u}] B →ₐ[R] R ⊗[H_S.{u}] (A ⊗[H_S.{u}] B) :=
    Algebra.TensorProduct.lift (Algebra.ofId R _)
      ((Algebra.TensorProduct.includeRight (R := H_S.{u}) (A := R) (B := A ⊗[H_S.{u}] B)).comp
        (Algebra.TensorProduct.includeRight (R := H_S.{u}) (A := A) (B := B)))
      (fun _ _ => Commute.all _ _)
  let bwd : (R ⊗[H_S.{u}] A) ⊗[R] (R ⊗[H_S.{u}] B) →ₐ[R] R ⊗[H_S.{u}] (A ⊗[H_S.{u}] B) :=
    Algebra.TensorProduct.lift gA gB (fun _ _ => Commute.all _ _)
  have hfwd_tmul : ∀ (r : R) (a : A) (b : B),
      fwd (r ⊗ₜ[H_S.{u}] (a ⊗ₜ[H_S.{u}] b)) = (r ⊗ₜ[H_S.{u}] a) ⊗ₜ[R] ((1 : R) ⊗ₜ[H_S.{u}] b) := by
    intro r a b
    change algebraMap R ((R ⊗[H_S.{u}] A) ⊗[R] (R ⊗[H_S.{u}] B)) r *
      ((((1 : R) ⊗ₜ[H_S.{u}] a) ⊗ₜ[R] (1 : R ⊗[H_S.{u}] B)) *
        ((1 : R ⊗[H_S.{u}] A) ⊗ₜ[R] ((1 : R) ⊗ₜ[H_S.{u}] b))) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, one_mul]
    rfl
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Algebra.TensorProduct.ext'
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add]
      exact congrArg₂ (· + ·) ih₁ ih₂
    | tmul r₁ a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y₁ y₂ ih₁ ih₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add]
        exact congrArg₂ (· + ·) ih₁ ih₂
      | tmul r₂ b =>
        have hbwd : bwd ((r₁ ⊗ₜ[H_S.{u}] a) ⊗ₜ[R] (r₂ ⊗ₜ[H_S.{u}] b)) =
            (r₁ * r₂) ⊗ₜ[H_S.{u}] (a ⊗ₜ[H_S.{u}] b) := by
          dsimp [bwd, gA, gB]
          simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        simp only [AlgHom.comp_apply, AlgHom.id_apply, hbwd, hfwd_tmul]
        have h1 : (r₁ * r₂) ⊗ₜ[H_S.{u}] a = r₂ • (r₁ ⊗ₜ[H_S.{u}] a) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm]
        rw [h1, TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · apply Algebra.TensorProduct.ext'
    intro r w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w₁ w₂ ih₁ ih₂ =>
      rw [TensorProduct.tmul_add, map_add, map_add]
      exact congrArg₂ (· + ·) ih₁ ih₂
    | tmul a b =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, hfwd_tmul]
      dsimp [bwd, gA, gB]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private lemma tensorBaseChangeEquiv_tmul (R A B : Type u) [CommRing R] [CommRing A]
    [CommRing B] [Algebra H_S.{u} R] [Algebra H_S.{u} A] [Algebra H_S.{u} B]
    (r : R) (a : A) (b : B) :
    tensorBaseChangeEquiv R A B (r ⊗ₜ[H_S.{u}] (a ⊗ₜ[H_S.{u}] b)) =
      (r ⊗ₜ[H_S.{u}] a) ⊗ₜ[R] ((1 : R) ⊗ₜ[H_S.{u}] b) := by
  dsimp [tensorBaseChangeEquiv]
  change algebraMap R ((R ⊗[H_S.{u}] A) ⊗[R] (R ⊗[H_S.{u}] B)) r *
    ((((1 : R) ⊗ₜ[H_S.{u}] a) ⊗ₜ[R] (1 : R ⊗[H_S.{u}] B)) *
      ((1 : R ⊗[H_S.{u}] A) ⊗ₜ[R] ((1 : R) ⊗ₜ[H_S.{u}] b))) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul, one_mul]
  rfl

private noncomputable def piTensorLinearEquiv {R M : Type u} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra H_S.{u} R] [AddCommGroup M] [Module H_S.{u} M] :
    R ⊗[H_S.{u}] (ι → M) ≃ₗ[R] (ι → R ⊗[H_S.{u}] M) := by
  let fwd : R ⊗[H_S.{u}] (ι → M) →ₗ[R] (ι → R ⊗[H_S.{u}] M) :=
    LinearMap.pi fun i => LinearMap.baseChange R (LinearMap.proj (R := H_S.{u}) (φ := fun _ : ι => M) i)
  let bwd : (ι → R ⊗[H_S.{u}] M) →ₗ[R] R ⊗[H_S.{u}] (ι → M) :=
    ∑ i : ι, (LinearMap.baseChange R (LinearMap.single H_S.{u} (fun _ : ι => M) i)).comp
      (LinearMap.proj (R := R) (φ := fun _ : ι => R ⊗[H_S.{u}] M) i)
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext
    intro g
    funext i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, LinearMap.pi_apply, bwd,
      LinearMap.coe_sum, Finset.sum_apply, map_sum, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · generalize g i = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul r m =>
        simp [LinearMap.baseChange_tmul, LinearMap.single_apply, Pi.single_eq_same]
    · intro j _ hji
      generalize g j = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | tmul r m =>
        simp [LinearMap.baseChange_tmul, LinearMap.single_apply, Pi.single_eq_of_ne (Ne.symm hji)]
    · intro h; exact absurd (Finset.mem_univ i) h
  · apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hx hy
    | tmul r f =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, LinearMap.coe_sum,
        Finset.sum_apply, LinearMap.proj_apply, LinearMap.pi_apply, LinearMap.baseChange_tmul]
      rw [← TensorProduct.tmul_sum]
      congr 1
      ext j
      simp [Finset.sum_apply, LinearMap.single_apply, Pi.single_apply]

private lemma piTensorLinearEquiv_tmul {R M : Type u} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra H_S.{u} R] [AddCommGroup M] [Module H_S.{u} M]
    (r : R) (f : ι → M) (i : ι) :
    piTensorLinearEquiv (R := R) (M := M) (r ⊗ₜ[H_S.{u}] f) i = r ⊗ₜ[H_S.{u}] (f i) :=
  LinearMap.baseChange_tmul (LinearMap.proj (R := H_S.{u}) (φ := fun _ : ι => M) i) r f

private noncomputable def alphaMap (n : ℕ) :
    A_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n →ₐ[A_cov.{u} n] (ZMod (3 ^ (n + 1)) → A_cov.{u} n) :=
  let fH : A_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n →ₐ[H_S.{u}] (ZMod (3 ^ (n + 1)) → A_cov.{u} n) :=
    Algebra.TensorProduct.lift (Pi.constAlgHom H_S.{u} (ZMod (3 ^ (n + 1))) (A_cov.{u} n))
      (valB.{u} n) (fun _ _ => Commute.all _ _)
  { fH with
    commutes' := fun a => by
      change fH (a ⊗ₜ[H_S.{u}] (1 : B_cov.{u} n)) = fun _ => a
      ext x
      simp only [fH, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      rfl }

private lemma alphaMap_tmul (n : ℕ) (a : A_cov.{u} n) (f : B_cov.{u} n) (x : ZMod (3 ^ (n + 1))) :
    alphaMap.{u} n (a ⊗ₜ[H_S.{u}] f) x = a * valB.{u} n f x := by
  change (Pi.constAlgHom H_S.{u} (ZMod (3 ^ (n + 1))) (A_cov.{u} n) a * valB.{u} n f) x = _
  rfl

private lemma alphaMap_bijective_of_equiv (n : ℕ) {R : Type u} [CommRing R] [Algebra H_S.{u} R]
    (v : Rˣ)
    (eA : R ⊗[H_S.{u}] A_cov.{u} n ≃ₐ[R]
      AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R)))
    (heσ : ∀ z, eA (Algebra.TensorProduct.map ((AlgHom.id R R).restrictScalars H_S.{u})
      (sigmaA.{u} n).toAlgHom z) = sigmaAdjoin n v (eA z)) :
    Function.Bijective (LinearMap.lTensor R ((alphaMap.{u} n).toLinearMap.restrictScalars H_S.{u})) := by
  set Ad := AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : R))
  let eB : R ⊗[H_S.{u}] B_cov.{u} n ≃ₐ[R] BAdSubalg n v :=
    B_cov_baseChange_of_equiv n v eA heσ
  let eL1 : R ⊗[H_S.{u}] (A_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n) ≃ₗ[R]
      (R ⊗[H_S.{u}] A_cov.{u} n) ⊗[R] (R ⊗[H_S.{u}] B_cov.{u} n) :=
    (tensorBaseChangeEquiv R (A_cov.{u} n) (B_cov.{u} n)).toLinearEquiv
  let eL2 : (R ⊗[H_S.{u}] A_cov.{u} n) ⊗[R] (R ⊗[H_S.{u}] B_cov.{u} n) ≃ₗ[R]
      Ad ⊗[R] BAdSubalg n v :=
    TensorProduct.congr eA.toLinearEquiv eB.toLinearEquiv
  let eL : R ⊗[H_S.{u}] (A_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n) ≃ₗ[R]
      (ZMod (3 ^ (n + 1)) → Ad) :=
    (eL1.trans eL2).trans ((alphaAdEquiv n v).toLinearEquiv.restrictScalars R)
  let eR : R ⊗[H_S.{u}] (ZMod (3 ^ (n + 1)) → A_cov.{u} n) ≃ₗ[R]
      (ZMod (3 ^ (n + 1)) → Ad) :=
    (piTensorLinearEquiv (R := R) (M := A_cov.{u} n) (ι := ZMod (3 ^ (n + 1)))).trans
      (LinearEquiv.piCongrRight fun _ => eA.toLinearEquiv)
  have hcomm : ∀ z, eR (LinearMap.lTensor R ((alphaMap.{u} n).toLinearMap.restrictScalars H_S.{u}) z) = eL z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | tmul r w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w₁ w₂ ih₁ ih₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, ih₁, ih₂]
      | tmul a f =>
        ext x
        rw [LinearMap.lTensor_tmul]
        have hLHS : eR (r ⊗ₜ[H_S.{u}] (((alphaMap.{u} n).toLinearMap.restrictScalars H_S.{u}) (a ⊗ₜ[H_S.{u}] f))) x =
            eA (r ⊗ₜ[H_S.{u}] (a * valB.{u} n f x)) := by
          change eA (piTensorLinearEquiv (R := R) (M := A_cov.{u} n)
            (r ⊗ₜ[H_S.{u}] alphaMap.{u} n (a ⊗ₜ[H_S.{u}] f)) x) = _
          rw [piTensorLinearEquiv_tmul, alphaMap_tmul]
        have hRHS : eL (r ⊗ₜ[H_S.{u}] (a ⊗ₜ[H_S.{u}] f)) x =
            eA (r ⊗ₜ[H_S.{u}] a) * (eB ((1 : R) ⊗ₜ[H_S.{u}] f)).1 x := by
          dsimp [eL, eL1, eL2]
          change (alphaAdEquiv n v) (TensorProduct.congr eA.toLinearEquiv eB.toLinearEquiv
            (tensorBaseChangeEquiv R (A_cov.{u} n) (B_cov.{u} n) (r ⊗ₜ[H_S.{u}] (a ⊗ₜ[H_S.{u}] f)))) x = _
          rw [tensorBaseChangeEquiv_tmul, TensorProduct.congr_tmul]
          change (Pi.constAlgHom R (ZMod (3 ^ (n + 1))) Ad (eA (r ⊗ₜ[H_S.{u}] a)) *
            (eB ((1 : R) ⊗ₜ[H_S.{u}] f)).1) x = _
          rfl
        have heB_val : (eB ((1 : R) ⊗ₜ[H_S.{u}] f)).1 x = eA ((1 : R) ⊗ₜ[H_S.{u}] valB.{u} n f x) := by
          change (algebraMap R Ad 1) * eA ((1 : R) ⊗ₜ[H_S.{u}] valB.{u} n f x) = _
          rw [map_one, one_mul]
        rw [hLHS, hRHS, heB_val, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hbij : Function.Bijective (eR ∘ LinearMap.lTensor R ((alphaMap.{u} n).toLinearMap.restrictScalars H_S.{u})) := by
    have heq : (eR ∘ LinearMap.lTensor R ((alphaMap.{u} n).toLinearMap.restrictScalars H_S.{u})) = eL :=
      funext hcomm
    rw [heq]; exact eL.bijective
  exact (Function.Bijective.of_comp_iff' eR.bijective _).mp hbij

private noncomputable def alphaEquiv (n : ℕ) :
    A_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n ≃ₐ[A_cov.{u} n] (ZMod (3 ^ (n + 1)) → A_cov.{u} n) := by
  refine AlgEquiv.ofBijective (alphaMap.{u} n) ?_
  refine bijective_of_away_add_eq_one ((alphaMap.{u} n).toLinearMap.restrictScalars H_S.{u})
    (eH.{u} n 0 0) (eH.{u} n 1 1) (ELam_trace (tn.{u} n)) ?_ ?_
  · have hu : IsUnit (algebraMap H_S.{u} (Localization.Away (eH.{u} n 0 0)) (eH.{u} n 0 0)) :=
      IsLocalization.Away.algebraMap_isUnit (eH.{u} n 0 0)
    exact alphaMap_bijective_of_equiv n (v0R n hu) (A_cov_baseChange0 n _ hu)
      (A_cov_baseChange0_sigma n _ hu)
  · have hu : IsUnit (algebraMap H_S.{u} (Localization.Away (eH.{u} n 1 1)) (eH.{u} n 1 1)) :=
      IsLocalization.Away.algebraMap_isUnit (eH.{u} n 1 1)
    exact alphaMap_bijective_of_equiv n (v1R n hu) (A_cov_baseChange1 n _ hu)
      (A_cov_baseChange1_sigma n _ hu)

private noncomputable def P_inv (n : ℕ) : A_cov.{u} n →ₗ[H_S.{u}] A_cov.{u} n where
  toFun a := invThreePowH.{u} n • ∑ c : Fin (3 ^ n), ((sigmaA.{u} n) ^ (c : ℕ)) a
  map_add' a b := by
    have h : (∑ c : Fin (3 ^ n), ((sigmaA.{u} n) ^ (c : ℕ)) (a + b)) =
        (∑ c : Fin (3 ^ n), (((sigmaA.{u} n) ^ (c : ℕ)) a + ((sigmaA.{u} n) ^ (c : ℕ)) b)) :=
      Finset.sum_congr rfl (fun c _ => map_add ((sigmaA.{u} n) ^ (c : ℕ)) a b)
    rw [h, Finset.sum_add_distrib, smul_add]
  map_smul' r a := by
    simp only [RingHom.id_apply]
    have h : (∑ c : Fin (3 ^ n), ((sigmaA.{u} n) ^ (c : ℕ)) (r • a)) =
        (∑ c : Fin (3 ^ n), r • ((sigmaA.{u} n) ^ (c : ℕ)) a) :=
      Finset.sum_congr rfl (fun c _ => map_smul ((sigmaA.{u} n) ^ (c : ℕ)) r a)
    rw [h, ← Finset.smul_sum, smul_comm]

private lemma P_inv_algebraMap (n : ℕ) (r : H_S.{u}) :
    P_inv.{u} n (algebraMap H_S.{u} (A_cov.{u} n) r) = algebraMap H_S.{u} (A_cov.{u} n) r := by
  dsimp [P_inv]
  have h1 : ∀ c : Fin (3 ^ n), ((sigmaA.{u} n) ^ (c : ℕ)) (algebraMap H_S.{u} (A_cov.{u} n) r) =
      algebraMap H_S.{u} (A_cov.{u} n) r := fun c => AlgEquiv.commutes _ r
  rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap H_S.{u} (A_cov.{u} n)),
    ← map_mul, invThreePowH_mul, map_one, one_mul]

private lemma algebraMap_A_cov_injective (n : ℕ) :
    Function.Injective (algebraMap H_S.{u} (A_cov.{u} n)) := by
  have hloc : ∀ (e : H_S.{u}) (v : (Localization.Away e)ˣ)
      (eA : Localization.Away e ⊗[H_S.{u}] A_cov.{u} n ≃ₐ[Localization.Away e]
        AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : Localization.Away e))),
      ∀ r : H_S.{u}, algebraMap H_S.{u} (A_cov.{u} n) r = 0 → ∃ k : ℕ, e ^ k * r = 0 := by
    intro e v eA r hr
    by_cases hR : Nontrivial (Localization.Away e)
    · have : Nontrivial (Localization.Away e) := hR
      set fP : (Localization.Away e)[X] := Polynomial.X ^ (3 ^ n) - Polynomial.C (v : Localization.Away e)
      have hmon : fP.Monic := Polynomial.monic_X_pow_sub_C (v : Localization.Away e) (by positivity)
      let pb := AdjoinRoot.powerBasis' hmon
      have hdim : pb.dim = 3 ^ n := by
        dsimp [pb]; rw [AdjoinRoot.powerBasis'_dim]; exact Polynomial.natDegree_X_pow_sub_C
      have hinj : Function.Injective (algebraMap (Localization.Away e) (AdjoinRoot fP)) := by
        intro x y hxy
        let i0 : Fin pb.dim := ⟨0, by rw [hdim]; positivity⟩
        have hrep : ∀ c : Localization.Away e, pb.basis.repr (algebraMap (Localization.Away e) (AdjoinRoot fP) c) i0 = c := fun c => by
          have hb0 : pb.basis i0 = 1 := by
            rw [pb.basis_eq_pow]; simp [i0]
          rw [Algebra.algebraMap_eq_smul_one, ← hb0, map_smul, Finsupp.smul_apply,
            pb.basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
        rw [← hrep x, ← hrep y, hxy]
      have hzero : algebraMap (Localization.Away e) (AdjoinRoot fP) (algebraMap H_S.{u} (Localization.Away e) r) = 0 := by
        have h1 : algebraMap (Localization.Away e) (AdjoinRoot fP) (algebraMap H_S.{u} (Localization.Away e) r) =
            eA ((algebraMap H_S.{u} (Localization.Away e) r) ⊗ₜ[H_S.{u}] (1 : A_cov.{u} n)) := (eA.commutes _).symm
        rw [h1]
        have h2 : (algebraMap H_S.{u} (Localization.Away e) r) ⊗ₜ[H_S.{u}] (1 : A_cov.{u} n) =
            (1 : Localization.Away e) ⊗ₜ[H_S.{u}] (algebraMap H_S.{u} (A_cov.{u} n) r) := by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
        rw [h2, hr, TensorProduct.tmul_zero, map_zero]
      have hloc0 : algebraMap H_S.{u} (Localization.Away e) r = 0 := hinj (by rw [hzero, map_zero])
      rw [IsLocalization.map_eq_zero_iff (Submonoid.powers e)] at hloc0
      obtain ⟨⟨s, k, hk⟩, hs⟩ := hloc0
      exact ⟨k, by simpa [hk] using hs⟩
    · have : Subsingleton (Localization.Away e) := not_nontrivial_iff_subsingleton.mp hR
      have hloc0 : algebraMap H_S.{u} (Localization.Away e) r = 0 := Subsingleton.elim _ _
      rw [IsLocalization.map_eq_zero_iff (Submonoid.powers e)] at hloc0
      obtain ⟨⟨s, k, hk⟩, hs⟩ := hloc0
      exact ⟨k, by simpa [hk] using hs⟩
  rw [injective_iff_map_eq_zero]
  intro r hr
  have hu0 : IsUnit (algebraMap H_S.{u} (Localization.Away (eH.{u} n 0 0)) (eH.{u} n 0 0)) :=
    IsLocalization.Away.algebraMap_isUnit (eH.{u} n 0 0)
  have hu1 : IsUnit (algebraMap H_S.{u} (Localization.Away (eH.{u} n 1 1)) (eH.{u} n 1 1)) :=
    IsLocalization.Away.algebraMap_isUnit (eH.{u} n 1 1)
  obtain ⟨k, hk⟩ := hloc _ (v0R n hu0) (A_cov_baseChange0 n _ hu0) r hr
  obtain ⟨l, hl⟩ := hloc _ (v1R n hu1) (A_cov_baseChange1 n _ hu1) r hr
  obtain ⟨a, b, hab⟩ := pow_span_top (ELam_trace (tn.{u} n)) k l
  change a * eH.{u} n 0 0 ^ k + b * eH.{u} n 1 1 ^ l = 1 at hab
  calc r = (a * eH.{u} n 0 0 ^ k + b * eH.{u} n 1 1 ^ l) * r := by rw [hab, one_mul]
    _ = a * (eH.{u} n 0 0 ^ k * r) + b * (eH.{u} n 1 1 ^ l * r) := by ring
    _ = 0 := by rw [hk, hl, mul_zero, mul_zero, add_zero]

set_option maxHeartbeats 800000 in
private lemma P_inv_mem_range_local (n : ℕ) (a : A_cov.{u} n) (e : H_S.{u})
    (v : (Localization.Away e)ˣ)
    (eA : Localization.Away e ⊗[H_S.{u}] A_cov.{u} n ≃ₐ[Localization.Away e]
      AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : Localization.Away e)))
    (heσ : ∀ z, eA (Algebra.TensorProduct.map
      ((AlgHom.id (Localization.Away e) (Localization.Away e)).restrictScalars H_S.{u})
      (sigmaA.{u} n).toAlgHom z) = sigmaAdjoin n v (eA z)) :
    ∃ (k : ℕ) (r : H_S.{u}), algebraMap H_S.{u} (A_cov.{u} n) r = e ^ k • P_inv.{u} n a := by
  by_cases hR : Nontrivial (Localization.Away e)
  · have : Nontrivial (Localization.Away e) := hR
    let fP : (Localization.Away e)[X] := Polynomial.X ^ (3 ^ n) - Polynomial.C (v : Localization.Away e)
    let zR : Localization.Away e := algebraMap H_S.{u} (Localization.Away e) (kToH (zeta.{u} n))
    let inv3n : Localization.Away e := algebraMap H_S.{u} (Localization.Away e) (invThreePowH.{u} n)
    have hinv3n : inv3n * ((3 ^ n : ℕ) : Localization.Away e) = 1 := by
      dsimp [inv3n]; rw [← map_natCast (algebraMap H_S.{u} (Localization.Away e)),
        ← map_mul, invThreePowH_mul, map_one]
    have hAd_P : ∀ z : AdjoinRoot fP, ∃ c : Localization.Away e,
        inv3n • ∑ j : Fin (3 ^ n), ((sigmaAdjoin n v) ^ (j : ℕ)) z =
          algebraMap (Localization.Away e) (AdjoinRoot fP) c := by
      intro z
      have hmon : fP.Monic := Polynomial.monic_X_pow_sub_C (v : Localization.Away e) (by positivity)
      let pb := AdjoinRoot.powerBasis' hmon
      have hz_sum : z = ∑ i : Fin pb.dim, pb.basis.repr z i • pb.basis i :=
        (pb.basis.sum_repr z).symm
      have hdim : pb.dim = 3 ^ n := by
        dsimp [pb]; rw [AdjoinRoot.powerBasis'_dim]; exact Polynomial.natDegree_X_pow_sub_C
      have hterm : ∀ i : Fin pb.dim,
          inv3n • ∑ j : Fin (3 ^ n), ((sigmaAdjoin n v) ^ (j : ℕ)) (pb.basis.repr z i • pb.basis i) =
            if (i : ℕ) = 0 then algebraMap (Localization.Away e) (AdjoinRoot fP) (pb.basis.repr z i) else 0 := by
        intro i
        have hbi : pb.basis i = (AdjoinRoot.root fP) ^ (i : ℕ) := by
          rw [pb.basis_eq_pow]; rfl
        have hσi : ∀ j : Fin (3 ^ n),
            ((sigmaAdjoin n v) ^ (j : ℕ)) (pb.basis.repr z i • pb.basis i) =
              ((zR ^ (i : ℕ)) ^ (j : ℕ) * pb.basis.repr z i) • (AdjoinRoot.root fP) ^ (i : ℕ) := by
          intro j
          rw [map_smul, hbi, map_pow, sigmaAdjoin_pow_root, _root_.smul_pow, smul_smul,
            mul_comm (pb.basis.repr z i), ← pow_mul, mul_comm (j : ℕ), pow_mul]
        simp_rw [hσi, ← Finset.sum_smul, ← Finset.sum_mul]
        by_cases hi0 : (i : ℕ) = 0
        · rw [if_pos hi0, hi0, pow_zero, pow_zero]
          simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one, smul_smul]
          rw [← mul_assoc, hinv3n, one_mul, Algebra.algebraMap_eq_smul_one]
        · rw [if_neg hi0]
          have hlt : (i : ℕ) < 3 ^ n := hdim ▸ i.isLt
          have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
          have hsum0 : ∑ j : Fin (3 ^ n), (zR ^ (i : ℕ)) ^ (j : ℕ) = 0 := by
            have hK := sum_zeta_pow.{u} n (i : ℕ) hpos hlt
            have hmap := congr_arg (algebraMap H_S.{u} (Localization.Away e) ∘ kToH.{u}) hK
            simpa [zR, map_sum, map_pow] using hmap
          rw [hsum0, zero_mul, zero_smul, smul_zero]
      have hfull : inv3n • ∑ j : Fin (3 ^ n), ((sigmaAdjoin n v) ^ (j : ℕ)) z =
          ∑ i : Fin pb.dim, if (i : ℕ) = 0 then
            algebraMap (Localization.Away e) (AdjoinRoot fP) (pb.basis.repr z i) else 0 := by
        conv_lhs => rw [hz_sum]
        have h1 : (∑ j : Fin (3 ^ n), ((sigmaAdjoin n v) ^ (j : ℕ))
            (∑ i : Fin pb.dim, pb.basis.repr z i • pb.basis i)) =
            ∑ i : Fin pb.dim, ∑ j : Fin (3 ^ n),
              ((sigmaAdjoin n v) ^ (j : ℕ)) (pb.basis.repr z i • pb.basis i) := by
          simp_rw [map_sum]
          exact Finset.sum_comm
        rw [h1, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => hterm i
      rw [hfull]
      let i0 : Fin pb.dim := ⟨0, by rw [hdim]; positivity⟩
      refine ⟨pb.basis.repr z i0, ?_⟩
      rw [Finset.sum_eq_single i0]
      · simp [i0]
      · intro i _ hne
        rw [if_neg (fun h => hne (Fin.ext h))]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have heσ_pow : ∀ (c : ℕ) (w : Localization.Away e ⊗[H_S.{u}] A_cov.{u} n),
        eA (Algebra.TensorProduct.map
          ((AlgHom.id (Localization.Away e) (Localization.Away e)).restrictScalars H_S.{u})
          ((sigmaA.{u} n) ^ c).toAlgHom w) = ((sigmaAdjoin n v) ^ c) (eA w) := by
      intro c
      induction c with
      | zero =>
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy =>
          rw [map_add, map_add, hx, hy, ← map_add, ← map_add]
        | tmul r x => simp
      | succ c ih =>
        intro w
        have hcomp : Algebra.TensorProduct.map
            ((AlgHom.id (Localization.Away e) (Localization.Away e)).restrictScalars H_S.{u})
            ((sigmaA.{u} n) ^ (c + 1)).toAlgHom w =
          Algebra.TensorProduct.map
            ((AlgHom.id (Localization.Away e) (Localization.Away e)).restrictScalars H_S.{u})
            (sigmaA.{u} n).toAlgHom
            (Algebra.TensorProduct.map
              ((AlgHom.id (Localization.Away e) (Localization.Away e)).restrictScalars H_S.{u})
              ((sigmaA.{u} n) ^ c).toAlgHom w) := by
          induction w using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
          | tmul r x => simp [pow_succ']
        have hstep : (sigmaAdjoin n v) ^ (c + 1) = (sigmaAdjoin n v) * ((sigmaAdjoin n v) ^ c) :=
          pow_succ' (sigmaAdjoin n v) c
        rw [hcomp, heσ, ih, hstep]
        rfl
    obtain ⟨c, hc⟩ := hAd_P (eA ((1 : Localization.Away e) ⊗ₜ[H_S.{u}] a))
    have h1P : eA ((1 : Localization.Away e) ⊗ₜ[H_S.{u}] P_inv.{u} n a) =
        algebraMap (Localization.Away e) (AdjoinRoot fP) c := by
      rw [← hc]
      dsimp [P_inv]
      have hsm : (1 : Localization.Away e) ⊗ₜ[H_S.{u}]
          (invThreePowH.{u} n • ∑ j : Fin (3 ^ n), ((sigmaA.{u} n) ^ (j : ℕ)) a) =
          inv3n • ((1 : Localization.Away e) ⊗ₜ[H_S.{u}] ∑ j : Fin (3 ^ n), ((sigmaA.{u} n) ^ (j : ℕ)) a) := by
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        symm
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hsum_tmul : ∀ (s : Finset (Fin (3 ^ n))) (g : Fin (3 ^ n) → A_cov.{u} n),
          eA ((1 : Localization.Away e) ⊗ₜ[H_S.{u}] (∑ j ∈ s, g j)) =
            ∑ j ∈ s, eA ((1 : Localization.Away e) ⊗ₜ[H_S.{u}] g j) := by
        intro s g
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, TensorProduct.tmul_add, map_add, ih]
      have hsm_mul : inv3n • ((1 : Localization.Away e) ⊗ₜ[H_S.{u}] ∑ j : Fin (3 ^ n), ((sigmaA.{u} n) ^ (j : ℕ)) a) =
          algebraMap (Localization.Away e) (Localization.Away e ⊗[H_S.{u}] A_cov.{u} n) inv3n *
            ((1 : Localization.Away e) ⊗ₜ[H_S.{u}] ∑ j : Fin (3 ^ n), ((sigmaA.{u} n) ^ (j : ℕ)) a) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rfl
      have hsm_eA : eA (inv3n • ((1 : Localization.Away e) ⊗ₜ[H_S.{u}] ∑ j : Fin (3 ^ n), ((sigmaA.{u} n) ^ (j : ℕ)) a)) =
          inv3n • eA ((1 : Localization.Away e) ⊗ₜ[H_S.{u}] ∑ j : Fin (3 ^ n), ((sigmaA.{u} n) ^ (j : ℕ)) a) := by
        rw [hsm_mul, map_mul, eA.commutes, ← Algebra.smul_def]
      rw [hsm, hsm_eA, hsum_tmul]
      apply congrArg (inv3n • ·)
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := heσ_pow (j : ℕ) ((1 : Localization.Away e) ⊗ₜ[H_S.{u}] a)
      rw [Algebra.TensorProduct.map_tmul] at hj
      exact hj
    have hten : (1 : Localization.Away e) ⊗ₜ[H_S.{u}] P_inv.{u} n a = c ⊗ₜ[H_S.{u}] (1 : A_cov.{u} n) := by
      apply eA.injective
      rw [h1P]
      exact (eA.commutes c).symm
    obtain ⟨⟨r0, s0_sub⟩, hc_eq⟩ := IsLocalization.surj (Submonoid.powers e) c
    obtain ⟨m0, hm0⟩ := s0_sub.2
    have hc_mk : c = Localization.mk r0 s0_sub := by
      rw [Localization.mk_eq_mk', IsLocalization.eq_mk'_iff_mul_eq]
      exact hc_eq
    have hmk_eq := congr_arg (LocalizedModule.equivTensorProduct (Submonoid.powers e) (A_cov.{u} n)).symm hten
    rw [LocalizedModule.equivTensorProduct_symm_apply_tmul_one] at hmk_eq
    have hrhs : (LocalizedModule.equivTensorProduct (Submonoid.powers e) (A_cov.{u} n)).symm
        (c ⊗ₜ[H_S.{u}] (1 : A_cov.{u} n)) =
        LocalizedModule.mk (algebraMap H_S.{u} (A_cov.{u} n) r0) s0_sub := by
      rw [hc_mk]
      have h1 : Localization.mk r0 s0_sub ⊗ₜ[H_S.{u}] (1 : A_cov.{u} n) =
          Localization.mk (1 : H_S.{u}) s0_sub ⊗ₜ[H_S.{u}] (algebraMap H_S.{u} (A_cov.{u} n) r0) := by
        have hr : Localization.mk r0 s0_sub = r0 • Localization.mk (1 : H_S.{u}) s0_sub := by
          rw [Algebra.smul_def]
          change Localization.mk r0 s0_sub = Localization.mk r0 1 * Localization.mk 1 s0_sub
          rw [Localization.mk_mul, mul_one, one_mul]
        rw [hr, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
      rw [h1, ← LocalizedModule.equivTensorProduct_apply_mk, LinearEquiv.symm_apply_apply]
    rw [hrhs, LocalizedModule.mk_eq] at hmk_eq
    obtain ⟨t_sub, ht⟩ := hmk_eq
    obtain ⟨j, hj⟩ := t_sub.2
    have ht' : t_sub.1 • (s0_sub.1 • P_inv.{u} n a) =
        t_sub.1 • ((1 : H_S.{u}) • algebraMap H_S.{u} (A_cov.{u} n) r0) := by
      simpa [Submonoid.smul_def] using ht
    have hpow_t : t_sub.1 = e ^ j := hj.symm
    have hpow_s : s0_sub.1 = e ^ m0 := hm0.symm
    rw [hpow_t, hpow_s, one_smul, ← mul_smul, ← pow_add] at ht'
    rw [Algebra.smul_def (r := e ^ j), ← map_mul] at ht'
    exact ⟨j + m0, e ^ j * r0, ht'.symm⟩
  · have : Subsingleton (Localization.Away e) := not_nontrivial_iff_subsingleton.mp hR
    have hloc0 : algebraMap H_S.{u} (Localization.Away e) 1 = 0 := Subsingleton.elim _ _
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers e)] at hloc0
    obtain ⟨s_sub, hs⟩ := hloc0
    obtain ⟨k, hk⟩ := s_sub.2
    have hek : e ^ k = 0 := by simpa [hk] using hs
    exact ⟨k, 0, by rw [map_zero, hek, zero_smul]⟩

private lemma P_inv_mem_range (n : ℕ) (a : A_cov.{u} n) :
    ∃ r : H_S.{u}, algebraMap H_S.{u} (A_cov.{u} n) r = P_inv.{u} n a := by
  have hu0 : IsUnit (algebraMap H_S.{u} (Localization.Away (eH.{u} n 0 0)) (eH.{u} n 0 0)) :=
    IsLocalization.Away.algebraMap_isUnit (eH.{u} n 0 0)
  have hu1 : IsUnit (algebraMap H_S.{u} (Localization.Away (eH.{u} n 1 1)) (eH.{u} n 1 1)) :=
    IsLocalization.Away.algebraMap_isUnit (eH.{u} n 1 1)
  obtain ⟨k, r0, hr0⟩ := P_inv_mem_range_local n a _ (v0R n hu0)
    (A_cov_baseChange0 n _ hu0) (A_cov_baseChange0_sigma n _ hu0)
  obtain ⟨l, r1, hr1⟩ := P_inv_mem_range_local n a _ (v1R n hu1)
    (A_cov_baseChange1 n _ hu1) (A_cov_baseChange1_sigma n _ hu1)
  obtain ⟨c0, c1, hc⟩ := pow_span_top (ELam_trace (tn.{u} n)) k l
  change c0 * eH.{u} n 0 0 ^ k + c1 * eH.{u} n 1 1 ^ l = 1 at hc
  refine ⟨c0 * r0 + c1 * r1, ?_⟩
  rw [map_add, map_mul, map_mul, hr0, hr1, ← Algebra.smul_def, ← Algebra.smul_def,
    ← mul_smul, ← mul_smul, ← add_smul, hc, one_smul]

private noncomputable def reynolds (n : ℕ) : A_cov.{u} n →ₗ[H_S.{u}] H_S.{u} where
  toFun a := Classical.choose (P_inv_mem_range.{u} n a)
  map_add' a b := algebraMap_A_cov_injective n (by
    have h1 := Classical.choose_spec (P_inv_mem_range.{u} n (a + b))
    have h2 := Classical.choose_spec (P_inv_mem_range.{u} n a)
    have h3 := Classical.choose_spec (P_inv_mem_range.{u} n b)
    calc algebraMap H_S.{u} (A_cov.{u} n) (Classical.choose (P_inv_mem_range.{u} n (a + b)))
        = P_inv.{u} n (a + b) := h1
      _ = P_inv.{u} n a + P_inv.{u} n b := map_add (P_inv.{u} n) a b
      _ = algebraMap H_S.{u} (A_cov.{u} n) (Classical.choose (P_inv_mem_range.{u} n a)) +
          algebraMap H_S.{u} (A_cov.{u} n) (Classical.choose (P_inv_mem_range.{u} n b)) :=
          congrArg₂ (· + ·) h2.symm h3.symm
      _ = algebraMap H_S.{u} (A_cov.{u} n)
          (Classical.choose (P_inv_mem_range.{u} n a) + Classical.choose (P_inv_mem_range.{u} n b)) :=
          (map_add _ _ _).symm)
  map_smul' r a := algebraMap_A_cov_injective n (by
    have h1 := Classical.choose_spec (P_inv_mem_range.{u} n (r • a))
    have h2 := Classical.choose_spec (P_inv_mem_range.{u} n a)
    calc algebraMap H_S.{u} (A_cov.{u} n) (Classical.choose (P_inv_mem_range.{u} n (r • a)))
        = P_inv.{u} n (r • a) := h1
      _ = r • P_inv.{u} n a := map_smul (P_inv.{u} n) r a
      _ = r • algebraMap H_S.{u} (A_cov.{u} n) (Classical.choose (P_inv_mem_range.{u} n a)) :=
          congrArg (r • ·) h2.symm
      _ = algebraMap H_S.{u} (A_cov.{u} n) (r * Classical.choose (P_inv_mem_range.{u} n a)) := by
          rw [Algebra.smul_def, map_mul])

private lemma algebraMap_reynolds (n : ℕ) (a : A_cov.{u} n) :
    algebraMap H_S.{u} (A_cov.{u} n) (reynolds.{u} n a) = P_inv.{u} n a :=
  Classical.choose_spec (P_inv_mem_range.{u} n a)

private lemma reynolds_algebraMap (n : ℕ) (r : H_S.{u}) :
    reynolds.{u} n (algebraMap H_S.{u} (A_cov.{u} n) r) = r :=
  algebraMap_A_cov_injective n (by rw [algebraMap_reynolds, P_inv_algebraMap])

private noncomputable def betaEquiv (n : ℕ) :
    A_cov.{u} n ⊗[H_S.{u}] (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n) ≃ₐ[A_cov.{u} n]
      (ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1)) → A_cov.{u} n) := by
  let e1 : A_cov.{u} n ⊗[H_S.{u}] (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n) ≃ₐ[A_cov.{u} n]
      (A_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n) ⊗[A_cov.{u} n] (A_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n) :=
    tensorBaseChangeEquiv (A_cov.{u} n) (B_cov.{u} n) (B_cov.{u} n)
  let e2 : (A_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n) ⊗[A_cov.{u} n] (A_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n)
      ≃ₐ[A_cov.{u} n]
      (ZMod (3 ^ (n + 1)) → A_cov.{u} n) ⊗[A_cov.{u} n] (ZMod (3 ^ (n + 1)) → A_cov.{u} n) :=
    Algebra.TensorProduct.congr (alphaEquiv.{u} n) (alphaEquiv.{u} n)
  let p1Hom : (ZMod (3 ^ (n + 1)) → A_cov.{u} n) →ₐ[A_cov.{u} n]
      (ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1)) → A_cov.{u} n) :=
    { toFun := fun f p => f p.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let p2Hom : (ZMod (3 ^ (n + 1)) → A_cov.{u} n) →ₐ[A_cov.{u} n]
      (ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1)) → A_cov.{u} n) :=
    { toFun := fun g p => g p.2
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let fwd3 : (ZMod (3 ^ (n + 1)) → A_cov.{u} n) ⊗[A_cov.{u} n] (ZMod (3 ^ (n + 1)) → A_cov.{u} n)
      →ₐ[A_cov.{u} n] (ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1)) → A_cov.{u} n) :=
    Algebra.TensorProduct.lift p1Hom p2Hom (fun _ _ => Commute.all _ _)
  let s1 : ZMod (3 ^ (n + 1)) → (ZMod (3 ^ (n + 1)) → A_cov.{u} n) :=
    fun x => Pi.single (M := fun _ : ZMod (3 ^ (n + 1)) => A_cov.{u} n) x (1 : A_cov.{u} n)
  let bwd3 : (ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1)) → A_cov.{u} n) →
      (ZMod (3 ^ (n + 1)) → A_cov.{u} n) ⊗[A_cov.{u} n] (ZMod (3 ^ (n + 1)) → A_cov.{u} n) :=
    fun h => ∑ p : ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1)),
      h p • (s1 p.1 ⊗ₜ[A_cov.{u} n] s1 p.2)
  have hbij3 : Function.Bijective fwd3 := by
    refine ⟨Function.LeftInverse.injective (g := bwd3) ?_,
      Function.RightInverse.surjective (g := bwd3) ?_⟩
    · intro z
      induction z using TensorProduct.induction_on with
      | zero => simp [bwd3]
      | add z₁ z₂ ih₁ ih₂ =>
        have hbadd : ∀ h₁ h₂, bwd3 (h₁ + h₂) = bwd3 h₁ + bwd3 h₂ := fun h₁ h₂ => by
          dsimp [bwd3]; simp only [add_smul, Finset.sum_add_distrib]
        rw [map_add, hbadd, ih₁, ih₂]
      | tmul f g =>
        have hf : f = ∑ x : ZMod (3 ^ (n + 1)), f x • s1 x := by
          ext y; simp [s1, Finset.sum_apply, Pi.single_apply]
        have hg : g = ∑ y : ZMod (3 ^ (n + 1)), g y • s1 y := by
          ext y; simp [s1, Finset.sum_apply, Pi.single_apply]
        dsimp [bwd3]
        have hfg : ∀ p, fwd3 (f ⊗ₜ[A_cov.{u} n] g) p = f p.1 * g p.2 := fun _ => rfl
        simp_rw [hfg]
        have hterm : ∀ x y, (f x • s1 x) ⊗ₜ[A_cov.{u} n] (g y • s1 y) =
            (f x * g y) • (s1 x ⊗ₜ[A_cov.{u} n] s1 y) := fun x y => by
          rw [← TensorProduct.smul_tmul, smul_smul, mul_comm, TensorProduct.smul_tmul']
        conv_rhs => rw [hf, hg, TensorProduct.sum_tmul]
        simp_rw [TensorProduct.tmul_sum, hterm]
        rw [Fintype.sum_prod_type]
    · intro h
      ext ⟨x, y⟩
      dsimp [bwd3]
      rw [map_sum]
      simp only [map_smul, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (x, y)]
      · change h (x, y) * (s1 x x * s1 y y) = h (x, y)
        simp [s1]
      · intro p _ hp
        change h p * (s1 p.1 x * s1 p.2 y) = 0
        have hne : p.1 ≠ x ∨ p.2 ≠ y := by
          by_contra hcon; push Not at hcon; exact hp (Prod.ext hcon.1 hcon.2)
        rcases hne with h1 | h2
        · simp [s1, Pi.single_eq_of_ne h1.symm]
        · simp [s1, Pi.single_eq_of_ne h2.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  exact (e1.trans e2).trans (AlgEquiv.ofBijective fwd3 hbij3)

private lemma betaEquiv_tmul (n : ℕ) (a : A_cov.{u} n) (f g : B_cov.{u} n)
    (p : ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1))) :
    betaEquiv.{u} n (a ⊗ₜ[H_S.{u}] (f ⊗ₜ[H_S.{u}] g)) p =
      a * valB.{u} n f p.1 * valB.{u} n g p.2 := by
  dsimp [betaEquiv]
  rw [tensorBaseChangeEquiv_tmul]
  change alphaMap.{u} n (a ⊗ₜ[H_S.{u}] f) p.1 *
    alphaMap.{u} n ((1 : A_cov.{u} n) ⊗ₜ[H_S.{u}] g) p.2 = _
  rw [alphaMap_tmul, alphaMap_tmul, one_mul, mul_assoc]

private lemma betaEquiv_sigma (n : ℕ)
    (z : A_cov.{u} n ⊗[H_S.{u}] (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n))
    (p : ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1))) :
    betaEquiv.{u} n
      (Algebra.TensorProduct.map (sigmaA.{u} n).toAlgHom (AlgHom.id H_S.{u} _) z) p =
    sigmaA.{u} n (betaEquiv.{u} n z ((fourUnit n)⁻¹ * p.1, (fourUnit n)⁻¹ * p.2)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | tmul a w =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w₁ w₂ ih₁ ih₂ =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, map_add,
        ih₁, ih₂]
    | tmul f g =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, betaEquiv_tmul, map_mul,
        valB_sigma]
      have h4 : (4 : ZMod (3 ^ (n + 1))) * ↑(fourUnit n)⁻¹ = 1 := (fourUnit n).mul_inv
      rw [← mul_assoc (4 : ZMod (3 ^ (n + 1))), h4, one_mul,
        ← mul_assoc (4 : ZMod (3 ^ (n + 1))), h4, one_mul]
      rfl

private lemma tensor_sigma_fixed_reynolds (n : ℕ)
    (z : A_cov.{u} n ⊗[H_S.{u}] (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n))
    (hfixed : Algebra.TensorProduct.map (sigmaA.{u} n).toAlgHom (AlgHom.id H_S.{u} _) z = z) :
    (1 : A_cov.{u} n) ⊗ₜ[H_S.{u}]
      ((TensorProduct.lid H_S.{u} (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n)).toLinearMap.comp
        (LinearMap.rTensor (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n) (reynolds.{u} n)) z) = z := by
  have hpow : ∀ c : ℕ,
      Algebra.TensorProduct.map ((sigmaA.{u} n) ^ c).toAlgHom
        (AlgHom.id H_S.{u} (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n)) z = z := by
    intro c
    induction c with
    | zero =>
      have hid : ∀ u : A_cov.{u} n ⊗[H_S.{u}] (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n),
          Algebra.TensorProduct.map ((sigmaA.{u} n) ^ 0).toAlgHom
            (AlgHom.id H_S.{u} (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n)) u = u := by
        intro u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => rw [map_add, hx, hy]
        | tmul a w => simp
      exact hid z
    | succ c ih =>
      have hcomp : ∀ u, Algebra.TensorProduct.map ((sigmaA.{u} n) ^ (c + 1)).toAlgHom
          (AlgHom.id H_S.{u} (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n)) u =
        Algebra.TensorProduct.map (sigmaA.{u} n).toAlgHom
          (AlgHom.id H_S.{u} (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n))
          (Algebra.TensorProduct.map ((sigmaA.{u} n) ^ c).toAlgHom
            (AlgHom.id H_S.{u} (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n)) u) := by
        intro u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
        | tmul a w => simp [pow_succ']
      rw [hcomp, ih, hfixed]
  have hgen : ∀ u : A_cov.{u} n ⊗[H_S.{u}] (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n),
      (1 : A_cov.{u} n) ⊗ₜ[H_S.{u}]
        ((TensorProduct.lid H_S.{u} (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n)).toLinearMap.comp
          (LinearMap.rTensor (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n) (reynolds.{u} n)) u) =
      invThreePowH.{u} n • ∑ c : Fin (3 ^ n),
        Algebra.TensorProduct.map ((sigmaA.{u} n) ^ (c : ℕ)).toAlgHom
          (AlgHom.id H_S.{u} (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n)) u := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ =>
      simp only [map_add, TensorProduct.tmul_add, ih₁, ih₂, Finset.sum_add_distrib, smul_add]
    | tmul a w =>
      change (1 : A_cov.{u} n) ⊗ₜ[H_S.{u}] (reynolds.{u} n a • w) = _
      have halg : reynolds.{u} n a • (1 : A_cov.{u} n) = P_inv.{u} n a := by
        rw [← Algebra.algebraMap_eq_smul_one, algebraMap_reynolds]
      rw [← TensorProduct.smul_tmul, halg]
      dsimp [P_inv]
      rw [← TensorProduct.smul_tmul', TensorProduct.sum_tmul]
  rw [hgen z]
  have hsum : (∑ c : Fin (3 ^ n),
      Algebra.TensorProduct.map ((sigmaA.{u} n) ^ (c : ℕ)).toAlgHom (AlgHom.id H_S.{u} _) z) =
      ∑ _c : Fin (3 ^ n), z := Finset.sum_congr rfl (fun c _ => hpow (c : ℕ))
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul H_S.{u}, smul_smul, invThreePowH_mul, one_smul]

private noncomputable def comulB (n : ℕ) :
    B_cov.{u} n →ₐ[H_S.{u}] B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n := by
  let addFun : B_cov.{u} n →ₐ[H_S.{u}] (ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1)) → A_cov.{u} n) :=
    { toFun := fun f p => valB.{u} n f (p.1 + p.2)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let comulA : B_cov.{u} n →ₐ[H_S.{u}]
      A_cov.{u} n ⊗[H_S.{u}] (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n) :=
    ((betaEquiv.{u} n).symm.toAlgHom.restrictScalars H_S.{u}).comp addFun
  let reyT : A_cov.{u} n ⊗[H_S.{u}] (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n) →ₗ[H_S.{u}]
      B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n :=
    (TensorProduct.lid H_S.{u} (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n)).toLinearMap.comp
      (LinearMap.rTensor (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n) (reynolds.{u} n))
  let incT : B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n →ₐ[H_S.{u}]
      A_cov.{u} n ⊗[H_S.{u}] (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n) :=
    Algebra.TensorProduct.includeRight
  have hrey_inc : ∀ w, reyT (incT w) = w := fun w => by
    change (TensorProduct.lid H_S.{u} _) (reynolds.{u} n 1 ⊗ₜ[H_S.{u}] w) = w
    have h1 : reynolds.{u} n 1 = 1 := by simpa using reynolds_algebraMap.{u} n 1
    rw [h1, TensorProduct.lid_tmul, one_smul]
  have hinc_inj : Function.Injective incT := Function.LeftInverse.injective hrey_inc
  have hfixed : ∀ f : B_cov.{u} n,
      Algebra.TensorProduct.map (sigmaA.{u} n).toAlgHom (AlgHom.id H_S.{u} _) (comulA f) =
        comulA f := by
    intro f
    apply (betaEquiv.{u} n).injective
    ext ⟨x, y⟩
    rw [betaEquiv_sigma]
    have hca : betaEquiv.{u} n (comulA f) = fun p => valB.{u} n f (p.1 + p.2) :=
      (betaEquiv.{u} n).apply_symm_apply _
    rw [hca]
    change sigmaA.{u} n (valB.{u} n f (↑(fourUnit n)⁻¹ * x + ↑(fourUnit n)⁻¹ * y)) =
      valB.{u} n f (x + y)
    rw [valB_sigma, mul_add, ← mul_assoc, ← mul_assoc]
    have h4 : (4 : ZMod (3 ^ (n + 1))) * ↑(fourUnit n)⁻¹ = 1 := (fourUnit n).mul_inv
    rw [h4, one_mul, one_mul]
  have hinc_rey : ∀ f : B_cov.{u} n, incT (reyT (comulA f)) = comulA f := fun f =>
    tensor_sigma_fixed_reynolds n (comulA f) (hfixed f)
  refine
    { toFun := fun f => reyT (comulA f)
      map_one' := hinc_inj (by rw [hinc_rey, map_one, map_one])
      map_mul' := fun f g => hinc_inj (by rw [hinc_rey, map_mul, map_mul, hinc_rey, hinc_rey])
      map_zero' := by simp
      map_add' := fun f g => by simp
      commutes' := fun r => hinc_inj (by rw [hinc_rey, AlgHom.commutes, AlgHom.commutes]) }

private lemma betaEquiv_comulB (n : ℕ) (f : B_cov.{u} n)
    (p : ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1))) :
    betaEquiv.{u} n ((1 : A_cov.{u} n) ⊗ₜ[H_S.{u}] comulB.{u} n f) p =
      valB.{u} n f (p.1 + p.2) := by
  let addFun : B_cov.{u} n →ₐ[H_S.{u}] (ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1)) → A_cov.{u} n) :=
    { toFun := fun f p => valB.{u} n f (p.1 + p.2)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hfixed : Algebra.TensorProduct.map (sigmaA.{u} n).toAlgHom (AlgHom.id H_S.{u} _)
      ((betaEquiv.{u} n).symm (addFun f)) = (betaEquiv.{u} n).symm (addFun f) := by
    apply (betaEquiv.{u} n).injective
    ext ⟨x, y⟩
    rw [betaEquiv_sigma, (betaEquiv.{u} n).apply_symm_apply]
    change sigmaA.{u} n (valB.{u} n f (↑(fourUnit n)⁻¹ * x + ↑(fourUnit n)⁻¹ * y)) =
      valB.{u} n f (x + y)
    rw [valB_sigma, mul_add, ← mul_assoc, ← mul_assoc]
    have h4 : (4 : ZMod (3 ^ (n + 1))) * ↑(fourUnit n)⁻¹ = 1 := (fourUnit n).mul_inv
    rw [h4, one_mul, one_mul]
  have h1 := tensor_sigma_fixed_reynolds n ((betaEquiv.{u} n).symm (addFun f)) hfixed
  have hcb : (1 : A_cov.{u} n) ⊗ₜ[H_S.{u}] comulB.{u} n f = (betaEquiv.{u} n).symm (addFun f) := h1
  rw [hcb, (betaEquiv.{u} n).apply_symm_apply]
  rfl

private noncomputable def downB (n : ℕ) : B_cov.{u} n →ₐ[H_S.{u}] B_cov.{u} (n + 1) where
  toFun f :=
    ⟨fun x => iotaA.{u} n (valB.{u} n f (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ (n + 1))) _ x)),
      fun x => by
        rw [sigmaA_iotaA, valB_sigma]
        congr 2
        rw [map_mul, map_ofNat]⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' f g := Subtype.ext (funext fun _ => map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' f g := Subtype.ext (funext fun _ => map_add _ _ _)
  commutes' r := Subtype.ext (funext fun _ => (iotaA.{u} n).commutes r)

private noncomputable abbrev covObj (i : ℕ) : Over (OMA.S_mo_230432.Base H_S.{u}) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap H_S.{u} (B_cov.{u} i))))

private noncomputable def ringHomOfMor {R : Type u} [CommRing R] {T : Scheme.{u}}
    (f : T ⟶ Spec (CommRingCat.of R)) : R →+* Γ(T, ⊤) :=
  (((ΓSpec.adjunction.homEquiv T (Opposite.op (CommRingCat.of R))).symm f).unop).hom

private noncomputable def morOfRingHom {R : Type u} [CommRing R] {T : Scheme.{u}}
    (φ : R →+* Γ(T, ⊤)) : T ⟶ Spec (CommRingCat.of R) :=
  ΓSpec.adjunction.homEquiv T (Opposite.op (CommRingCat.of R)) (Opposite.op (CommRingCat.ofHom φ))

private lemma ringHomOfMor_morOfRingHom {R : Type u} [CommRing R] {T : Scheme.{u}}
    (φ : R →+* Γ(T, ⊤)) : ringHomOfMor (morOfRingHom φ) = φ := by
  dsimp only [ringHomOfMor, morOfRingHom]
  have h : (ΓSpec.adjunction.homEquiv T (Opposite.op (CommRingCat.of R))).symm
      (ΓSpec.adjunction.homEquiv T (Opposite.op (CommRingCat.of R))
        (Opposite.op (CommRingCat.ofHom φ))) = Opposite.op (CommRingCat.ofHom φ) :=
    Equiv.symm_apply_apply _ _
  rw [h]
  rfl

private lemma morOfRingHom_ringHomOfMor {R : Type u} [CommRing R] {T : Scheme.{u}}
    (f : T ⟶ Spec (CommRingCat.of R)) : morOfRingHom (ringHomOfMor f) = f := by
  dsimp only [ringHomOfMor, morOfRingHom]
  exact Equiv.apply_symm_apply _ f

private lemma ringHomOfMor_comp_specMap {R S : Type u} [CommRing R] [CommRing S] {T : Scheme.{u}}
    (f : T ⟶ Spec (CommRingCat.of S)) (g : R →+* S) :
    ringHomOfMor (f ≫ Spec.map (CommRingCat.ofHom g)) = (ringHomOfMor f).comp g := by
  dsimp only [ringHomOfMor]
  have h := ΓSpec.adjunction.homEquiv_naturality_right_symm f (Opposite.op (CommRingCat.ofHom g))
  change (((ΓSpec.adjunction.homEquiv T (Opposite.op (CommRingCat.of R))).symm
      (f ≫ Scheme.Spec.map (Opposite.op (CommRingCat.ofHom g)))).unop).hom = _
  rw [h]
  rfl

private lemma ringHomOfMor_comp_left {R : Type u} [CommRing R] {T T' : Scheme.{u}}
    (a : T' ⟶ T) (f : T ⟶ Spec (CommRingCat.of R)) :
    ringHomOfMor (a ≫ f) = a.appTop.hom.comp (ringHomOfMor f) := by
  dsimp only [ringHomOfMor]
  have h := ΓSpec.adjunction.homEquiv_naturality_left_symm a f
  change (((ΓSpec.adjunction.homEquiv T' (Opposite.op (CommRingCat.of R))).symm (a ≫ f)).unop).hom = _
  rw [h]
  rfl

private lemma morOfRingHom_comp_specMap {R S : Type u} [CommRing R] [CommRing S] {T : Scheme.{u}}
    (φ : S →+* Γ(T, ⊤)) (g : R →+* S) :
    morOfRingHom φ ≫ Spec.map (CommRingCat.ofHom g) = morOfRingHom (φ.comp g) := by
  rw [← morOfRingHom_ringHomOfMor (morOfRingHom φ ≫ Spec.map (CommRingCat.ofHom g)),
    ringHomOfMor_comp_specMap, ringHomOfMor_morOfRingHom]

private lemma comp_morOfRingHom {R : Type u} [CommRing R] {T T' : Scheme.{u}}
    (a : T' ⟶ T) (φ : R →+* Γ(T, ⊤)) :
    a ≫ morOfRingHom φ = morOfRingHom (a.appTop.hom.comp φ) := by
  rw [← morOfRingHom_ringHomOfMor (a ≫ morOfRingHom φ),
    ringHomOfMor_comp_left, ringHomOfMor_morOfRingHom]

private noncomputable def algHomOfSec (i : ℕ) {T : Scheme.{u}} (t : T ⟶ OMA.S_mo_230432.Base H_S.{u})
    (x : OMA.S_mo_230432.Sections (covObj.{u} i) t) :
    letI : Algebra H_S.{u} Γ(T, ⊤) := (ringHomOfMor t).toAlgebra
    B_cov.{u} i →ₐ[H_S.{u}] Γ(T, ⊤) :=
  letI : Algebra H_S.{u} Γ(T, ⊤) := (ringHomOfMor t).toAlgebra
  { ringHomOfMor x.val with
    commutes' := fun r => by
      have h := RingHom.congr_fun (ringHomOfMor_comp_specMap x.val (algebraMap H_S.{u} (B_cov.{u} i))) r
      have hx : x.val ≫ Spec.map (CommRingCat.ofHom (algebraMap H_S.{u} (B_cov.{u} i))) = t := x.property
      rw [hx] at h
      exact h.symm }

private noncomputable def F_tower_sum (i : ℕ) {T : Scheme.{u}} (t : T ⟶ OMA.S_mo_230432.Base H_S.{u})
    (x y : OMA.S_mo_230432.Sections (covObj.{u} i) t) :
    OMA.S_mo_230432.Sections (covObj.{u} i) t := by
  letI : Algebra H_S.{u} Γ(T, ⊤) := (ringHomOfMor t).toAlgebra
  let φsum : B_cov.{u} i →ₐ[H_S.{u}] Γ(T, ⊤) :=
    (Algebra.TensorProduct.lift (algHomOfSec i t x) (algHomOfSec i t y) (fun _ _ => Commute.all _ _)).comp
      (comulB.{u} i)
  refine ⟨morOfRingHom φsum.toRingHom, ?_⟩
  change morOfRingHom φsum.toRingHom ≫
    Spec.map (CommRingCat.ofHom (algebraMap H_S.{u} (B_cov.{u} i))) = t
  rw [morOfRingHom_comp_specMap]
  have hcomp : φsum.toRingHom.comp (algebraMap H_S.{u} (B_cov.{u} i)) = ringHomOfMor t := by
    ext r; exact φsum.commutes r
  rw [hcomp, morOfRingHom_ringHomOfMor]

private lemma ringHomOfMor_F_tower_sum (i : ℕ) {T : Scheme.{u}} (t : T ⟶ OMA.S_mo_230432.Base H_S.{u})
    (x y : OMA.S_mo_230432.Sections (covObj.{u} i) t) (f : B_cov.{u} i) :
    let _ : Algebra H_S.{u} Γ(T, ⊤) := (ringHomOfMor t).toAlgebra
    ringHomOfMor (F_tower_sum i t x y).val f =
      Algebra.TensorProduct.lift (algHomOfSec i t x) (algHomOfSec i t y)
        (fun _ _ => Commute.all _ _) (comulB.{u} i f) := by
  dsimp only [F_tower_sum]
  rw [ringHomOfMor_morOfRingHom]
  rfl

private noncomputable def F_tower_down (i : ℕ) {T : Scheme.{u}} (t : T ⟶ OMA.S_mo_230432.Base H_S.{u})
    (x : OMA.S_mo_230432.Sections (covObj.{u} (i + 1)) t) :
    OMA.S_mo_230432.Sections (covObj.{u} i) t :=
  let xv : T ⟶ Spec (CommRingCat.of (B_cov.{u} (i + 1))) := x.val
  ⟨xv ≫ Spec.map (CommRingCat.ofHom (downB.{u} i).toRingHom), by
    change (xv ≫ Spec.map (CommRingCat.ofHom (downB.{u} i).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap H_S.{u} (B_cov.{u} i))) = t
    rw [Category.assoc, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (algebraMap H_S.{u} (B_cov.{u} i)) ≫
        CommRingCat.ofHom (downB.{u} i).toRingHom =
        CommRingCat.ofHom (algebraMap H_S.{u} (B_cov.{u} (i + 1))) := by
      ext r; exact (downB.{u} i).commutes r
    rw [hcomp]
    exact x.property⟩

private noncomputable abbrev F_tower : OMA.S_mo_230432.Tower (OMA.S_mo_230432.Base H_S.{u}) where
  cover := covObj.{u}
  sum := F_tower_sum.{u}
  down := F_tower_down.{u}

private lemma exists_gamma_K {K : Type u} [Field K] [IsAlgClosed K] [Algebra H_S.{u} K] (n : ℕ) :
    Nonempty (A_cov.{u} n →ₐ[H_S.{u}] K) := by
  have hsum : algebraMap H_S.{u} K (eH.{u} n 0 0) + algebraMap H_S.{u} K (eH.{u} n 1 1) = 1 := by
    rw [← map_add]; change algebraMap H_S.{u} K (ELam (tn n) 0 0 + ELam (tn n) 1 1) = 1
    rw [ELam_trace, map_one]
  have hcase : IsUnit (algebraMap H_S.{u} K (eH.{u} n 0 0)) ∨
      IsUnit (algebraMap H_S.{u} K (eH.{u} n 1 1)) := by
    by_cases h0 : algebraMap H_S.{u} K (eH.{u} n 0 0) = 0
    · right; rw [h0, zero_add] at hsum; rw [hsum]; exact isUnit_one
    · left; exact isUnit_iff_ne_zero.mpr h0
  have hfrom : ∀ (v : Kˣ)
      (eA : K ⊗[H_S.{u}] A_cov.{u} n ≃ₐ[K] AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : K))),
      Nonempty (A_cov.{u} n →ₐ[H_S.{u}] K) := by
    intro v eA
    set fP : K[X] := Polynomial.X ^ (3 ^ n) - Polynomial.C (v : K)
    have hdeg : fP.degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (by positivity : 0 < 3 ^ n) (v : K)]
      intro h0
      exact (by positivity : (3 ^ n : ℕ) ≠ 0) (Nat.cast_injective (WithBot.coe_injective h0))
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root fP hdeg
    let ev : AdjoinRoot fP →ₐ[K] K := AdjoinRoot.liftAlgHom fP (AlgHom.id K K) r (by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hr)
    exact ⟨((ev.comp eA.toAlgHom).restrictScalars H_S.{u}).comp Algebra.TensorProduct.includeRight⟩
  rcases hcase with hu0 | hu1
  · exact hfrom (v0R n hu0) (A_cov_baseChange0 n K hu0)
  · exact hfrom (v1R n hu1) (A_cov_baseChange1 n K hu1)

private lemma exists_gamma_step {K : Type u} [Field K] [IsAlgClosed K] [Algebra H_S.{u} K]
    (n : ℕ) (γ : A_cov.{u} n →ₐ[H_S.{u}] K) :
    ∃ γ' : A_cov.{u} (n + 1) →ₐ[H_S.{u}] K, γ'.comp (iotaA.{u} n) = γ := by
  classical
  obtain ⟨γ0⟩ := exists_gamma_K (K := K) (n + 1)
  set γ1 : A_cov.{u} n →ₐ[H_S.{u}] K := γ0.comp (iotaA.{u} n)
  have hsum : algebraMap H_S.{u} K (eH.{u} n 0 0) + algebraMap H_S.{u} K (eH.{u} n 1 1) = 1 := by
    rw [← map_add]; change algebraMap H_S.{u} K (ELam (tn n) 0 0 + ELam (tn n) 1 1) = 1
    rw [ELam_trace, map_one]
  have hcase : IsUnit (algebraMap H_S.{u} K (eH.{u} n 0 0)) ∨
      IsUnit (algebraMap H_S.{u} K (eH.{u} n 1 1)) := by
    by_cases h0 : algebraMap H_S.{u} K (eH.{u} n 0 0) = 0
    · right; rw [h0, zero_add] at hsum; rw [hsum]; exact isUnit_one
    · left; exact isUnit_iff_ne_zero.mpr h0
  have htwist : ∀ (v : Kˣ)
      (eA : K ⊗[H_S.{u}] A_cov.{u} n ≃ₐ[K] AdjoinRoot (Polynomial.X ^ (3 ^ n) - Polynomial.C (v : K)))
      (heσ : ∀ z, eA (Algebra.TensorProduct.map ((AlgHom.id K K).restrictScalars H_S.{u})
        (sigmaA.{u} n).toAlgHom z) = sigmaAdjoin n v (eA z)),
      ∃ c : ℕ, γ1.comp ((sigmaA.{u} n) ^ c).toAlgHom = γ := by
    intro v eA heσ
    let fP : K[X] := Polynomial.X ^ (3 ^ n) - Polynomial.C (v : K)
    let liftK : (A_cov.{u} n →ₐ[H_S.{u}] K) → (AdjoinRoot fP →ₐ[K] K) := fun g =>
      (Algebra.TensorProduct.lift (AlgHom.id K K) g (fun _ _ => Commute.all _ _)).comp
        eA.symm.toAlgHom
    set r := liftK γ (AdjoinRoot.root fP)
    set r1 := liftK γ1 (AdjoinRoot.root fP)
    have hr_pow : r ^ (3 ^ n) = (v : K) := by
      have h0 : (AdjoinRoot.root fP) ^ (3 ^ n) = algebraMap K (AdjoinRoot fP) (v : K) := by
        have hz := AdjoinRoot.eval₂_root fP
        simp only [fP, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hz
        exact sub_eq_zero.mp hz
      rw [← map_pow, h0, AlgHom.commutes]
      rfl
    have hr1_pow : r1 ^ (3 ^ n) = (v : K) := by
      have h0 : (AdjoinRoot.root fP) ^ (3 ^ n) = algebraMap K (AdjoinRoot fP) (v : K) := by
        have hz := AdjoinRoot.eval₂_root fP
        simp only [fP, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hz
        exact sub_eq_zero.mp hz
      rw [← map_pow, h0, AlgHom.commutes]
      rfl
    have hr1_ne : r1 ≠ 0 := by
      intro h0; rw [h0, zero_pow (by positivity)] at hr1_pow; exact v.ne_zero hr1_pow.symm
    set zK : K := algebraMap H_S.{u} K (kToH (zeta.{u} n))
    have hq_pow : (r / r1) ^ (3 ^ n) = 1 := by
      rw [div_pow, hr_pow, hr1_pow, div_self v.ne_zero]
    have hpowers : ∃ c : Fin (3 ^ n), zK ^ (c : ℕ) = r / r1 := by
      let S : Finset K := Finset.univ.image (fun c : Fin (3 ^ n) => zK ^ (c : ℕ))
      have hinj : Function.Injective (fun c : Fin (3 ^ n) => zK ^ (c : ℕ)) := by
        have hlt_ne : ∀ c₁ c₂ : Fin (3 ^ n), (c₁ : ℕ) < (c₂ : ℕ) → zK ^ (c₁ : ℕ) ≠ zK ^ (c₂ : ℕ) := by
          intro c₁ c₂ hlt heq
          have hdiff_pos : 0 < (c₂ : ℕ) - (c₁ : ℕ) := Nat.sub_pos_of_lt hlt
          have hdiff_lt : (c₂ : ℕ) - (c₁ : ℕ) < 3 ^ n := lt_of_le_of_lt (Nat.sub_le _ _) c₂.isLt
          have hzk_ne : zK ≠ 0 := by
            intro h0
            have hinjK := RingHom.injective ((algebraMap H_S.{u} K).comp kToH.{u})
            have hz0 : zeta.{u} n = 0 := hinjK (by simpa [zK] using h0)
            have hpow1 := zeta_pow_three_pow.{u} n
            rw [hz0, zero_pow (by positivity)] at hpow1
            exact zero_ne_one hpow1
          have hpow_eq : zK ^ ((c₂ : ℕ) - (c₁ : ℕ)) = 1 := by
            have hmul : zK ^ (c₁ : ℕ) * zK ^ ((c₂ : ℕ) - (c₁ : ℕ)) = zK ^ (c₁ : ℕ) * 1 := by
              rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, heq]
            exact mul_left_cancel₀ (pow_ne_zero _ hzk_ne) hmul
          have hK5 : ((algebraMap H_S.{u} K).comp kToH.{u}) ((zeta.{u} n) ^ ((c₂ : ℕ) - (c₁ : ℕ))) =
              ((algebraMap H_S.{u} K).comp kToH.{u}) 1 := by
            simpa [zK, map_pow] using hpow_eq
          exact zeta_pow_ne_one n _ hdiff_pos hdiff_lt
            (RingHom.injective ((algebraMap H_S.{u} K).comp kToH.{u}) hK5)
        intro c₁ c₂ heq
        rcases lt_trichotomy (c₁ : ℕ) (c₂ : ℕ) with hlt | hEq | hgt
        · exact absurd heq (hlt_ne c₁ c₂ hlt)
        · exact Fin.ext hEq
        · exact absurd heq.symm (hlt_ne c₂ c₁ hgt)
      have hcardS : S.card = 3 ^ n := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      set gP : K[X] := Polynomial.X ^ (3 ^ n) - 1
      have hgP_ne : gP ≠ 0 := by
        intro h0
        have hc0 := congr_arg (fun p : K[X] => p.coeff (3 ^ n)) h0
        have hpos : 3 ^ n ≠ 0 := by positivity
        simp only [gP, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true,
          Polynomial.coeff_one, if_neg hpos, sub_zero, Polynomial.coeff_zero] at hc0
        exact one_ne_zero hc0
      have hmem : ∀ a ∈ S, a ∈ gP.roots := by
        intro a ha
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
        rw [Polynomial.mem_roots hgP_ne]
        simp only [Polynomial.IsRoot, gP, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one]
        rw [← pow_mul, mul_comm, pow_mul]
        have hzpow : zK ^ (3 ^ n) = 1 := by
          have h1 := congr_arg ((algebraMap H_S.{u} K).comp kToH.{u}) (zeta_pow_three_pow.{u} n)
          simpa [zK, map_pow] using h1
        rw [hzpow, one_pow, sub_self]
      have hsub : S ⊆ gP.roots.toFinset := fun a ha => Multiset.mem_toFinset.mpr (hmem a ha)
      have hle : gP.roots.toFinset.card ≤ 3 ^ n := by
        calc gP.roots.toFinset.card ≤ gP.roots.card := Multiset.toFinset_card_le _
          _ ≤ gP.natDegree := Polynomial.card_roots' gP
          _ = 3 ^ n := Polynomial.natDegree_X_pow_sub_C
      have heqS : S = gP.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by rw [hcardS]; exact hle)
      have hrq_mem : r / r1 ∈ S := by
        rw [heqS, Multiset.mem_toFinset, Polynomial.mem_roots hgP_ne]
        simp [Polynomial.IsRoot, gP, hq_pow]
      obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hrq_mem
      exact ⟨c, hc⟩
    obtain ⟨c, hc⟩ := hpowers
    refine ⟨(c : ℕ), ?_⟩
    have heσ_pow : ∀ (k : ℕ) (w : K ⊗[H_S.{u}] A_cov.{u} n),
        eA (Algebra.TensorProduct.map ((AlgHom.id K K).restrictScalars H_S.{u})
          ((sigmaA.{u} n) ^ k).toAlgHom w) = ((sigmaAdjoin n v) ^ k) (eA w) := by
      intro k
      induction k with
      | zero =>
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]
        | tmul x y => simp
      | succ k ih =>
        intro w
        have hcomp : Algebra.TensorProduct.map ((AlgHom.id K K).restrictScalars H_S.{u})
            ((sigmaA.{u} n) ^ (k + 1)).toAlgHom w =
          Algebra.TensorProduct.map ((AlgHom.id K K).restrictScalars H_S.{u})
            (sigmaA.{u} n).toAlgHom
            (Algebra.TensorProduct.map ((AlgHom.id K K).restrictScalars H_S.{u})
              ((sigmaA.{u} n) ^ k).toAlgHom w) := by
          induction w using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
          | tmul x y => simp [pow_succ']
        rw [hcomp, heσ, ih, pow_succ', AlgEquiv.mul_apply]
    have hAd_eq : liftK (γ1.comp ((sigmaA.{u} n) ^ (c : ℕ)).toAlgHom) = liftK γ := by
      apply AdjoinRoot.algHom_ext
      have hstep : liftK (γ1.comp ((sigmaA.{u} n) ^ (c : ℕ)).toAlgHom) (AdjoinRoot.root fP) =
          liftK γ1 (((sigmaAdjoin n v) ^ (c : ℕ)) (AdjoinRoot.root fP)) := by
        dsimp [liftK]
        have hpre : eA.symm (((sigmaAdjoin n v) ^ (c : ℕ)) (AdjoinRoot.root fP)) =
            Algebra.TensorProduct.map ((AlgHom.id K K).restrictScalars H_S.{u})
              ((sigmaA.{u} n) ^ (c : ℕ)).toAlgHom (eA.symm (AdjoinRoot.root fP)) := by
          apply eA.injective
          rw [eA.apply_symm_apply, heσ_pow, eA.apply_symm_apply]
        rw [hpre]
        generalize eA.symm (AdjoinRoot.root fP) = w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp [hx, hy]
        | tmul k a => simp
      rw [hstep, sigmaAdjoin_pow_root, map_smul, smul_eq_mul]
      change zK ^ (c : ℕ) * r1 = r
      rw [hc, div_mul_cancel₀ _ hr1_ne]
    apply AlgHom.ext
    intro a
    have h1 := AlgHom.congr_fun hAd_eq (eA ((1 : K) ⊗ₜ[H_S.{u}] a))
    dsimp [liftK] at h1
    rw [eA.symm_apply_apply] at h1
    simpa using h1
  have hcomp_c : ∀ c : ℕ,
      (γ0.comp ((sigmaA.{u} (n + 1)) ^ c).toAlgHom).comp (iotaA.{u} n) =
        γ1.comp ((sigmaA.{u} n) ^ c).toAlgHom := by
    intro c
    apply AlgHom.ext
    intro a
    simp only [AlgHom.comp_apply, γ1]
    congr 1
    have hstep : ∀ k (b : A_cov.{u} n),
        ((sigmaA.{u} (n + 1)) ^ k) (iotaA.{u} n b) = iotaA.{u} n (((sigmaA.{u} n) ^ k) b) := by
      intro k
      induction k with
      | zero => intro b; simp
      | succ k ih =>
        intro b
        rw [pow_succ', AlgEquiv.mul_apply, pow_succ', AlgEquiv.mul_apply, ih, sigmaA_iotaA]
    exact hstep c a
  rcases hcase with hu0 | hu1
  · obtain ⟨c, hc⟩ := htwist (v0R n hu0) (A_cov_baseChange0 n K hu0) (A_cov_baseChange0_sigma n K hu0)
    exact ⟨γ0.comp ((sigmaA.{u} (n + 1)) ^ c).toAlgHom, by rw [hcomp_c, hc]⟩
  · obtain ⟨c, hc⟩ := htwist (v1R n hu1) (A_cov_baseChange1 n K hu1) (A_cov_baseChange1_sigma n K hu1)
    exact ⟨γ0.comp ((sigmaA.{u} (n + 1)) ^ c).toAlgHom, by rw [hcomp_c, hc]⟩

private noncomputable def gammaTower {K : Type u} [Field K] [IsAlgClosed K] [Algebra H_S.{u} K] :
    ∀ n : ℕ, A_cov.{u} n →ₐ[H_S.{u}] K
  | 0 => Classical.choice (exists_gamma_K (K := K) 0)
  | n + 1 => Classical.choose (exists_gamma_step (K := K) n (gammaTower n))

private lemma gammaTower_compat {K : Type u} [Field K] [IsAlgClosed K] [Algebra H_S.{u} K] (n : ℕ) :
    (gammaTower (K := K) (n + 1)).comp (iotaA.{u} n) = gammaTower (K := K) n :=
  Classical.choose_spec (exists_gamma_step (K := K) n (gammaTower n))

private lemma ringHomOfMor_specMap {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) :
    ringHomOfMor (Spec.map (CommRingCat.ofHom g)) =
      ((Scheme.ΓSpecIso (CommRingCat.of S)).symm.commRingCatIsoToRingEquiv).toRingHom.comp g := by
  have hspec : ΓSpec.adjunction.homEquiv (OMA.S_mo_230432.Base S)
      (Opposite.op (CommRingCat.of R))
      (Opposite.op (CommRingCat.ofHom g ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).inv)) =
      Spec.map (CommRingCat.ofHom g) := by
    apply (ΓSpec.adjunction.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Opposite.unop_injective
    have hnat := ΓSpec.adjunction.homEquiv_naturality_right_symm (𝟙 (OMA.S_mo_230432.Base S))
      (Opposite.op (CommRingCat.ofHom g))
    rw [Category.id_comp] at hnat
    change CommRingCat.ofHom g ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).inv =
      ((ΓSpec.adjunction.homEquiv (OMA.S_mo_230432.Base S) (Opposite.op (CommRingCat.of R))).symm
        (Scheme.Spec.map (Opposite.op (CommRingCat.ofHom g)))).unop
    rw [hnat]
    change CommRingCat.ofHom g ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).inv =
      CommRingCat.ofHom g ≫ (((ΓSpec.adjunction.homEquiv (OMA.S_mo_230432.Base S)
        (Opposite.op (CommRingCat.of S))).symm (𝟙 _)).unop)
    congr 1
  rw [← hspec]
  exact ringHomOfMor_morOfRingHom _

private lemma F_tower_localSystem : OMA.S_mo_230432.LocalSystem 3 F_tower.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    constructor
    · change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap H_S.{u} (B_cov.{u} i))))
      rw [IsFinite.SpecMap_iff]
      change RingHom.Finite (algebraMap H_S.{u} (B_cov.{u} i))
      rw [RingHom.finite_algebraMap]
      exact B_cov_finite i
    · change Etale (Spec.map (CommRingCat.ofHom (algebraMap H_S.{u} (B_cov.{u} i))))
      rw [HasRingHomProperty.Spec_iff (P := @Etale)]
      exact B_cov_etale i
  · intro i T T' t a
    constructor
    · intro x y
      apply Subtype.ext
      apply (ΓSpec.adjunction.homEquiv _ _).symm.injective
      apply Opposite.unop_injective
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro f
      change ringHomOfMor (a ≫ (F_tower_sum i t x y).val) f =
        ringHomOfMor (F_tower_sum i (a ≫ t) (OMA.S_mo_230432.restrict a x) (OMA.S_mo_230432.restrict a y)).val f
      rw [ringHomOfMor_comp_left, RingHom.comp_apply, ringHomOfMor_F_tower_sum, ringHomOfMor_F_tower_sum]
      let _ : Algebra H_S.{u} Γ(T, ⊤) := (ringHomOfMor t).toAlgebra
      let _ : Algebra H_S.{u} Γ(T', ⊤) := (ringHomOfMor (a ≫ t)).toAlgebra
      have hcomm : ∀ w : B_cov.{u} i ⊗[H_S.{u}] B_cov.{u} i,
          a.appTop.hom (Algebra.TensorProduct.lift (algHomOfSec i t x) (algHomOfSec i t y)
            (fun _ _ => Commute.all _ _) w) =
          Algebra.TensorProduct.lift (algHomOfSec i (a ≫ t) (OMA.S_mo_230432.restrict a x))
            (algHomOfSec i (a ≫ t) (OMA.S_mo_230432.restrict a y))
            (fun _ _ => Commute.all _ _) w := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add w₁ w₂ ih₁ ih₂ => simp [ih₁, ih₂]
        | tmul f₁ f₂ =>
          simp only [Algebra.TensorProduct.lift_tmul, map_mul]
          change a.appTop.hom (ringHomOfMor x.val f₁) * a.appTop.hom (ringHomOfMor y.val f₂) =
            ringHomOfMor (a ≫ x.val) f₁ * ringHomOfMor (a ≫ y.val) f₂
          rw [ringHomOfMor_comp_left, ringHomOfMor_comp_left]
          rfl
      exact hcomm (comulB.{u} i f)
    · intro x
      apply Subtype.ext
      exact (Category.assoc a x.val _).symm
  · intro K _ _ t
    let φ : H_S.{u} →+* K := (Spec.fullyFaithful.preimage t).unop.hom
    have ht : Spec.map (CommRingCat.ofHom φ) = t := by
      change Scheme.Spec.map (Spec.fullyFaithful.preimage t) = t
      exact Spec.fullyFaithful.map_preimage t
    let _ : Algebra H_S.{u} K := φ.toAlgebra
    let γ : ∀ i, A_cov.{u} i →ₐ[H_S.{u}] K := gammaTower (K := K)
    let evB : ∀ i, ZMod (3 ^ (i + 1)) → (B_cov.{u} i →ₐ[H_S.{u}] K) := fun i m =>
      { toFun := fun f => γ i (valB.{u} i f m)
        map_one' := by simp
        map_mul' := fun f g => by simp
        map_zero' := by simp
        map_add' := fun f g => by simp
        commutes' := fun r => (γ i).commutes r }
    have hbij_alg : ∀ i, Function.Bijective (evB i) := by
      intro i
      let ψof : (B_cov.{u} i →ₐ[H_S.{u}] K) → ((ZMod (3 ^ (i + 1)) → A_cov.{u} i) →ₐ[H_S.{u}] K) :=
        fun ψ => (Algebra.TensorProduct.lift (γ i) ψ (fun _ _ => Commute.all _ _)).comp
          ((alphaEquiv.{u} i).symm.toAlgHom.restrictScalars H_S.{u})
      have hψof_val : ∀ (ψ : B_cov.{u} i →ₐ[H_S.{u}] K) (a : A_cov.{u} i) (f : B_cov.{u} i),
          ψof ψ (fun x => a * valB.{u} i f x) = γ i a * ψ f := by
        intro ψ a f
        have h1 : (fun x => a * valB.{u} i f x) = alphaEquiv.{u} i (a ⊗ₜ[H_S.{u}] f) := by
          ext x; exact (alphaMap_tmul i a f x).symm
        dsimp [ψof]
        rw [h1, (alphaEquiv.{u} i).symm_apply_apply, Algebra.TensorProduct.lift_tmul]
      let eSingle : ZMod (3 ^ (i + 1)) → (ZMod (3 ^ (i + 1)) → A_cov.{u} i) :=
        fun m => Pi.single (M := fun _ : ZMod (3 ^ (i + 1)) => A_cov.{u} i) m (1 : A_cov.{u} i)
      constructor
      · intro m₁ m₂ hmeq
        have h1 : ψof (evB i m₁) = (γ i).comp (Pi.evalAlgHom H_S.{u} _ m₁) := by
          apply AlgHom.ext
          intro h
          have heq := (alphaEquiv.{u} i).apply_symm_apply h
          rw [← heq]
          generalize (alphaEquiv.{u} i).symm h = w
          induction w using TensorProduct.induction_on with
          | zero => simp
          | add w₁ w₂ ih₁ ih₂ => simp [ih₁, ih₂]
          | tmul a f =>
            change ψof (evB i m₁) (fun x => a * valB.{u} i f x) = γ i (alphaMap.{u} i (a ⊗ₜ f) m₁)
            rw [hψof_val, alphaMap_tmul, map_mul]
            rfl
        have h2 : ψof (evB i m₂) = (γ i).comp (Pi.evalAlgHom H_S.{u} _ m₂) := by
          apply AlgHom.ext
          intro h
          have heq := (alphaEquiv.{u} i).apply_symm_apply h
          rw [← heq]
          generalize (alphaEquiv.{u} i).symm h = w
          induction w using TensorProduct.induction_on with
          | zero => simp
          | add w₁ w₂ ih₁ ih₂ => simp [ih₁, ih₂]
          | tmul a f =>
            change ψof (evB i m₂) (fun x => a * valB.{u} i f x) = γ i (alphaMap.{u} i (a ⊗ₜ f) m₂)
            rw [hψof_val, alphaMap_tmul, map_mul]
            rfl
        have h12 : (γ i).comp (Pi.evalAlgHom H_S.{u} (fun _ : ZMod (3 ^ (i + 1)) => A_cov.{u} i) m₁) =
            (γ i).comp (Pi.evalAlgHom H_S.{u} (fun _ : ZMod (3 ^ (i + 1)) => A_cov.{u} i) m₂) := by
          rw [← h1, hmeq, h2]
        have hev := AlgHom.congr_fun h12 (eSingle m₁)
        change γ i (eSingle m₁ m₁) = γ i (eSingle m₁ m₂) at hev
        simp only [eSingle, Pi.single_eq_same, map_one] at hev
        by_contra hne
        rw [Pi.single_eq_of_ne (Ne.symm hne), map_zero] at hev
        exact one_ne_zero hev
      · intro ψ
        have hsum1 : ∑ m : ZMod (3 ^ (i + 1)), ψof ψ (eSingle m) = 1 := by
          rw [← map_sum]
          have hs : ∑ m : ZMod (3 ^ (i + 1)), eSingle m = 1 := by
            ext x; simp [eSingle, Finset.sum_apply, Pi.single_apply]
          rw [hs, map_one]
        have hidemp : ∀ m, ψof ψ (eSingle m) = 0 ∨ ψof ψ (eSingle m) = 1 := fun m => by
          have hm2 : eSingle m * eSingle m = eSingle m := by
            ext x; by_cases hx : x = m <;> simp [eSingle, hx]
          have hsq : ψof ψ (eSingle m) * ψof ψ (eSingle m) = ψof ψ (eSingle m) := by
            rw [← map_mul, hm2]
          have hfac : ψof ψ (eSingle m) * (ψof ψ (eSingle m) - 1) = 0 := by linear_combination hsq
          rcases mul_eq_zero.mp hfac with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (sub_eq_zero.mp h1)
        have hex : ∃ m : ZMod (3 ^ (i + 1)), ψof ψ (eSingle m) = 1 := by
          by_contra hnone; push Not at hnone
          have hall0 : ∀ m, ψof ψ (eSingle m) = 0 := fun m =>
            (hidemp m).resolve_right (hnone m)
          rw [Finset.sum_congr rfl (fun m _ => hall0 m), Finset.sum_const_zero] at hsum1
          exact zero_ne_one hsum1
        obtain ⟨m, hm⟩ := hex
        refine ⟨m, ?_⟩
        apply AlgHom.ext
        intro f
        have hmul : valB.{u} i f * eSingle m = (fun x => valB.{u} i f m * eSingle m x) := by
          ext x
          by_cases hx : x = m
          · subst hx; simp [eSingle]
          · simp [eSingle, hx]
        have h1 : ψ f = ψof ψ (valB.{u} i f) := by
          have h := hψof_val ψ 1 f
          simpa using h.symm
        have h2 : ψof ψ (fun x => valB.{u} i f m * eSingle m x) =
            γ i (valB.{u} i f m) * ψof ψ (eSingle m) := by
          have hconst : (fun x => valB.{u} i f m * eSingle m x) =
              (fun _ => valB.{u} i f m) * eSingle m := by
            ext x; rfl
          rw [hconst, map_mul]
          congr 1
          have hv := hψof_val ψ (valB.{u} i f m) 1
          simpa using hv
        calc evB i m f = γ i (valB.{u} i f m) * ψof ψ (eSingle m) := by rw [hm, mul_one]; rfl
          _ = ψof ψ (valB.{u} i f * eSingle m) := by rw [hmul, h2]
          _ = ψ f := by rw [map_mul, ← h1, hm, mul_one]
    let toAlg : ∀ i, OMA.S_mo_230432.Sections (F_tower.cover i) t ≃ (B_cov.{u} i →ₐ[H_S.{u}] K) :=
      fun i =>
        { toFun := fun s =>
            let sv : OMA.S_mo_230432.Base K ⟶ OMA.S_mo_230432.Base (B_cov.{u} i) := s.val
            { (Spec.fullyFaithful.preimage sv).unop.hom with
              commutes' := fun r => by
                have h := Spec.fullyFaithful.preimage_map
                  (f := (CommRingCat.ofHom (algebraMap H_S.{u} (B_cov.{u} i))).op)
                have hs : sv ≫ Scheme.Spec.map (CommRingCat.ofHom (algebraMap H_S.{u} (B_cov.{u} i))).op = t :=
                  s.property
                have hcomp : Spec.fullyFaithful.preimage
                    (sv ≫ Scheme.Spec.map (CommRingCat.ofHom (algebraMap H_S.{u} (B_cov.{u} i))).op) =
                    Spec.fullyFaithful.preimage t := congr_arg _ hs
                rw [Spec.fullyFaithful.preimage_comp, h] at hcomp
                exact congr_arg (fun f : (CommRingCat.of H_S.{u} ⟶ CommRingCat.of K)ᵒᵖ => f.unop.hom r) hcomp }
          invFun := fun ψ =>
            ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom), by
              change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
                Spec.map (CommRingCat.ofHom (algebraMap H_S.{u} (B_cov.{u} i))) = t
              rw [← Spec.map_comp, ← ht]
              congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r; exact ψ.commutes r⟩
          left_inv := fun s => Subtype.ext (Spec.fullyFaithful.map_preimage s.val)
          right_inv := fun ψ => by
            apply AlgHom.ext; intro f
            have h := Spec.fullyFaithful.preimage_map (f := (CommRingCat.ofHom ψ.toRingHom).op)
            exact congr_arg (fun g : (CommRingCat.of (B_cov.{u} i) ⟶ CommRingCat.of K)ᵒᵖ => g.unop.hom f) h }
    let b0 : ∀ i, OMA.S_mo_230432.Sections (F_tower.cover i) t ≃ ZMod (3 ^ (i + 1)) :=
      fun i => (toAlg i).trans (Equiv.ofBijective (evB i) (hbij_alg i)).symm
    refine ⟨1, fun i => (b0 i).trans (Equiv.funUnique (Fin 1) (ZMod (3 ^ (i + 1)))).symm, ?_⟩
    intro i
    have hb0_spec : ∀ (k : ℕ) (s : OMA.S_mo_230432.Sections (F_tower.cover k) t),
        toAlg k s = evB k (b0 k s) := fun k s =>
      (Equiv.ofBijective (evB k) (hbij_alg k)).apply_symm_apply (toAlg k s) |>.symm
    constructor
    · intro x y
      ext j
      fin_cases j
      change b0 i (F_tower_sum i t x y) = b0 i x + b0 i y
      apply (hbij_alg i).1
      rw [← hb0_spec i (F_tower_sum i t x y)]
      apply AlgHom.ext
      intro f
      let isoK : K ≃+* Γ(OMA.S_mo_230432.Base K, ⊤) :=
        (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv
      have hring_iso : ∀ (R : Type u) [CommRing R] (g : R →+* K),
          ringHomOfMor (Spec.map (CommRingCat.ofHom g)) = isoK.toRingHom.comp g :=
        fun _ _ g => ringHomOfMor_specMap g
      have hx_ring : ringHomOfMor (x.val : OMA.S_mo_230432.Base K ⟶ Spec (CommRingCat.of (B_cov.{u} i))) =
          isoK.toRingHom.comp (toAlg i x).toRingHom := by
        have h := (toAlg i).left_inv x
        have hv : (x.val : OMA.S_mo_230432.Base K ⟶ Spec (CommRingCat.of (B_cov.{u} i))) =
            Spec.map (CommRingCat.ofHom (toAlg i x).toRingHom) := congr_arg Subtype.val h.symm
        rw [hv]; exact hring_iso (B_cov.{u} i) _
      have hy_ring : ringHomOfMor (y.val : OMA.S_mo_230432.Base K ⟶ Spec (CommRingCat.of (B_cov.{u} i))) =
          isoK.toRingHom.comp (toAlg i y).toRingHom := by
        have h := (toAlg i).left_inv y
        have hv : (y.val : OMA.S_mo_230432.Base K ⟶ Spec (CommRingCat.of (B_cov.{u} i))) =
            Spec.map (CommRingCat.ofHom (toAlg i y).toRingHom) := congr_arg Subtype.val h.symm
        rw [hv]; exact hring_iso (B_cov.{u} i) _
      have hsum_ring : ringHomOfMor ((F_tower_sum i t x y).val :
          OMA.S_mo_230432.Base K ⟶ Spec (CommRingCat.of (B_cov.{u} i))) =
          isoK.toRingHom.comp (toAlg i (F_tower_sum i t x y)).toRingHom := by
        have h := (toAlg i).left_inv (F_tower_sum i t x y)
        have hv : ((F_tower_sum i t x y).val : OMA.S_mo_230432.Base K ⟶ Spec (CommRingCat.of (B_cov.{u} i))) =
            Spec.map (CommRingCat.ofHom (toAlg i (F_tower_sum i t x y)).toRingHom) :=
          congr_arg Subtype.val h.symm
        rw [hv]; exact hring_iso (B_cov.{u} i) _
      apply isoK.injective
      have hLHS : isoK (toAlg i (F_tower_sum i t x y) f) =
          ringHomOfMor (F_tower_sum i t x y).val f := by
        rw [hsum_ring]; rfl
      rw [hLHS, ringHomOfMor_F_tower_sum]
      let _ : Algebra H_S.{u} Γ(OMA.S_mo_230432.Base K, ⊤) := (ringHomOfMor t).toAlgebra
      have hlift_eq : ∀ w : B_cov.{u} i ⊗[H_S.{u}] B_cov.{u} i,
          Algebra.TensorProduct.lift (algHomOfSec i t x) (algHomOfSec i t y)
            (fun _ _ => Commute.all _ _) w =
          isoK (Algebra.TensorProduct.lift (evB i (b0 i x)) (evB i (b0 i y))
            (fun _ _ => Commute.all _ _) w) := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add w₁ w₂ ih₁ ih₂ => simp [ih₁, ih₂]
        | tmul f₁ f₂ =>
          simp only [Algebra.TensorProduct.lift_tmul, map_mul]
          change ringHomOfMor x.val f₁ * ringHomOfMor y.val f₂ = _
          rw [hx_ring, hy_ring, hb0_spec i x, hb0_spec i y]
          rfl
      change _ = isoK (evB i (b0 i x + b0 i y) f)
      rw [hlift_eq (comulB.{u} i f)]
      congr 1
      let θ : (ZMod (3 ^ (i + 1)) × ZMod (3 ^ (i + 1)) → A_cov.{u} i) →ₐ[H_S.{u}] K :=
        (γ i).comp (Pi.evalAlgHom H_S.{u} _ (b0 i x, b0 i y))
      have hθ : ∀ z : A_cov.{u} i ⊗[H_S.{u}] (B_cov.{u} i ⊗[H_S.{u}] B_cov.{u} i),
          θ (betaEquiv.{u} i z) =
            Algebra.TensorProduct.lift (γ i)
              (Algebra.TensorProduct.lift (evB i (b0 i x)) (evB i (b0 i y))
                (fun _ _ => Commute.all _ _))
              (fun _ _ => Commute.all _ _) z := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂]
        | tmul a w =>
          induction w using TensorProduct.induction_on with
          | zero => simp
          | add w₁ w₂ ih₁ ih₂ => rw [TensorProduct.tmul_add, map_add, map_add, map_add, ih₁, ih₂]
          | tmul f₁ f₂ =>
            simp only [θ, AlgHom.comp_apply, Pi.evalAlgHom_apply, betaEquiv_tmul, map_mul,
              Algebra.TensorProduct.lift_tmul]
            exact mul_assoc _ _ _
      have hspec := hθ ((1 : A_cov.{u} i) ⊗ₜ[H_S.{u}] comulB.{u} i f)
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul] at hspec
      rw [← hspec]
      change γ i (betaEquiv.{u} i ((1 : A_cov.{u} i) ⊗ₜ[H_S.{u}] comulB.{u} i f) (b0 i x, b0 i y)) =
        γ i (valB.{u} i f (b0 i x + b0 i y))
      rw [betaEquiv_comulB]
    · intro x j
      fin_cases j
      change b0 i (F_tower_down i t x) = ((b0 (i + 1) x).val : ZMod (3 ^ (i + 1)))
      apply (hbij_alg i).1
      rw [← hb0_spec i (F_tower_down i t x)]
      apply AlgHom.ext
      intro f
      have hdown_alg : toAlg i (F_tower_down i t x) = (toAlg (i + 1) x).comp (downB.{u} i) := by
        apply AlgHom.ext; intro g
        let xv : OMA.S_mo_230432.Base K ⟶ OMA.S_mo_230432.Base (B_cov.{u} (i + 1)) := x.val
        have h1 := Spec.fullyFaithful.preimage_comp xv
          (Scheme.Spec.map (CommRingCat.ofHom (downB.{u} i).toRingHom).op)
        have h2 := Spec.fullyFaithful.preimage_map (f := (CommRingCat.ofHom (downB.{u} i).toRingHom).op)
        change (Spec.fullyFaithful.preimage
          (xv ≫ Scheme.Spec.map (CommRingCat.ofHom (downB.{u} i).toRingHom).op)).unop.hom g = _
        rw [h1, h2]; rfl
      rw [hdown_alg, AlgHom.comp_apply, hb0_spec (i + 1) x]
      change γ (i + 1) (iotaA.{u} i (valB.{u} i f (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ (i + 1))) _ (b0 (i + 1) x)))) =
        γ i (valB.{u} i f ((b0 (i + 1) x).val : ZMod (3 ^ (i + 1))))
      have hcompat : ∀ a : A_cov.{u} i, γ (i + 1) (iotaA.{u} i a) = γ i a := fun a =>
        AlgHom.congr_fun (gammaTower_compat (K := K) i) a
      rw [hcompat]
      have hcast : ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ (i + 1))) (ZMod (3 ^ (i + 1))) (b0 (i + 1) x) =
          ((b0 (i + 1) x).val : ZMod (3 ^ (i + 1))) := by
        have h1 : ((b0 (i + 1) x).val : ZMod (3 ^ (i + 1 + 1))) = b0 (i + 1) x :=
          ZMod.natCast_zmod_val (b0 (i + 1) x)
        conv_lhs => rw [← h1]
        exact map_natCast (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ (i + 1))) (ZMod (3 ^ (i + 1)))) _
      exact congrArg (fun m => γ i (valB.{u} i f m)) hcast

-- Explicit L1 / L2 trivialization sections of F_tower
end LocalSystemConstruction
section ValuationPart

private lemma dvrK {k : Type u} [Field k] [CharZero k] (V : ValuationSubring k)
    (h3 : (3 : k)⁻¹ ∉ V) (K : IntermediateField ℚ k) [FiniteDimensional ℚ K] :
    ∃ O : Subring k, IsDiscreteValuationRing O ∧ (∀ c, c ∈ O ↔ c ∈ V ∧ c ∈ K) ∧
      (∀ c ∈ K, ∃ C : ℕ, 3 ^ C * c ∈ O) := by
  classical
  have hNF : NumberField K := ⟨⟩
  let O : Subring k := V.toSubring ⊓ K.toSubfield.toSubring
  have hO : ∀ c, c ∈ O ↔ c ∈ V ∧ c ∈ K := fun c => Iff.rfl
  have hint : ∀ x : NumberField.RingOfIntegers K, ((x : K) : k) ∈ V := by
    intro x
    have h1 : IsIntegral ℤ ((x : K) : k) := (NumberField.RingOfIntegers.isIntegral_coe x).map
      (IsScalarTower.toAlgHom ℤ K k)
    have h2 : IsIntegral V ((x : K) : k) := h1.tower_top
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
    rw [← hy]; exact y.2
  let i0 : NumberField.RingOfIntegers K →+* k :=
    (algebraMap K k).comp (algebraMap (NumberField.RingOfIntegers K) K)
  let iV : NumberField.RingOfIntegers K →+* V := i0.codRestrict V.toSubring hint
  let iO : NumberField.RingOfIntegers K →+* O := i0.codRestrict O (fun x => ⟨hint x, (x : K).2⟩)
  let P : Ideal (NumberField.RingOfIntegers K) := (IsLocalRing.maximalIdeal V).comap iV
  have hPp : P.IsPrime := Ideal.comap_isPrime _ _
  have hmemP : ∀ x, x ∈ P ↔ (i0 x)⁻¹ ∉ V ∨ i0 x = 0 := by
    intro x
    change iV x ∈ IsLocalRing.maximalIdeal V ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro h
      by_cases h0 : i0 x = 0
      · exact Or.inr h0
      · left; intro hi
        exact h (IsUnit.of_mul_eq_one ⟨(i0 x)⁻¹, hi⟩ (Subtype.ext (mul_inv_cancel₀ h0)))
    · rintro (h | h) hu
      · obtain ⟨y, hy⟩ := hu.exists_right_inv
        have : i0 x * (y : k) = 1 := congr_arg Subtype.val hy
        exact h (by rw [inv_eq_of_mul_eq_one_right this]; exact y.2)
      · exact hu.ne_zero (Subtype.ext h)
  have hinj : Function.Injective i0 := (algebraMap K k).injective.comp NumberField.RingOfIntegers.coe_injective
  have hP3 : (3 : NumberField.RingOfIntegers K) ∈ P := by
    rw [hmemP]; left; rw [map_ofNat]; exact h3
  have hPb : P ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hP3; have h9 := congr_arg i0 hP3; rw [map_ofNat, map_zero] at h9; exact three_ne_zero h9
  have hfrac : ∀ w ∈ O, ∃ a b, b ∉ P ∧ w * i0 b = i0 a := by
    intro w hw
    by_cases hw0 : w = 0
    · exact ⟨0, 1, fun h => hPp.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp [hw0]⟩
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := NumberField.RingOfIntegers K)
      (⟨w, hw.2⟩ : K)
    have hb0 : i0 b ≠ 0 := fun h => nonZeroDivisors.ne_zero hb (hinj (h.trans (map_zero i0).symm))
    have hwab : w * i0 b = i0 a := by
      have := congr_arg (algebraMap K k) hab
      rw [map_div₀] at this
      change i0 a / i0 b = w at this
      rw [← this, div_mul_cancel₀ _ hb0]
    have hdvr := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      (NumberField.RingOfIntegers K) hPb (Localization.AtPrime P)
    have hinjL : Function.Injective (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime P)) :=
      IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors
    rcases ValuationRing.dvd_total (algebraMap _ (Localization.AtPrime P) b)
        (algebraMap _ (Localization.AtPrime P) a) with ⟨c, hc⟩ | ⟨c, hc⟩
    · obtain ⟨c, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl c
      have h1 : a * s = b * c := by
        apply hinjL
        rw [map_mul, hc, mul_assoc, mul_comm (IsLocalization.mk' _ c s), IsLocalization.mk'_eq_mul_mk'_one,
          ← mul_assoc (algebraMap _ _ (s : NumberField.RingOfIntegers K))]
        rw [mul_comm (algebraMap _ _ (s : NumberField.RingOfIntegers K)), mul_assoc (algebraMap _ _ c),
          IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one, IsLocalization.mk'_self, mul_one, map_mul]
      refine ⟨c, s, s.2, mul_left_cancel₀ hb0 ?_⟩
      have := congr_arg i0 h1
      rw [map_mul, map_mul, ← hwab] at this
      linear_combination this
    · obtain ⟨c, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl c
      have h1 : b * s = a * c := by
        apply hinjL
        rw [map_mul, hc, mul_assoc, mul_comm (IsLocalization.mk' _ c s), IsLocalization.mk'_eq_mul_mk'_one,
          ← mul_assoc (algebraMap _ _ (s : NumberField.RingOfIntegers K))]
        rw [mul_comm (algebraMap _ _ (s : NumberField.RingOfIntegers K)), mul_assoc (algebraMap _ _ c),
          IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one, IsLocalization.mk'_self, mul_one, map_mul]
      have h2 : w * i0 c = i0 s := by
        have := congr_arg i0 h1
        rw [map_mul, map_mul, ← hwab] at this
        exact mul_left_cancel₀ hb0 (by linear_combination -this)
      refine ⟨s, c, fun hcP => s.2 ?_, h2⟩
      have : iV s = ⟨w, hw.1⟩ * iV c := Subtype.ext h2.symm
      change iV s ∈ IsLocalRing.maximalIdeal V
      rw [this]; exact Ideal.mul_mem_left _ _ hcP
  let _ : Algebra (NumberField.RingOfIntegers K) O := iO.toAlgebra
  have hloc : IsLocalization.AtPrime O P := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      have h1 : ¬ ((i0 y)⁻¹ ∉ V ∨ i0 y = 0) := fun h => hy ((hmemP y).mpr h)
      push Not at h1
      exact IsUnit.of_mul_eq_one ⟨(i0 y)⁻¹, h1.1, K.inv_mem (y : K).2⟩
        (Subtype.ext (mul_inv_cancel₀ h1.2))
    · intro w
      obtain ⟨a, b, hb, h⟩ := hfrac w w.2
      exact ⟨(a, ⟨b, hb⟩), Subtype.ext h⟩
    · intro x y h
      have h9 : x = y := hinj (congr_arg (fun z : O => (z : k)) h)
      exact ⟨1, by rw [h9]⟩
  have hD : IsDiscreteValuationRing O :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ hPb O
  refine ⟨O, hD, hO, ?_⟩
  intro c hc
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := NumberField.RingOfIntegers K)
    (⟨c, hc⟩ : K)
  have hb0 : i0 b ≠ 0 := fun h => nonZeroDivisors.ne_zero hb (hinj (h.trans (map_zero i0).symm))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hb0' : iO b ≠ 0 := fun h => hb0 (congr_arg Subtype.val h)
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb0' hϖ
  have h3n : ¬ IsUnit (3 : O) := by
    intro h
    obtain ⟨y, hy⟩ := h.exists_right_inv
    have : (3 : k) * (y : k) = 1 := congr_arg Subtype.val hy
    exact h3 (by rw [inv_eq_of_mul_eq_one_right this]; exact y.2.1)
  have h30 : (3 : O) ≠ 0 := fun h => three_ne_zero (congr_arg Subtype.val h : (3 : k) = 0)
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible h30 hϖ
  have he1 : e ≠ 0 := by rintro rfl; rw [pow_zero, associated_one_iff_isUnit] at he; exact h3n he
  have hdvd : iO b ∣ 3 ^ m := by
    have h1 : ϖ ∣ 3 := (dvd_pow_self ϖ he1).trans he.symm.dvd
    exact hm.dvd.trans (pow_dvd_pow_of_dvd h1 m)
  obtain ⟨d, hd⟩ := hdvd
  refine ⟨m, ?_⟩
  have h1 : (3 : k) ^ m = i0 b * d := congr_arg Subtype.val hd
  have h2 : i0 a / i0 b = c := by
    have := congr_arg (algebraMap K k) hab
    rwa [map_div₀] at this
  have h4 : (3 : k) ^ m * c = d * i0 a := by rw [h1, ← h2]; field_simp
  rw [h4]; exact O.mul_mem d.2 (iO a).2

end ValuationPart
section GcdPart

/-- a common-divisor-free family clears denominators -/
private lemma gcdClear {U W ι : Type*} [CommRing U] [IsDomain U] [UniqueFactorizationMonoid U]
    [CommRing W] [IsDomain W] (j : U →+* W) (hj : Function.Injective j) (s : Finset ι) (a : ι → U)
    (ha : ∀ d, (∀ i ∈ s, d ∣ a i) → IsUnit d) (h0 : ∃ i ∈ s, a i ≠ 0)
    (z : W) (hz : ∀ i ∈ s, ∃ w, z * j (a i) = j w) : ∃ w, z = j w := by
  classical
  let _ : StrongNormalizationMonoid U := UniqueFactorizationMonoid.normalizationMonoid
  let _ : NormalizedGCDMonoid U := UniqueFactorizationMonoid.toNormalizedGCDMonoid U
  choose! w hw using hz
  obtain ⟨i, hi, hai⟩ := h0
  have hd : ∀ l ∈ s, a i ∣ w i * a l := by
    intro l hl
    refine ⟨w l, hj ?_⟩
    rw [map_mul, map_mul, ← hw i hi, ← hw l hl]; ring
  have h1 : a i ∣ s.gcd (fun l => w i * a l) := Finset.dvd_gcd hd
  have hu : IsUnit (s.gcd a) := ha _ (fun l hl => Finset.gcd_dvd hl)
  have h2 : a i ∣ w i :=
    (hu.dvd_mul_right).mp (h1.trans (Finset.gcd_mul_left' s a (w i)).dvd)
  obtain ⟨c, hc⟩ := h2
  refine ⟨c, ?_⟩
  have hne : j (a i) ≠ 0 := fun h => hai (hj (h.trans (map_zero j).symm))
  apply mul_right_cancel₀ hne
  rw [hw i hi, hc, map_mul, mul_comm]

private lemma gcd_pow_unit {U ι : Type*} [CommRing U] [IsDomain U] [UniqueFactorizationMonoid U]
    (s : Finset ι) (a : ι → U) (ha : ∀ d, (∀ i ∈ s, d ∣ a i) → IsUnit d) (h0 : ∃ i ∈ s, a i ≠ 0)
    (N : ℕ) (d : U) (hd : ∀ i ∈ s, d ∣ a i ^ N) : IsUnit d := by
  obtain ⟨i, hi, hai⟩ := h0
  have hd0 : d ≠ 0 := fun h => pow_ne_zero N hai (zero_dvd_iff.mp (h ▸ hd i hi))
  by_contra hu
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd0
  have hpp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  exact hp.not_isUnit (ha p (fun l hl => hpp.dvd_of_dvd_pow (hpd.trans (hd l hl))))

private lemma exists_primitive {U ι : Type*} [CommRing U] [IsDomain U] [UniqueFactorizationMonoid U]
    (s : Finset ι) (e : ι → U) (h0 : ∃ i ∈ s, e i ≠ 0) :
    ∃ (d : U) (a : ι → U), (∀ i ∈ s, e i = d * a i) ∧ d ≠ 0 ∧ (∃ i ∈ s, a i ≠ 0) ∧
      ∀ c, (∀ i ∈ s, c ∣ a i) → IsUnit c := by
  classical
  let _ : StrongNormalizationMonoid U := UniqueFactorizationMonoid.normalizationMonoid
  let _ : NormalizedGCDMonoid U := UniqueFactorizationMonoid.toNormalizedGCDMonoid U
  obtain ⟨i, hi, hei⟩ := h0
  have hg : s.gcd e ≠ 0 := fun h => hei (Finset.gcd_eq_zero_iff.mp h i hi)
  have hd : ∀ i ∈ s, s.gcd e ∣ e i := fun i hi => Finset.gcd_dvd hi
  choose! a ha using hd
  refine ⟨s.gcd e, a, ha, hg, ⟨i, hi, ?_⟩, ?_⟩
  · intro h; rw [ha i hi, h, mul_zero] at hei; exact hei rfl
  · intro c hc
    have : s.gcd e * c ∣ s.gcd e := Finset.dvd_gcd (fun l hl => by
      conv_rhs => rw [ha l hl]
      exact mul_dvd_mul_left _ (hc l hl))
    obtain ⟨t, ht⟩ := this
    exact IsUnit.of_mul_eq_one t (mul_left_cancel₀ hg (by rw [mul_one, ← mul_assoc, ← ht]))

end GcdPart

section RootPart

/-- coefficientwise integrality of a power series over a subring -/
private def InS {F : Type*} [CommRing F] (A : Subring F) (f : PowerSeries F) : Prop :=
  ∀ j, PowerSeries.coeff j f ∈ A

private lemma InS.mul {F : Type*} [CommRing F] {A : Subring F} {f g : PowerSeries F} (hf : InS A f)
    (hg : InS A g) : InS A (f * g) := by
  intro j; rw [PowerSeries.coeff_mul]
  exact A.sum_mem fun p _ => A.mul_mem (hf _) (hg _)

private lemma InS.add {F : Type*} [CommRing F] {A : Subring F} {f g : PowerSeries F} (hf : InS A f)
    (hg : InS A g) : InS A (f + g) := by
  intro j; rw [map_add]; exact A.add_mem (hf _) (hg _)

private lemma InS.smul {F : Type*} [CommRing F] {A : Subring F} {f : PowerSeries F} (hf : InS A f)
    {c : F} (hc : c ∈ A) : InS A (PowerSeries.C c * f) := by
  intro j; rw [PowerSeries.coeff_C_mul]; exact A.mul_mem hc (hf _)

/-- w = z + z^2 * (a + b z) with w integral, z(0) = 0, forces z integral -/
private lemma root_step {F : Type*} [CommRing F] {A : Subring F} {z w : PowerSeries F}
    {a b : F} (ha : a ∈ A) (hb : b ∈ A) (hz : PowerSeries.coeff 0 z = 0) (hw : InS A w)
    (h : w = z + PowerSeries.C a * z ^ 2 + PowerSeries.C b * z ^ 3) : InS A z := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [hz]; exact A.zero_mem
    have h2 : ∀ e ≤ d, PowerSeries.coeff e (z ^ 2) ∈ A := by
      intro e he
      rw [pow_two, PowerSeries.coeff_mul]
      refine A.sum_mem fun p hp => ?_
      have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rcases Nat.eq_zero_or_pos p.1 with h1 | h1
      · rw [h1, hz, zero_mul]; exact A.zero_mem
      rcases Nat.eq_zero_or_pos p.2 with h1' | h1'
      · rw [h1', hz, mul_zero]; exact A.zero_mem
      exact A.mul_mem (ih _ (by omega)) (ih _ (by omega))
    have h30 : PowerSeries.coeff 0 (z ^ 2) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hz ⊢
      rw [map_pow, hz]; simp
    have h3 : PowerSeries.coeff d (z ^ 3) ∈ A := by
      rw [pow_succ, PowerSeries.coeff_mul]
      refine A.sum_mem fun p hp => ?_
      have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rcases Nat.eq_zero_or_pos p.1 with h1 | h1
      · rw [h1, h30, zero_mul]; exact A.zero_mem
      exact A.mul_mem (h2 _ (by omega)) (ih _ (by omega))
    have hc := congr_arg (PowerSeries.coeff d) h
    rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hc
    have : PowerSeries.coeff d z = PowerSeries.coeff d w - a * PowerSeries.coeff d (z ^ 2)
        - b * PowerSeries.coeff d (z ^ 3) := by linear_combination -hc
    rw [this]
    exact A.sub_mem (A.sub_mem (hw d) (A.mul_mem ha (h2 d le_rfl))) (A.mul_mem hb h3)

/-- iterated cube roots and a square root -/
private lemma root_bound {F : Type*} [Field F] [CharZero F] {A : Subring F} (h2A : (2 : F)⁻¹ ∈ A) :
    ∀ (n : ℕ) (g w : PowerSeries F), PowerSeries.coeff 0 g = 1 → InS A w →
      PowerSeries.coeff 0 w = 0 →
      g ^ (2 * 3 ^ n) = 1 + PowerSeries.C ((3 : F) ^ (n + 1)) * w →
      ∃ z, InS A z ∧ PowerSeries.coeff 0 z = 0 ∧ g = 1 + PowerSeries.C 3 * z
  | 0, g, w, hg, hw, hw0, h => by
    have h3 : (3 : F) ≠ 0 := three_ne_zero
    have h3A : (3 : F) ∈ A := by have := natCast_mem A 3; simpa using this
    let z := PowerSeries.C (3 : F)⁻¹ * (g - 1)
    have hC : PowerSeries.C (3 : F) * PowerSeries.C (3 : F)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ h3, map_one]
    have hz : g = 1 + PowerSeries.C 3 * z := by
      simp only [z]; linear_combination -(g - 1) * hC
    have hz0 : PowerSeries.coeff 0 z = 0 := by
      simp only [z, PowerSeries.coeff_C_mul, map_sub, hg]; simp
    refine ⟨z, ?_, hz0, hz⟩
    have hC2 : PowerSeries.C (2 : F) * PowerSeries.C (2 : F)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
    refine root_step (a := 3 * 2⁻¹) (b := 0) (A.mul_mem h3A h2A) A.zero_mem hz0 (hw.smul h2A) ?_
    have h33 : PowerSeries.C (3 : F) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ PowerSeries.C_injective]; exact h3
    apply mul_left_cancel₀ h33
    rw [hz] at h
    have e2 : (2 : PowerSeries F) = PowerSeries.C 2 := (map_ofNat _ 2).symm
    simp only [pow_zero, mul_one, zero_add, pow_one] at h
    rw [map_mul, map_zero, zero_mul, add_zero]
    have hC2' := hC2
    rw [← e2] at hC2'
    linear_combination (-PowerSeries.C (2 : F)⁻¹) * h + (PowerSeries.C (3 : F) * z) * hC2'
  | n + 1, g, w, hg, hw, hw0, h => by
    have h3 : (3 : F) ≠ 0 := three_ne_zero
    have h3A : (3 : F) ∈ A := by have := natCast_mem A 3; simpa using this
    have hgn : PowerSeries.coeff 0 (g ^ (2 * 3 ^ n)) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hg ⊢
      rw [map_pow, hg, one_pow]
    let z := PowerSeries.C ((3 : F) ^ (n + 1))⁻¹ * (g ^ (2 * 3 ^ n) - 1)
    have hC : PowerSeries.C ((3 : F) ^ (n + 1)) * PowerSeries.C ((3 : F) ^ (n + 1))⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ h3), map_one]
    have hz : g ^ (2 * 3 ^ n) = 1 + PowerSeries.C ((3 : F) ^ (n + 1)) * z := by
      simp only [z]; linear_combination -(g ^ (2 * 3 ^ n) - 1) * hC
    have hz0 : PowerSeries.coeff 0 z = 0 := by
      simp only [z, PowerSeries.coeff_C_mul, map_sub, hgn]; simp
    have hzA : InS A z := by
      refine root_step (a := 3 ^ (n + 1)) (b := 3 ^ (2 * n + 1)) (A.pow_mem h3A _) (A.pow_mem h3A _)
        hz0 hw ?_
      have h33 : PowerSeries.C ((3 : F) ^ (n + 1 + 1)) ≠ 0 := by
        rw [Ne, map_eq_zero_iff _ PowerSeries.C_injective]; exact pow_ne_zero _ h3
      apply mul_left_cancel₀ h33
      have h' : g ^ (2 * 3 ^ (n + 1)) = (g ^ (2 * 3 ^ n)) ^ 3 := by rw [← pow_mul]; ring_nf
      rw [h', hz] at h
      have e3 : (3 : PowerSeries F) = PowerSeries.C 3 := (map_ofNat _ 3).symm
      simp only [map_pow, ← e3] at h ⊢
      linear_combination -h
    exact root_bound h2A n g z hg hzA hz0 hz

end RootPart
section LocalRingPart

private lemma primeC {R : Type*} [CommRing R] [IsDomain R] {p : R} (hp : Prime p) :
    Prime (PowerSeries.C p) := by
  have hdvd : ∀ F : PowerSeries R, PowerSeries.C p ∣ F ↔
      PowerSeries.map (Ideal.Quotient.mk (Ideal.span {p})) F = 0 := by
    intro F
    constructor
    · rintro ⟨G, rfl⟩
      rw [map_mul, PowerSeries.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self p),
        map_zero, zero_mul]
    · intro h
      have : ∀ j, ∃ c, PowerSeries.coeff j F = p * c := by
        intro j
        have := congr_arg (PowerSeries.coeff j) h
        rw [PowerSeries.coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at this
        exact this
      choose c hc using this
      exact ⟨PowerSeries.mk c, by ext j; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hc]⟩
  have hprime : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  refine ⟨?_, ?_, ?_⟩
  · rw [Ne, map_eq_zero_iff _ PowerSeries.C_injective]; exact hp.ne_zero
  · intro h
    have := h.map (PowerSeries.constantCoeff (R := R))
    rw [PowerSeries.constantCoeff_C] at this
    exact hp.not_unit this
  · intro a b hab
    rw [hdvd, map_mul, mul_eq_zero] at hab
    rw [hdvd, hdvd]; exact hab

variable {k : Type u} [Field k]

private abbrev WW (k : Type u) [Field k] : Type u := FractionRing (PowerSeries k)

private noncomputable def dD (O : Subring k) : PowerSeries O →+* WW k :=
  (algebraMap (PowerSeries k) (WW k)).comp (PowerSeries.map O.subtype)

private lemma dD_inj (O : Subring k) : Function.Injective (dD O) :=
  (IsFractionRing.injective (PowerSeries k) (WW k)).comp (PowerSeries.map_injective _ O.subtype_injective)

/-- localization of O[[x]] at the prime ϖ, inside the fraction field of k[[x]] -/
private noncomputable def AA (O : Subring k) [IsDomain O] (ϖ : O) (hϖ : Prime ϖ) : Subring (WW k) where
  carrier := {w | ∃ a b : PowerSeries O, ¬ PowerSeries.C ϖ ∣ b ∧ w * dD O b = dD O a}
  mul_mem' := by
    rintro w w' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', fun hd => ((primeC hϖ).dvd_or_dvd hd).elim hb hb', ?_⟩
    rw [map_mul, map_mul, ← h, ← h']; ring
  one_mem' := ⟨1, 1, fun h => (primeC hϖ).not_unit (isUnit_of_dvd_one h), by simp⟩
  add_mem' := by
    rintro w w' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + a' * b, b * b', fun hd => ((primeC hϖ).dvd_or_dvd hd).elim hb hb', ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']; ring
  zero_mem' := ⟨0, 1, fun h => (primeC hϖ).not_unit (isUnit_of_dvd_one h), by simp⟩
  neg_mem' := by
    rintro w ⟨a, b, hb, h⟩
    exact ⟨-a, b, hb, by rw [map_neg, ← h]; ring⟩

private lemma dD_mem (O : Subring k) [IsDomain O] (ϖ : O) (hϖ : Prime ϖ) (a : PowerSeries O) :
    dD O a ∈ AA O ϖ hϖ :=
  ⟨a, 1, fun h => (primeC hϖ).not_unit (isUnit_of_dvd_one h), by simp⟩

private lemma AA_factor (O : Subring k) [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Prime ϖ)
    (w : AA O ϖ hϖ) (hw : w ≠ 0) : ∃ (e : ℕ) (v : (AA O ϖ hϖ)ˣ),
      w = ⟨dD O (PowerSeries.C ϖ), dD_mem O ϖ hϖ _⟩ ^ e * v := by
  obtain ⟨a, b, hb, h⟩ := w.2
  have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero _)
  have hdb : dD O b ≠ 0 := fun h => hb0 (dD_inj O (h.trans (map_zero _).symm))
  have hw' : (w : WW k) ≠ 0 := fun h => hw (Subtype.ext h)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact (mul_ne_zero hw' hdb) h
  obtain ⟨e, a0, ha, hae⟩ := WfDvdMonoid.max_power_factor ha0 (primeC hϖ).irreducible
  have ha00 : dD O a0 ≠ 0 := fun h => ha (by
    rw [dD_inj O (h.trans (map_zero _).symm)]; exact dvd_zero _)
  let v : AA O ϖ hϖ := ⟨dD O a0 / dD O b, a0, b, hb, div_mul_cancel₀ _ hdb⟩
  let v' : AA O ϖ hϖ := ⟨dD O b / dD O a0, b, a0, ha, div_mul_cancel₀ _ ha00⟩
  refine ⟨e, ⟨v, v', Subtype.ext ?_, Subtype.ext ?_⟩, Subtype.ext ?_⟩
  · change dD O a0 / dD O b * (dD O b / dD O a0) = 1; field_simp
  · change dD O b / dD O a0 * (dD O a0 / dD O b) = 1; field_simp
  · change (w : WW k) = dD O (PowerSeries.C ϖ) ^ e * (dD O a0 / dD O b)
    rw [← map_pow, ← mul_div_assoc, ← map_mul, ← hae, ← h, mul_div_cancel_right₀ _ hdb]

private lemma AA_prime (O : Subring k) [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Prime ϖ) :
    Prime (⟨dD O (PowerSeries.C ϖ), dD_mem O ϖ hϖ _⟩ : AA O ϖ hϖ) := by
  have hdvd : ∀ w : AA O ϖ hϖ, ∀ a b : PowerSeries O, ¬ PowerSeries.C ϖ ∣ b → (w : WW k) * dD O b = dD O a →
      ((⟨dD O (PowerSeries.C ϖ), dD_mem O ϖ hϖ _⟩ : AA O ϖ hϖ) ∣ w ↔ PowerSeries.C ϖ ∣ a) := by
    intro w a b hb h
    have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero _)
    have hdb : dD O b ≠ 0 := fun h => hb0 (dD_inj O (h.trans (map_zero _).symm))
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨a', b', hb', h'⟩ := t.2
      have h1 : a * b' = PowerSeries.C ϖ * (a' * b) := by
        apply dD_inj O
        rw [map_mul, map_mul, map_mul, ← h, ← h']
        change dD O (PowerSeries.C ϖ) * (t : WW k) * _ * _ = _
        ring
      exact ((primeC hϖ).dvd_or_dvd ⟨_, h1⟩).resolve_right hb'
    · rintro ⟨a', rfl⟩
      refine ⟨⟨dD O a' / dD O b, a', b, hb, div_mul_cancel₀ _ hdb⟩, Subtype.ext ?_⟩
      change (w : WW k) = dD O (PowerSeries.C ϖ) * (dD O a' / dD O b)
      rw [← mul_div_assoc, ← map_mul, ← h, mul_div_cancel_right₀ _ hdb]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact (primeC hϖ).ne_zero (dD_inj O ((congr_arg Subtype.val h).trans (map_zero _).symm))
  · intro h
    have := (hdvd 1 1 1 (fun h => (primeC hϖ).not_unit (isUnit_of_dvd_one h)) (by simp)).mp h.dvd
    exact (primeC hϖ).not_unit (isUnit_of_dvd_one this)
  · intro w w' h
    obtain ⟨a, b, hb, h1⟩ := w.2
    obtain ⟨a', b', hb', h1'⟩ := w'.2
    rw [hdvd (w * w') (a * a') (b * b') (fun hd => ((primeC hϖ).dvd_or_dvd hd).elim hb hb')
      (by rw [map_mul, map_mul, ← h1, ← h1']; change (w : WW k) * w' * _ = _; ring)] at h
    rw [hdvd w a b hb h1, hdvd w' a' b' hb' h1']
    exact (primeC hϖ).dvd_or_dvd h

private lemma AA_pid (O : Subring k) [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Prime ϖ) :
    IsPrincipalIdealRing (AA O ϖ hϖ) := by
  have : IsDiscreteValuationRing (AA O ϖ hϖ) :=
    IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
      ⟨⟨dD O (PowerSeries.C ϖ), dD_mem O ϖ hϖ _⟩, (AA_prime O ϖ hϖ).irreducible, fun {w} hw => by
        obtain ⟨e, v, h⟩ := AA_factor O ϖ hϖ w hw
        exact ⟨e, v, h.symm⟩⟩
  infer_instance

end LocalRingPart
section GrowthPart

variable {k : Type u} [Field k] [CharZero k]

private abbrev PP (k : Type u) [Field k] : Type u := PowerSeries (PowerSeries k)

private def Gr1 (V : ValuationSubring k) (K : IntermediateField ℚ k) (C M : ℕ) (z : PowerSeries k) : Prop :=
  ∀ i, PowerSeries.coeff i z ∈ K ∧ (3 : k) ^ (C + M * i) * PowerSeries.coeff i z ∈ V

private def Gr2 (V : ValuationSubring k) (K : IntermediateField ℚ k) (C M : ℕ) (F : PP k) : Prop :=
  ∀ j, Gr1 V K (C + M * j) M (PowerSeries.coeff j F)

private lemma three_pow_mem (V : ValuationSubring k) (m : ℕ) : (3 : k) ^ m ∈ V :=
  pow_mem (by simpa using natCast_mem V 3) m

private lemma Gr1.mono {V : ValuationSubring k} {K K' : IntermediateField ℚ k} {C C' M M' : ℕ}
    {z : PowerSeries k} (h : Gr1 V K C M z) (hK : K ≤ K') (hC : C ≤ C') (hM : M ≤ M') :
    Gr1 V K' C' M' z := fun i => ⟨hK (h i).1, by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (add_le_add hC (Nat.mul_le_mul_right i hM))
  rw [hd, add_comm, pow_add, mul_assoc]
  exact mul_mem (three_pow_mem V d) (h i).2⟩

private lemma Gr2.mono {V : ValuationSubring k} {K K' : IntermediateField ℚ k} {C C' M M' : ℕ}
    {z : PP k} (h : Gr2 V K C M z) (hK : K ≤ K') (hC : C ≤ C') (hM : M ≤ M') :
    Gr2 V K' C' M' z := fun j => (h j).mono hK (add_le_add hC (Nat.mul_le_mul_right j hM)) hM

private lemma Gr1.add {V : ValuationSubring k} {K : IntermediateField ℚ k} {C M : ℕ}
    {z w : PowerSeries k} (h : Gr1 V K C M z) (h' : Gr1 V K C M w) : Gr1 V K C M (z + w) := fun i => by
  rw [map_add, mul_add]; exact ⟨add_mem (h i).1 (h' i).1, add_mem (h i).2 (h' i).2⟩

private lemma Gr1.zero {V : ValuationSubring k} {K : IntermediateField ℚ k} {C M : ℕ} :
    Gr1 V K C M 0 := fun i => by simp

private lemma Gr1.sum {V : ValuationSubring k} {K : IntermediateField ℚ k} {C M : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → PowerSeries k) (h : ∀ i ∈ s, Gr1 V K C M (f i)) : Gr1 V K C M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Gr1.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

private lemma Gr1.mul {V : ValuationSubring k} {K : IntermediateField ℚ k} {C C' M : ℕ}
    {z w : PowerSeries k} (h : Gr1 V K C M z) (h' : Gr1 V K C' M w) : Gr1 V K (C + C') M (z * w) := fun i => by
  rw [PowerSeries.coeff_mul]
  refine ⟨sum_mem fun p _ => mul_mem (h _).1 (h' _).1, ?_⟩
  rw [Finset.mul_sum]
  refine sum_mem fun p hp => ?_
  have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have : (3 : k) ^ (C + C' + M * i) * (PowerSeries.coeff p.1 z * PowerSeries.coeff p.2 w) =
      (3 ^ (C + M * p.1) * PowerSeries.coeff p.1 z) * (3 ^ (C' + M * p.2) * PowerSeries.coeff p.2 w) := by
    rw [← hp]; ring
  rw [this]; exact mul_mem (h _).2 (h' _).2

private lemma Gr2.mul {V : ValuationSubring k} {K : IntermediateField ℚ k} {C C' M : ℕ}
    {z w : PP k} (h : Gr2 V K C M z) (h' : Gr2 V K C' M w) : Gr2 V K (C + C') M (z * w) := fun j => by
  rw [PowerSeries.coeff_mul]
  refine Gr1.sum _ _ fun p hp => ?_
  have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  exact ((h p.1).mul (h' p.2)).mono le_rfl (by rw [← hp]; ring_nf; rfl) le_rfl

private lemma Gr2.add {V : ValuationSubring k} {K : IntermediateField ℚ k} {C M : ℕ}
    {z w : PP k} (h : Gr2 V K C M z) (h' : Gr2 V K C M w) : Gr2 V K C M (z + w) := fun j => by
  rw [map_add]; exact (h j).add (h' j)

private lemma Gr1.neg {V : ValuationSubring k} {K : IntermediateField ℚ k} {C M : ℕ}
    {z : PowerSeries k} (h : Gr1 V K C M z) : Gr1 V K C M (-z) := fun i => by
  rw [map_neg, mul_neg]; exact ⟨neg_mem (h i).1, neg_mem (h i).2⟩

private lemma Gr1.C {V : ValuationSubring k} {K : IntermediateField ℚ k} {C M : ℕ} {c : k} (hc : c ∈ K)
    (h : (3 : k) ^ C * c ∈ V) : Gr1 V K C M (PowerSeries.C c) := fun i => by
  rw [PowerSeries.coeff_C]
  split_ifs with hi
  · subst hi; exact ⟨hc, by simpa using h⟩
  · simp

private lemma Gr2.C {V : ValuationSubring k} {K : IntermediateField ℚ k} {C M : ℕ} {z : PowerSeries k}
    (h : Gr1 V K C M z) : Gr2 V K C M (PowerSeries.C z) := fun j => by
  rw [PowerSeries.coeff_C]
  split_ifs with hi
  · subst hi; simpa using h
  · exact Gr1.zero

/-- one-variable series with coefficients in a number field and growth rate at most 3^M -/
private def D1 (V : ValuationSubring k) (M : ℕ) : Subring (PowerSeries k) where
  carrier := {z | ∃ K : IntermediateField ℚ k, FiniteDimensional ℚ K ∧ ∃ C, Gr1 V K C M z}
  mul_mem' := by
    rintro z w ⟨K, hK, C, h⟩ ⟨K', hK', C', h'⟩
    exact ⟨K ⊔ K', inferInstance, C + C', (h.mono le_sup_left le_rfl le_rfl).mul (h'.mono le_sup_right le_rfl le_rfl)⟩
  one_mem' := ⟨⊥, inferInstance, 0, by
    have := Gr1.C (V := V) (K := ⊥) (C := 0) (M := M) (c := 1) (one_mem _) (by simpa using one_mem V)
    rwa [map_one] at this⟩
  add_mem' := by
    rintro z w ⟨K, hK, C, h⟩ ⟨K', hK', C', h'⟩
    exact ⟨K ⊔ K', inferInstance, C + C', (h.mono le_sup_left (by omega) le_rfl).add (h'.mono le_sup_right (by omega) le_rfl)⟩
  zero_mem' := ⟨⊥, inferInstance, 0, Gr1.zero⟩
  neg_mem' := by
    rintro z ⟨K, hK, C, h⟩
    exact ⟨K, hK, C, h.neg⟩

/-- two-variable series with coefficients in a number field and growth rate at most 3^M -/
private def GG (V : ValuationSubring k) (M : ℕ) : Subring (PP k) where
  carrier := {z | ∃ K : IntermediateField ℚ k, FiniteDimensional ℚ K ∧ ∃ C, Gr2 V K C M z}
  mul_mem' := by
    rintro z w ⟨K, hK, C, h⟩ ⟨K', hK', C', h'⟩
    exact ⟨K ⊔ K', inferInstance, C + C', (h.mono le_sup_left le_rfl le_rfl).mul (h'.mono le_sup_right le_rfl le_rfl)⟩
  one_mem' := ⟨⊥, inferInstance, 0, by
    have := Gr1.C (V := V) (K := ⊥) (C := 0) (M := M) (c := 1) (one_mem _) (by simpa using one_mem V)
    rw [map_one] at this
    have := Gr2.C this
    rwa [map_one] at this⟩
  add_mem' := by
    rintro z w ⟨K, hK, C, h⟩ ⟨K', hK', C', h'⟩
    exact ⟨K ⊔ K', inferInstance, C + C', (h.mono le_sup_left (by omega) le_rfl).add (h'.mono le_sup_right (by omega) le_rfl)⟩
  zero_mem' := ⟨⊥, inferInstance, 0, fun j => by rw [map_zero]; exact Gr1.zero⟩
  neg_mem' := by
    rintro z ⟨K, hK, C, h⟩
    exact ⟨K, hK, C, fun j => by rw [map_neg]; exact (h j).neg⟩

private lemma GG_uniform {V : ValuationSubring k} {M : ℕ} {κ : Type*} [Finite κ] (f : κ → PP k)
    (h : ∀ i, f i ∈ GG V M) : ∃ K : IntermediateField ℚ k, FiniteDimensional ℚ K ∧
      ∃ C, ∀ i, Gr2 V K C M (f i) := by
  classical
  have := Fintype.ofFinite κ
  choose K hK C hC using h
  exact ⟨⨆ i, K i, inferInstance, ∑ i, C i, fun i => (hC i).mono (le_iSup K i)
    (Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) le_rfl⟩

private lemma three_WW : algebraMap (PowerSeries k) (WW k) (PowerSeries.C (3 : k)) = 3 := by
  rw [map_ofNat (PowerSeries.C (R := k)) 3, map_ofNat]

/-- substitution x -> 3^M x, y -> 3^M y -/
private noncomputable def rho (M : ℕ) : PP k →+* PowerSeries (WW k) :=
  (PowerSeries.rescale ((3 : WW k) ^ M)).comp
    (PowerSeries.map ((algebraMap (PowerSeries k) (WW k)).comp (PowerSeries.rescale ((3 : k) ^ M))))

private lemma coeff_rho (M j : ℕ) (F : PP k) : PowerSeries.coeff j (rho M F) =
    algebraMap (PowerSeries k) (WW k) (PowerSeries.C (((3 : k) ^ M) ^ j) *
      PowerSeries.rescale ((3 : k) ^ M) (PowerSeries.coeff j F)) := by
  simp only [rho, RingHom.comp_apply, PowerSeries.coeff_rescale, PowerSeries.coeff_map, map_mul, map_pow, three_WW]

private lemma algMap_mem_AA {O : Subring k} [IsDomain O] {ϖ : O} (hϖ : Prime ϖ) {z : PowerSeries k}
    (hz : ∀ i, PowerSeries.coeff i z ∈ O) : algebraMap (PowerSeries k) (WW k) z ∈ AA O ϖ hϖ := by
  have : algebraMap (PowerSeries k) (WW k) z = dD O (PowerSeries.mk fun i => ⟨_, hz i⟩) := by
    rw [dD, RingHom.comp_apply]; congr 1; ext i; simp
  rw [this]; exact dD_mem O ϖ hϖ _

private lemma rho_InS {V : ValuationSubring k} {K : IntermediateField ℚ k} {O : Subring k} [IsDomain O]
    (hO : ∀ c, c ∈ O ↔ c ∈ V ∧ c ∈ K) {ϖ : O} (hϖ : Prime ϖ) {C M : ℕ} {F : PP k} (h : Gr2 V K C M F) :
    InS (AA O ϖ hϖ) (PowerSeries.C ((3 : WW k) ^ C) * rho M F) := by
  intro j
  rw [PowerSeries.coeff_C_mul, coeff_rho]
  have : (3 : WW k) ^ C = algebraMap (PowerSeries k) (WW k) (PowerSeries.C ((3 : k) ^ C)) := by
    rw [map_pow, map_pow, three_WW]
  rw [this, ← map_mul]
  apply algMap_mem_AA
  intro i
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
  have h1 := h j i
  have h3K : (3 : k) ∈ K := by simpa using natCast_mem K 3
  rw [hO]
  refine ⟨?_, mul_mem (pow_mem h3K _) (mul_mem (pow_mem (pow_mem h3K _) _) (mul_mem (pow_mem (pow_mem h3K _) _) h1.1))⟩
  convert h1.2 using 1
  ring

/-- descent of integrality from the localization back to coefficients -/
private lemma descend {V : ValuationSubring k} (h3 : (3 : k)⁻¹ ∉ V) {K : IntermediateField ℚ k}
    {O : Subring k} [IsDiscreteValuationRing O] (hO : ∀ c, c ∈ O ↔ c ∈ V ∧ c ∈ K)
    [FiniteDimensional ℚ K] {ϖ : O} (hϖ : Prime ϖ)
    {z : PowerSeries k} (hz : ∃ K' : IntermediateField ℚ k, FiniteDimensional ℚ K' ∧ ∃ C : ℕ, ∀ i,
      PowerSeries.coeff i z ∈ K' ∧ (3 : k) ^ C * PowerSeries.coeff i z ∈ V)
    (h : algebraMap (PowerSeries k) (WW k) z ∈ AA O ϖ hϖ) (i : ℕ) : PowerSeries.coeff i z ∈ V := by
  obtain ⟨K', hK', C, hC⟩ := hz
  obtain ⟨a, b, hb, hab⟩ := h
  have hab : z * PowerSeries.map O.subtype b = PowerSeries.map O.subtype a := by
    apply IsFractionRing.injective (PowerSeries k) (WW k)
    rw [map_mul]; exact hab
  obtain ⟨O', hD, hO', -⟩ := dvrK V h3 (K ⊔ K')
  obtain ⟨ϖ', hϖ'⟩ := IsDiscreteValuationRing.exists_irreducible O'
  have hp' := hϖ'.prime
  have hOO : O ≤ O' := fun c hc => (hO' c).mpr ⟨((hO c).mp hc).1, (le_sup_left : K ≤ K ⊔ K') ((hO c).mp hc).2⟩
  have h3K : ∀ m, (3 : k) ^ m ∈ O' := fun m => (hO' _).mpr ⟨three_pow_mem V m,
    pow_mem (by simpa using natCast_mem (K ⊔ K') 3) m⟩
  let ι := Subring.inclusion hOO
  let z0 : PowerSeries O' := PowerSeries.mk fun i => ⟨3 ^ C * PowerSeries.coeff i z, (hO' _).mpr
    ⟨(hC i).2, mul_mem ((hO' _).mp (h3K C)).2 ((le_sup_right : K' ≤ K ⊔ K') (hC i).1)⟩⟩
  have hsub : Function.Injective (PowerSeries.map O'.subtype) := PowerSeries.map_injective _ O'.subtype_injective
  have hz0 : PowerSeries.map O'.subtype z0 = PowerSeries.C ((3 : k) ^ C) * z := by
    ext i; rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]; rfl
  have hcomp : ∀ c : PowerSeries O, PowerSeries.map O'.subtype (PowerSeries.map ι c) = PowerSeries.map O.subtype c := by
    intro c; ext i; simp [ι]
  have hrel : PowerSeries.map ι b * z0 = PowerSeries.C (⟨3 ^ C, h3K C⟩ : O') * PowerSeries.map ι a := by
    apply hsub
    rw [map_mul, map_mul, hcomp, hcomp, hz0, ← hab, PowerSeries.map_C]
    change _ = PowerSeries.C ((3 : k) ^ C) * _
    ring
  have hnb : ¬ PowerSeries.C ϖ' ∣ PowerSeries.map ι b := by
    rintro ⟨c, hc⟩
    apply hb
    have : ∀ i, ϖ ∣ PowerSeries.coeff i b := by
      intro i
      have h1 := congr_arg (PowerSeries.coeff i) hc
      rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul] at h1
      by_contra hn
      have hu : IsUnit (PowerSeries.coeff i b) := by
        by_contra hnu
        have := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ.irreducible
        exact hn (Ideal.mem_span_singleton.mp (this ▸ (IsLocalRing.mem_maximalIdeal _).mpr hnu))
      exact hp'.not_unit (isUnit_of_dvd_unit ⟨_, h1⟩ (hu.map ι))
    choose c hc using this
    exact ⟨PowerSeries.mk c, by ext i; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hc]⟩
  have h30 : (⟨3 ^ C, h3K C⟩ : O') ≠ 0 := fun h => pow_ne_zero C three_ne_zero (congr_arg Subtype.val h : (3 : k) ^ C = 0)
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible h30 hϖ'
  have hdiv : PowerSeries.C (⟨3 ^ C, h3K C⟩ : O') ∣ z0 := by
    have h1 : PowerSeries.C ϖ' ^ m ∣ z0 := by
      apply (primeC hp').pow_dvd_of_dvd_mul_left m hnb
      rw [hrel, ← map_pow]
      exact Dvd.dvd.mul_right (_root_.map_dvd _ hm.symm.dvd) _
    exact (by rw [← map_pow] at h1; exact (_root_.map_dvd PowerSeries.C hm.dvd).trans h1)
  obtain ⟨z1, hz1⟩ := hdiv
  have h2 := congr_arg (PowerSeries.map O'.subtype) hz1
  rw [hz0, map_mul, PowerSeries.map_C] at h2
  have h4 := congr_arg (PowerSeries.coeff i) h2
  rw [PowerSeries.coeff_C_mul] at h4
  change _ = PowerSeries.coeff i (PowerSeries.C ((3 : k) ^ C) * _) at h4
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map] at h4
  rw [mul_left_cancel₀ (pow_ne_zero C (three_ne_zero (α := k))) h4]
  exact ((hO' _).mp (PowerSeries.coeff i z1).2).1

end GrowthPart
section CorePart

/-- series that become integral after multiplication by a power of 3 -/
private def TT {W : Type*} [Field W] (A : Subring W) (h3 : (3 : W) ∈ A) : Subring (PowerSeries W) where
  carrier := {z | ∃ C : ℕ, InS A (PowerSeries.C ((3 : W) ^ C) * z)}
  mul_mem' := by
    rintro z w ⟨C, h⟩ ⟨C', h'⟩
    refine ⟨C + C', ?_⟩
    have := h.mul h'
    rwa [show PowerSeries.C ((3 : W) ^ C) * z * (PowerSeries.C ((3 : W) ^ C') * w) =
      PowerSeries.C ((3 : W) ^ (C + C')) * (z * w) by rw [pow_add, map_mul]; ring] at this
  one_mem' := ⟨0, fun j => by
    rw [pow_zero, map_one, mul_one, PowerSeries.coeff_one]; split_ifs; exacts [A.one_mem, A.zero_mem]⟩
  add_mem' := by
    rintro z w ⟨C, h⟩ ⟨C', h'⟩
    refine ⟨C + C', ?_⟩
    have := (h.smul (A.pow_mem h3 C')).add (h'.smul (A.pow_mem h3 C))
    rwa [show PowerSeries.C ((3 : W) ^ C') * (PowerSeries.C ((3 : W) ^ C) * z) +
      PowerSeries.C ((3 : W) ^ C) * (PowerSeries.C ((3 : W) ^ C') * w) =
      PowerSeries.C ((3 : W) ^ (C + C')) * (z + w) by rw [pow_add, map_mul]; ring] at this
  zero_mem' := ⟨0, fun j => by rw [mul_zero, map_zero]; exact A.zero_mem⟩
  neg_mem' := by
    rintro z ⟨C, h⟩
    exact ⟨C, fun j => by rw [mul_neg, map_neg]; exact A.neg_mem (h j)⟩

variable {W : Type*} [Field W] {A : Subring W}

private lemma InS_iff {z : PowerSeries W} : InS A z ↔ ∃ w : PowerSeries A, z = PowerSeries.map A.subtype w := by
  constructor
  · intro h; exact ⟨PowerSeries.mk fun j => ⟨_, h j⟩, by ext j; rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]; rfl⟩
  · rintro ⟨w, rfl⟩ j; rw [PowerSeries.coeff_map]; exact (PowerSeries.coeff j w).2

private lemma TT_of (h3 : (3 : W) ∈ A) (w : PowerSeries A) : PowerSeries.map A.subtype w ∈ TT A h3 :=
  ⟨0, by rw [pow_zero, map_one, one_mul]; exact InS_iff.mpr ⟨w, rfl⟩⟩

private lemma mapA_inj : Function.Injective (PowerSeries.map A.subtype) :=
  PowerSeries.map_injective _ A.subtype_injective

private lemma gcdClearT [IsDomain A] [IsPrincipalIdealRing A] (h3 : (3 : W) ∈ A) {ι : Type*} [Fintype ι]
    (a : ι → PowerSeries A) (ha : ∀ d, (∀ i, d ∣ a i) → IsUnit d) (h0 : ∃ i, a i ≠ 0) (z : PowerSeries W)
    (hz : ∀ i, z * PowerSeries.map A.subtype (a i) ∈ TT A h3) : z ∈ TT A h3 := by
  classical
  choose C hC using hz
  refine ⟨∑ i, C i, InS_iff.mpr ?_⟩
  refine gcdClear (PowerSeries.map A.subtype) mapA_inj Finset.univ a (fun d hd => ha d fun i => hd i (Finset.mem_univ i))
    (by obtain ⟨i, hi⟩ := h0; exact ⟨i, Finset.mem_univ i, hi⟩) _ ?_
  intro i _
  have h1 := InS_iff.mp ((hC i).smul (A.pow_mem h3 (∑ l ∈ Finset.univ.erase i, C l)))
  obtain ⟨w, hw⟩ := h1
  refine ⟨w, hw ▸ ?_⟩
  rw [← Finset.add_sum_erase _ C (Finset.mem_univ i), pow_add, map_mul]; ring

/-- units of A[[y]][1/3] are a constant times a unit of A[[y]] -/
private lemma unit_shape [IsDomain A] [IsPrincipalIdealRing A] (h3 : (3 : W) ∈ A) (h30 : (3 : W) ≠ 0)
    {π : A} (hπ : Prime π) (h3π : ∀ m : ℕ, ∃ (e : ℕ) (v : Aˣ), (⟨3, h3⟩ : A) ^ m = v * π ^ e)
    {u v : PowerSeries W} (hu : u ∈ TT A h3) (hv : v ∈ TT A h3) (huv : u * v = 1) :
    InS A (PowerSeries.C (PowerSeries.coeff 0 u)⁻¹ * u) := by
  obtain ⟨C, hC⟩ := hu
  obtain ⟨C', hC'⟩ := hv
  obtain ⟨u1, hu1⟩ := InS_iff.mp hC
  obtain ⟨v1, hv1⟩ := InS_iff.mp hC'
  obtain ⟨e, ε, hε⟩ := h3π (C + C')
  have hprod : u1 * v1 = PowerSeries.C (ε : A) * PowerSeries.C π ^ e := by
    apply mapA_inj (A := A)
    rw [map_mul, ← hu1, ← hv1, ← map_pow, ← map_mul, ← hε, PowerSeries.map_C]
    have : A.subtype ((⟨3, h3⟩ : A) ^ (C + C')) = (3 : W) ^ C * 3 ^ C' := by rw [map_pow, pow_add]; rfl
    rw [this, map_mul]
    linear_combination (PowerSeries.C ((3 : W) ^ C) * PowerSeries.C ((3 : W) ^ C')) * huv
  obtain ⟨i, j, b, c, hij, hbc, hb, hc⟩ := mul_eq_mul_prime_pow (primeC hπ) hprod
  have hbu : IsUnit b := isUnit_of_dvd_unit ⟨c, hbc⟩ (ε.isUnit.map PowerSeries.C)
  have hb0 : IsUnit (PowerSeries.coeff 0 b) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hbu.map _
  obtain ⟨t, ht⟩ := hb0.exists_right_inv
  have hs : ((π : W) ^ i) ≠ 0 := pow_ne_zero _ (fun h => hπ.ne_zero (Subtype.ext h))
  have h3C : ((3 : W) ^ C) ≠ 0 := pow_ne_zero _ h30
  have hu2 : PowerSeries.C ((3 : W) ^ C) * u = PowerSeries.C ((π : W) ^ i) * PowerSeries.map A.subtype b := by
    rw [hu1, hb, map_mul, map_pow, PowerSeries.map_C, map_pow]; exact mul_comm _ _
  have hu0 := congr_arg (PowerSeries.coeff 0) hu2
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_map] at hu0
  have ht' : ((PowerSeries.coeff 0 b : A) : W) * (t : W) = 1 := congr_arg Subtype.val ht
  have hbne : ((PowerSeries.coeff 0 b : A) : W) ≠ 0 := left_ne_zero_of_mul_eq_one ht'
  intro l
  have hul := congr_arg (PowerSeries.coeff l) hu2
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_map] at hul
  rw [PowerSeries.coeff_C_mul]
  change _ = _ * ((PowerSeries.coeff 0 b : A) : W) at hu0
  change _ = _ * ((PowerSeries.coeff l b : A) : W) at hul
  have h1 : PowerSeries.coeff 0 u = (π : W) ^ i * (PowerSeries.coeff 0 b : A) / 3 ^ C := by
    rw [← hu0]; field_simp
  have h2 : PowerSeries.coeff l u = (π : W) ^ i * (PowerSeries.coeff l b : A) / 3 ^ C := by
    rw [← hul]; field_simp
  have : (PowerSeries.coeff 0 u)⁻¹ * PowerSeries.coeff l u = (t : W) * (PowerSeries.coeff l b : A) := by
    rw [h1, h2, show (t : W) = ((PowerSeries.coeff 0 b : A) : W)⁻¹ from eq_inv_of_mul_eq_one_right ht']
    field_simp
  rw [this]; exact A.mul_mem t.2 (PowerSeries.coeff l b).2

/-- the eigenline argument over A[[y]][1/3] -/
private lemma eigenline [CharZero W] [IsDomain A] [IsPrincipalIdealRing A] (h3 : (3 : W) ∈ A) (h2 : (2 : W)⁻¹ ∈ A)
    {π : A} (hπ : Prime π) (h3π : ∀ m : ℕ, ∃ (e : ℕ) (v : Aˣ), (⟨3, h3⟩ : A) ^ m = v * π ^ e)
    (hbd : ∀ a : A, a ≠ 0 → ∃ (C : ℕ), (3 : W) ^ C * (a : W)⁻¹ ∈ A)
    {ι : Type*} [Fintype ι] (n : ℕ) (P Q : ι → PowerSeries W) (F : PowerSeries W)
    (hsum : ∑ i, P i * Q i = 1) (hPQ : ∀ i j, P i * Q j ∈ TT A h3)
    (hPN : ∀ i, P i ^ (2 * 3 ^ n) ∈ TT A h3) (hQN : ∀ i, Q i ^ (2 * 3 ^ n) ∈ TT A h3)
    (hP0 : ∀ i, ∃ C : ℕ, (3 : W) ^ C * PowerSeries.coeff 0 (P i) ∈ A)
    (hF : ∀ i, F * Q i ∈ TT A h3) :
    ∃ C : ℕ, ∀ j, (3 : W) ^ (C + (n + 1) * j) * PowerSeries.coeff j F ∈ A := by
  classical
  have h30 : (3 : W) ≠ 0 := three_ne_zero
  set jj := PowerSeries.map A.subtype with hjj
  -- an index where both constant terms are nonzero
  obtain ⟨i1, hi1⟩ : ∃ i, PowerSeries.constantCoeff (P i) * PowerSeries.constantCoeff (Q i) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := congr_arg (PowerSeries.constantCoeff (R := W)) hsum
    rw [map_sum, map_one] at this
    simp only [map_mul, hcon, Finset.sum_const_zero] at this
    exact zero_ne_one this
  have hP1 := left_ne_zero_of_mul hi1
  have hQ1 := right_ne_zero_of_mul hi1
  have key : ∀ (R : ι → PowerSeries W) (S : PowerSeries W), PowerSeries.constantCoeff S ≠ 0 →
      PowerSeries.constantCoeff (R i1) ≠ 0 → (∀ i, R i * S ∈ TT A h3) →
      ∃ (G : PowerSeries W) (a : ι → PowerSeries A), (∀ i, G * jj (a i) = R i) ∧ a i1 ≠ 0 ∧
        (∀ d, (∀ i, d ∣ a i) → IsUnit d) := by
    intro R S hS hR hRS
    choose C hC using hRS
    have hC' : ∀ i, ∃ w : PowerSeries A, PowerSeries.C ((3 : W) ^ (∑ l, C l)) * (R i * S) = jj w := by
      intro i
      obtain ⟨w, hw⟩ := InS_iff.mp ((hC i).smul (A.pow_mem h3 (∑ l ∈ Finset.univ.erase i, C l)))
      refine ⟨w, hw ▸ ?_⟩
      rw [← Finset.add_sum_erase _ C (Finset.mem_univ i), pow_add, map_mul]; ring
    choose e he using hC'
    set S' := PowerSeries.C ((3 : W) ^ (∑ l, C l)) * S with hS'
    have hS'0 : PowerSeries.constantCoeff S' ≠ 0 := by
      rw [hS', map_mul, PowerSeries.constantCoeff_C]; exact mul_ne_zero (pow_ne_zero _ h30) hS
    have hR0 : R i1 ≠ 0 := fun h => hR (by rw [h, map_zero])
    have hS0 : S' ≠ 0 := fun h => hS'0 (by rw [h, map_zero])
    have he1 : e i1 ≠ 0 := by
      intro h
      have h1 := he i1
      rw [h, map_zero, show PowerSeries.C ((3 : W) ^ (∑ l, C l)) * (R i1 * S) = R i1 * S' by rw [hS']; ring] at h1
      exact mul_ne_zero hR0 hS0 h1
    obtain ⟨d, a, ha, hd, -, hprim⟩ := exists_primitive Finset.univ e ⟨i1, Finset.mem_univ _, he1⟩
    refine ⟨jj d * S'⁻¹, a, fun i => ?_, ?_, fun d hd => hprim d fun i _ => hd i⟩
    · have h1 := he i
      rw [ha i (Finset.mem_univ i), map_mul] at h1
      have h2 := PowerSeries.mul_inv_cancel S' hS'0
      calc jj d * S'⁻¹ * jj (a i) = (jj d * jj (a i)) * S'⁻¹ := by ring
        _ = R i * (S' * S'⁻¹) := by rw [← h1, hS']; ring
        _ = R i := by rw [h2, mul_one]
    · intro h; exact he1 (by rw [ha i1 (Finset.mem_univ _), h, mul_zero])
  obtain ⟨G, a, hG, ha1, haP⟩ := key P (Q i1) hQ1 hP1 (fun i => hPQ i i1)
  obtain ⟨H, b, hH, hb1, hbP⟩ := key Q (P i1) hP1 hQ1 (fun i => by rw [mul_comm]; exact hPQ i1 i)
  have hpow : ∀ (G : PowerSeries W) (a : ι → PowerSeries A), a i1 ≠ 0 → (∀ d, (∀ i, d ∣ a i) → IsUnit d) →
      (∀ i, (G * jj (a i)) ^ (2 * 3 ^ n) ∈ TT A h3) → G ^ (2 * 3 ^ n) ∈ TT A h3 := by
    intro G a h1 hp h
    refine gcdClearT h3 (fun i => a i ^ (2 * 3 ^ n)) (fun d hd => ?_) ⟨i1, pow_ne_zero _ h1⟩ _ (fun i => ?_)
    · exact gcd_pow_unit Finset.univ a (fun d hd => hp d fun i => hd i (Finset.mem_univ i))
        ⟨i1, Finset.mem_univ _, h1⟩ _ d (fun i _ => hd i)
    · rw [map_pow, ← mul_pow]; exact h i
  have hGN := hpow G a ha1 haP (fun i => by rw [hG]; exact hPN i)
  have hHN := hpow H b hb1 hbP (fun i => by rw [hH]; exact hQN i)
  have hrel : (G * H) * ∑ i, jj (a i) * jj (b i) = 1 := by
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← hG, ← hH]; ring
  have hinvT : ∑ i, jj (a i) * jj (b i) ∈ TT A h3 :=
    sum_mem fun i _ => mul_mem (TT_of h3 _) (TT_of h3 _)
  have huv : G ^ (2 * 3 ^ n) * (H ^ (2 * 3 ^ n) * (∑ i, jj (a i) * jj (b i)) ^ (2 * 3 ^ n)) = 1 := by
    rw [← mul_assoc, ← mul_pow, ← mul_pow, hrel, one_pow]
  have hshape := unit_shape h3 h30 hπ h3π hGN (mul_mem hHN (pow_mem hinvT _)) huv
  -- normalise the generator
  have hG0 : PowerSeries.constantCoeff G ≠ 0 := by
    intro h
    have := congr_arg (PowerSeries.constantCoeff (R := W)) hrel
    rw [map_mul, map_mul, h, zero_mul, zero_mul, map_one] at this
    exact zero_ne_one this
  set g0 := PowerSeries.constantCoeff G with hg0
  set g := PowerSeries.C g0⁻¹ * G with hg
  have hgc : PowerSeries.coeff 0 g = 1 := by
    rw [hg, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hg0, inv_mul_cancel₀ hG0]
  have hgN : InS A (g ^ (2 * 3 ^ n)) := by
    have : g ^ (2 * 3 ^ n) = PowerSeries.C (PowerSeries.coeff 0 (G ^ (2 * 3 ^ n)))⁻¹ * G ^ (2 * 3 ^ n) := by
      rw [hg, mul_pow, ← map_pow, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        map_pow (PowerSeries.constantCoeff (R := W)) G, ← hg0, inv_pow]
    rw [this]; exact hshape
  have hgN0 : PowerSeries.coeff 0 (g ^ (2 * 3 ^ n)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hgc ⊢
    rw [map_pow, hgc, one_pow]
  set c := (3 : W) ^ (n + 1) with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ h30
  have hcA : c ∈ A := A.pow_mem h3 _
  obtain ⟨z, hzA, -, hz⟩ := root_bound h2 n (PowerSeries.rescale c g)
    (PowerSeries.mk fun j => if j = 0 then 0 else c ^ (j - 1) * PowerSeries.coeff j (g ^ (2 * 3 ^ n)))
    (by rw [PowerSeries.coeff_rescale, pow_zero, one_mul, hgc])
    (fun j => by
      rw [PowerSeries.coeff_mk]; split_ifs
      · exact A.zero_mem
      · exact A.mul_mem (A.pow_mem hcA _) (hgN j))
    (by simp)
    (by
      rw [← map_pow]; ext j
      rw [PowerSeries.coeff_rescale, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      split_ifs with hj
      · rw [hj, hgN0]; simp
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        rw [Nat.succ_sub_one, pow_succ]; ring)
  have hgA : ∀ j, c ^ j * PowerSeries.coeff j g ∈ A := by
    intro j
    have : c ^ j * PowerSeries.coeff j g = PowerSeries.coeff j (PowerSeries.rescale c g) := by
      rw [PowerSeries.coeff_rescale]
    rw [this, hz, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
    refine A.add_mem ?_ (A.mul_mem h3 (hzA j))
    split_ifs; exacts [A.one_mem, A.zero_mem]
  -- the constant term of G
  obtain ⟨Cg, hCg⟩ : ∃ C : ℕ, (3 : W) ^ C * g0 ∈ A := by
    obtain ⟨C1, h1⟩ := hP0 i1
    have h2 := congr_arg (PowerSeries.constantCoeff (R := W)) (hG i1)
    rw [map_mul, ← hg0] at h2
    have h3' : PowerSeries.constantCoeff (jj (a i1)) = ((PowerSeries.coeff 0 (a i1) : A) : W) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hjj, PowerSeries.coeff_map]; rfl
    have hne : PowerSeries.coeff 0 (a i1) ≠ 0 := by
      intro h; rw [h3', h] at h2; apply hP1; rw [← h2]; simp
    obtain ⟨C2, h4⟩ := hbd _ hne
    refine ⟨C1 + C2, ?_⟩
    have hne' : ((PowerSeries.coeff 0 (a i1) : A) : W) ≠ 0 := fun h => hne (Subtype.ext h)
    have : (3 : W) ^ (C1 + C2) * g0 = (3 ^ C1 * PowerSeries.coeff 0 (P i1)) *
        (3 ^ C2 * ((PowerSeries.coeff 0 (a i1) : A) : W)⁻¹) := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ← h2, h3', pow_add]; field_simp
    rw [this]; exact A.mul_mem h1 h4
  have ht : ∑ i, F * Q i * jj (a i) ∈ TT A h3 := sum_mem fun i _ => mul_mem (hF i) (TT_of h3 _)
  obtain ⟨Ct, hCt⟩ := ht
  set t := ∑ i, F * Q i * jj (a i) with htdef
  have hFt : F = g * (PowerSeries.C g0 * t) := by
    have h1 : G * t = F := by
      rw [htdef, Finset.mul_sum]
      calc ∑ i, G * (F * Q i * jj (a i)) = ∑ i, F * (P i * Q i) :=
            Finset.sum_congr rfl fun i _ => by rw [← hG i]; ring
        _ = F := by rw [← Finset.mul_sum, hsum, mul_one]
    have h2 : PowerSeries.C g0⁻¹ * PowerSeries.C g0 = (1 : PowerSeries W) := by
      rw [← map_mul, inv_mul_cancel₀ hG0, map_one]
    rw [← h1, hg]; linear_combination (-G * t) * h2
  refine ⟨Cg + Ct, fun j => ?_⟩
  rw [hFt, PowerSeries.coeff_mul, Finset.mul_sum]
  refine sum_mem fun p hp => ?_
  have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h1 := hCt p.2
  rw [PowerSeries.coeff_C_mul] at h1
  have : (3 : W) ^ (Cg + Ct + (n + 1) * j) * (PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 (PowerSeries.C g0 * t)) =
      (c ^ p.1 * PowerSeries.coeff p.1 g) * (c ^ p.2 * ((3 ^ Cg * g0) * (3 ^ Ct * PowerSeries.coeff p.2 t))) := by
    have e1 : (3 : W) ^ (Cg + Ct + (n + 1) * j) = 3 ^ Cg * 3 ^ Ct * (c ^ p.1 * c ^ p.2) := by
      rw [hc, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← hp]; congr 1; ring
    rw [PowerSeries.coeff_C_mul p.2 t g0, e1]; ring
  rw [this]
  exact A.mul_mem (hgA _) (A.mul_mem (A.pow_mem hcA _) (A.mul_mem hCg h1))

end CorePart
section CoreFinal

variable {k : Type u} [Field k] [CharZero k]

private lemma half_mem {V : ValuationSubring k} (h3 : (3 : k)⁻¹ ∉ V) : (2 : k)⁻¹ ∈ V := by
  by_contra h2
  have hn : ∀ (c : k) (hc : c ∈ V), c⁻¹ ∉ V → (⟨c, hc⟩ : V) ∈ IsLocalRing.maximalIdeal V := by
    intro c hc h
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have : c * (y : k) = 1 := congr_arg Subtype.val hy
    exact h (by rw [inv_eq_of_mul_eq_one_right this]; exact y.2)
  have h3V : (3 : k) ∈ V := by simpa using natCast_mem V 3
  have h2V : (2 : k) ∈ V := by simpa using natCast_mem V 2
  have := Ideal.sub_mem _ (hn 3 h3V h3) (hn 2 h2V h2)
  apply (IsLocalRing.maximalIdeal.isMaximal V).ne_top
  rw [Ideal.eq_top_iff_one]
  convert this using 1
  apply Subtype.ext
  change (1 : k) = 3 - 2
  norm_num

private theorem core {V : ValuationSubring k} (h3 : (3 : k)⁻¹ ∉ V) (M n : ℕ) {ι : Type} [Fintype ι]
    (p q : ι → PP k) (F : PP k) (hpD : ∀ i, PowerSeries.coeff 0 (p i) ∈ D1 V M)
    (hFD : ∀ j, PowerSeries.coeff j F ∈ D1 V M) (hsum : ∑ i, p i * q i = 1)
    (hpq : ∀ i j, p i * q j ∈ GG V M) (hpN : ∀ i, p i ^ (2 * 3 ^ n) ∈ GG V M)
    (hqN : ∀ i, q i ^ (2 * 3 ^ n) ∈ GG V M) (hF : ∀ i, F * q i ∈ GG V M) :
    ∃ C : ℕ, ∀ j i, (3 : k) ^ (C + (M + n + 1) * j + M * i) * PowerSeries.coeff i (PowerSeries.coeff j F) ∈ V := by
  classical
  let f : (ι × ι) ⊕ ι ⊕ ι ⊕ ι ⊕ ι → PP k := Sum.elim (fun x => p x.1 * q x.2)
    (Sum.elim (fun i => p i ^ (2 * 3 ^ n)) (Sum.elim (fun i => q i ^ (2 * 3 ^ n))
      (Sum.elim (fun i => F * q i) (fun i => PowerSeries.C (PowerSeries.coeff 0 (p i))))))
  have hf : ∀ x, f x ∈ GG V M := by
    rintro (x | x | x | x | x)
    · exact hpq _ _
    · exact hpN _
    · exact hqN _
    · exact hF _
    · obtain ⟨K, hK, C, h⟩ := hpD x
      exact ⟨K, hK, C, Gr2.C h⟩
  obtain ⟨K, hK, C, hC⟩ := GG_uniform f hf
  obtain ⟨O, hD, hO, hbO⟩ := dvrK V h3 K
  obtain ⟨ϖ, hϖi⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hϖ := hϖi.prime
  let A := AA O ϖ hϖ
  have hpid : IsPrincipalIdealRing A := AA_pid O ϖ hϖ
  have h3K : (3 : k) ∈ K := by simpa using natCast_mem K 3
  have h3V : (3 : k) ∈ V := by simpa using natCast_mem V 3
  have h3O : (3 : k) ∈ O := (hO _).mpr ⟨h3V, h3K⟩
  have h30 : (3 : k) ≠ 0 := three_ne_zero
  have : CharZero (WW k) := charZero_of_injective_ringHom
    (f := (algebraMap (PowerSeries k) (WW k)).comp PowerSeries.C) ((IsFractionRing.injective (PowerSeries k) (WW k)).comp PowerSeries.C_injective :
      Function.Injective ((algebraMap (PowerSeries k) (WW k)).comp PowerSeries.C))
  have hconst : ∀ c ∈ O, algebraMap (PowerSeries k) (WW k) (PowerSeries.C c) ∈ A := by
    intro c hc
    apply algMap_mem_AA
    intro i; rw [PowerSeries.coeff_C]; split_ifs; exacts [hc, O.zero_mem]
  have h3A : (3 : WW k) ∈ A := by rw [← three_WW]; exact hconst 3 h3O
  have h2A : (2 : WW k)⁻¹ ∈ A := by
    have h2 : algebraMap (PowerSeries k) (WW k) (PowerSeries.C (2 : k)⁻¹) = (2 : WW k)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      have : (2 : WW k) = algebraMap (PowerSeries k) (WW k) (PowerSeries.C (2 : k)) := by
        rw [map_ofNat (PowerSeries.C (R := k)) 2, map_ofNat]
      rw [this, ← map_mul, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one, map_one]
    rw [← h2]
    exact hconst _ ((hO _).mpr ⟨half_mem h3, inv_mem (by simpa using natCast_mem K 2)⟩)
  let π : A := ⟨dD O (PowerSeries.C ϖ), dD_mem O ϖ hϖ _⟩
  have hπ : Prime π := AA_prime O ϖ hϖ
  let cA : O →+* A := ((dD O).comp PowerSeries.C).codRestrict A (fun c => dD_mem O ϖ hϖ _)
  have hcA : ∀ c : O, ((cA c : A) : WW k) = algebraMap (PowerSeries k) (WW k) (PowerSeries.C (c : k)) := by
    intro c
    change algebraMap (PowerSeries k) (WW k) (PowerSeries.map O.subtype (PowerSeries.C c)) = _
    rw [PowerSeries.map_C]; rfl
  have h3c : cA ⟨3, h3O⟩ = ⟨3, h3A⟩ := Subtype.ext ((hcA _).trans three_WW)
  have h3π : ∀ m : ℕ, ∃ (e : ℕ) (v : Aˣ), (⟨3, h3A⟩ : A) ^ m = v * π ^ e := by
    intro m
    have h30' : (⟨3, h3O⟩ : O) ^ m ≠ 0 := pow_ne_zero m (fun h => h30 (congr_arg Subtype.val h))
    obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible h30' hϖi
    obtain ⟨v, hv⟩ := he.symm
    refine ⟨e, Units.map cA.toMonoidHom v, ?_⟩
    rw [← h3c, ← map_pow, ← hv, map_mul, map_pow, mul_comm]; rfl
  have hϖ3 : ϖ ∣ (⟨3, h3O⟩ : O) := by
    have hnu : ¬ IsUnit (⟨3, h3O⟩ : O) := by
      intro hu
      obtain ⟨y, hy⟩ := hu.exists_right_inv
      have : (3 : k) * (y : k) = 1 := congr_arg Subtype.val hy
      exact h3 (by rw [inv_eq_of_mul_eq_one_right this]; exact ((hO _).mp y.2).1)
    have := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖi
    exact Ideal.mem_span_singleton.mp (this ▸ (IsLocalRing.mem_maximalIdeal _).mpr hnu)
  have hbd : ∀ a : A, a ≠ 0 → ∃ (C : ℕ), (3 : WW k) ^ C * (a : WW k)⁻¹ ∈ A := by
    intro a ha
    obtain ⟨e, v, hav⟩ := AA_factor O ϖ hϖ a ha
    obtain ⟨d, hd⟩ := pow_dvd_pow_of_dvd hϖ3 e
    refine ⟨e, ?_⟩
    have h1 : (3 : WW k) ^ e = (π : WW k) ^ e * (cA d : WW k) := by
      have := congr_arg cA hd
      rw [map_pow, h3c, map_mul, map_pow] at this
      exact congr_arg Subtype.val this
    have h2 : (a : WW k) = (π : WW k) ^ e * ((v : A) : WW k) := congr_arg Subtype.val hav
    have hvv : ((v : A) : WW k) * (((v⁻¹ : Aˣ) : A) : WW k) = 1 := congr_arg Subtype.val v.mul_inv
    have hπ0 : (π : WW k) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
    have : (3 : WW k) ^ e * (a : WW k)⁻¹ = (cA d : WW k) * (((v⁻¹ : Aˣ) : A) : WW k) := by
      rw [h1, h2, eq_comm, ← div_eq_mul_inv, eq_div_iff (mul_ne_zero (pow_ne_zero _ hπ0) (left_ne_zero_of_mul_eq_one hvv))]
      linear_combination ((cA d : WW k) * (π : WW k) ^ e) * hvv
    rw [this]; exact A.mul_mem (cA d).2 (v⁻¹ : Aˣ).1.2
  have hT : ∀ x, rho M (f x) ∈ TT A h3A := fun x => ⟨C, rho_InS hO hϖ (hC x)⟩
  obtain ⟨C', hC'⟩ := eigenline h3A h2A hπ h3π hbd n (fun i => rho M (p i)) (fun i => rho M (q i)) (rho M F)
    (by simp only [← map_mul]; rw [← map_sum, hsum, map_one])
    (fun i j => by rw [← map_mul]; exact hT (Sum.inl (i, j)))
    (fun i => by rw [← map_pow]; exact hT (Sum.inr (Sum.inl i)))
    (fun i => by rw [← map_pow]; exact hT (Sum.inr (Sum.inr (Sum.inl i))))
    (fun i => ⟨C, by
      have := rho_InS (O := O) hO hϖ (hC (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) 0
      rw [PowerSeries.coeff_C_mul, coeff_rho] at this
      rw [coeff_rho]
      simpa [f] using this⟩)
    (fun i => by rw [← map_mul]; exact hT (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
  refine ⟨C', fun j i => ?_⟩
  let z : PowerSeries k := PowerSeries.C ((3 : k) ^ (C' + (n + 1) * j) * ((3 : k) ^ M) ^ j) *
    PowerSeries.rescale ((3 : k) ^ M) (PowerSeries.coeff j F)
  have hzc : ∀ i, PowerSeries.coeff i z = (3 : k) ^ (C' + (M + n + 1) * j + M * i) *
      PowerSeries.coeff i (PowerSeries.coeff j F) := by
    intro i
    simp only [z]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]; ring
  have hzA : algebraMap (PowerSeries k) (WW k) z ∈ AA O ϖ hϖ := by
    have := hC' j
    rw [coeff_rho] at this
    convert this using 1
    simp only [z, map_mul, map_pow, three_WW]; ring
  rw [← hzc]
  refine descend h3 hO hϖ ?_ hzA i
  obtain ⟨K', hK', D, hD'⟩ := hFD j
  refine ⟨K', hK', D, fun i => ?_⟩
  rw [hzc]
  have h3K' : (3 : k) ∈ K' := by simpa using natCast_mem K' 3
  refine ⟨mul_mem (pow_mem h3K' _) (hD' i).1, ?_⟩
  have : (3 : k) ^ D * (3 ^ (C' + (M + n + 1) * j + M * i) * PowerSeries.coeff i (PowerSeries.coeff j F)) =
      3 ^ (C' + (M + n + 1) * j) * (3 ^ (D + M * i) * PowerSeries.coeff i (PowerSeries.coeff j F)) := by ring
  rw [this]; exact mul_mem (three_pow_mem V _) (hD' i).2

end CoreFinal
section ClosedPoints

private lemma order_two (n : ℕ) : orderOf (2 : ZMod (3 ^ (n + 1))) = 2 * 3 ^ n := by
  have h4 : orderOf ((2 : ZMod (3 ^ (n + 1))) ^ 2) = 3 ^ n := by
    have := ZMod.orderOf_one_add_prime Nat.prime_three (by norm_num) n
    convert this using 2
    push_cast; norm_num
  have hd : 3 ^ n ∣ orderOf (2 : ZMod (3 ^ (n + 1))) := h4 ▸ orderOf_pow_dvd 2
  have hu : orderOf (2 : ZMod (3 ^ (n + 1))) ∣ 2 * 3 ^ n := by
    rw [orderOf_dvd_iff_pow_eq_one, pow_mul, ← h4, pow_orderOf_eq_one]
  obtain ⟨c, hc⟩ := hd
  rw [hc, mul_comm] at hu
  have hc2 : c ∣ 2 := Nat.dvd_of_mul_dvd_mul_right (pow_pos (by norm_num) n) hu
  rcases (Nat.dvd_prime Nat.prime_two).mp hc2 with h | h
  · exfalso
    rw [h, mul_one] at hc
    have h1 : (2 : ZMod (3 ^ (n + 1))) ^ 3 ^ n = 1 := by rw [← hc]; exact pow_orderOf_eq_one _
    have h2 := congr_arg (ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero n)) (ZMod 3)) h1
    rw [map_pow, map_ofNat, map_one, show (2 : ZMod 3) = -1 by decide,
      Odd.neg_one_pow (Odd.pow (by decide))] at h2
    exact absurd h2 (by decide)
  · rw [hc, h, mul_comm]

private lemma Z0 (n : ℕ) : (2 : ZMod (3 ^ (n + 1))) ^ (2 * 3 ^ n) = 1 := by
  rw [← order_two]; exact pow_orderOf_eq_one _

private lemma Z1 (n i : ℕ) (h0 : 0 < i) (h : i < 2 * 3 ^ n) : (2 : ZMod (3 ^ (n + 1))) ^ i ≠ 1 := by
  rw [← order_two] at h
  exact pow_ne_one_of_lt_orderOf h0.ne' h

private lemma Z2 (n : ℕ) (j : ZMod (3 ^ (n + 1))) (hj : IsUnit j) : ∃ i < 2 * 3 ^ n, j = 2 ^ i := by
  have h2 : IsUnit (2 : ZMod (3 ^ (n + 1))) := IsUnit.of_mul_eq_one (2 ^ (2 * 3 ^ n - 1)) (by
    rw [← pow_succ', Nat.sub_add_cancel (by have := pow_pos (show 0 < 3 by norm_num) n; omega)]; exact Z0 n)
  obtain ⟨t, ht⟩ := h2
  obtain ⟨w, rfl⟩ := hj
  have : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
  have ho : orderOf t = Nat.card (ZMod (3 ^ (n + 1)))ˣ := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_three,
      ← orderOf_units, ht, order_two]; ring
  have hm : w ∈ Subgroup.zpowers t := by
    rw [Subgroup.eq_top_of_card_eq (Subgroup.zpowers t) (by rw [Nat.card_zpowers, ho])]; trivial
  rw [mem_zpowers_iff_mem_range_orderOf] at hm
  simp only [Finset.mem_image, Finset.mem_range] at hm
  obtain ⟨i, hi, h⟩ := hm
  refine ⟨i, ?_, ?_⟩
  · rwa [← orderOf_units, ht, order_two] at hi
  · rw [← h, Units.val_pow_eq_pow_val, ht]

private lemma Z3 (n : ℕ) (hn : 1 ≤ n) (j : ZMod (3 ^ (n + 1))) (hj : ¬ IsUnit j) :
    ∃ i, 0 < i ∧ i < 2 * 3 ^ n ∧ 2 ^ i * j = j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : NeZero (3 ^ (m + 1 + 1)) := ⟨by positivity⟩
  have h3 : 3 ∣ j.val := by
    by_contra h
    apply hj
    rw [← ZMod.natCast_zmod_val j]
    exact (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h).symm)
  obtain ⟨c, hc⟩ := h3
  refine ⟨2 * 3 ^ m, by positivity, by rw [pow_succ]; have := pow_pos (show 0 < 3 by norm_num) m; omega, ?_⟩
  have h1 : ((2 ^ (2 * 3 ^ m) : ℕ) : ZMod (3 ^ (m + 1))) = ((1 : ℕ) : ZMod (3 ^ (m + 1))) := by
    push_cast; exact Z0 m
  rw [ZMod.natCast_eq_natCast_iff] at h1
  have h2 := h1.mul_right' (c := 3)
  have h4 : ((2 ^ (2 * 3 ^ m) * 3 : ℕ) : ZMod (3 ^ (m + 1 + 1))) = ((1 * 3 : ℕ) : ZMod (3 ^ (m + 1 + 1))) := by
    rw [ZMod.natCast_eq_natCast_iff]; exact h2
  push_cast at h4
  rw [← ZMod.natCast_zmod_val j, hc]
  push_cast
  linear_combination (c : ZMod (3 ^ (m + 1 + 1))) * h4

variable {k : Type u} [Field k] [IsAlgClosed k]

private lemma maxPoint {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] (I : Ideal B)
    [hI : I.IsMaximal] : ∃ x : B →ₐ[k] k, ∀ b ∈ I, x b = 0 := by
  let _ : Field (B ⧸ I) := Ideal.Quotient.field I
  have : Module.Finite k (B ⧸ I) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ I)
  have hb : Function.Bijective (algebraMap k (B ⧸ I)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : k ≃ₐ[k] (B ⧸ I) := AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ I)) hb
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k I), fun b hb => ?_⟩
  change e.symm (Ideal.Quotient.mk I b) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]

private lemma nilp_of_points {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] (f : B)
    (h : ∀ x : B →ₐ[k] k, x f = 0) : IsNilpotent f := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  rw [← mem_nilradical, nilradical, Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
  rintro I ⟨-, hI⟩
  by_contra hf
  obtain ⟨y, i, hi, hyi⟩ := hI.exists_inv hf
  obtain ⟨x, hx⟩ := maxPoint (k := k) I
  have := congr_arg x hyi
  rw [map_add, map_mul, h, mul_zero, hx i hi, map_one, zero_add] at this
  exact zero_ne_one this

end ClosedPoints

section FiberTrace

variable {k : Type u} [Field k] [IsAlgClosed k] {R B : Type u} [CommRing R] [CommRing B] [Algebra k R]
  [Algebra k B] [Algebra R B] [IsScalarTower k R B]

private abbrev Sv (v : R →ₐ[k] k) : Type u := {x : B →ₐ[k] k // ∀ r, x (algebraMap R B r) = v r}

open TensorProduct in
private lemma fiber_facts [Algebra.Etale R B] [Module.Finite R B] (v : R →ₐ[k] k) [Fintype (Sv (B := B) v)] :
    (∀ g : Sv (B := B) v → k, ∃ b : B, ∀ x, x.1 b = g x) ∧
    ∀ {m : ℕ} (π : (Fin m → R) →ₗ[R] B) (s : B →ₗ[R] (Fin m → R)), π ∘ₗ s = LinearMap.id →
      Fintype.card (Sv (B := B) v) ≤ m ∧
      ∀ c, v (LinearMap.trace R _ (s ∘ₗ (LinearMap.mulLeft R c ∘ₗ π))) = ∑ x : Sv (B := B) v, x.1 c := by
  classical
  let _ : Algebra R k := v.toRingHom.toAlgebra
  have : Nontrivial R := v.toRingHom.domain_nontrivial
  have hvalg : ∀ r, algebraMap R k r = v r := fun _ => rfl
  have hsc : IsScalarTower k R k := IsScalarTower.of_algebraMap_eq fun c => (v.commutes c).symm
  let Bv := k ⊗[R] B
  let lft : Sv (B := B) v → (Bv →ₐ[k] k) := fun x =>
    Algebra.TensorProduct.lift (AlgHom.id k k) { x.1.toRingHom with commutes' := fun r => x.2 r }
      (fun _ _ => Commute.all _ _)
  have hlft : ∀ x a b, lft x (a ⊗ₜ b) = a * x.1 b := fun x a b => by
    simp only [lft, Algebra.TensorProduct.lift_tmul]; rfl
  have hall : ∀ y : Bv →ₐ[k] k, ∃ x, y = lft x := by
    intro y
    let x0 : B →ₐ[k] k :=
      { y.toRingHom.comp (Algebra.TensorProduct.includeRight : B →ₐ[R] Bv).toRingHom with
        commutes' := fun c => by
          change y ((1 : k) ⊗ₜ[R] algebraMap k B c) = c
          rw [IsScalarTower.algebraMap_apply k R B, Algebra.algebraMap_eq_smul_one (A := B), ← TensorProduct.smul_tmul,
            Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply k R k]
          exact y.commutes c }
    have hx0 : ∀ b, x0 b = y ((1 : k) ⊗ₜ[R] b) := fun _ => rfl
    refine ⟨⟨x0, fun r => ?_⟩, ?_⟩
    · rw [hx0, Algebra.algebraMap_eq_smul_one (A := B), ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hvalg]
      exact y.commutes (v r)
    · apply AlgHom.ext; intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | tmul a b =>
        rw [hlft]; change _ = a * y ((1 : k) ⊗ₜ[R] b)
        rw [show a ⊗ₜ[R] b = a • ((1 : k) ⊗ₜ[R] b) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul,
          smul_eq_mul]
  let Φ : Bv →ₐ[k] (Sv (B := B) v → k) := Pi.algHom k _ lft
  have hΦ : ∀ z x, Φ z x = lft x z := fun _ _ => rfl
  have hred : IsReduced Bv := Algebra.FormallyUnramified.isReduced_of_field k Bv
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    refine (nilp_of_points (k := k) z fun y => ?_).eq_zero
    obtain ⟨x, rfl⟩ := hall y
    rw [← hΦ, hz]; rfl
  have hlinj : Function.Injective lft := by
    intro x y h
    apply Subtype.ext; apply AlgHom.ext; intro b
    have := DFunLike.congr_fun h ((1 : k) ⊗ₜ[R] b)
    rwa [hlft, hlft, one_mul, one_mul] at this
  have hsurj : Function.Surjective Φ := by
    rw [← AlgHom.coe_toLinearMap, ← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    apply hf0
    have hli : LinearIndependent k (fun x : Sv (B := B) v => ((lft x : Bv →ₐ[k] k) : Bv → k)) :=
      (linearIndependent_monoidHom Bv k).comp (fun x => ((lft x : Bv →ₐ[k] k) : Bv →* k)) (fun x y h => hlinj (by
        apply AlgHom.ext; intro z; exact DFunLike.congr_fun h z))
    rw [Fintype.linearIndependent_iff] at hli
    have := hli (fun x => f (Pi.single x 1)) (by
      funext z
      have h1 : f (Φ z) = 0 := hf ⟨z, rfl⟩
      refine Eq.trans ?_ h1
      conv_rhs => rw [← Finset.univ_sum_single (Φ z), map_sum]
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
      rfl)
    apply LinearMap.pi_ext'; intro x; apply LinearMap.ext_ring; exact this x
  let e : Bv ≃ₐ[k] (Sv (B := B) v → k) := AlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  have hvs : Function.Surjective (algebraMap R k) := fun c => ⟨algebraMap k R c, v.commutes c⟩
  refine ⟨fun g => ?_, fun {m} π s hs => ⟨?_, fun c => ?_⟩⟩
  · obtain ⟨z, hz⟩ := hsurj g
    have hz1 : ∃ b : B, z = (1 : k) ⊗ₜ[R] b := by
      clear hz
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | add a b ha hb =>
        obtain ⟨a', rfl⟩ := ha; obtain ⟨b', rfl⟩ := hb
        exact ⟨a' + b', by rw [TensorProduct.tmul_add]⟩
      | tmul a b =>
        obtain ⟨r, rfl⟩ := hvs a
        exact ⟨r • b, by rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]⟩
    obtain ⟨b, rfl⟩ := hz1
    refine ⟨b, fun x => ?_⟩
    rw [← hz, hΦ, hlft, one_mul]
  · have h1 : Module.finrank k (Sv (B := B) v → k) ≤ Module.finrank k (k ⊗[R] (Fin m → R)) := by
      apply LinearMap.finrank_le_finrank_of_surjective (f := e.toLinearMap ∘ₗ π.baseChange k)
      apply e.surjective.comp
      apply LinearMap.lTensor_surjective
      intro b; exact ⟨s b, LinearMap.congr_fun hs b⟩
    rw [Module.finrank_pi, Module.finrank_baseChange, Module.finrank_pi, Fintype.card_fin] at h1
    exact h1
  · have h1 := LinearMap.trace_baseChange (s ∘ₗ (LinearMap.mulLeft R c ∘ₗ π)) k
    rw [hvalg] at h1
    rw [← h1, LinearMap.baseChange_comp, LinearMap.trace_comp_comm', LinearMap.baseChange_comp, LinearMap.comp_assoc,
      ← LinearMap.baseChange_comp, hs, LinearMap.baseChange_id, LinearMap.comp_id,
      ← LinearMap.trace_conj' _ e.toLinearEquiv, LinearMap.trace_eq_matrix_trace k (Pi.basisFun k _), Matrix.trace]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, LinearEquiv.conj_apply_apply]
    obtain ⟨z, hz⟩ := e.surjective (Pi.single x 1)
    have hz' : e.toLinearEquiv.symm (Pi.single x 1) = z := by rw [← hz]; exact e.symm_apply_apply z
    rw [hz']
    have h2 : (LinearMap.mulLeft R c).baseChange k z = ((1 : k) ⊗ₜ[R] c) * z := by
      clear hz hz'
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, ha, hb, mul_add]
      | tmul a b => rw [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.mulLeft_apply]
    rw [h2]
    change e (((1 : k) ⊗ₜ[R] c) * z) x = _
    rw [map_mul, hz, Pi.mul_apply, Pi.single_eq_same, mul_one]
    exact (show e ((1 : k) ⊗ₜ[R] c) x = lft x ((1 : k) ⊗ₜ[R] c) from rfl).trans (by rw [hlft, one_mul])

end FiberTrace
section AlgPart

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {R B : Type u} [CommRing R] [CommRing B] [Algebra k R]
  [Algebra k B] [Algebra R B] [IsScalarTower k R B]

private def Eig (ψ : B →ₐ[R] B) (η : k) (b : B) : Prop := ∀ x : B →ₐ[k] k, x (ψ b) = η * x b

private def Inv (ψ : B →ₐ[R] B) (η : k) (d : B) : Prop :=
  (∀ x : B →ₐ[k] k, x (ψ d) = x d) ∧ ∃ b, (Eig ψ η b ∨ Eig ψ η⁻¹ b) ∧ b ∣ d

private def LV (ψ : B →ₐ[R] B) (n : ℕ) : Prop := ∀ v : R →ₐ[k] k, ∃ r, ∃ b : Sv (B := B) v ≃ (Fin r → ZMod (3 ^ (n + 1))),
  ∀ x y : Sv (B := B) v, (∀ z, y.1 z = x.1 (ψ z)) → b y = b x + b x

/-- precomposition with an iterate of the doubling map -/
private def pt (ψ : B →ₐ[R] B) (i : ℕ) (x : B →ₐ[k] k) : B →ₐ[k] k :=
  x.comp ((ψ ^ i).restrictScalars k)

private lemma pt_apply (ψ : B →ₐ[R] B) (i : ℕ) (x : B →ₐ[k] k) (z : B) : pt ψ i x z = x ((ψ ^ i) z) := rfl

private lemma pt_alg (ψ : B →ₐ[R] B) (i : ℕ) (x : B →ₐ[k] k) (r : R) :
    pt ψ i x (algebraMap R B r) = x (algebraMap R B r) := by
  rw [pt_apply, AlgHom.commutes]

private lemma pt_group {ψ : B →ₐ[R] B} {n : ℕ} {v : R →ₐ[k] k} {r : ℕ}
    {b : Sv (B := B) v ≃ (Fin r → ZMod (3 ^ (n + 1)))}
    (hb : ∀ x y : Sv (B := B) v, (∀ z, y.1 z = x.1 (ψ z)) → b y = b x + b x) (x : Sv (B := B) v) :
    ∀ i, ∃ y : Sv (B := B) v, y.1 = pt ψ i x.1 ∧ b y = fun l => 2 ^ i * b x l
  | 0 => ⟨x, by apply AlgHom.ext; intro z; rw [pt_apply, pow_zero]; rfl, by simp⟩
  | i + 1 => by
    obtain ⟨y, hy, hby⟩ := pt_group hb x i
    refine ⟨⟨pt ψ (i + 1) x.1, fun r => by rw [pt_alg]; exact x.2 r⟩, rfl, ?_⟩
    rw [hb y _ (fun z => by rw [hy, pt_apply, pt_apply, pow_succ]; rfl), hby]
    funext l; change 2 ^ i * b x l + 2 ^ i * b x l = 2 ^ (i + 1) * b x l
    linear_combination -(b x l) * pow_succ (2 : ZMod (3 ^ (n + 1))) i

private lemma pt_N {ψ : B →ₐ[R] B} {n : ℕ} (h : LV (k := k) ψ n) (x : B →ₐ[k] k) (z : B) :
    x ((ψ ^ (2 * 3 ^ n)) z) = x z := by
  obtain ⟨r, b, hb⟩ := h (x.comp (Algebra.ofId R B |>.restrictScalars k))
  obtain ⟨y, hy, hby⟩ := pt_group hb ⟨x, fun _ => rfl⟩ (2 * 3 ^ n)
  have : y = ⟨x, fun _ => rfl⟩ := b.injective (by rw [hby]; funext l; rw [Z0, one_mul])
  rw [← pt_apply, ← hy, this]

private lemma eig_vanish {ψ : B →ₐ[R] B} {n : ℕ} {η : k} (hη : IsPrimitiveRoot η (2 * 3 ^ n)) {b : B}
    (hb : Eig ψ η b ∨ Eig ψ η⁻¹ b) (x : B →ₐ[k] k) (i : ℕ) (hi0 : 0 < i) (hi : i < 2 * 3 ^ n)
    (h : pt ψ i x = x) : x b = 0 := by
  have hgen : ∀ (θ : k), Eig ψ θ b → ∀ i (x : B →ₐ[k] k), x ((ψ ^ i) b) = θ ^ i * x b := by
    intro θ hθ i
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      have h1 : x ((ψ ^ (i + 1)) b) = pt ψ i x (ψ b) := by rw [pt_apply, pow_succ]; rfl
      rw [h1, hθ, pt_apply, ih, pow_succ]; ring
  have h1 : x ((ψ ^ i) b) = x b := by rw [← pt_apply, h]
  have key : ∀ θ : k, θ ^ i ≠ 1 → Eig ψ θ b → x b = 0 := by
    intro θ hθ1 hθ
    rw [hgen θ hθ] at h1
    have : (θ ^ i - 1) * x b = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hθ1)
  have hη1 := hη.pow_ne_one_of_pos_of_lt hi0.ne' hi
  rcases hb with hb | hb
  · exact key η hη1 hb
  · exact key η⁻¹ (by rw [inv_pow]; exact fun h => hη1 (inv_eq_one.mp h)) hb

/-- averaging gives eigenfunctions -/
private lemma eig_avg {ψ : B →ₐ[R] B} {n : ℕ} (h : LV (k := k) ψ n) {η : k} (hη : η ^ (2 * 3 ^ n) = 1) (b0 : B) :
    Eig ψ η (∑ i ∈ Finset.range (2 * 3 ^ n), algebraMap k B (η⁻¹ ^ i) * (ψ ^ i) b0) := by
  intro x
  have hη0 : η ≠ 0 := by
    rintro rfl; rw [zero_pow (by positivity)] at hη; exact zero_ne_one hη
  let f : ℕ → k := fun i => η⁻¹ ^ i * x ((ψ ^ i) b0)
  have h1 : x (∑ i ∈ Finset.range (2 * 3 ^ n), algebraMap k B (η⁻¹ ^ i) * (ψ ^ i) b0) =
      ∑ i ∈ Finset.range (2 * 3 ^ n), f i := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, AlgHom.commutes]; rfl
  have h2 : x (ψ (∑ i ∈ Finset.range (2 * 3 ^ n), algebraMap k B (η⁻¹ ^ i) * (ψ ^ i) b0)) =
      ∑ i ∈ Finset.range (2 * 3 ^ n), η * f (i + 1) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, IsScalarTower.algebraMap_apply k R B, AlgHom.commutes, ← IsScalarTower.algebraMap_apply, map_mul,
      AlgHom.commutes]
    have : ψ ((ψ ^ i) b0) = (ψ ^ (i + 1)) b0 := by rw [pow_succ']; rfl
    rw [this]
    simp only [f]
    rw [pow_succ η⁻¹, Algebra.algebraMap_self_apply]; field_simp
  have h3 : ∑ i ∈ Finset.range (2 * 3 ^ n), f (i + 1) = ∑ i ∈ Finset.range (2 * 3 ^ n), f i := by
    have e1 := Finset.sum_range_succ f (2 * 3 ^ n)
    have e2 := Finset.sum_range_succ' f (2 * 3 ^ n)
    have e3 : f (2 * 3 ^ n) = f 0 := by
      simp only [f]; rw [inv_pow, hη, pt_N h]; simp
    rw [e2, e3] at e1
    exact add_right_cancel e1
  rw [h1, h2, ← Finset.mul_sum, h3]

private lemma exists_eig [Algebra.Etale R B] [Module.Finite R B] {ψ : B →ₐ[R] B} {n : ℕ} (h : LV (k := k) ψ n) {η : k}
    (hη : η ^ (2 * 3 ^ n) = 1) (x : B →ₐ[k] k) (hx : ∀ i, 0 < i → i < 2 * 3 ^ n → pt ψ i x ≠ x) :
    ∃ b, Eig ψ η b ∧ x b = 1 := by
  classical
  let v : R →ₐ[k] k := x.comp (Algebra.ofId R B |>.restrictScalars k)
  obtain ⟨r, b, hb⟩ := h v
  have : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
  let _ : Fintype (Sv (B := B) v) := Fintype.ofEquiv _ b.symm
  obtain ⟨b0, hb0⟩ := (fiber_facts (B := B) v).1 (fun y => if y.1 = x then 1 else 0)
  refine ⟨_, eig_avg h hη b0, ?_⟩
  have hval : ∀ i, x ((ψ ^ i) b0) = if pt ψ i x = x then 1 else 0 := fun i =>
    hb0 ⟨pt ψ i x, fun r => pt_alg ψ i x r⟩
  rw [map_sum, Finset.sum_eq_single 0]
  · rw [map_mul, hval, if_pos (by apply AlgHom.ext; intro z; rw [pt_apply, pow_zero]; rfl)]; simp
  · intro i hi hi0
    rw [map_mul, hval, if_neg (hx i (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hi)), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by positivity)) h

private lemma card_unit_filter (n : ℕ) [Fintype (ZMod (3 ^ (n + 1)))] [DecidablePred (fun j : ZMod (3 ^ (n + 1)) => IsUnit j)] :
    (Finset.univ.filter (fun j : ZMod (3 ^ (n + 1)) => IsUnit j)).card = 2 * 3 ^ n := by
  classical
  have : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
  have h1 : (Finset.univ.filter (fun j : ZMod (3 ^ (n + 1)) => IsUnit j)).card = Fintype.card (ZMod (3 ^ (n + 1)))ˣ := by
    rw [← Finset.card_univ, ← Finset.card_map ⟨Units.val, Units.val_injective⟩]
    congr 1; ext j; constructor
    · intro h; obtain ⟨u, hu⟩ := (Finset.mem_filter.mp h).2
      exact Finset.mem_map.mpr ⟨u, Finset.mem_univ _, hu⟩
    · intro h; obtain ⟨u, -, hu⟩ := Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hu⟩⟩
  rw [h1, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_three]; ring

/-- in a rank-one fibre an invariant function has the same value on all generators -/
private lemma fibre_one {ψ : B →ₐ[R] B} {n : ℕ} (hn : 1 ≤ n) {η : k} (hη : IsPrimitiveRoot η (2 * 3 ^ n))
    {v : R →ₐ[k] k} [Fintype (Sv (B := B) v)] (b : Sv (B := B) v ≃ (Fin 1 → ZMod (3 ^ (n + 1))))
    (hb : ∀ x y : Sv (B := B) v, (∀ z, y.1 z = x.1 (ψ z)) → b y = b x + b x) (d : B) (hd : Inv ψ η d)
    (x : Sv (B := B) v) : (IsUnit (b x 0) → ∑ y : Sv (B := B) v, y.1 d = (2 * 3 ^ n : ℕ) * x.1 d) ∧
      (¬ IsUnit (b x 0) → x.1 d = 0) := by
  classical
  have : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
  have hnon : ∀ y : Sv (B := B) v, ¬ IsUnit (b y 0) → y.1 d = 0 := by
    intro y hy
    obtain ⟨i, hi0, hi, hij⟩ := Z3 n hn _ hy
    obtain ⟨y', hy', hby'⟩ := pt_group hb y i
    have h1 : y' = y := b.injective (by rw [hby']; funext l; rw [Subsingleton.elim l 0, hij])
    obtain ⟨-, c, hc, t, rfl⟩ := hd
    rw [map_mul, eig_vanish hη hc y.1 i hi0 hi (by rw [← hy', h1]), zero_mul]
  have hiter : ∀ i (x : B →ₐ[k] k), x ((ψ ^ i) d) = x d := by
    intro i
    induction i with
    | zero => intro x; rfl
    | succ i ih =>
      intro x
      have h1 : x ((ψ ^ (i + 1)) d) = pt ψ i x (ψ d) := by rw [pt_apply, pow_succ]; rfl
      rw [h1, hd.1, pt_apply, ih]
  refine ⟨fun hx => ?_, hnon x⟩
  have hval : ∀ y : Sv (B := B) v, y.1 d = if IsUnit (b y 0) then x.1 d else 0 := by
    intro y
    split_ifs with hy
    · obtain ⟨t, ht⟩ := hx
      obtain ⟨i, -, hi⟩ := Z2 n (b y 0 * (t⁻¹ : (ZMod (3 ^ (n + 1)))ˣ)) (hy.mul (Units.isUnit _))
      obtain ⟨y', hy', hby'⟩ := pt_group hb x i
      have h1 : y' = y := b.injective (by
        rw [hby']; funext l; rw [Subsingleton.elim l 0, ← hi, ← ht, mul_assoc, Units.inv_mul, mul_one])
      rw [← h1, hy', pt_apply, hiter]
    · exact hnon y hy
  rw [Finset.sum_congr rfl fun y _ => hval y]
  have hse := Fintype.sum_equiv (b.trans (Equiv.funUnique (Fin 1) (ZMod (3 ^ (n + 1)))))
    (fun y => if IsUnit (b y 0) then x.1 d else 0) (fun j => if IsUnit j then x.1 d else 0) (fun y => rfl)
  rw [hse]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_unit_filter, nsmul_eq_mul]

end AlgPart
section AlgMain

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {R B : Type u} [CommRing R] [CommRing B] [Algebra k R]
  [Algebra k B] [Algebra R B] [IsScalarTower k R B]

private theorem alg1 [Algebra.FiniteType k R] [Algebra.FiniteType k B] [Algebra.Etale R B] [Module.Finite R B]
    (n : ℕ) (hn : 1 ≤ n) (ψ : B →ₐ[R] B) (h : LV (k := k) ψ n) (η : k) (hη : IsPrimitiveRoot η (2 * 3 ^ n))
    (x0 : B →ₐ[k] k) (hx0 : ∀ i, 0 < i → i < 2 * 3 ^ n → pt ψ i x0 ≠ x0)
    (hcard : Nat.card (Sv (B := B) (x0.comp (Algebra.ofId R B |>.restrictScalars k))) = 3 ^ (n + 1)) :
    ∃ (m : ℕ) (b c : Fin m → B), (∀ i, Eig ψ η (b i)) ∧ (∀ i, Eig ψ η⁻¹ (c i)) ∧
      ∀ (P : Type u) [CommRing P] [IsDomain P] [Algebra k P] (σ : B →ₐ[k] P) (ev : P →ₐ[k] k),
        (∀ z, ev (σ z) = x0 z) → ∑ i, σ (b i) * σ (c i) = 1 ∧
          ∀ d, Inv ψ η d → ∃ r : R, σ d = σ (algebraMap R B r) := by
  classical
  have hNZ : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
  have hFin : ∀ v : R →ₐ[k] k, Finite (Sv (B := B) v) := by
    intro v; obtain ⟨r, b, -⟩ := h v; exact Finite.of_equiv _ b.symm
  let _ : ∀ v : R →ₐ[k] k, Fintype (Sv (B := B) v) := fun v => Fintype.ofFinite _
  -- a projective presentation
  have hfp : Module.FinitePresentation R B :=
    Module.FinitePresentation.of_finite_of_finitePresentation _ _
  have hfl : Module.Flat R B := inferInstance
  have hproj : Module.Projective R B := Module.Flat.projective_of_finitePresentation
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' R B
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let T : B → R := fun c => LinearMap.trace R _ (s ∘ₗ (LinearMap.mulLeft R c ∘ₗ π))
  have hT : ∀ (v : R →ₐ[k] k) c, v (T c) = ∑ x : Sv (B := B) v, x.1 c := fun v => ((fiber_facts (B := B) v).2 π s hs).2
  have hm : ∀ v : R →ₐ[k] k, Fintype.card (Sv (B := B) v) ≤ m := fun v => ((fiber_facts (B := B) v).2 π s hs).1
  set N : ℕ := 2 * 3 ^ n with hN
  have hN0 : (N : k) ≠ 0 := by rw [Nat.cast_ne_zero]; positivity
  -- the function detecting rank one
  let q : ℕ → k := fun r => ((3 ^ ((n + 1) * r) : ℕ) : k)
  have hq : ∀ r r', q r = q r' → r = r' := by
    intro r r' hr
    have h1 : 3 ^ ((n + 1) * r) = 3 ^ ((n + 1) * r') := Nat.cast_injective hr
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) (Nat.pow_right_injective (show 2 ≤ 3 by norm_num) h1)
  let e : R := ∏ r ∈ (Finset.range (m + 1)).erase 1, ((T 1 - algebraMap k R (q r)) * algebraMap k R (q 1 - q r)⁻¹)
  have hcardv : ∀ (v : R →ₐ[k] k) r (b : Sv (B := B) v ≃ (Fin r → ZMod (3 ^ (n + 1)))), v (T 1) = q r ∧ r ≤ m := by
    intro v r b
    have h1 : Fintype.card (Sv (B := B) v) = 3 ^ ((n + 1) * r) := by
      rw [Fintype.card_congr b, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
    refine ⟨?_, ?_⟩
    · rw [hT]; simp only [map_one, Finset.sum_const, Finset.card_univ, h1, nsmul_eq_mul, mul_one]; rfl
    · have h2 := hm v
      rw [h1] at h2
      calc r ≤ (n + 1) * r := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
        _ ≤ 3 ^ ((n + 1) * r) := (Nat.lt_pow_self (by norm_num)).le
        _ ≤ m := h2
  have he1 : ∀ (v : R →ₐ[k] k) (b : Sv (B := B) v ≃ (Fin 1 → ZMod (3 ^ (n + 1)))), v e = 1 := by
    intro v b
    simp only [e, map_prod, map_mul, map_sub, AlgHom.commutes, (hcardv v 1 b).1]
    refine Finset.prod_eq_one fun r hr => ?_
    exact mul_inv_cancel₀ (sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hr).1 (hq _ _ h).symm)
  have he0 : ∀ (v : R →ₐ[k] k) r (b : Sv (B := B) v ≃ (Fin r → ZMod (3 ^ (n + 1)))), r ≠ 1 → v e = 0 := by
    intro v r b hr
    simp only [e, map_prod, map_mul, map_sub, AlgHom.commutes, (hcardv v r b).1]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hr, Finset.mem_range.mpr (Nat.lt_succ_of_le (hcardv v r b).2)⟩)
      (by simp)
  let rs : (B →ₐ[k] k) → (R →ₐ[k] k) := fun x => x.comp (Algebra.ofId R B |>.restrictScalars k)
  have hrs : ∀ x r, x (algebraMap R B r) = rs x r := fun _ _ => rfl
  -- key pointwise identity
  have hkey : ∀ w d, Inv ψ η w → Inv ψ η d → ∀ x : B →ₐ[k] k,
      x (algebraMap R B e * w * (algebraMap k B N * d - algebraMap R B (T d))) = 0 := by
    intro w d hw hd x
    obtain ⟨r, b, hb⟩ := h (rs x)
    by_cases hr : r = 1
    · subst hr
      have h1 := fibre_one hn hη b hb d hd ⟨x, fun _ => rfl⟩
      have h2 := fibre_one hn hη b hb w hw ⟨x, fun _ => rfl⟩
      rw [map_mul, map_mul, map_sub, map_mul, AlgHom.commutes, hrs x (T d), hT]
      by_cases hu : IsUnit (b ⟨x, fun _ => rfl⟩ 0)
      · rw [h1.1 hu]; simp [hN]
      · rw [show x w = 0 from h2.2 hu]; simp
    · rw [map_mul, map_mul, hrs, he0 _ r b hr]; simp
  have hbasic : ∀ x : B →ₐ[k] k, (∀ i, 0 < i → i < N → pt ψ i x ≠ x) →
      ∃ b c, Eig ψ η b ∧ Eig ψ η⁻¹ c ∧ x (b * c) = 1 ∧ Inv ψ η (b * c) := by
    intro x hx
    obtain ⟨b, hb, hxb⟩ := exists_eig h hη.pow_eq_one x hx
    obtain ⟨c, hc, hxc⟩ := exists_eig (η := η⁻¹) h (by rw [inv_pow, hη.pow_eq_one, inv_one]) x hx
    refine ⟨b, c, hb, hc, by rw [map_mul, hxb, hxc, one_mul], fun y => ?_, b, Or.inl hb, dvd_mul_right _ _⟩
    have hη0 : η ≠ 0 := hη.ne_zero (by positivity)
    rw [map_mul, map_mul, map_mul, hb, hc]; field_simp
  -- the traces generate the unit ideal
  let S : Set R := {r | ∃ b c, Eig ψ η b ∧ Eig ψ η⁻¹ c ∧ Inv ψ η (b * c) ∧ r = T (b * c)}
  have htop : Ideal.span S ⊔ Ideal.span {1 - e} = ⊤ := by
    by_contra hne
    obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨v, hv⟩ := maxPoint (k := k) I
    have hve : v e = 1 := by
      have := hv _ (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
      rw [map_sub, map_one] at this; exact (sub_eq_zero.mp this).symm
    obtain ⟨r, b, hb⟩ := h v
    have hr : r = 1 := by
      by_contra hr; rw [he0 v r b hr] at hve; exact zero_ne_one hve
    subst hr
    let x1 := b.symm (fun _ => 1)
    have hx1 : ∀ i, 0 < i → i < N → pt ψ i x1.1 ≠ x1.1 := by
      intro i hi0 hi hc
      obtain ⟨y, hy, hby⟩ := pt_group hb x1 i
      have : y = x1 := Subtype.ext (hy.trans hc)
      rw [this] at hby
      have h1 := congr_fun hby 0
      simp only [x1, Equiv.apply_symm_apply, mul_one] at h1
      exact Z1 n i hi0 hi h1.symm
    obtain ⟨b', c', hb', hc', hbc, hinv⟩ := hbasic x1.1 hx1
    have h1 := hv _ (hle (Ideal.mem_sup_left (Ideal.subset_span ⟨b', c', hb', hc', hinv, rfl⟩)))
    rw [hT, (fibre_one hn hη b hb _ hinv x1).1 (by simp [x1]), hbc, mul_one] at h1
    exact hN0 h1
  obtain ⟨j, hj, t, ht, hjt⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp htop)
  obtain ⟨t', rfl⟩ := Ideal.mem_span_singleton'.mp ht
  obtain ⟨m', f, g, hfg⟩ := Submodule.mem_span_set'.mp hj
  choose b c hb hc hinv hTbc using fun i => (g i).2
  refine ⟨m', fun i => algebraMap R B (f i * algebraMap k R N) * b i, c, fun i x => ?_, hc, ?_⟩
  · change x (ψ (algebraMap R B _ * b i)) = η * x (algebraMap R B _ * b i)
    rw [map_mul ψ, AlgHom.commutes, map_mul x, map_mul x, hb i x]; ring
  intro P _ _ _ σ ev hev
  have hnil : ∀ z : B, (∀ x : B →ₐ[k] k, x z = 0) → σ z = 0 := fun z hz => ((nilp_of_points (k := k) z hz).map σ).eq_zero
  obtain ⟨r0, b0, hb0⟩ := h (rs x0)
  have hr0 : r0 = 1 := by
    have h1 : Nat.card (Sv (B := B) (rs x0)) = 3 ^ ((n + 1) * r0) := by
      rw [Nat.card_congr b0, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
    rw [show Nat.card (Sv (B := B) (rs x0)) = 3 ^ (n + 1) from hcard] at h1
    have h2 := Nat.pow_right_injective (show 2 ≤ 3 by norm_num) h1
    exact (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) ((mul_one _).trans h2)).symm
  subst hr0
  have hφe : σ (algebraMap R B e) = 1 := by
    have h1 := hnil (algebraMap R B e * (algebraMap R B e - 1)) (fun x => by
      obtain ⟨r, b, hb⟩ := h (rs x)
      rw [map_mul, map_sub, map_one, hrs]
      by_cases hr : r = 1
      · subst hr; rw [he1 _ b]; simp
      · rw [he0 _ r b hr]; simp)
    rw [map_mul, map_sub, map_one] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exfalso
      have h3 := hev (algebraMap R B e)
      rw [h2, map_zero, hrs, he1 _ b0] at h3
      exact zero_ne_one h3
    · exact sub_eq_zero.mp h2
  obtain ⟨b1, c1, -, -, hx1, hw⟩ := hbasic x0 hx0
  have hσT : ∀ d, Inv ψ η d → σ (algebraMap R B (T d)) = algebraMap k P N * σ d := by
    intro d hd
    have h1 := hnil _ (hkey _ d hw hd)
    rw [map_mul, map_mul, hφe, one_mul] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exfalso
      have h3 := hev (b1 * c1)
      rw [h2, map_zero, hx1] at h3; exact zero_ne_one h3
    · rw [map_sub, map_mul, AlgHom.commutes] at h2; exact (sub_eq_zero.mp h2).symm
  refine ⟨?_, fun d hd => ⟨algebraMap k R (N : k)⁻¹ * T d, ?_⟩⟩
  · have h1 := congr_arg (fun r => σ (algebraMap R B r)) hjt
    simp only [map_add, map_mul, map_sub, map_one, hφe, sub_self, mul_zero, add_zero] at h1
    rw [← h1, ← hfg, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : σ (algebraMap R B (algebraMap k R N)) = algebraMap k P N := by
      rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    have e2 : σ (algebraMap R B (f i • (g i : R))) = σ (algebraMap R B (f i)) * (algebraMap k P N * σ (b i * c i)) := by
      rw [hTbc i, smul_eq_mul, map_mul, map_mul, hσT _ (hinv i)]
    rw [e2]
    simp only [map_mul, e1]; ring
  · rw [map_mul, map_mul, hσT d hd, ← IsScalarTower.algebraMap_apply, AlgHom.commutes, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hN0, map_one, one_mul]

end AlgMain
section HenselGrowth

variable {k : Type u} [Field k]

private def LamS (O : Subring k) : Subring (PP k) where
  carrier := {F | ∀ j i, PowerSeries.coeff i (PowerSeries.coeff j F) ∈ O}
  mul_mem' := by
    intro F G hF hG j i
    rw [PowerSeries.coeff_mul, map_sum]
    refine O.sum_mem fun p _ => ?_
    rw [PowerSeries.coeff_mul]
    exact O.sum_mem fun q _ => O.mul_mem (hF _ _) (hG _ _)
  one_mem' := by
    intro j i; rw [PowerSeries.coeff_one]
    split_ifs
    · rw [PowerSeries.coeff_one]; split_ifs; exacts [O.one_mem, O.zero_mem]
    · rw [map_zero]; exact O.zero_mem
  add_mem' := by intro F G hF hG j i; rw [map_add, map_add]; exact O.add_mem (hF _ _) (hG _ _)
  zero_mem' := by intro j i; rw [map_zero, map_zero]; exact O.zero_mem
  neg_mem' := by intro F hF j i; rw [map_neg, map_neg]; exact O.neg_mem (hF _ _)

private def Nn (e : ℕ) (F : PP k) : Prop := ∀ j i, i + j < e → PowerSeries.coeff i (PowerSeries.coeff j F) = 0

private lemma Nn.mul {a b : ℕ} {F G : PP k} (hF : Nn a F) (hG : Nn b G) : Nn (a + b) (F * G) := by
  intro j i hij
  rw [PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hq := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  by_cases h : q.1 + p.1 < a
  · rw [hF _ _ h, zero_mul]
  · rw [hG _ _ (by omega), mul_zero]

private noncomputable def cc2 : PP k →+* k := (PowerSeries.constantCoeff (R := k)).comp PowerSeries.constantCoeff

private lemma cc2_eq (F : PP k) : cc2 F = PowerSeries.coeff 0 (PowerSeries.coeff 0 F) := by
  simp [cc2]

private noncomputable def CC : k →+* PP k := (PowerSeries.C (R := PowerSeries k)).comp PowerSeries.C

private lemma coeff_CC_mul (c : k) (F : PP k) (j i : ℕ) : PowerSeries.coeff i (PowerSeries.coeff j (CC c * F)) =
    c * PowerSeries.coeff i (PowerSeries.coeff j F) := by
  rw [CC, RingHom.comp_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]

private lemma lead_mul {e : ℕ} (A : PP k) {μ : PP k} (hμ : Nn e μ) (j i : ℕ) (hij : i + j = e) :
    PowerSeries.coeff i (PowerSeries.coeff j (A * μ)) = cc2 A * PowerSeries.coeff i (PowerSeries.coeff j μ) := by
  have h1 : Nn 1 (A - CC (cc2 A)) := by
    intro j i h
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ i = 0 := by omega
    rw [map_sub, map_sub, ← cc2_eq, ← cc2_eq, sub_eq_zero]
    simp [cc2, CC]
  have h2 := (h1.mul hμ) j i (by omega)
  have h3 : A * μ = CC (cc2 A) * μ + (A - CC (cc2 A)) * μ := by ring
  rw [h3, map_add, map_add, h2, add_zero, coeff_CC_mul]

private lemma hens2 (O : Subring k) (G : (PP k)[X]) (hG : ∀ l, G.coeff l ∈ LamS O) (θ : PP k) (h0 : G.eval θ = 0)
    (hθ : cc2 θ ∈ O) (hd : cc2 (G.derivative.eval θ) = 1) : θ ∈ LamS O := by
  have hev : ∀ (Q : (PP k)[X]), (∀ l, Q.coeff l ∈ LamS O) → ∀ z ∈ LamS O, Q.eval z ∈ LamS O := by
    intro Q hQ z hz
    rw [Polynomial.eval_eq_sum_range]
    exact sum_mem fun l _ => mul_mem (hQ l) (pow_mem hz l)
  have key : ∀ e, ∀ j i, i + j < e → PowerSeries.coeff i (PowerSeries.coeff j θ) ∈ O := by
    intro e
    induction e with
    | zero => intro j i h; omega
    | succ e ih =>
      intro j i hij
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
      · exact ih j i h
      rcases Nat.eq_zero_or_pos e with he | he
      · obtain ⟨rfl, rfl⟩ : j = 0 ∧ i = 0 := by omega
        rw [← cc2_eq]; exact hθ
      let lam : PP k := PowerSeries.mk fun j => PowerSeries.mk fun i =>
        if i + j < e then PowerSeries.coeff i (PowerSeries.coeff j θ) else 0
      have hlc : ∀ j i, PowerSeries.coeff i (PowerSeries.coeff j lam) =
          if i + j < e then PowerSeries.coeff i (PowerSeries.coeff j θ) else 0 := by
        intro j i; simp [lam]
      have hlam : lam ∈ LamS O := by
        intro j i; rw [hlc]; split_ifs with h
        · exact ih j i h
        · exact O.zero_mem
      have hμ : Nn e (θ - lam) := by
        intro j i h; rw [map_sub, map_sub, hlc, if_pos h, sub_self]
      obtain ⟨q, hq⟩ := Polynomial.binomExpansion G lam (θ - lam)
      rw [add_sub_cancel, h0] at hq
      have hcc : cc2 (G.derivative.eval lam) = 1 := by
        rw [← hd, ← Polynomial.eval_map_apply, ← Polynomial.eval_map_apply]
        congr 1
        rw [cc2_eq, cc2_eq, hlc, if_pos (by omega)]
      have h1 := congr_arg (fun F => PowerSeries.coeff i (PowerSeries.coeff j F)) hq
      simp only [map_add, map_zero] at h1
      rw [lead_mul _ hμ j i h, hcc, one_mul, pow_two,
        (((show Nn 0 q from fun _ _ h => absurd h (Nat.not_lt_zero _)).mul (hμ.mul hμ)) j i (by omega)), add_zero,
        map_sub, map_sub, hlc, if_neg (by omega), sub_zero] at h1
      have h2 : PowerSeries.coeff i (PowerSeries.coeff j θ) = -PowerSeries.coeff i (PowerSeries.coeff j (G.eval lam)) := by
        linear_combination -h1
      rw [h2]; exact O.neg_mem (hev G hG lam hlam j i)
  intro j i; exact key (i + j + 1) j i (Nat.lt_succ_self _)

/-- scaling both variables by t -/
private noncomputable def scl (t : k) : PP k →+* PP k :=
  (PowerSeries.rescale (PowerSeries.C t)).comp (PowerSeries.map (PowerSeries.rescale t))

private lemma coeff_scl (t : k) (F : PP k) (j i : ℕ) : PowerSeries.coeff i (PowerSeries.coeff j (scl t F)) =
    t ^ (i + j) * PowerSeries.coeff i (PowerSeries.coeff j F) := by
  rw [scl, RingHom.comp_apply, PowerSeries.coeff_rescale, PowerSeries.coeff_map, ← map_pow, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, pow_add]; ring

variable [CharZero k] {V : ValuationSubring k}

private lemma three_in (K : IntermediateField ℚ k) (m : ℕ) : (3 : k) ^ m ∈ K :=
  pow_mem (by simpa using natCast_mem K 3) m

private lemma GG_inv (h3 : (3 : k)⁻¹ ∉ V) {M : ℕ} {F w : PP k} (hF : F ∈ GG V M) (hFw : F * w = 1) : ∃ M', w ∈ GG V M' := by
  obtain ⟨K, hK, C, hC⟩ := hF
  obtain ⟨O, -, hO, hbO⟩ := dvrK V h3 K
  set δ := cc2 F with hδ
  have hδw : δ * cc2 w = 1 := by rw [hδ, ← map_mul, hFw, map_one]
  have hδ0 : δ ≠ 0 := left_ne_zero_of_mul_eq_one hδw
  have hδK : δ ∈ K := by rw [hδ, cc2_eq]; exact (hC 0 0).1
  obtain ⟨c, hc⟩ := hbO δ⁻¹ (inv_mem hδK)
  have hF' : CC δ⁻¹ * scl ((3 : k) ^ (M + C + c)) F ∈ LamS O := by
    intro j i
    rw [coeff_CC_mul, coeff_scl]
    by_cases hij : i + j = 0
    · obtain ⟨rfl, rfl⟩ : j = 0 ∧ i = 0 := by omega
      rw [← cc2_eq, ← hδ, pow_zero, one_mul, inv_mul_cancel₀ hδ0]; exact O.one_mem
    · have h1 : δ⁻¹ * (((3 : k) ^ (M + C + c)) ^ (i + j) * PowerSeries.coeff i (PowerSeries.coeff j F)) =
          3 ^ ((C + c) * (i + j - 1)) * ((3 ^ c * δ⁻¹) * (3 ^ (C + M * j + M * i) * PowerSeries.coeff i (PowerSeries.coeff j F))) := by
        obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hij
        have e1 : ((3 : k) ^ (M + C + c)) ^ (i + j) = 3 ^ ((C + c) * (i + j - 1)) * (3 ^ c * 3 ^ (C + M * j + M * i)) := by
          rw [← pow_mul, ← pow_add, ← pow_add]; congr 1
          rw [hl, Nat.succ_sub_one, show C + M * j + M * i = C + M * (i + j) by ring, hl]; ring_nf; rw [Nat.succ_eq_add_one]; ring
        rw [e1]; ring
      rw [h1]
      exact O.mul_mem ((hO _).mpr ⟨three_pow_mem V _, three_in K _⟩) (O.mul_mem hc ((hO _).mpr ⟨(hC j i).2,
        mul_mem (three_in K _) (hC j i).1⟩))
  have hrel : (CC δ⁻¹ * scl ((3 : k) ^ (M + C + c)) F) * (CC δ * scl ((3 : k) ^ (M + C + c)) w) = 1 := by
    have h1 : CC δ⁻¹ * CC δ = (1 : PP k) := by rw [← map_mul, inv_mul_cancel₀ hδ0, map_one]
    have h2 : scl ((3 : k) ^ (M + C + c)) F * scl ((3 : k) ^ (M + C + c)) w = 1 := by rw [← map_mul, hFw, map_one]
    linear_combination (scl ((3 : k) ^ (M + C + c)) F * scl ((3 : k) ^ (M + C + c)) w) * h1 + h2
  have hccs : ∀ (t : k) (z : PP k), cc2 (scl t z) = cc2 z := by
    intro t z; rw [cc2_eq, cc2_eq, coeff_scl]; simp
  have hccC : ∀ c : k, cc2 (CC c) = c := by intro c; simp [cc2, CC]
  have hw' := hens2 O (Polynomial.C (CC δ⁻¹ * scl ((3 : k) ^ (M + C + c)) F) * Polynomial.X - 1) (fun l => by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
      refine sub_mem (mul_mem hF' ?_) ?_ <;> split_ifs <;> first | exact one_mem _ | exact zero_mem _)
    (CC δ * scl ((3 : k) ^ (M + C + c)) w) (by simp [hrel]) (by
      rw [map_mul, hccC, hccs, hδw]; exact O.one_mem) (by
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
        Polynomial.derivative_one, zero_mul, zero_add, mul_one, sub_zero, Polynomial.eval_C]
      rw [map_mul, hccC, hccs, ← hδ, inv_mul_cancel₀ hδ0])
  refine ⟨M + C + c, K, hK, c, fun j i => ?_⟩
  have h1 := hw' j i
  rw [coeff_CC_mul, coeff_scl] at h1
  have h2 := (hO _).mp h1
  set z := PowerSeries.coeff i (PowerSeries.coeff j w) with hz
  have h30 : ((3 : k) ^ (M + C + c)) ^ (i + j) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ three_ne_zero)
  constructor
  · have : z = δ⁻¹ * ((((3 : k) ^ (M + C + c)) ^ (i + j))⁻¹ * (δ * (((3 : k) ^ (M + C + c)) ^ (i + j) * z))) := by
      field_simp
    rw [this]
    exact mul_mem (inv_mem hδK) (mul_mem (inv_mem (pow_mem (three_in K _) _)) h2.2)
  · have : (3 : k) ^ (c + (M + C + c) * j + (M + C + c) * i) * z =
        (3 ^ c * δ⁻¹) * (δ * (((3 : k) ^ (M + C + c)) ^ (i + j) * z)) := by
      have : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ0
      rw [← pow_mul]
      have e1 : (3 : k) ^ (c + (M + C + c) * j + (M + C + c) * i) = 3 ^ c * 3 ^ ((M + C + c) * (i + j)) := by
        rw [← pow_add]; congr 1; ring
      rw [e1]; linear_combination (-(3 : k) ^ c * 3 ^ ((M + C + c) * (i + j)) * z) * this
    rw [this]; exact mul_mem ((hO _).mp hc).1 h2.1

/-- a simple root of a polynomial with polynomial-type coefficients has finite growth rate -/
private lemma GG_root (h3 : (3 : k)⁻¹ ∉ V) (hfin : ∀ c : k, PowerSeries.C (PowerSeries.C c) ∈ GG V 0) (f : (PP k)[X])
    (hf : ∀ l, f.coeff l ∈ GG V 0) (θ : PP k)
    (h0 : f.eval θ = 0) (hd : cc2 (f.derivative.eval θ) ≠ 0) : ∃ M, θ ∈ GG V M := by
  classical
  have hCC : ∀ c : k, CC c ∈ GG V 0 := hfin
  set θ0 := cc2 θ with hθ0
  set τ := θ - CC θ0 with hτ
  set ft := Polynomial.taylor (CC θ0) f with hft
  have hft0 : ft.eval τ = 0 := by rw [hft, Polynomial.taylor_eval, hτ, sub_add_cancel, h0]
  have hftc : ∀ l, ft.coeff l ∈ GG V 0 := by
    intro l
    rw [hft, Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range]
    refine sum_mem fun m _ => mul_mem ?_ (pow_mem (hCC _) _)
    rw [Polynomial.hasseDeriv_coeff]; exact mul_mem (natCast_mem _ _) (hf _)
  set δ := cc2 (ft.coeff 1) with hδ
  have hccC : ∀ c : k, cc2 (CC c) = c := by intro c; simp [cc2, CC]
  have hδ0 : δ ≠ 0 := by
    have h1 : ft.coeff 1 = f.derivative.eval (CC θ0) := by rw [hft, Polynomial.taylor_coeff_one]
    rw [hδ, h1, ← Polynomial.eval_map_apply, hccC, hθ0, Polynomial.eval_map_apply]; exact hd
  have hccs : ∀ (t : k) (z : PP k), cc2 (scl t z) = cc2 z := by
    intro t z; rw [cc2_eq, cc2_eq, coeff_scl]; simp
  have hτ0 : cc2 τ = 0 := by rw [hτ, map_sub, hccC, ← hθ0, sub_self]
  have hf00 : cc2 (ft.coeff 0) = 0 := by
    have h1 := congr_arg cc2 hft0
    rw [← Polynomial.eval_map_apply, hτ0, map_zero, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h1
    exact h1
  obtain ⟨K, hK, C, hC⟩ := GG_uniform (V := V) (M := 0) (fun l : Option (Fin (ft.natDegree + 1)) =>
    l.elim (CC δ) (fun l => ft.coeff l)) (by rintro (_ | l); exacts [hCC δ, hftc l])
  have hC' : ∀ l, Gr2 V K C 0 (ft.coeff l) := by
    intro l
    by_cases hl : l < ft.natDegree + 1
    · exact hC (some ⟨l, hl⟩)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      intro j; rw [map_zero]; exact Gr1.zero
  obtain ⟨O, -, hO, hbO⟩ := dvrK V h3 K
  have hδK : δ ∈ K := by
    have := (hC none 0 0).1
    change PowerSeries.coeff 0 (PowerSeries.coeff 0 (CC δ)) ∈ K at this
    rwa [← cc2_eq, hccC] at this
  obtain ⟨c, hc⟩ := hbO δ⁻¹ (inv_mem hδK)
  set L := C + c with hL
  set t : k := 3 ^ (2 * L) with ht
  have h30 : (3 : k) ≠ 0 := three_ne_zero
  let G : (PP k)[X] := Polynomial.C (CC (δ⁻¹ * (3 ^ L)⁻¹)) * (ft.map (scl t)).comp (Polynomial.C (CC (3 ^ L)) * Polynomial.X)
  have hGc : ∀ l, G.coeff l = CC (δ⁻¹ * (3 ^ L)⁻¹ * (3 ^ L) ^ l) * scl t (ft.coeff l) := by
    intro l
    simp only [G]
    rw [Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map, map_mul CC _ ((3 ^ L) ^ l), map_pow CC ((3 : k) ^ L) l]; ring
  have hGΛ : ∀ l, G.coeff l ∈ LamS O := by
    intro l j i
    rw [hGc, coeff_CC_mul, coeff_scl]
    have h1 := hC' l j i
    set z := PowerSeries.coeff i (PowerSeries.coeff j (ft.coeff l)) with hz
    have hzO : 3 ^ C * z ∈ O := by
      have := h1.2; simp only [zero_mul, add_zero] at this
      exact (hO _).mpr ⟨this, mul_mem (three_in K _) h1.1⟩
    by_cases hbig : 1 ≤ i + j ∨ 2 ≤ l
    · obtain ⟨a, ha⟩ : ∃ a, 2 * L * (i + j) + L * l = L + (L + a) := by
        rcases hbig with h | h
        · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h
          exact ⟨2 * L * b + L * l, by rw [hb]; ring⟩
        · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h
          exact ⟨2 * L * (i + j) + L * b, by rw [hb]; ring⟩
      have : δ⁻¹ * (3 ^ L)⁻¹ * (3 ^ L) ^ l * (t ^ (i + j) * z) = 3 ^ a * ((3 ^ c * δ⁻¹) * (3 ^ C * z)) := by
        have e1 : ((3 : k) ^ L) ^ l * t ^ (i + j) = 3 ^ L * (3 ^ a * (3 ^ c * 3 ^ C)) := by
          rw [ht, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; rw [add_comm, ha, hL]; ring
        have e2 : ((3 : k) ^ L)⁻¹ * 3 ^ L = 1 := inv_mul_cancel₀ (pow_ne_zero _ h30)
        linear_combination (δ⁻¹ * (3 ^ L)⁻¹ * z) * e1 + (δ⁻¹ * (3 ^ a * (3 ^ c * 3 ^ C)) * z) * e2
      rw [this]
      exact O.mul_mem ((hO _).mpr ⟨three_pow_mem V _, three_in K _⟩) (O.mul_mem hc hzO)
    · push Not at hbig
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ i = 0 := by omega
      rw [← cc2_eq] at hz
      have hl : l = 0 ∨ l = 1 := by omega
      rcases hl with rfl | rfl
      · rw [hz, hf00]; simp [O.zero_mem]
      · rw [hz, ← hδ]
        have : δ⁻¹ * (3 ^ L)⁻¹ * (3 ^ L) ^ 1 * (t ^ (0 + 0) * δ) = 1 := by
          have := pow_ne_zero L h30
          simp only [add_zero, pow_zero, pow_one, one_mul]; field_simp
        rw [this]; exact O.one_mem
  have hmain := hens2 O G hGΛ (CC (3 ^ L)⁻¹ * scl t τ) (by
      simp only [G]
      rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X,
        ← mul_assoc, ← map_mul CC, mul_inv_cancel₀ (pow_ne_zero _ h30), map_one, one_mul, Polynomial.eval_map_apply, hft0,
        map_zero, mul_zero])
    (by rw [map_mul, hccs, hτ0, mul_zero]; exact O.zero_mem)
    (by
      rw [← Polynomial.eval_map_apply, map_mul, hccs, hτ0, mul_zero, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
        Polynomial.coeff_derivative, hGc]
      simp only [zero_add, Nat.cast_zero, mul_one, pow_one]
      rw [map_mul, hccC, hccs, ← hδ]
      have := pow_ne_zero L h30; field_simp)
  have hτG : τ ∈ GG V (2 * L) := by
    refine ⟨K, hK, 0, fun j i => ?_⟩
    have h1 := hmain j i
    rw [coeff_CC_mul, coeff_scl] at h1
    have h2 := (hO _).mp h1
    set z := PowerSeries.coeff i (PowerSeries.coeff j τ) with hz
    have hL0 := pow_ne_zero L h30
    have ht0 : t ^ (i + j) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ h30)
    constructor
    · have : z = 3 ^ L * ((t ^ (i + j))⁻¹ * ((3 ^ L)⁻¹ * (t ^ (i + j) * z))) := by field_simp
      rw [this]
      exact mul_mem (three_in K _) (mul_mem (inv_mem (pow_mem (three_in K _) _)) h2.2)
    · have : (3 : k) ^ (0 + 2 * L * j + 2 * L * i) * z = 3 ^ L * ((3 ^ L)⁻¹ * (t ^ (i + j) * z)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hL0, one_mul, ht, ← pow_mul]; congr 2; ring
      rw [this]; exact mul_mem (three_pow_mem V _) h2.1
  refine ⟨2 * L, ?_⟩
  have : θ = τ + CC θ0 := by rw [hτ, sub_add_cancel]
  rw [this]
  refine add_mem hτG ?_
  obtain ⟨K', hK', C', h'⟩ := hCC θ0
  exact ⟨K', hK', C', h'.mono le_rfl le_rfl (Nat.zero_le _)⟩

end HenselGrowth
section Restrict

variable {k : Type u} [Field k]

/-- substitution of a series divisible by X for the outer variable -/
private lemma exists_evY (Y : PowerSeries k) (hY : PowerSeries.X ∣ Y) : ∃ ev : PP k →+* PowerSeries k,
    (∀ z, ev (PowerSeries.C z) = z) ∧ ev PowerSeries.X = Y ∧
    ∀ F d, PowerSeries.coeff d (ev F) =
      ∑ j ∈ Finset.range (d + 1), PowerSeries.coeff d (PowerSeries.coeff j F * Y ^ j) := by
  classical
  let e : PP k → PowerSeries k := fun F => PowerSeries.mk fun d =>
    ∑ j ∈ Finset.range (d + 1), PowerSeries.coeff d (PowerSeries.coeff j F * Y ^ j)
  have hzero : ∀ (z : PowerSeries k) d j, d < j → PowerSeries.coeff d (z * Y ^ j) = 0 := by
    intro z d j hdj
    exact PowerSeries.X_pow_dvd_iff.mp (((pow_dvd_pow_of_dvd hY j)).mul_left z) d hdj
  have he : ∀ F d N, d ≤ N → PowerSeries.coeff d (e F) = PowerSeries.coeff d ((PowerSeries.trunc (N + 1) F).eval Y) := by
    intro F d N hdN
    rw [Polynomial.eval_eq_sum_range' (PowerSeries.natDegree_trunc_lt F N), map_sum]
    simp only [e, PowerSeries.coeff_mk]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdN))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [PowerSeries.coeff_trunc, if_pos (by have := Finset.mem_range.mp hj; omega)]
    · intro j _ hj
      exact hzero _ _ _ (by have := Finset.mem_range.not.mp hj; omega)
  have hmul : ∀ F G, e (F * G) = e F * e G := by
    intro F G
    ext d
    rw [he _ d d le_rfl, PowerSeries.coeff_mul]
    have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, PowerSeries.coeff p.1 (e F) * PowerSeries.coeff p.2 (e G) =
        PowerSeries.coeff d ((PowerSeries.trunc (d + 1) F * PowerSeries.trunc (d + 1) G).eval Y) := by
      rw [Polynomial.eval_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [he _ _ d (by omega), he _ _ d (by omega)]
    rw [h1, ← sub_eq_zero, ← map_sub, ← Polynomial.eval_sub]
    have h2 : (Polynomial.X : (PowerSeries k)[X]) ^ (d + 1) ∣
        PowerSeries.trunc (d + 1) (F * G) - PowerSeries.trunc (d + 1) F * PowerSeries.trunc (d + 1) G := by
      rw [Polynomial.X_pow_dvd_iff]
      intro m hm
      rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hm, Polynomial.coeff_mul, PowerSeries.coeff_mul, sub_eq_zero]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos (by omega), if_pos (by omega)]
    obtain ⟨q, hq⟩ := h2
    rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    exact hzero _ _ _ (Nat.lt_succ_self d)
  have hC : ∀ z, e (PowerSeries.C z) = z := by
    intro z; ext d
    simp only [e, PowerSeries.coeff_mk]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; rw [PowerSeries.coeff_C, if_neg hj, zero_mul, map_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h
  refine ⟨{ toFun := e, map_one' := ?_, map_mul' := hmul, map_zero' := ?_, map_add' := ?_ }, hC, ?_, fun F d => ?_⟩
  · have := hC 1; rwa [map_one] at this
  · ext d; simp [e]
  · intro F G; ext d; simp only [e, PowerSeries.coeff_mk, map_add, add_mul, Finset.sum_add_distrib]
  · ext d
    change PowerSeries.coeff d (e PowerSeries.X) = _
    rw [he _ d (d + 1) (Nat.le_succ d)]
    have : PowerSeries.trunc (d + 1 + 1) (PowerSeries.X : PP k) = Polynomial.X := by
      ext j; rw [PowerSeries.coeff_trunc, PowerSeries.coeff_X, Polynomial.coeff_X]
      split_ifs <;> first | rfl | omega
    rw [this, Polynomial.eval_X]
  · change PowerSeries.coeff d (e F) = _
    simp [e]

variable [CharZero k]

private def GrV (V : ValuationSubring k) (M : ℕ) (z : PowerSeries k) : Prop :=
  ∃ C : ℕ, ∀ i, (3 : k) ^ (C + M * i) * PowerSeries.coeff i z ∈ V

private lemma GrV.mul {V : ValuationSubring k} {M : ℕ} {z w : PowerSeries k} (h : GrV V M z) (h' : GrV V M w) :
    GrV V M (z * w) := by
  obtain ⟨C, h⟩ := h; obtain ⟨C', h'⟩ := h'
  refine ⟨C + C', fun i => ?_⟩
  rw [PowerSeries.coeff_mul, Finset.mul_sum]
  refine sum_mem fun p hp => ?_
  have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have : (3 : k) ^ (C + C' + M * i) * (PowerSeries.coeff p.1 z * PowerSeries.coeff p.2 w) =
      (3 ^ (C + M * p.1) * PowerSeries.coeff p.1 z) * (3 ^ (C' + M * p.2) * PowerSeries.coeff p.2 w) := by
    rw [← hp]; ring
  rw [this]; exact mul_mem (h _) (h' _)

private lemma GrV.add {V : ValuationSubring k} {M : ℕ} {z w : PowerSeries k} (h : GrV V M z) (h' : GrV V M w) :
    GrV V M (z + w) := by
  obtain ⟨C, h⟩ := h; obtain ⟨C', h'⟩ := h'
  refine ⟨C + C', fun i => ?_⟩
  have : (3 : k) ^ (C + C' + M * i) * PowerSeries.coeff i (z + w) =
      3 ^ C' * (3 ^ (C + M * i) * PowerSeries.coeff i z) + 3 ^ C * (3 ^ (C' + M * i) * PowerSeries.coeff i w) := by
    rw [map_add]; ring
  rw [this]; exact add_mem (mul_mem (three_pow_mem V _) (h _)) (mul_mem (three_pow_mem V _) (h' _))

private lemma GrV.sum {V : ValuationSubring k} {M : ℕ} {ι : Type*} (s : Finset ι) (f : ι → PowerSeries k)
    (h : ∀ i ∈ s, GrV V M (f i)) : GrV V M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun i => by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

private lemma GrV.of_D1 {V : ValuationSubring k} {M M' : ℕ} (hM : M ≤ M') {z : PowerSeries k} (h : z ∈ D1 V M) : GrV V M' z := by
  obtain ⟨K, -, C, h⟩ := h
  exact ⟨C, fun i => ((h.mono le_rfl le_rfl hM) i).2⟩

/-- the restriction to y = x^2 J of a series with growth (M, 2M+4) has growth M+2 -/
private lemma GrV_restrict {V : ValuationSubring k} {M : ℕ} (J : PowerSeries k) (hJ : ∀ i, PowerSeries.coeff i J ∈ V)
    (ev : PP k →+* PowerSeries k) (hev : ∀ F d, PowerSeries.coeff d (ev F) =
      ∑ j ∈ Finset.range (d + 1), PowerSeries.coeff d (PowerSeries.coeff j F * (PowerSeries.X ^ 2 * J) ^ j))
    (F : PP k) (hF : ∃ C : ℕ, ∀ j i, (3 : k) ^ (C + (M + (M + 3) + 1) * j + M * i) * PowerSeries.coeff i (PowerSeries.coeff j F) ∈ V) :
    GrV V (M + 2) (ev F) := by
  obtain ⟨C, hC⟩ := hF
  have hJ' : ∀ j i, PowerSeries.coeff i (J ^ j) ∈ V := by
    intro j
    induction j with
    | zero => intro i; rw [pow_zero, PowerSeries.coeff_one]; split_ifs; exacts [one_mem V, zero_mem V]
    | succ j ih => intro i; rw [pow_succ, PowerSeries.coeff_mul]; exact sum_mem fun p _ => mul_mem (ih _) (hJ _)
  refine ⟨C, fun d => ?_⟩
  rw [hev, Finset.mul_sum]
  refine sum_mem fun j _ => ?_
  have h1 : PowerSeries.coeff j F * (PowerSeries.X ^ 2 * J) ^ j = (PowerSeries.coeff j F * J ^ j) * PowerSeries.X ^ (2 * j) := by
    rw [mul_pow, ← pow_mul]; ring
  rw [h1, PowerSeries.coeff_mul_X_pow']
  split_ifs with hj
  · rw [PowerSeries.coeff_mul, Finset.mul_sum]
    refine sum_mem fun p hp => ?_
    have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    obtain ⟨a, ha⟩ : ∃ a, C + (M + 2) * d = a + (C + (M + (M + 3) + 1) * j + M * p.1) := by
      apply Nat.exists_eq_add_of_le'
      have hd : d = p.1 + p.2 + 2 * j := by omega
      rw [hd]; nlinarith [Nat.zero_le (M * p.2), Nat.zero_le p.1, Nat.zero_le p.2]
    rw [ha, pow_add, show (3 : k) ^ a * 3 ^ (C + (M + (M + 3) + 1) * j + M * p.1) * (PowerSeries.coeff p.1 (PowerSeries.coeff j F) *
      PowerSeries.coeff p.2 (J ^ j)) = 3 ^ a * ((3 ^ (C + (M + (M + 3) + 1) * j + M * p.1) * PowerSeries.coeff p.1 (PowerSeries.coeff j F)) *
      PowerSeries.coeff p.2 (J ^ j)) by ring]
    exact mul_mem (three_pow_mem V _) (mul_mem (hC _ _) (hJ' _ _))
  · rw [mul_zero]; exact zero_mem V

/-- the 3^n-th root of 1+X has growth rate at least n -/
private lemma root_growth {V : ValuationSubring k} (h3 : (3 : k)⁻¹ ∉ V) (n : ℕ) (c : PowerSeries k)
    (hc : c ^ (3 ^ n) = 1 + PowerSeries.X) (hc0 : PowerSeries.constantCoeff c = 1) (M : ℕ) (hM : M < n) :
    ¬ GrV V M (PowerSeries.X ^ 2 * c) := by
  rintro ⟨C, hC⟩
  set N : k := (3 : k) ^ n with hN
  have hode : ∀ d, N * ((d + 1 : ℕ) : k) * PowerSeries.coeff (d + 1) c = (1 - N * d) * PowerSeries.coeff d c := by
    have h1 : PowerSeries.C N * ((1 + PowerSeries.X) * PowerSeries.derivative k c) = c := by
      have hcu : c ^ (3 ^ n - 1) ≠ 0 := by
        intro h
        have := congr_arg (PowerSeries.constantCoeff (R := k)) h
        rw [map_pow, hc0, one_pow, map_zero] at this; exact one_ne_zero this
      have h2 := congr_arg (PowerSeries.derivative k) hc
      rw [Derivation.leibniz_pow] at h2
      apply mul_left_cancel₀ hcu
      have h4 : c ^ (3 ^ n - 1) * c = 1 + PowerSeries.X := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)), hc]
      have h5 : (3 ^ n) • (c ^ (3 ^ n - 1) * PowerSeries.derivative k c) = 1 := by
        have h6 : PowerSeries.derivative k (1 + PowerSeries.X : PowerSeries k) = 1 := by
          rw [map_add, Derivation.map_one_eq_zero, zero_add]; exact PowerSeries.derivative_X
        rw [h6] at h2; exact h2
      have h7 : PowerSeries.C N * (c ^ (3 ^ n - 1) * PowerSeries.derivative k c) = 1 := by
        rw [← h5, nsmul_eq_mul]; congr 1; rw [hN]; push_cast; rw [map_pow, map_ofNat]
      linear_combination (1 + PowerSeries.X) * h7 - h4
    intro d
    have h2 := congr_arg (PowerSeries.coeff d) h1
    rw [PowerSeries.coeff_C_mul, add_mul, one_mul, map_add, PowerSeries.coeff_derivativeFun] at h2
    rcases d with _ | d
    · rw [PowerSeries.coeff_zero_X_mul] at h2
      push_cast at h2 ⊢; linear_combination h2
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivativeFun] at h2
      push_cast at h2 ⊢; linear_combination h2
  have h3V : (3 : k) ∈ V := by simpa using natCast_mem V 3
  have hunit : ∀ (x : k), x ∈ V → 1 - 3 * x ≠ 0 ∧ (1 - 3 * x)⁻¹ ∈ V := by
    intro x hx
    by_cases h0 : 1 - 3 * x = 0
    · exact absurd (by rw [inv_eq_of_mul_eq_one_right (show 3 * x = 1 by linear_combination -h0)]; exact hx) h3
    refine ⟨h0, ?_⟩
    rcases V.mem_or_inv_mem (1 - 3 * x) with h | h
    · by_contra hn
      -- 1 - 3x and 3 both lie in the maximal ideal
      rcases V.mem_or_inv_mem ((1 - 3 * x) / 3) with h' | h'
      · apply h3
        have : (3 : k)⁻¹ = (1 - 3 * x) / 3 + x := by field_simp; ring
        rw [this]; exact add_mem h' hx
      · apply hn
        have h4 : (1 - 3 * x)⁻¹ = 1 + x * ((1 - 3 * x) / 3)⁻¹ := by
          rw [inv_div]; field_simp; ring
        rw [h4]; exact add_mem (one_mem V) (mul_mem hx h')
    · exact h
  have hz : ∀ d, N ^ d * (d.factorial : k) * PowerSeries.coeff d c ≠ 0 ∧
      (N ^ d * (d.factorial : k) * PowerSeries.coeff d c)⁻¹ ∈ V := by
    intro d
    induction d with
    | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hc0]; simp [one_mem V]
    | succ d ih =>
      have h1 : N ^ (d + 1) * ((d + 1).factorial : k) * PowerSeries.coeff (d + 1) c =
          (1 - N * d) * (N ^ d * (d.factorial : k) * PowerSeries.coeff d c) := by
        rw [Nat.factorial_succ]; push_cast
        have := hode d; push_cast at this
        linear_combination (N ^ d * (d.factorial : k)) * this
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
      have h2 := hunit (3 ^ m * d) (mul_mem (three_pow_mem V m) (natCast_mem V d))
      have h4 : (1 : k) - 3 * (3 ^ m * d) = 1 - N * d := by rw [hN, pow_succ]; ring
      rw [h4] at h2
      rw [h1]
      exact ⟨mul_ne_zero h2.1 ih.1, by rw [mul_inv]; exact mul_mem h2.2 ih.2⟩
  set d := C + 2 * M + 1 with hd
  have h1 := hC (d + 2)
  rw [PowerSeries.coeff_X_pow_mul] at h1
  obtain ⟨a, ha⟩ : ∃ a, n * d = a + (C + M * (d + 2)) + 1 := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hM
    exact ⟨b * d, by rw [hd]; ring⟩
  apply h3
  have h2 := hz d
  have h4 : (3 : k)⁻¹ = (N ^ d * (d.factorial : k) * PowerSeries.coeff d c)⁻¹ *
      (3 ^ a * (d.factorial : k) * (3 ^ (C + M * (d + 2)) * PowerSeries.coeff d c)) := by
    have h5 : N ^ d = 3 ^ a * 3 ^ (C + M * (d + 2)) * 3 := by rw [hN, ← pow_mul, ha, pow_succ, pow_add]
    rw [eq_inv_mul_iff_mul_eq₀ h2.1, h5]; field_simp
  rw [h4]
  exact mul_mem h2.2 (mul_mem (mul_mem (three_pow_mem V _) (natCast_mem V _)) h1)

end Restrict
section FinalA

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

private lemma exists_V (k : Type u) [Field k] [CharZero k] : ∃ V : ValuationSubring k, (3 : k)⁻¹ ∉ V := by
  let A : Subring k := (Int.castRingHom k).range
  have h3A : (3 : k) ∈ A := ⟨3, by simp⟩
  have hI : Ideal.span {(⟨3, h3A⟩ : A)} ≠ ⊤ := by
    intro h
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton'] at h
    obtain ⟨⟨a, z, rfl⟩, ha⟩ := h
    have h1 : ((z * 3 : ℤ) : k) = ((1 : ℤ) : k) := by
      have := congr_arg Subtype.val ha
      push_cast; simpa using this
    have := Int.cast_injective h1
    omega
  obtain ⟨V, hAV, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  refine ⟨V, fun h => ?_⟩
  have h1 : (3 : k) ∈ V.nonunits := hV ⟨⟨3, h3A⟩, Ideal.subset_span rfl, rfl⟩
  rw [ValuationSubring.mem_nonunits_iff] at h1
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀] at h
  have h30 : V.valuation (3 : k) ≠ 0 := (Valuation.ne_zero_iff _).mpr three_ne_zero
  have := mul_lt_mul_of_pos_right h1 (zero_lt_iff.mpr (inv_ne_zero h30))
  rw [mul_inv_cancel₀ h30, one_mul] at this
  exact absurd (this.trans_le h) (lt_irrefl _)

variable {V : ValuationSubring k}

private lemma const_GG (h3 : (3 : k)⁻¹ ∉ V) (halg : Algebra.IsAlgebraic ℚ k) (c : k) :
    PowerSeries.C (PowerSeries.C c) ∈ GG V 0 := by
  have hK : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {c}) :=
    IntermediateField.adjoin.finiteDimensional (halg.isAlgebraic c).isIntegral
  obtain ⟨O, -, hO, hb⟩ := dvrK V h3 (IntermediateField.adjoin ℚ {c})
  have hc := IntermediateField.mem_adjoin_simple_self ℚ c
  obtain ⟨C, hC⟩ := hb c hc
  exact ⟨_, hK, C, Gr2.C (Gr1.C hc ((hO _).mp hC).1)⟩

private lemma D1_mono {M M' : ℕ} (h : M ≤ M') : D1 V M ≤ D1 V M' := by
  rintro z ⟨K, hK, C, hz⟩; exact ⟨K, hK, C, hz.mono le_rfl le_rfl h⟩

private lemma GG_mono {M M' : ℕ} (h : M ≤ M') : GG V M ≤ GG V M' := by
  rintro z ⟨K, hK, C, hz⟩; exact ⟨K, hK, C, hz.mono le_rfl le_rfl h⟩

private lemma GG_coeff {M : ℕ} {F : PP k} (h : F ∈ GG V M) (j : ℕ) : PowerSeries.coeff j F ∈ D1 V M := by
  obtain ⟨K, hK, C, hF⟩ := h; exact ⟨K, hK, C + M * j, hF j⟩

private lemma D1_C {M : ℕ} {z : PowerSeries k} (h : z ∈ D1 V M) : PowerSeries.C z ∈ GG V M := by
  obtain ⟨K, hK, C, hz⟩ := h; exact ⟨K, hK, C, Gr2.C hz⟩

private lemma const_D1 (h3 : (3 : k)⁻¹ ∉ V) (halg : Algebra.IsAlgebraic ℚ k) (M : ℕ) (c : k) :
    PowerSeries.C c ∈ D1 V M := by
  have := GG_coeff (const_GG h3 halg c) 0
  rw [PowerSeries.coeff_C, if_pos rfl] at this
  exact D1_mono (Nat.zero_le _) this

private lemma intser_D1 (M : ℕ) (z : PowerSeries k) (hz : ∀ i, ∃ m : ℤ, PowerSeries.coeff i z = m) : z ∈ D1 V M := by
  refine ⟨⊥, inferInstance, 0, fun i => ?_⟩
  obtain ⟨m, hm⟩ := hz i
  rw [hm]
  exact ⟨intCast_mem _ m, mul_mem (three_pow_mem V _) (intCast_mem V m)⟩

private lemma X_D1 (M : ℕ) : (PowerSeries.X : PowerSeries k) ∈ D1 V M :=
  intser_D1 M _ fun i => by
    rw [PowerSeries.coeff_X]; split_ifs; exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

private lemma Y_GG : (PowerSeries.X : PP k) ∈ GG V 0 := by
  refine ⟨⊥, inferInstance, 0, fun j => ?_⟩
  rw [PowerSeries.coeff_X]
  split_ifs
  · have := Gr1.C (V := V) (K := ⊥) (C := 0 + 0 * j) (M := 0) (c := 1) (one_mem _) (by simpa using one_mem V)
    rwa [map_one] at this
  · exact Gr1.zero

/-- the values on a principal open have uniformly bounded growth rate -/
private lemma locGrowth (h3 : (3 : k)⁻¹ ∉ V) {H : Type u} [CommRing H] (h : H) (χ : Localization.Away h →+* PowerSeries k)
    (hχ : ∀ z : H, χ (algebraMap H _ z) ∈ D1 V 0) (h0 : PowerSeries.constantCoeff (χ (algebraMap H _ h)) ≠ 0) :
    ∃ M, ∀ z, χ z ∈ D1 V M := by
  have hinv := PowerSeries.mul_inv_cancel _ h0
  obtain ⟨M, hM⟩ := GG_inv h3 (D1_C (hχ h)) (w := PowerSeries.C (χ (algebraMap H _ h))⁻¹)
    (by rw [← map_mul, hinv, map_one])
  have hw := GG_coeff hM 0
  rw [PowerSeries.coeff_C, if_pos rfl] at hw
  refine ⟨M, fun z => ?_⟩
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj h z
  have h1 := congr_arg χ ha
  rw [map_mul, map_pow] at h1
  have h2 : χ z = χ (algebraMap H _ a) * ((χ (algebraMap H _ h))⁻¹) ^ n := by
    have h4 : (χ (algebraMap H _ h)) ^ n * ((χ (algebraMap H _ h))⁻¹) ^ n = 1 := by rw [← mul_pow, hinv, one_pow]
    rw [← h1]; linear_combination (-χ z) * h4
  rw [h2]
  exact mul_mem (D1_mono (Nat.zero_le _) (hχ a)) (pow_mem hw n)

private noncomputable def qA (k : Type u) [Field k] : MvPolynomial (Fin 2) k →+* PP k :=
  MvPolynomial.eval₂Hom CC ![PowerSeries.C PowerSeries.X, PowerSeries.X]

private lemma qA_GG (h3 : (3 : k)⁻¹ ∉ V) (halg : Algebra.IsAlgebraic ℚ k) (p : MvPolynomial (Fin 2) k) : qA k p ∈ GG V 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [qA, MvPolynomial.eval₂Hom_C]; exact const_GG h3 halg c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rw [qA, MvPolynomial.eval₂Hom_X']
    fin_cases i
    · exact D1_C (X_D1 0)
    · exact Y_GG

/-- the formal lift of a standard etale neighbourhood has bounded growth rate -/
private lemma phi_growth (h3 : (3 : k)⁻¹ ∉ V) (halg : Algebra.IsAlgebraic ℚ k) {R : Type u} [CommRing R]
    [Algebra (MvPolynomial (Fin 2) k) R] [hR : Algebra.IsStandardEtale (MvPolynomial (Fin 2) k) R] (φ : R →+* PP k)
    (hφ : ∀ p, φ (algebraMap _ R p) = qA k p) : ∃ M, ∀ r, φ r ∈ GG V M := by
  obtain ⟨P⟩ := hR.nonempty_standardEtalePresentation
  have hev : ∀ p : (MvPolynomial (Fin 2) k)[X], φ (Polynomial.aeval P.x p) = (p.map (qA k)).eval (φ P.x) := by
    intro p
    rw [Polynomial.eval_map, Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1; exact RingHom.ext hφ
  have hu1 : IsUnit (φ (Polynomial.aeval P.x P.f.derivative)) := P.hasMap.isUnit_derivative_f.map φ
  have hu2 : IsUnit (φ (Polynomial.aeval P.x P.g)) := P.hasMap.2.map φ
  have hcu : ∀ F : PP k, IsUnit F → cc2 F ≠ 0 := fun F hF => (hF.map cc2).ne_zero
  obtain ⟨M1, h1⟩ := GG_root h3 (const_GG h3 halg) (P.f.map (qA k)) (fun l => by rw [Polynomial.coeff_map]; exact qA_GG h3 halg _)
    (φ P.x) (by rw [← hev, P.hasMap.1, map_zero]) (by rw [Polynomial.derivative_map, ← hev]; exact hcu _ hu1)
  have hpol : ∀ p : (MvPolynomial (Fin 2) k)[X], φ (Polynomial.aeval P.x p) ∈ GG V M1 := by
    intro p
    rw [hev, Polynomial.eval_eq_sum_range]
    exact sum_mem fun l _ => mul_mem (by rw [Polynomial.coeff_map]; exact GG_mono (Nat.zero_le _) (qA_GG h3 halg _)) (pow_mem h1 l)
  obtain ⟨w, hw⟩ := hu2.exists_right_inv
  obtain ⟨M2, h2⟩ := GG_inv h3 (hpol P.g) hw
  refine ⟨max M1 M2, fun r => ?_⟩
  obtain ⟨p, n, hp⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x r
  have h4 := congr_arg φ hp
  rw [map_mul, map_pow] at h4
  have h5 : φ r = φ (Polynomial.aeval P.x p) * w ^ n := by
    have h6 : φ (Polynomial.aeval P.x P.g) ^ n * w ^ n = 1 := by rw [← mul_pow, hw, one_pow]
    rw [← h4]; linear_combination (-φ r) * h6
  rw [h5]
  exact mul_mem (GG_mono (le_max_left _ _) (hpol p)) (pow_mem (GG_mono (le_max_right _ _) h2) n)

private lemma liftS {F R : Type*} [CommRing F] [CommRing R] (S : Subring F) (f : R →+* PowerSeries F)
    (hf : ∀ r j, PowerSeries.coeff j (f r) ∈ S) : ∃ g : R →+* PowerSeries S, ∀ r, PowerSeries.map S.subtype (g r) = f r := by
  have hinj : Function.Injective (PowerSeries.map S.subtype) := PowerSeries.map_injective _ S.subtype_injective
  let g0 : R → PowerSeries S := fun r => PowerSeries.mk fun j => ⟨_, hf r j⟩
  have hg : ∀ r, PowerSeries.map S.subtype (g0 r) = f r := by
    intro r; ext j; rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]; rfl
  exact ⟨{ toFun := g0
           map_one' := hinj (by rw [hg, map_one, map_one])
           map_zero' := hinj (by rw [hg, map_zero, map_zero])
           map_mul' := fun a b => hinj (by rw [hg, map_mul, map_mul, hg, hg])
           map_add' := fun a b => hinj (by rw [hg, map_add, map_add, hg, hg]) }, hg⟩

/-- lifting along the outer variable for (formally) etale algebras -/
private lemma etale_lift {R B S : Type u} [CommRing R] [CommRing B] [CommRing S] [Algebra R B] [Algebra.FormallySmooth R B]
    (a : R →+* PowerSeries S) (x : B →+* S) (hx : ∀ r, x (algebraMap R B r) = PowerSeries.constantCoeff (a r)) :
    ∃ σ : B →+* PowerSeries S, (∀ r, σ (algebraMap R B r) = a r) ∧ ∀ b, PowerSeries.constantCoeff (σ b) = x b := by
  let _ : Algebra R (PowerSeries S) := a.toAlgebra
  let I : Ideal (PowerSeries S) := Ideal.span {PowerSeries.X}
  have hmk : ∀ F : PowerSeries S, Ideal.Quotient.mk I (PowerSeries.C (PowerSeries.constantCoeff F)) = Ideal.Quotient.mk I F := by
    intro F
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]; simp
  let f : B →ₐ[R] PowerSeries S ⧸ I :=
    { (Ideal.Quotient.mk I).comp ((PowerSeries.C (R := S)).comp x) with
      commutes' := fun r => by
        change Ideal.Quotient.mk I (PowerSeries.C (x (algebraMap R B r))) = Ideal.Quotient.mk I (a r)
        rw [hx, hmk] }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  refine ⟨g.toRingHom, fun r => g.commutes r, fun b => ?_⟩
  have h1 : Ideal.Quotient.mk I (g b) = Ideal.Quotient.mk I (PowerSeries.C (x b)) := DFunLike.congr_fun hg b
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at h1
  exact h1

/-- uniqueness of lifts along k[[X]] -> k -/
private lemma etale_unique {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Algebra.FormallyUnramified R B]
    (x y : B →+* PowerSeries k) (hR : ∀ r, x (algebraMap R B r) = y (algebraMap R B r))
    (h0 : ∀ b, PowerSeries.constantCoeff (x b) = PowerSeries.constantCoeff (y b)) : x = y := by
  let _ : Algebra R (PowerSeries k) := (x.comp (algebraMap R B)).toAlgebra
  let x' : B →ₐ[R] PowerSeries k := { x with commutes' := fun r => rfl }
  let y' : B →ₐ[R] PowerSeries k := { y with commutes' := fun r => (hR r).symm }
  have h := Algebra.FormallyUnramified.ext_of_iInf (R := R) (A := B) (I := Ideal.span {(PowerSeries.X : PowerSeries k)}) (by
      rw [eq_bot_iff]
      intro F hF
      rw [Ideal.mem_bot]
      ext d
      have h1 := (Ideal.mem_iInf.mp hF) (d + 1)
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at h1
      rw [h1 d (Nat.lt_succ_self d), map_zero]) (g₁ := x') (g₂ := y') (by
      intro b
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, sub_eq_zero]
      exact h0 b)
  exact RingHom.ext fun b => DFunLike.congr_fun h b

end FinalA
section FinalB

/-- everything the extension gives at one level, in ring language -/
private structure LD {H : Type u} [CommRing H] (h : H) {R : Type u} [CommRing R] (ρ : R →+* Localization.Away h)
    (k : Type u) [Field k] (n : ℕ) (Bc : Type u) [CommRing Bc] [Algebra H Bc]
    (dbl : ∀ (T : Type u) [CommRing T], (Bc →+* T) → (Bc →+* T) → Prop) : Type (u + 1) where
  B : Type u
  [cr : CommRing B]
  [alg : Algebra R B]
  [et : Algebra.Etale R B]
  [fin : Module.Finite R B]
  ψ : B →ₐ[R] B
  E : ∀ (T : Type u) [CommRing T] (φ : Localization.Away h →+* T),
    {y : Bc →+* T // ∀ r : H, y (algebraMap H Bc r) = φ (algebraMap H _ r)} ≃
      {x : B →+* T // ∀ r : R, x (algebraMap R B r) = φ (ρ r)}
  nat : ∀ (T T' : Type u) [CommRing T] [CommRing T'] (φ : Localization.Away h →+* T) (g : T →+* T') y y',
    (∀ z, y'.1 z = g (y.1 z)) → ∀ z, (E T' (g.comp φ) y').1 z = g ((E T φ y).1 z)
  dblE : ∀ (T : Type u) [CommRing T] (φ : Localization.Away h →+* T) y y', dbl T y.1 y'.1 →
    ∀ z, (E T φ y').1 z = (E T φ y).1 (ψ z)
  lv : ∀ v : R →+* k, ∃ r, ∃ b : {x : B →+* k // ∀ r, x (algebraMap R B r) = v r} ≃ (Fin r → ZMod (3 ^ (n + 1))),
    ∀ x y, (∀ z, y.1 z = x.1 (ψ z)) → b y = b x + b x


variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

private theorem final_alg (halg : Algebra.IsAlgebraic ℚ k) {H : Type u} [CommRing H]
    (u0 : MvPolynomial (Fin 2) k →+* H) (l1 : H →+* k[X]) (l2 : H →+* PowerSeries k) (J : PowerSeries k)
    (hJ : (1 + PowerSeries.X) * J = 1)
    (h1x : l1 (u0 (MvPolynomial.X 0)) = Polynomial.X) (h1y : l1 (u0 (MvPolynomial.X 1)) = 0)
    (h1C : ∀ c, l1 (u0 (MvPolynomial.C c)) = Polynomial.C c)
    (h2x : l2 (u0 (MvPolynomial.X 0)) = PowerSeries.X) (h2y : l2 (u0 (MvPolynomial.X 1)) = PowerSeries.X ^ 2 * J)
    (h2C : ∀ c, l2 (u0 (MvPolynomial.C c)) = PowerSeries.C c)
    (h2s : ∀ z, ∃ p, l2 z = l2 (u0 p))
    (h00 : ∀ z, (l1 z).eval 0 = PowerSeries.constantCoeff (l2 z))
    (h : H) (hh : (l1 h).eval 0 ≠ 0)
    {R : Type u} [CommRing R] [Algebra (MvPolynomial (Fin 2) k) R] [Algebra.IsStandardEtale (MvPolynomial (Fin 2) k) R]
    (ρ : R →+* Localization.Away h) (hρ : ∀ p, ρ (algebraMap _ R p) = algebraMap H _ (u0 p))
    (hlev : ∀ n, 1 ≤ n → ∃ (Bc : Type u) (_ : CommRing Bc) (_ : Algebra H Bc)
      (dbl : ∀ (T : Type u) [CommRing T], (Bc →+* T) → (Bc →+* T) → Prop) (_ : LD h ρ k n Bc dbl)
      (s1 : ZMod (3 ^ (n + 1)) → Bc →+* k[X]) (s2 : ZMod (3 ^ (n + 1)) → Bc →+* PowerSeries k) (β : Bc) (η : k)
      (c : PowerSeries k),
        (∀ m r, s1 m (algebraMap H Bc r) = l1 r) ∧ (∀ m r, s2 m (algebraMap H Bc r) = l2 r) ∧
        (∀ (T : Type u) [CommRing T] (g : k[X] →+* T) m, dbl T (g.comp (s1 m)) (g.comp (s1 (m + m)))) ∧
        (∀ m, dbl _ (s2 m) (s2 (m + m))) ∧
        (∀ m z, (s1 m z).eval 0 = PowerSeries.constantCoeff (s2 m z)) ∧
        (∀ m m', (∀ z, (s1 m z).eval 0 = (s1 m' z).eval 0) → m = m') ∧
        (∀ y : Bc →+* k, (∀ r : H, y (algebraMap H Bc r) = (l1 r).eval 0) → ∃ m, ∀ z, y z = (s1 m z).eval 0) ∧
        IsPrimitiveRoot η (2 * 3 ^ n) ∧ c ^ (3 ^ n) = 1 + PowerSeries.X ∧ PowerSeries.constantCoeff c = 1 ∧
        ∑ i ∈ Finset.range (2 * 3 ^ n), PowerSeries.C (η⁻¹ ^ i) * s2 (2 ^ i) β = PowerSeries.X ^ 2 * c) : False := by
  classical
  obtain ⟨V, h3⟩ := exists_V k
  -- the two restriction maps on H_h
  let co : k[X] →+* PowerSeries k := Polynomial.coeToPowerSeries.ringHom
  have hco : ∀ p, co p = (p : PowerSeries k) := fun _ => rfl
  have hco0 : ∀ p : k[X], PowerSeries.constantCoeff (co p) = p.eval 0 := by
    intro p; rw [hco, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  have hcoD : ∀ M p, co p ∈ D1 V M := by
    intro M p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hco, hco, Polynomial.coe_C, Polynomial.coe_X]
      exact mul_mem (const_D1 h3 halg M a) (pow_mem (X_D1 M) n)
  have hu1 : IsUnit ((co.comp l1) h) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.comp_apply, hco0]; exact hh.isUnit
  have hu2 : IsUnit (l2 h) := by rw [PowerSeries.isUnit_iff_constantCoeff, ← h00]; exact hh.isUnit
  let χ1 : Localization.Away h →+* PowerSeries k := IsLocalization.Away.lift h hu1
  let χ2 : Localization.Away h →+* PowerSeries k := IsLocalization.Away.lift h hu2
  have hχ1 : ∀ z, χ1 (algebraMap H _ z) = co (l1 z) := fun z => IsLocalization.Away.lift_eq h hu1 z
  have hχ2 : ∀ z, χ2 (algebraMap H _ z) = l2 z := fun z => IsLocalization.Away.lift_eq h hu2 z
  have hJi : ∀ i, PowerSeries.coeff i J = (-1) ^ i := by
    intro i
    induction i with
    | zero =>
      have := congr_arg (PowerSeries.constantCoeff (R := k)) hJ
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, pow_zero]
      simpa using this
    | succ i ih =>
      have := congr_arg (PowerSeries.coeff (i + 1)) hJ
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero i), ih] at this
      rw [pow_succ]; linear_combination this
  have hl2D : ∀ z, l2 z ∈ D1 V 0 := by
    intro z
    obtain ⟨p, hp⟩ := h2s z
    rw [hp]
    clear hp
    induction p using MvPolynomial.induction_on with
    | C c => rw [h2C]; exact const_D1 h3 halg 0 c
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul]
      refine mul_mem hp ?_
      fin_cases i
      · change l2 (u0 (MvPolynomial.X 0)) ∈ _; rw [h2x]; exact X_D1 0
      · change l2 (u0 (MvPolynomial.X 1)) ∈ _; rw [h2y]
        exact mul_mem (pow_mem (X_D1 0) 2) (intser_D1 0 J fun i => ⟨(-1) ^ i, by rw [hJi]; push_cast; rfl⟩)
  obtain ⟨M1, hM1⟩ := locGrowth h3 h χ1 (fun z => by rw [hχ1]; exact hcoD 0 _)
    (by rw [hχ1, hco0]; exact hh)
  obtain ⟨M2, hM2⟩ := locGrowth h3 h χ2 (fun z => by rw [hχ2]; exact hl2D z)
    (by rw [hχ2, ← h00]; exact hh)
  -- the formal lift of R
  have hetR : Algebra.Etale (MvPolynomial (Fin 2) k) R := inferInstance
  have hq0 : ∀ p, PowerSeries.constantCoeff (qA k p) = co (l1 (u0 p)) := by
    intro p
    have : (PowerSeries.constantCoeff (R := PowerSeries k)).comp (qA k) = co.comp (l1.comp u0) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, h1C, qA, MvPolynomial.eval₂Hom_C, hco, Polynomial.coe_C, CC,
          RingHom.comp_apply, PowerSeries.constantCoeff_C]
      · intro i
        rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, qA, MvPolynomial.eval₂Hom_X']
        fin_cases i
        · change PowerSeries.constantCoeff (PowerSeries.C PowerSeries.X) = co (l1 (u0 (MvPolynomial.X 0)))
          rw [h1x, PowerSeries.constantCoeff_C, hco, Polynomial.coe_X]
        · change PowerSeries.constantCoeff PowerSeries.X = co (l1 (u0 (MvPolynomial.X 1)))
          rw [h1y, map_zero]; exact PowerSeries.constantCoeff_X
    exact RingHom.congr_fun this p
  obtain ⟨φ, hφA, hφ0⟩ := etale_lift (R := MvPolynomial (Fin 2) k) (B := R) (qA k) (χ1.comp ρ) (fun p => by
    rw [RingHom.comp_apply, hρ, hχ1, hq0])
  obtain ⟨M3, hM3⟩ := phi_growth h3 halg φ hφA
  set M := max M1 (max M2 M3) with hM
  have hM1' : ∀ z, χ1 z ∈ D1 V M := fun z => D1_mono (le_max_left _ _) (hM1 z)
  have hM2' : ∀ z, χ2 z ∈ D1 V M := fun z => D1_mono ((le_max_left _ _).trans (le_max_right _ _)) (hM2 z)
  have hM3' : ∀ r, φ r ∈ GG V M := fun r => GG_mono ((le_max_right _ _).trans (le_max_right _ _)) (hM3 r)
  obtain ⟨φM, hφM⟩ := liftS (D1 V M) φ (fun r j => GG_coeff (hM3' r) j)
  -- the level
  set n := M + 3 with hn
  have hn1 : 1 ≤ n := by omega
  obtain ⟨Bc, iBc, iaBc, dbl, D, s1, s2, β, η, c, hs1, hs2, hd1, hd2, hs0, hinj, hsurj, hη, hc, hc0, hβ⟩ := hlev n hn1
  let _ := D.cr
  let _ := D.alg
  let _ := D.et
  let _ := D.fin
  let ψ := D.ψ
  let _ : Algebra k R := ((algebraMap (MvPolynomial (Fin 2) k) R).comp MvPolynomial.C).toAlgebra
  let _ : Algebra k D.B := ((algebraMap R D.B).comp (algebraMap k R)).toAlgebra
  have hsc : IsScalarTower k R D.B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hscR : IsScalarTower k (MvPolynomial (Fin 2) k) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hftR : Algebra.FiniteType k R := Algebra.FiniteType.trans (S := MvPolynomial (Fin 2) k) inferInstance inferInstance
  have hftB : Algebra.FiniteType k D.B := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  -- points of the fibres as algebra maps
  have hconv : ∀ v : R →ₐ[k] k, ∃ e : Sv (B := D.B) v ≃ {x : D.B →+* k // ∀ r, x (algebraMap R D.B r) = (v : R →+* k) r},
      ∀ x z, (e x).1 z = x.1 z := fun v =>
    ⟨{ toFun := fun x => ⟨x.1.toRingHom, x.2⟩
       invFun := fun y => ⟨{ y.1 with commutes' := fun c => (y.2 (algebraMap k R c)).trans (v.commutes c) }, y.2⟩
       left_inv := fun x => rfl
       right_inv := fun y => rfl }, fun _ _ => rfl⟩
  have hLV : LV (k := k) ψ n := by
    intro v
    obtain ⟨r, b, hb⟩ := D.lv (v : R →+* k)
    obtain ⟨e, he⟩ := hconv v
    refine ⟨r, e.trans b, fun x y hxy => ?_⟩
    exact hb (e x) (e y) (fun z => by rw [he, he]; exact hxy z)
  -- the point s
  have hφeq : ∀ (T : Type u) [CommRing T] (φa φb : Localization.Away h →+* T) (hab : φa = φb) y y', (∀ z, y.1 z = y'.1 z) →
      ∀ z, (D.E T φa y).1 z = (D.E T φb y').1 z := by
    intro T _ φa φb hab y y' hy z
    subst hab
    rw [show y = y' from Subtype.ext (RingHom.ext hy)]
  let κ : PowerSeries k →+* k := PowerSeries.constantCoeff
  have hκ : κ.comp χ1 = κ.comp χ2 := by
    apply IsLocalization.ringHom_ext (Submonoid.powers h)
    apply RingHom.ext; intro z
    change κ (χ1 (algebraMap H _ z)) = κ (χ2 (algebraMap H _ z))
    rw [hχ1, hχ2]; exact (hco0 _).trans (h00 z)
  let χ1D : Localization.Away h →+* D1 V M := χ1.codRestrict _ hM1'
  let coD : k[X] →+* D1 V M := co.codRestrict _ (hcoD M)
  let y1 : ∀ m, {y : Bc →+* D1 V M // ∀ r : H, y (algebraMap H Bc r) = χ1D (algebraMap H _ r)} := fun m =>
    ⟨coD.comp (s1 m), fun r => Subtype.ext (by
      change co (s1 m (algebraMap H Bc r)) = χ1 (algebraMap H _ r); rw [hs1, hχ1])⟩
  let y2 : ∀ m, {y : Bc →+* PowerSeries k // ∀ r : H, y (algebraMap H Bc r) = χ2 (algebraMap H _ r)} := fun m =>
    ⟨s2 m, fun r => by rw [hs2, hχ2]⟩
  let x1 := D.E _ χ1D (y1 1)
  let x2 := fun i : ℕ => D.E _ χ2 (y2 (2 ^ i))
  let κD : D1 V M →+* k := κ.comp (D1 V M).subtype
  have hκD : κD.comp χ1D = κ.comp χ1 := RingHom.ext fun _ => rfl
  let φ0 := κD.comp χ1D
  let y0 : ∀ m, {y : Bc →+* k // ∀ r : H, y (algebraMap H Bc r) = φ0 (algebraMap H _ r)} := fun m =>
    ⟨κD.comp (y1 m).1, fun r => congr_arg κD ((y1 m).2 r)⟩
  have hy0 : ∀ m z, (y0 m).1 z = (s1 m z).eval 0 := fun m z => hco0 _
  have hx10 : ∀ z, (D.E _ φ0 (y0 1)).1 z = κD (x1.1 z) := D.nat _ _ χ1D κD (y1 1) (y0 1) (fun _ => rfl)
  have hx20 : ∀ i z, (D.E _ φ0 (y0 (2 ^ i))).1 z = κ ((x2 i).1 z) := by
    intro i z
    have h1 := D.nat _ _ χ2 κ (y2 (2 ^ i)) ⟨κ.comp (s2 (2 ^ i)), fun r => congr_arg κ ((y2 (2 ^ i)).2 r)⟩ (fun _ => rfl) z
    rw [← h1]
    exact hφeq k _ _ (hκD.trans hκ) _ _ (fun z => (hy0 _ z).trans (hs0 _ z)) z
  have hpowψ : ∀ i z, (D.E _ φ0 (y0 (2 ^ i))).1 z = (D.E _ φ0 (y0 1)).1 ((ψ ^ i) z) := by
    intro i
    induction i with
    | zero => intro z; rw [pow_zero, pow_zero]; rfl
    | succ i ih =>
      intro z
      have h1 := D.dblE _ φ0 (y0 (2 ^ i)) (y0 (2 ^ i + 2 ^ i)) (hd1 k (κD.comp coD) (2 ^ i)) z
      rw [show (2 : ZMod (3 ^ (n + 1))) ^ (i + 1) = 2 ^ i + 2 ^ i by ring, h1, ih]
      exact congr_arg (D.E _ φ0 (y0 1)).1 (DFunLike.congr_fun (pow_succ ψ i) z).symm
  have hx2ψ : ∀ i z, (x2 i).1 z = (x2 0).1 ((ψ ^ i) z) := by
    intro i
    induction i with
    | zero => intro z; rfl
    | succ i ih =>
      intro z
      have h1 := D.dblE _ χ2 (y2 (2 ^ i)) (y2 (2 ^ i + 2 ^ i)) (hd2 (2 ^ i)) z
      change (D.E _ χ2 (y2 (2 ^ (i + 1)))).1 z = _
      rw [show (2 : ZMod (3 ^ (n + 1))) ^ (i + 1) = 2 ^ i + 2 ^ i by ring, h1]
      change (x2 i).1 (ψ z) = _
      rw [ih, pow_succ]; rfl
  have hkalg : ∀ c : k, φ0 (ρ (algebraMap k R c)) = c := by
    intro c
    change κ (χ1 (ρ (algebraMap (MvPolynomial (Fin 2) k) R (MvPolynomial.C c)))) = c
    rw [hρ, hχ1, h1C]; exact (hco0 _).trans Polynomial.eval_C
  let x0 : D.B →ₐ[k] k := { (D.E _ φ0 (y0 1)).1 with
    commutes' := fun c => ((D.E _ φ0 (y0 1)).2 (algebraMap k R c)).trans (hkalg c) }
  have hx0v : ∀ z, x0 z = (D.E _ φ0 (y0 1)).1 z := fun _ => rfl
  have hx0i : ∀ i, 0 < i → i < 2 * 3 ^ n → pt ψ i x0 ≠ x0 := by
    intro i hi0 hi hcon
    have h1 : D.E _ φ0 (y0 (2 ^ i)) = D.E _ φ0 (y0 1) := by
      apply Subtype.ext; apply RingHom.ext; intro z
      rw [hpowψ, ← hx0v, ← hx0v, ← pt_apply, hcon]
    have h2 := (D.E _ φ0).injective h1
    refine Z1 n i hi0 hi (hinj _ _ fun z => ?_)
    rw [← hy0, ← hy0, h2]
  have hcard : Nat.card (Sv (B := D.B) (x0.comp (Algebra.ofId R D.B |>.restrictScalars k))) = 3 ^ (n + 1) := by
    obtain ⟨e, -⟩ := hconv (x0.comp (Algebra.ofId R D.B |>.restrictScalars k))
    have hv : ∀ r, ((x0.comp (Algebra.ofId R D.B |>.restrictScalars k) : R →ₐ[k] k) : R →+* k) r = φ0 (ρ r) := fun r =>
      (D.E _ φ0 (y0 1)).2 r
    let e2 : {x : D.B →+* k // ∀ r, x (algebraMap R D.B r) = ((x0.comp (Algebra.ofId R D.B |>.restrictScalars k) : R →ₐ[k] k) : R →+* k) r} ≃
        {x : D.B →+* k // ∀ r, x (algebraMap R D.B r) = φ0 (ρ r)} :=
      Equiv.subtypeEquivRight fun x => forall_congr' fun r => by rw [hv]
    have hb : Function.Bijective y0 := by
      constructor
      · intro m m' hmm; exact hinj _ _ fun z => by rw [← hy0, ← hy0, hmm]
      · rintro ⟨y, hy⟩
        obtain ⟨m, hm⟩ := hsurj y (fun r => (hy r).trans (by
          change κ (χ1 (algebraMap H _ r)) = _; rw [hχ1]; exact hco0 _))
        exact ⟨m, Subtype.ext (RingHom.ext fun z => (hy0 m z).trans (hm z).symm)⟩
    rw [Nat.card_congr ((e.trans e2).trans ((D.E _ φ0).symm.trans (Equiv.ofBijective y0 hb).symm)), Nat.card_zmod]
  -- the flat section
  obtain ⟨σ, hσR, hσ0⟩ := etale_lift (R := R) (B := D.B) φM x1.1 (fun r => by
    rw [x1.2]
    apply Subtype.ext
    change χ1 (ρ r) = _
    have h1 := congr_arg (PowerSeries.coeff 0) (hφM r)
    rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, hφ0] at h1
    exact h1.symm)
  let ms := PowerSeries.map (D1 V M).subtype
  let σP : D.B →+* PP k := ms.comp σ
  have hσP : ∀ r, σP (algebraMap R D.B r) = φ r := fun r => by
    change ms (σ _) = _; rw [hσR, hφM]
  let _ : Algebra k (PowerSeries (D1 V M)) := (φM.comp (algebraMap k R)).toAlgebra
  let σk : D.B →ₐ[k] PowerSeries (D1 V M) := { σ with commutes' := fun c => hσR _ }
  let evk : PowerSeries (D1 V M) →ₐ[k] k := { κD.comp PowerSeries.constantCoeff with
    commutes' := fun c => by
      change κD (PowerSeries.constantCoeff (φM (algebraMap k R c))) = c
      rw [← hσR, hσ0, x1.2]; exact hkalg c }
  obtain ⟨m, b, c', hb, hc', hmain⟩ := alg1 n hn1 ψ hLV η hη x0 hx0i hcard
  obtain ⟨hsum, hinv⟩ := hmain (PowerSeries (D1 V M)) σk evk (fun z => by
    change κD (PowerSeries.constantCoeff (σ z)) = _
    rw [hσ0, hx0v, hx10])
  have hinvG : ∀ d, Inv ψ η d → σP d ∈ GG V M := by
    intro d hd
    obtain ⟨r, hr⟩ := hinv d hd
    have : σP d = σP (algebraMap R D.B r) := congr_arg ms hr
    rw [this, hσP]; exact hM3' r
  have hη0 : η ≠ 0 := hη.ne_zero (by positivity)
  have hprodInv : ∀ a a', Eig ψ η a → Eig ψ η⁻¹ a' → Inv ψ η (a * a') := by
    intro a a' ha ha'
    refine ⟨fun x => ?_, a, Or.inl ha, dvd_mul_right _ _⟩
    rw [map_mul, map_mul, map_mul, ha, ha']; field_simp
  have hpowInv : ∀ a θ, (θ = η ∨ θ = η⁻¹) → Eig ψ θ a → Inv ψ η (a ^ (2 * 3 ^ n)) := by
    intro a θ hθ ha
    refine ⟨fun x => ?_, a, ?_, dvd_pow_self _ (by positivity)⟩
    · have h1 : θ ^ (2 * 3 ^ n) = 1 := by
        rcases hθ with rfl | rfl
        · exact hη.pow_eq_one
        · rw [inv_pow, hη.pow_eq_one, inv_one]
      rw [map_pow, map_pow, map_pow, ha, mul_pow, h1, one_mul]
    · rcases hθ with rfl | rfl
      exacts [Or.inl ha, Or.inr ha]
  have hσD : ∀ z j, PowerSeries.coeff j (σP z) ∈ D1 V M := by
    intro z j
    change PowerSeries.coeff j (ms (σ z)) ∈ _
    rw [PowerSeries.coeff_map]; exact (PowerSeries.coeff j (σ z)).2
  have hcore : ∀ a, Eig ψ η a → ∃ C : ℕ, ∀ j i, (3 : k) ^ (C + (M + n + 1) * j + M * i) *
      PowerSeries.coeff i (PowerSeries.coeff j (σP a)) ∈ V := by
    intro a ha
    refine core h3 M n (fun i => σP (b i)) (fun i => σP (c' i)) (σP a) (fun i => hσD _ _) (fun j => hσD _ _) ?_
      (fun i j => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · have h1 := congr_arg ms hsum
      rw [map_sum, map_one] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun i _ => (map_mul ms _ _).symm
    · rw [← map_mul]; exact hinvG _ (hprodInv _ _ (hb i) (hc' j))
    · rw [← map_pow]; exact hinvG _ (hpowInv _ η (Or.inl rfl) (hb i))
    · rw [← map_pow]; exact hinvG _ (hpowInv _ η⁻¹ (Or.inr rfl) (hc' i))
    · rw [← map_mul]; exact hinvG _ (hprodInv _ _ ha (hc' i))
  -- restriction to the second branch
  obtain ⟨ev, hevC, hevX, hevc⟩ := exists_evY (PowerSeries.X ^ 2 * J) ((dvd_pow_self _ two_ne_zero).mul_right J)
  have hev0 : ∀ F, PowerSeries.constantCoeff (ev F) = PowerSeries.constantCoeff (PowerSeries.constantCoeff F) := by
    intro F
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hevc]
    simp
  have hevφ : ev.comp φ = χ2.comp ρ := by
    refine etale_unique (R := MvPolynomial (Fin 2) k) _ _ (fun p => ?_) (fun r => ?_)
    · rw [RingHom.comp_apply, RingHom.comp_apply, hφA, hρ, hχ2]
      have : ev.comp (qA k) = l2.comp u0 := by
        apply MvPolynomial.ringHom_ext
        · intro c
          rw [RingHom.comp_apply, RingHom.comp_apply, h2C, qA, MvPolynomial.eval₂Hom_C, CC, RingHom.comp_apply, hevC]
        · intro i
          rw [RingHom.comp_apply, RingHom.comp_apply, qA, MvPolynomial.eval₂Hom_X']
          fin_cases i
          · change ev (PowerSeries.C PowerSeries.X) = l2 (u0 (MvPolynomial.X 0)); rw [hevC, h2x]
          · change ev PowerSeries.X = l2 (u0 (MvPolynomial.X 1)); rw [hevX, h2y]
      exact RingHom.congr_fun this p
    · rw [RingHom.comp_apply, RingHom.comp_apply, hev0, hφ0]
      exact RingHom.congr_fun hκ (ρ r)
  have hevσ : ev.comp σP = (x2 0).1 := by
    refine etale_unique (R := R) _ _ (fun r => ?_) (fun z => ?_)
    · rw [RingHom.comp_apply, hσP, (x2 0).2]; exact RingHom.congr_fun hevφ r
    · rw [RingHom.comp_apply, hev0]
      have h1 : PowerSeries.constantCoeff (σP z) = ((PowerSeries.constantCoeff (σ z) : D1 V M) : PowerSeries k) := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact PowerSeries.coeff_map (D1 V M).subtype 0 (σ z)
      rw [h1, hσ0]
      have h2 := hx20 0 z
      rw [pow_zero] at h2
      exact (hx10 z).symm.trans h2
  have hgr : ∀ a, Eig ψ η a → GrV V (M + 2) ((x2 0).1 a) := by
    intro a ha
    rw [← hevσ]
    exact GrV_restrict J (fun i => by rw [hJi]; exact pow_mem (neg_mem (one_mem V)) i) ev hevc (σP a) (hcore a ha)
  -- the test function
  let _ : Algebra R (Localization.Away h) := ρ.toAlgebra
  let _ : Algebra R (PowerSeries k) := (χ2.comp ρ).toAlgebra
  let T0 := TensorProduct R (Localization.Away h) D.B
  let iL : Localization.Away h →+* T0 := (Algebra.TensorProduct.includeLeftRingHom)
  let xU : {x : D.B →+* T0 // ∀ r : R, x (algebraMap R D.B r) = iL (ρ r)} :=
    ⟨(Algebra.TensorProduct.includeRight : D.B →ₐ[R] T0).toRingHom, fun r => by
      change (1 : Localization.Away h) ⊗ₜ[R] (algebraMap R D.B r) = (ρ r) ⊗ₜ[R] (1 : D.B)
      rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]; rfl⟩
  let yU := (D.E T0 iL).symm xU
  let g : ℕ → (T0 →ₐ[R] PowerSeries k) := fun i => Algebra.TensorProduct.lift
    ({ χ2 with commutes' := fun r => rfl } : Localization.Away h →ₐ[R] PowerSeries k)
    ({ (x2 i).1 with commutes' := fun r => (x2 i).2 r } : D.B →ₐ[R] PowerSeries k) (fun _ _ => Commute.all _ _)
  have hg : ∀ i a b, g i (a ⊗ₜ[R] b) = χ2 a * (x2 i).1 b := fun i a b => Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have hgy : ∀ i z, g i (yU.1 z) = s2 (2 ^ i) z := by
    intro i
    have hcomp : (g i).toRingHom.comp iL = χ2 := RingHom.ext fun a => by
      change g i (a ⊗ₜ[R] (1 : D.B)) = _; rw [hg, map_one, mul_one]
    let y' : {y : Bc →+* PowerSeries k // ∀ r : H, y (algebraMap H Bc r) = ((g i).toRingHom.comp iL) (algebraMap H _ r)} :=
      ⟨(g i).toRingHom.comp yU.1, fun r => congr_arg (g i) (yU.2 r)⟩
    have h1 := D.nat _ _ iL (g i).toRingHom yU y' (fun _ => rfl)
    have h2 : D.E _ χ2 ⟨y'.1, fun r => by rw [y'.2, hcomp]⟩ = x2 i := by
      apply Subtype.ext; apply RingHom.ext; intro z
      rw [← hφeq _ _ _ hcomp y' _ (fun _ => rfl) z, h1]
      have h4 : (D.E T0 iL yU) = xU := (D.E T0 iL).apply_symm_apply xU
      rw [h4]
      change g i ((1 : Localization.Away h) ⊗ₜ[R] z) = _
      rw [hg, map_one, one_mul]
    have h5 := (D.E _ χ2).injective h2
    intro z
    exact RingHom.congr_fun (congr_arg Subtype.val h5) z
  have hall : ∀ t : T0, GrV V (M + 2) (∑ i ∈ Finset.range (2 * 3 ^ n), PowerSeries.C (η⁻¹ ^ i) * g i t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero, Finset.sum_const_zero]; exact ⟨0, fun i => by simp⟩
    | add a b ha hb => simp only [map_add, mul_add, Finset.sum_add_distrib]; exact ha.add hb
    | tmul a b0 =>
      have h1 : ∑ i ∈ Finset.range (2 * 3 ^ n), PowerSeries.C (η⁻¹ ^ i) * g i (a ⊗ₜ[R] b0) =
          χ2 a * (x2 0).1 (∑ i ∈ Finset.range (2 * 3 ^ n), algebraMap k D.B (η⁻¹ ^ i) * (ψ ^ i) b0) := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h2 : (x2 0).1 (algebraMap k D.B (η⁻¹ ^ i)) = PowerSeries.C (η⁻¹ ^ i) := by
          refine ((x2 0).2 (algebraMap k R (η⁻¹ ^ i))).trans ?_
          change χ2 (ρ (algebraMap (MvPolynomial (Fin 2) k) R (MvPolynomial.C (η⁻¹ ^ i)))) = _
          rw [hρ, hχ2, h2C]
        rw [hg, map_mul, h2, ← hx2ψ]; ring
      rw [h1]
      exact (GrV.of_D1 (Nat.le_add_right M 2) (hM2' a)).mul (hgr _ (eig_avg hLV hη.pow_eq_one b0))
  have hfin := hall (yU.1 β)
  simp only [hgy] at hfin
  rw [hβ] at hfin
  exact root_growth h3 n c hc hc0 (M + 2) (by omega) hfin

end FinalB
section TowerFacts

open TensorProduct

private noncomputable def secFromGammaHom {R : Type u} [CommRing R]
    (n : ℕ) (γ : A_cov.{u} n →+* R) (m : ZMod (3 ^ (n + 1))) : B_cov.{u} n →+* R where
  toFun := fun f => γ (valB.{u} n f m)
  map_one' := by simp
  map_mul' := fun _ _ => by simp
  map_zero' := by simp
  map_add' := fun _ _ => by simp

private noncomputable def secFromGamma {R : Type u} [CommRing R] (φ : H_S.{u} →+* R)
    (n : ℕ) (γ : A_cov.{u} n →+* R) (hγ : γ.comp (algebraMap H_S.{u} (A_cov.{u} n)) = φ)
    (m : ZMod (3 ^ (n + 1))) :
    OMA.S_mo_230432.Sections (F_tower.{u}.cover n) (Spec.map (CommRingCat.ofHom φ)) :=
  ⟨Spec.map (CommRingCat.ofHom (secFromGammaHom n γ m)), by
    change Spec.map (CommRingCat.ofHom (secFromGammaHom n γ m)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap H_S.{u} (B_cov.{u} n))) =
      Spec.map (CommRingCat.ofHom φ)
    rw [← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    exact RingHom.congr_fun hγ r⟩

private lemma secFromGamma_sum {K : Type u} [CommRing K] (φ : H_S.{u} →+* K)
    (n : ℕ) (γ : A_cov.{u} n →+* K) (hγ : γ.comp (algebraMap H_S.{u} (A_cov.{u} n)) = φ)
    (m₁ m₂ : ZMod (3 ^ (n + 1))) :
    F_tower.{u}.sum n (Spec.map (CommRingCat.ofHom φ))
      (secFromGamma φ n γ hγ m₁) (secFromGamma φ n γ hγ m₂) =
      secFromGamma φ n γ hγ (m₁ + m₂) := by
  let _ : Algebra H_S.{u} K := φ.toAlgebra
  let γA : A_cov.{u} n →ₐ[H_S.{u}] K := { γ with commutes' := fun r => RingHom.congr_fun hγ r }
  let evB : ZMod (3 ^ (n + 1)) → (B_cov.{u} n →ₐ[H_S.{u}] K) := fun m =>
    { secFromGammaHom n γ m with commutes' := fun r => RingHom.congr_fun hγ r }
  let isoK : K ≃+* Γ(OMA.S_mo_230432.Base K, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv
  apply Subtype.ext
  apply (ΓSpec.adjunction.homEquiv _ _).symm.injective
  apply Opposite.unop_injective
  apply CommRingCat.hom_ext
  apply RingHom.ext; intro f
  change ringHomOfMor (F_tower_sum n (Spec.map (CommRingCat.ofHom φ))
    (secFromGamma φ n γ hγ m₁) (secFromGamma φ n γ hγ m₂)).val f =
    ringHomOfMor (Spec.map (CommRingCat.ofHom (secFromGammaHom n γ (m₁ + m₂)))) f
  rw [ringHomOfMor_F_tower_sum]
  conv_rhs => rw [ringHomOfMor_specMap]
  let _ : Algebra H_S.{u} Γ(OMA.S_mo_230432.Base K, ⊤) :=
    (ringHomOfMor (Spec.map (CommRingCat.ofHom φ))).toAlgebra
  have hlift_eq : ∀ w : B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n,
      Algebra.TensorProduct.lift (algHomOfSec n (Spec.map (CommRingCat.ofHom φ)) (secFromGamma φ n γ hγ m₁))
        (algHomOfSec n (Spec.map (CommRingCat.ofHom φ)) (secFromGamma φ n γ hγ m₂))
        (fun _ _ => Commute.all _ _) w =
      isoK (Algebra.TensorProduct.lift (evB m₁) (evB m₂) (fun _ _ => Commute.all _ _) w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w₁ w₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | tmul f₁ f₂ =>
      simp only [Algebra.TensorProduct.lift_tmul, map_mul]
      change ringHomOfMor (Spec.map (CommRingCat.ofHom (secFromGammaHom n γ m₁))) f₁ *
        ringHomOfMor (Spec.map (CommRingCat.ofHom (secFromGammaHom n γ m₂))) f₂ = _
      rw [ringHomOfMor_specMap, ringHomOfMor_specMap]; rfl
  change _ = isoK (evB (m₁ + m₂) f)
  rw [hlift_eq (comulB.{u} n f)]
  congr 1
  let θ : (ZMod (3 ^ (n + 1)) × ZMod (3 ^ (n + 1)) → A_cov.{u} n) →ₐ[H_S.{u}] K :=
    γA.comp (Pi.evalAlgHom H_S.{u} _ (m₁, m₂))
  have hθ : ∀ z : A_cov.{u} n ⊗[H_S.{u}] (B_cov.{u} n ⊗[H_S.{u}] B_cov.{u} n),
      θ (betaEquiv.{u} n z) =
        Algebra.TensorProduct.lift γA
          (Algebra.TensorProduct.lift (evB m₁) (evB m₂) (fun _ _ => Commute.all _ _))
          (fun _ _ => Commute.all _ _) z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | tmul a w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w₁ w₂ ih₁ ih₂ => rw [TensorProduct.tmul_add, map_add, map_add, map_add, ih₁, ih₂]
      | tmul f₁ f₂ =>
        simp only [θ, AlgHom.comp_apply, Pi.evalAlgHom_apply, betaEquiv_tmul, map_mul,
          Algebra.TensorProduct.lift_tmul]
        exact mul_assoc _ _ _
  have hspec := hθ ((1 : A_cov.{u} n) ⊗ₜ[H_S.{u}] comulB.{u} n f)
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul] at hspec
  rw [← hspec]
  change γ (betaEquiv.{u} n ((1 : A_cov.{u} n) ⊗ₜ[H_S.{u}] comulB.{u} n f) (m₁, m₂)) =
    γ (valB.{u} n f (m₁ + m₂))
  rw [betaEquiv_comulB]

private lemma secFromGamma_bijective {K : Type u} [Field K] (φ : H_S.{u} →+* K)
    (n : ℕ) (γ : A_cov.{u} n →+* K)
    (hγ : γ.comp (algebraMap H_S.{u} (A_cov.{u} n)) = φ) :
    Function.Bijective (secFromGamma φ n γ hγ) := by
  let _ : Algebra H_S.{u} K := φ.toAlgebra
  let γA : A_cov.{u} n →ₐ[H_S.{u}] K :=
    { γ with commutes' := fun r => RingHom.congr_fun hγ r }
  let evB : ZMod (3 ^ (n + 1)) → (B_cov.{u} n →ₐ[H_S.{u}] K) := fun m =>
    { secFromGammaHom n γ m with commutes' := fun r => RingHom.congr_fun hγ r }
  have hevB : Function.Bijective evB := by
    let ψof : (B_cov.{u} n →ₐ[H_S.{u}] K) → ((ZMod (3 ^ (n + 1)) → A_cov.{u} n) →ₐ[H_S.{u}] K) :=
      fun ψ => (Algebra.TensorProduct.lift γA ψ (fun _ _ => Commute.all _ _)).comp
        ((alphaEquiv.{u} n).symm.toAlgHom.restrictScalars H_S.{u})
    have hψof_val : ∀ (ψ : B_cov.{u} n →ₐ[H_S.{u}] K) (a : A_cov.{u} n) (f : B_cov.{u} n),
        ψof ψ (fun x => a * valB.{u} n f x) = γA a * ψ f := by
      intro ψ a f
      have h1 : (fun x => a * valB.{u} n f x) = alphaEquiv.{u} n (a ⊗ₜ[H_S.{u}] f) := by
        ext x; exact (alphaMap_tmul n a f x).symm
      dsimp [ψof]
      rw [h1, (alphaEquiv.{u} n).symm_apply_apply, Algebra.TensorProduct.lift_tmul]
    let eSingle : ZMod (3 ^ (n + 1)) → (ZMod (3 ^ (n + 1)) → A_cov.{u} n) :=
      fun m => Pi.single (M := fun _ : ZMod (3 ^ (n + 1)) => A_cov.{u} n) m (1 : A_cov.{u} n)
    constructor
    · intro m₁ m₂ hmeq
      have h1 : ψof (evB m₁) = γA.comp (Pi.evalAlgHom H_S.{u} _ m₁) := by
        apply AlgHom.ext
        intro h
        have heq := (alphaEquiv.{u} n).apply_symm_apply h
        rw [← heq]
        generalize (alphaEquiv.{u} n).symm h = w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add w₁ w₂ ih₁ ih₂ => simp [ih₁, ih₂]
        | tmul a f =>
          change ψof (evB m₁) (fun x => a * valB.{u} n f x) = γA (alphaMap.{u} n (a ⊗ₜ f) m₁)
          rw [hψof_val, alphaMap_tmul, map_mul]
          rfl
      have h2 : ψof (evB m₂) = γA.comp (Pi.evalAlgHom H_S.{u} _ m₂) := by
        apply AlgHom.ext
        intro h
        have heq := (alphaEquiv.{u} n).apply_symm_apply h
        rw [← heq]
        generalize (alphaEquiv.{u} n).symm h = w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add w₁ w₂ ih₁ ih₂ => simp [ih₁, ih₂]
        | tmul a f =>
          change ψof (evB m₂) (fun x => a * valB.{u} n f x) = γA (alphaMap.{u} n (a ⊗ₜ f) m₂)
          rw [hψof_val, alphaMap_tmul, map_mul]
          rfl
      have h12 : γA.comp (Pi.evalAlgHom H_S.{u} (fun _ : ZMod (3 ^ (n + 1)) => A_cov.{u} n) m₁) =
          γA.comp (Pi.evalAlgHom H_S.{u} (fun _ : ZMod (3 ^ (n + 1)) => A_cov.{u} n) m₂) := by
        rw [← h1, hmeq, h2]
      have hev := AlgHom.congr_fun h12 (eSingle m₁)
      change γA (eSingle m₁ m₁) = γA (eSingle m₁ m₂) at hev
      simp only [eSingle, Pi.single_eq_same, map_one] at hev
      by_contra hne
      rw [Pi.single_eq_of_ne (Ne.symm hne), map_zero] at hev
      exact one_ne_zero hev
    · intro ψ
      have hsum1 : ∑ m : ZMod (3 ^ (n + 1)), ψof ψ (eSingle m) = 1 := by
        rw [← map_sum]
        have hs : ∑ m : ZMod (3 ^ (n + 1)), eSingle m = 1 := by
          ext x; simp [eSingle, Finset.sum_apply, Pi.single_apply]
        rw [hs, map_one]
      have hidemp : ∀ m, ψof ψ (eSingle m) = 0 ∨ ψof ψ (eSingle m) = 1 := fun m => by
        have hm2 : eSingle m * eSingle m = eSingle m := by
          ext x; by_cases hx : x = m <;> simp [eSingle, hx]
        have hsq : ψof ψ (eSingle m) * ψof ψ (eSingle m) = ψof ψ (eSingle m) := by
          rw [← map_mul, hm2]
        have hfac : ψof ψ (eSingle m) * (ψof ψ (eSingle m) - 1) = 0 := by
          linear_combination hsq
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      have hex : ∃ m : ZMod (3 ^ (n + 1)), ψof ψ (eSingle m) = 1 := by
        by_contra hnone; push Not at hnone
        have hall0 : ∀ m, ψof ψ (eSingle m) = 0 := fun m =>
          (hidemp m).resolve_right (hnone m)
        rw [Finset.sum_congr rfl (fun m _ => hall0 m), Finset.sum_const_zero] at hsum1
        exact zero_ne_one hsum1
      obtain ⟨m, hm⟩ := hex
      refine ⟨m, ?_⟩
      apply AlgHom.ext
      intro f
      have hmul : valB.{u} n f * eSingle m = (fun x => valB.{u} n f m * eSingle m x) := by
        ext x
        by_cases hx : x = m
        · subst hx; simp [eSingle]
        · simp [eSingle, hx]
      have h1 : ψ f = ψof ψ (valB.{u} n f) := by
        have h := hψof_val ψ 1 f
        simpa using h.symm
      have h2 : ψof ψ (fun x => valB.{u} n f m * eSingle m x) =
          γA (valB.{u} n f m) * ψof ψ (eSingle m) := by
        have hconst : (fun x => valB.{u} n f m * eSingle m x) =
            (fun _ => valB.{u} n f m) * eSingle m := by
          ext x; rfl
        rw [hconst, map_mul]
        congr 1
        have hv := hψof_val ψ (valB.{u} n f m) 1
        simpa using hv
      calc evB m f = γA (valB.{u} n f m) * ψof ψ (eSingle m) := by rw [hm, mul_one]; rfl
        _ = ψof ψ (valB.{u} n f * eSingle m) := by rw [hmul, h2]
        _ = ψ f := by rw [map_mul, ← h1, hm, mul_one]
  let toAlg : OMA.S_mo_230432.Sections (F_tower.{u}.cover n)
      (Spec.map (CommRingCat.ofHom φ)) → (B_cov.{u} n →ₐ[H_S.{u}] K) :=
    fun s =>
      { (Spec.fullyFaithful.preimage s.val).unop.hom with
        commutes' := fun r => by
          have h := Spec.fullyFaithful.preimage_map
            (f := (CommRingCat.ofHom (algebraMap H_S.{u} (B_cov.{u} n))).op)
          have hs : s.val ≫ Scheme.Spec.map
              (CommRingCat.ofHom (algebraMap H_S.{u} (B_cov.{u} n))).op =
              Spec.map (CommRingCat.ofHom φ) := s.property
          have hcomp : Spec.fullyFaithful.preimage
              (s.val ≫ Scheme.Spec.map
                (CommRingCat.ofHom (algebraMap H_S.{u} (B_cov.{u} n))).op) =
              Spec.fullyFaithful.preimage (Spec.map (CommRingCat.ofHom φ)) :=
            congr_arg _ hs
          have hφ : Spec.fullyFaithful.preimage (Spec.map (CommRingCat.ofHom φ)) =
              (CommRingCat.ofHom φ).op := by
            change Spec.fullyFaithful.preimage (Scheme.Spec.map (CommRingCat.ofHom φ).op) = _
            exact Spec.fullyFaithful.preimage_map _
          rw [Spec.fullyFaithful.preimage_comp, h, hφ] at hcomp
          exact congr_arg (fun g : (CommRingCat.of H_S.{u} ⟶ CommRingCat.of K)ᵒᵖ =>
            g.unop.hom r) hcomp }
  have htoAlg_spec : ∀ s, Spec.map (CommRingCat.ofHom (toAlg s).toRingHom) = s.val := by
    intro s
    change Scheme.Spec.map (Spec.fullyFaithful.preimage s.val) = s.val
    exact Spec.fullyFaithful.map_preimage s.val
  have htoAlg_sec : ∀ m, toAlg (secFromGamma φ n γ hγ m) = evB m := by
    intro m
    apply AlgHom.ext; intro f
    have h := Spec.fullyFaithful.preimage_map (f := (CommRingCat.ofHom (evB m).toRingHom).op)
    exact congr_arg (fun g : (CommRingCat.of (B_cov.{u} n) ⟶ CommRingCat.of K)ᵒᵖ =>
      g.unop.hom f) h
  constructor
  · intro m₁ m₂ hmeq
    apply hevB.1
    rw [← htoAlg_sec m₁, ← htoAlg_sec m₂, hmeq]
  · intro s
    obtain ⟨m, hm⟩ := hevB.2 (toAlg s)
    refine ⟨m, ?_⟩
    apply Subtype.ext
    have h1 : (secFromGamma φ n γ hγ m).val = Spec.map (CommRingCat.ofHom (evB m).toRingHom) := rfl
    rw [h1, hm]
    exact htoAlg_spec s

private def dblT (n : ℕ) (T : Type u) [CommRing T] (y y' : B_cov.{u} n →+* T) : Prop :=
  ∃ (γ : A_cov.{u} n →+* T) (m : ZMod (3 ^ (n + 1))), y = secFromGammaHom n γ m ∧ y' = secFromGammaHom n γ (m + m)

private noncomputable def mkGam {T : Type u} [CommRing T] (n : ℕ) (e : P2H.{u} →+* T) (he : e (hP.{u} n) = 1) :
    A_cov.{u} n →+* T :=
  Ideal.Quotient.lift (I_cov.{u} n) (e.comp (S_alg.{u} n).val.toRingHom) (by
    intro x hx
    have hle : I_cov.{u} n ≤ RingHom.ker (e.comp (S_alg.{u} n).val.toRingHom) := by
      rw [I_cov, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
      exact he
    exact RingHom.mem_ker.mp (hle hx))

private lemma mkGam_mkA {T : Type u} [CommRing T] (n : ℕ) (e : P2H.{u} →+* T) (he : e (hP.{u} n) = 1) (x : S_alg.{u} n) :
    mkGam n e he (mkA.{u} n x) = e x.1 := rfl

private lemma mkGam_alg {T : Type u} [CommRing T] (n : ℕ) (e : P2H.{u} →+* T) (he : e (hP.{u} n) = 1) (r : H_S.{u}) :
    mkGam n e he (algebraMap H_S.{u} (A_cov.{u} n) r) = e (MvPolynomial.C r) := rfl

private lemma exists_root_one_add_X (n : ℕ) : ∃ c : PowerSeries K5.{u}, c ^ (3 ^ n) = 1 + PowerSeries.X ∧
    PowerSeries.constantCoeff c = 1 := by
  have hH : HenselianRing (PowerSeries K5.{u}) (Ideal.span {PowerSeries.X}) := inferInstance
  have hu : IsUnit ((3 ^ n : ℕ) : PowerSeries K5.{u}) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_natCast]
    exact (Nat.cast_ne_zero.mpr (by positivity)).isUnit
  obtain ⟨c, hc, hc1⟩ := hH.is_henselian (Polynomial.X ^ (3 ^ n) - Polynomial.C (1 + PowerSeries.X))
    (Polynomial.monic_X_pow_sub_C _ (by positivity)) 1 (by
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_pow]
      rw [Ideal.mem_span_singleton]; exact ⟨-1, by ring⟩) (by
      simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, Polynomial.eval_C]
      exact hu.map _)
  refine ⟨c, ?_, ?_⟩
  · rw [Polynomial.IsRoot.def] at hc
    simpa [sub_eq_zero] using hc
  · rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, map_one, sub_eq_zero] at hc1
    exact hc1

private lemma exists_eta (n : ℕ) : ∃ η : K5.{u}, IsPrimitiveRoot η (2 * 3 ^ n) ∧ η ^ 2 = zeta.{u} n := by
  have hz : orderOf (zeta.{u} n) = 3 ^ n := by
    have h1 := orderOf_dvd_of_pow_eq_one (zeta_pow_three_pow.{u} n)
    by_contra hne
    exact zeta_pow_ne_one n _ (Nat.pos_of_dvd_of_pos h1 (by positivity))
      (lt_of_le_of_ne (Nat.le_of_dvd (by positivity) h1) hne) (pow_orderOf_eq_one _)
  have key : ∀ η : K5.{u}, η ^ 2 = zeta.{u} n → orderOf η = 3 ^ n ∨ orderOf η = 2 * 3 ^ n := by
    intro η hη
    have hd : 3 ^ n ∣ orderOf η := by rw [← hz, ← hη]; exact orderOf_pow_dvd 2
    have hu : orderOf η ∣ 2 * 3 ^ n := by
      rw [orderOf_dvd_iff_pow_eq_one, pow_mul, hη, zeta_pow_three_pow]
    obtain ⟨c, hc⟩ := hd
    rw [hc, mul_comm] at hu
    have hc2 : c ∣ 2 := Nat.dvd_of_mul_dvd_mul_right (pow_pos (by norm_num) n) hu
    rcases (Nat.dvd_prime Nat.prime_two).mp hc2 with h | h
    · left; rw [hc, h, mul_one]
    · right; rw [hc, h, mul_comm]
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (zeta.{u} n) (show 0 < 2 by norm_num)
  rcases key η hη with h | h
  · have h2 : (-η) ^ 2 = zeta.{u} n := by rw [neg_sq, hη]
    rcases key (-η) h2 with h' | h'
    · exfalso
      have h3 : (-η) ^ (3 ^ n) = 1 := by rw [← h']; exact pow_orderOf_eq_one _
      have h4 : η ^ (3 ^ n) = 1 := by rw [← h]; exact pow_orderOf_eq_one _
      rw [Odd.neg_pow (Odd.pow (by decide)), h4] at h3
      have : (2 : K5.{u}) = 0 := by linear_combination -h3
      exact two_ne_zero_K5 this
    · exact ⟨-η, h' ▸ IsPrimitiveRoot.orderOf _, h2⟩
  · exact ⟨η, h ▸ IsPrimitiveRoot.orderOf _, hη⟩

private lemma toL_eval0 (z : H_S.{u}) : (toL1.{u} z).eval 0 = PowerSeries.constantCoeff (toL2 z) := by
  have hrs : Function.Surjective (Ideal.Quotient.mk I_S.{u}) := Ideal.Quotient.mk_surjective
  obtain ⟨p, hp⟩ := hrs (r_S z)
  have h1 : toL1.{u} z = aToL1 p := by change rToL1 (r_S z) = _; rw [← hp]; simp [rToL1]
  have h2 : toL2.{u} z = aToL2 p := by change rToL2 (r_S z) = _; rw [← hp]; simp [rToL2]
  rw [h1, h2]
  have : (Polynomial.evalRingHom (0 : K5.{u})).comp aToL1 = (PowerSeries.constantCoeff (R := K5.{u})).comp aToL2 := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [aToL1_C, aToL2_C]
    · intro i
      fin_cases i
      · change Polynomial.eval 0 (aToL1 xA) = PowerSeries.constantCoeff (aToL2 xA); rw [aToL1_x, aToL2_x]; simp
      · change Polynomial.eval 0 (aToL1 yA) = PowerSeries.constantCoeff (aToL2 yA); rw [aToL1_y, aToL2_y]; simp
  exact RingHom.congr_fun this p

private lemma toL2_surj (z : H_S.{u}) : ∃ p, toL2.{u} z = toL2 (u0_S p) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := I_S.{u}) (r_S z)
  refine ⟨p, ?_⟩
  rw [toL2_u0]; change rToL2 (r_S z) = _; rw [← hp]; simp [rToL2]

private theorem tower_level (n : ℕ) : ∃ (s1 : ZMod (3 ^ (n + 1)) → B_cov.{u} n →+* (K5.{u})[X])
    (s2 : ZMod (3 ^ (n + 1)) → B_cov.{u} n →+* PowerSeries K5.{u}) (β : B_cov.{u} n) (η : K5.{u}) (c : PowerSeries K5.{u}),
        (∀ m r, s1 m (algebraMap H_S.{u} (B_cov.{u} n) r) = toL1 r) ∧ (∀ m r, s2 m (algebraMap H_S.{u} (B_cov.{u} n) r) = toL2 r) ∧
        (∀ (T : Type u) [CommRing T] (g : (K5.{u})[X] →+* T) m, dblT n T (g.comp (s1 m)) (g.comp (s1 (m + m)))) ∧
        (∀ m, dblT n _ (s2 m) (s2 (m + m))) ∧
        (∀ m z, (s1 m z).eval 0 = PowerSeries.constantCoeff (s2 m z)) ∧
        (∀ m m', (∀ z, (s1 m z).eval 0 = (s1 m' z).eval 0) → m = m') ∧
        (∀ y : B_cov.{u} n →+* K5.{u}, (∀ r : H_S.{u}, y (algebraMap H_S.{u} (B_cov.{u} n) r) = (toL1 r).eval 0) →
          ∃ m, ∀ z, y z = (s1 m z).eval 0) ∧
        IsPrimitiveRoot η (2 * 3 ^ n) ∧ c ^ (3 ^ n) = 1 + PowerSeries.X ∧ PowerSeries.constantCoeff c = 1 ∧
        ∑ i ∈ Finset.range (2 * 3 ^ n), PowerSeries.C (η⁻¹ ^ i) * s2 (2 ^ i) β = PowerSeries.X ^ 2 * c := by
  classical
  obtain ⟨η, hη, hη2⟩ := exists_eta.{u} n
  obtain ⟨c, hc, hc0⟩ := exists_root_one_add_X.{u} n
  let e1 : P2H.{u} →+* (K5.{u})[X] := (MvPolynomial.eval₂Hom (RingHom.id _) ![1, 0]).comp mapL1.{u}
  let e2 : P2H.{u} →+* PowerSeries K5.{u} :=
    (MvPolynomial.eval₂Hom (RingHom.id _) ![c * qq0 n, c * PowerSeries.X ^ 2]).comp mapL2.{u}
  have he1 : e1 (hP.{u} n) = 1 := by
    change MvPolynomial.eval₂Hom (RingHom.id _) ![1, 0] (mapL1 (hP n)) = 1
    rw [mapL1_hP, map_pow]; simp
  have hetac : MvPolynomial.eval₂Hom (RingHom.id _) ![c * qq0.{u} n, c * PowerSeries.X ^ 2] (etaL2 n) = c := by
    simp only [etaL2, map_add, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.id_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination c * pp_qq.{u} n
  have he2 : e2 (hP.{u} n) = 1 := by
    change MvPolynomial.eval₂Hom (RingHom.id _) ![c * qq0 n, c * PowerSeries.X ^ 2] (mapL2 (hP n)) = 1
    rw [mapL2_hP, map_mul, map_pow, hetac, hc, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
    linear_combination J2_mul.{u}
  let γ1 := mkGam n e1 he1
  let γ2 := mkGam n e2 he2
  have hγ1 : ∀ r, γ1 (algebraMap H_S.{u} (A_cov.{u} n) r) = toL1 r := fun r => by
    change e1 (MvPolynomial.C r) = _
    change MvPolynomial.eval₂Hom (RingHom.id _) ![1, 0] (mapL1 (MvPolynomial.C r)) = _
    rw [mapL1_C, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
  have hγ2 : ∀ r, γ2 (algebraMap H_S.{u} (A_cov.{u} n) r) = toL2 r := fun r => by
    change MvPolynomial.eval₂Hom (RingHom.id _) ![c * qq0 n, c * PowerSeries.X ^ 2] (mapL2 (MvPolynomial.C r)) = _
    rw [mapL2_C, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
  let ev0 : (K5.{u})[X] →+* K5.{u} := Polynomial.evalRingHom 0
  have hγ0 : ∀ x, ev0 (γ1 x) = PowerSeries.constantCoeff (γ2 x) := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change ev0 (e1 x.1) = PowerSeries.constantCoeff (e2 x.1)
    have : ev0.comp e1 = (PowerSeries.constantCoeff (R := K5.{u})).comp e2 := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change ev0 (γ1 (algebraMap H_S.{u} (A_cov.{u} n) r)) = PowerSeries.constantCoeff (γ2 (algebraMap H_S.{u} (A_cov.{u} n) r))
        rw [hγ1, hγ2]; exact toL_eval0 r
      · intro i
        fin_cases i <;> simp [e1, e2, mapL1, mapL2, ev0, qq0, hc0, tPS]
    exact RingHom.congr_fun this x.1
  let φ0 : H_S.{u} →+* K5.{u} := ev0.comp toL1
  have hbij := secFromGamma_bijective φ0 n (ev0.comp γ1) (RingHom.ext fun r => congr_arg ev0 (hγ1 r))
  let z := mkA.{u} n (w1S.{u} n)
  have hz : γ2 z = PowerSeries.X ^ 2 * c := by
    change MvPolynomial.eval₂Hom (RingHom.id _) ![c * qq0 n, c * PowerSeries.X ^ 2] (mapL2 (w1P n)) = _
    rw [mapL2_w1P, map_mul, hetac, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
  refine ⟨fun m => secFromGammaHom n γ1 m, fun m => secFromGammaHom n γ2 m, projB n (Pi.single 1 z), η, c, fun m r => hγ1 r,
    fun m r => hγ2 r, fun T _ g m => ⟨g.comp γ1, m, rfl, rfl⟩, fun m => ⟨γ2, m, rfl, rfl⟩, fun m z => hγ0 _, ?_, ?_, hη, hc, hc0, ?_⟩
  · intro m m' h
    apply hbij.1
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom (secFromGammaHom n (ev0.comp γ1) m)) = Spec.map (CommRingCat.ofHom (secFromGammaHom n (ev0.comp γ1) m'))
    rw [show secFromGammaHom n (ev0.comp γ1) m = secFromGammaHom n (ev0.comp γ1) m' from RingHom.ext h]
  · intro y hy
    obtain ⟨m, hm⟩ := hbij.2 ⟨Spec.map (CommRingCat.ofHom y), by
      change Spec.map (CommRingCat.ofHom y) ≫ Spec.map (CommRingCat.ofHom (algebraMap H_S.{u} (B_cov.{u} n))) = _
      rw [← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; exact RingHom.ext hy⟩
    refine ⟨m, fun w => ?_⟩
    have h1 := congr_arg Subtype.val hm
    change Spec.map (CommRingCat.ofHom (secFromGammaHom n (ev0.comp γ1) m)) = Spec.map (CommRingCat.ofHom y) at h1
    have h2 := Spec.map_injective h1
    exact (RingHom.congr_fun (congr_arg CommRingCat.Hom.hom h2) w).symm
  · have h4 : ∀ (a i : ℕ), a < 3 ^ n → i < 2 * 3 ^ n →
        (((fourUnit n)⁻¹ ^ a : (ZMod (3 ^ (n + 1)))ˣ) : ZMod (3 ^ (n + 1))) * 2 ^ i = 1 → i = 2 * a := by
      intro a i ha hi h
      have h1 : (2 : ZMod (3 ^ (n + 1))) ^ i = 2 ^ (2 * a) := by
        have h2 : (((fourUnit n) ^ a : (ZMod (3 ^ (n + 1)))ˣ) : ZMod (3 ^ (n + 1))) = 2 ^ (2 * a) := by
          rw [Units.val_pow_eq_pow_val, fourUnit_val, pow_mul]; norm_num
        rw [← h2]
        have h3 : (((fourUnit n) ^ a : (ZMod (3 ^ (n + 1)))ˣ) : ZMod (3 ^ (n + 1))) *
            (((fourUnit n)⁻¹ ^ a : (ZMod (3 ^ (n + 1)))ˣ) : ZMod (3 ^ (n + 1))) = 1 := by
          rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
        linear_combination (((fourUnit n) ^ a : (ZMod (3 ^ (n + 1)))ˣ) : ZMod (3 ^ (n + 1))) * h - 2 ^ i * h3
      exact pow_injOn_Iio_orderOf (by rw [order_two]; exact hi) (by rw [order_two]; simp; omega) h1
    have h5 : ∀ a, (((fourUnit n)⁻¹ ^ a : (ZMod (3 ^ (n + 1)))ˣ) : ZMod (3 ^ (n + 1))) * 2 ^ (2 * a) = 1 := by
      intro a
      have h2 : (((fourUnit n) ^ a : (ZMod (3 ^ (n + 1)))ˣ) : ZMod (3 ^ (n + 1))) = 2 ^ (2 * a) := by
        rw [Units.val_pow_eq_pow_val, fourUnit_val, pow_mul]; norm_num
      rw [← h2, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one]
    have hs : ∀ i, secFromGammaHom n γ2 (2 ^ i) (projB n (Pi.single 1 z)) = toL2 (invThreePowH n) *
        ∑ a : Fin (3 ^ n), if (((fourUnit n)⁻¹ ^ (a : ℕ) : (ZMod (3 ^ (n + 1)))ˣ) : ZMod (3 ^ (n + 1))) * 2 ^ i = 1 then
          PowerSeries.C (zeta.{u} n ^ (a : ℕ)) * (PowerSeries.X ^ 2 * c) else 0 := by
      intro i
      change γ2 (valB n (projB n (Pi.single 1 z)) (2 ^ i)) = _
      rw [valB_projB, Algebra.smul_def, map_mul, hγ2, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.single_apply]
      split_ifs with h
      · rw [sigmaA_pow_w1, Algebra.smul_def, map_mul, hγ2, map_pow, toL2_kToH, ← map_pow]
        exact congr_arg _ hz
      · rw [map_zero, map_zero]
    have h6 : ∑ i ∈ Finset.range (2 * 3 ^ n), PowerSeries.C (η⁻¹ ^ i) * secFromGammaHom n γ2 (2 ^ i) (projB n (Pi.single 1 z)) =
        toL2 (invThreePowH n) * ∑ a : Fin (3 ^ n), ∑ i ∈ Finset.range (2 * 3 ^ n),
          if (((fourUnit n)⁻¹ ^ (a : ℕ) : (ZMod (3 ^ (n + 1)))ˣ) : ZMod (3 ^ (n + 1))) * 2 ^ i = 1 then
            PowerSeries.C (η⁻¹ ^ i) * (PowerSeries.C (zeta.{u} n ^ (a : ℕ)) * (PowerSeries.X ^ 2 * c)) else 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    rw [h6]
    have h7 : ∀ a : Fin (3 ^ n), (∑ i ∈ Finset.range (2 * 3 ^ n),
          if (((fourUnit n)⁻¹ ^ (a : ℕ) : (ZMod (3 ^ (n + 1)))ˣ) : ZMod (3 ^ (n + 1))) * 2 ^ i = 1 then
            PowerSeries.C (η⁻¹ ^ i) * (PowerSeries.C (zeta.{u} n ^ (a : ℕ)) * (PowerSeries.X ^ 2 * c)) else 0) =
          PowerSeries.X ^ 2 * c := by
      intro a
      rw [Finset.sum_eq_single (2 * (a : ℕ))]
      · rw [if_pos (h5 _), ← mul_assoc, ← map_mul, ← hη2, ← pow_mul, ← mul_pow,
          inv_mul_cancel₀ (hη.ne_zero (by positivity)), one_pow, map_one, one_mul]
      · intro i hi hne
        rw [if_neg fun h => hne (h4 a i a.2 (Finset.mem_range.mp hi) h)]
      · intro h; exact absurd (Finset.mem_range.mpr (by have := a.2; omega)) h
    rw [Finset.sum_congr rfl fun a _ => h7 a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    have h8 := congr_arg toL2.{u} (invThreePowH_mul.{u} n)
    rw [map_mul, map_natCast, map_one] at h8
    rw [h8, one_mul]

end TowerFacts
section TowerPullback

open CategoryTheory.Limits

private noncomputable abbrev pullCover {Y U : Scheme.{u}} (f : Y ⟶ U)
    (G : OMA.S_mo_230432.Tower U) (i : ℕ) : Over Y :=
  Over.mk (pullback.snd (G.cover i).hom f)

private noncomputable def pullSectionsEquiv {Y U T : Scheme.{u}} (f : Y ⟶ U)
    (G : OMA.S_mo_230432.Tower U) (i : ℕ) (t : T ⟶ Y) :
    OMA.S_mo_230432.Sections (pullCover f G i) t ≃
      OMA.S_mo_230432.Sections (G.cover i) (t ≫ f) where
  toFun s := ⟨s.val ≫ pullback.fst (G.cover i).hom f, by
    have hs : s.val ≫ pullback.snd (G.cover i).hom f = t := s.property
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs]⟩
  invFun x := ⟨pullback.lift x.val t x.property, pullback.lift_snd _ _ _⟩
  left_inv s := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · have hs : s.val ≫ pullback.snd (G.cover i).hom f = t := s.property
      rw [pullback.lift_snd]
      exact hs.symm
  right_inv x := by
    apply Subtype.ext
    exact pullback.lift_fst _ _ _

private lemma pullSectionsEquiv_restrict {Y U T T' : Scheme.{u}} (f : Y ⟶ U)
    (G : OMA.S_mo_230432.Tower U) (i : ℕ) {t : T ⟶ Y} (b : T' ⟶ T)
    (s : OMA.S_mo_230432.Sections (pullCover f G i) t) :
    pullSectionsEquiv f G i (b ≫ t) (OMA.S_mo_230432.restrict b s) =
      OMA.S_mo_230432.restrict b (pullSectionsEquiv f G i t s) :=
  Subtype.ext (by simp [pullSectionsEquiv, OMA.S_mo_230432.restrict, Category.assoc])

private noncomputable def pullTower_sum {Y U : Scheme.{u}} (f : Y ⟶ U)
    (G : OMA.S_mo_230432.Tower U) (i : ℕ) {T : Scheme.{u}} (t : T ⟶ Y)
    (x y : OMA.S_mo_230432.Sections (pullCover f G i) t) :
    OMA.S_mo_230432.Sections (pullCover f G i) t :=
  (pullSectionsEquiv f G i t).symm
    (G.sum i (t ≫ f) (pullSectionsEquiv f G i t x) (pullSectionsEquiv f G i t y))

private noncomputable def pullTower_down {Y U : Scheme.{u}} (f : Y ⟶ U)
    (G : OMA.S_mo_230432.Tower U) (i : ℕ) {T : Scheme.{u}} (t : T ⟶ Y)
    (x : OMA.S_mo_230432.Sections (pullCover f G (i + 1)) t) :
    OMA.S_mo_230432.Sections (pullCover f G i) t :=
  (pullSectionsEquiv f G i t).symm
    (G.down i (t ≫ f) (pullSectionsEquiv f G (i + 1) t x))

private noncomputable abbrev pullTower {Y U : Scheme.{u}} (f : Y ⟶ U)
    (G : OMA.S_mo_230432.Tower U) : OMA.S_mo_230432.Tower Y where
  cover := pullCover f G
  sum := pullTower_sum f G
  down := pullTower_down f G

private lemma pullSectionsEquiv_pullTower_sum {Y U T : Scheme.{u}} (f : Y ⟶ U)
    (G : OMA.S_mo_230432.Tower U) (i : ℕ) {t : T ⟶ Y}
    (x y : OMA.S_mo_230432.Sections ((pullTower f G).cover i) t) :
    pullSectionsEquiv f G i t ((pullTower f G).sum i t x y) =
      G.sum i (t ≫ f) (pullSectionsEquiv f G i t x) (pullSectionsEquiv f G i t y) :=
  (pullSectionsEquiv f G i t).apply_symm_apply _

private lemma pullSectionsEquiv_pullTower_down {Y U T : Scheme.{u}} (f : Y ⟶ U)
    (G : OMA.S_mo_230432.Tower U) (i : ℕ) {t : T ⟶ Y}
    (x : OMA.S_mo_230432.Sections ((pullTower f G).cover (i + 1)) t) :
    pullSectionsEquiv f G i t ((pullTower f G).down i t x) =
      G.down i (t ≫ f) (pullSectionsEquiv f G (i + 1) t x) :=
  (pullSectionsEquiv f G i t).apply_symm_apply _

private lemma comesFrom_pullTower {Y U : Scheme.{u}} (f : Y ⟶ U)
    (G : OMA.S_mo_230432.Tower U) :
    OMA.S_mo_230432.ComesFrom f (pullTower f G) G := by
  refine ⟨fun i {T} t => pullSectionsEquiv f G i t, ?_⟩
  intro i T t
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    exact pullSectionsEquiv_pullTower_sum f G i x y
  · intro x
    exact pullSectionsEquiv_pullTower_down f G i x
  · intro T' b x
    simp only [pullSectionsEquiv, OMA.S_mo_230432.restrict]
    exact Category.assoc b x.val _

private lemma localSystem_pullTower {Y U : Scheme.{u}} (f : Y ⟶ U)
    (G : OMA.S_mo_230432.Tower U) (ℓ : ℕ) (hG : OMA.S_mo_230432.LocalSystem ℓ G) :
    OMA.S_mo_230432.LocalSystem ℓ (pullTower f G) := by
  obtain ⟨hfe, hnat, hfib⟩ := hG
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨hfin, het⟩ := hfe i
    refine ⟨?_, ?_⟩
    · have := hfin
      show IsFinite (pullback.snd (G.cover i).hom f)
      infer_instance
    · have := het
      show Etale (pullback.snd (G.cover i).hom f)
      infer_instance
  · intro i T T' t a
    obtain ⟨hsumG, hdownG⟩ := hnat i (t ≫ f) a
    refine ⟨?_, ?_⟩
    · intro x y
      apply (pullSectionsEquiv f G i (a ≫ t)).injective
      rw [pullSectionsEquiv_restrict, pullSectionsEquiv_pullTower_sum,
        pullSectionsEquiv_pullTower_sum, pullSectionsEquiv_restrict,
        pullSectionsEquiv_restrict]
      exact hsumG _ _
    · intro x
      apply (pullSectionsEquiv f G i (a ≫ t)).injective
      rw [pullSectionsEquiv_restrict, pullSectionsEquiv_pullTower_down,
        pullSectionsEquiv_pullTower_down, pullSectionsEquiv_restrict]
      exact hdownG _
  · intro K _ _ t
    obtain ⟨r, b, hb⟩ := hfib K (t ≫ f)
    refine ⟨r, fun i => (pullSectionsEquiv f G i t).trans (b i), ?_⟩
    intro i
    obtain ⟨hs, hd⟩ := hb i
    refine ⟨?_, ?_⟩
    · intro x y
      change b i (pullSectionsEquiv f G i t ((pullTower f G).sum i t x y)) = _
      rw [pullSectionsEquiv_pullTower_sum]
      exact hs _ _
    · intro x j
      change b i (pullSectionsEquiv f G i t ((pullTower f G).down i t x)) j = _
      rw [pullSectionsEquiv_pullTower_down]
      exact hd _ _

private lemma comesFrom_pullTower_of_factor {X U0 U : Scheme.{u}} (a0 : X ⟶ U0)
    (ι : U0 ⟶ U) {F : OMA.S_mo_230432.Tower X} {G : OMA.S_mo_230432.Tower U}
    (h : OMA.S_mo_230432.ComesFrom (a0 ≫ ι) F G) :
    OMA.S_mo_230432.ComesFrom a0 F (pullTower ι G) := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun i {T} t => (e i t).trans (pullSectionsEquiv ι G i (t ≫ a0)).symm, ?_⟩
  intro i T t
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    apply (pullSectionsEquiv ι G i (t ≫ a0)).injective
    exact ((pullSectionsEquiv ι G i (t ≫ a0)).apply_symm_apply _).trans
      (((he i t).1 x y).trans
        ((congrArg₂ (G.sum i ((t ≫ a0) ≫ ι))
          ((pullSectionsEquiv ι G i (t ≫ a0)).apply_symm_apply _).symm
          ((pullSectionsEquiv ι G i (t ≫ a0)).apply_symm_apply _).symm).trans
          (pullSectionsEquiv_pullTower_sum ι G i _ _).symm))
  · intro x
    apply (pullSectionsEquiv ι G i (t ≫ a0)).injective
    exact ((pullSectionsEquiv ι G i (t ≫ a0)).apply_symm_apply _).trans
      (((he i t).2.1 x).trans
        ((congrArg (G.down i ((t ≫ a0) ≫ ι))
          ((pullSectionsEquiv ι G (i + 1) (t ≫ a0)).apply_symm_apply _).symm).trans
          (pullSectionsEquiv_pullTower_down ι G i _).symm))
  · intro T' b x
    have hnat := (he i t).2.2 b x
    apply pullback.hom_ext
    · calc (pullback.lift (e i (b ≫ t) (OMA.S_mo_230432.restrict b x)).val
            ((b ≫ t) ≫ a0) (e i (b ≫ t) (OMA.S_mo_230432.restrict b x)).property) ≫
          pullback.fst (G.cover i).hom ι
          = (e i (b ≫ t) (OMA.S_mo_230432.restrict b x)).val := pullback.lift_fst _ _ _
        _ = b ≫ (e i t x).val := hnat
        _ = b ≫ ((pullback.lift (e i t x).val (t ≫ a0) (e i t x).property) ≫
            pullback.fst (G.cover i).hom ι) :=
          congrArg (b ≫ ·) (pullback.lift_fst _ _ _).symm
        _ = (b ≫ pullback.lift (e i t x).val (t ≫ a0) (e i t x).property) ≫
            pullback.fst (G.cover i).hom ι := (Category.assoc _ _ _).symm
    · calc (pullback.lift (e i (b ≫ t) (OMA.S_mo_230432.restrict b x)).val
            ((b ≫ t) ≫ a0) (e i (b ≫ t) (OMA.S_mo_230432.restrict b x)).property) ≫
          pullback.snd (G.cover i).hom ι
          = (b ≫ t) ≫ a0 := pullback.lift_snd _ _ _
        _ = b ≫ (t ≫ a0) := Category.assoc _ _ _
        _ = b ≫ ((pullback.lift (e i t x).val (t ≫ a0) (e i t x).property) ≫
            pullback.snd (G.cover i).hom ι) :=
          congrArg (b ≫ ·) (pullback.lift_snd _ _ _).symm
        _ = (b ≫ pullback.lift (e i t x).val (t ≫ a0) (e i t x).property) ≫
            pullback.snd (G.cover i).hom ι := (Category.assoc _ _ _).symm


end TowerPullback
section Geometry

open OMA.S_mo_230432 CategoryTheory.Limits

/-- ring-theoretic form of one level of a local system on an affine base -/
private lemma level_ring {R : Type u} [CommRing R] (G : Tower (Base R)) (hG : LocalSystem 3 G) (n : ℕ) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B) (_ : Module.Finite R B) (ψ : B →ₐ[R] B)
      (Θ : ∀ (T : Type u) [CommRing T] (v : R →+* T), Sections (G.cover n) (Spec.map (CommRingCat.ofHom v)) ≃
        {x : B →+* T // ∀ r, x (algebraMap R B r) = v r}),
      (∀ (T T' : Type u) [CommRing T] [CommRing T'] (v : R →+* T) (g : T →+* T') s s',
        s'.val = Spec.map (CommRingCat.ofHom g) ≫ s.val → ∀ z, (Θ T' (g.comp v) s').1 z = g ((Θ T v s).1 z)) ∧
      ∀ (T : Type u) [CommRing T] (v : R →+* T) s z, (Θ T v (G.sum n _ s s)).1 z = (Θ T v s).1 (ψ z) := by
  obtain ⟨hfe, hnat, -⟩ := hG
  obtain ⟨hfin, het⟩ := hfe n
  let W : Scheme.{u} := (G.cover n).left
  let q : W ⟶ Base R := (G.cover n).hom
  have hfin' : IsFinite q := hfin
  have het' : Etale q := het
  have hW : IsAffine W := isAffine_of_isAffineHom q
  let j := W.isoSpec
  let f : CommRingCat.of R ⟶ Γ(W, ⊤) := Spec.preimage (j.inv ≫ q)
  have hf : Spec.map f = j.inv ≫ q := Spec.map_preimage _
  let _ : Algebra R Γ(W, ⊤) := f.hom.toAlgebra
  have h1 : Module.Finite R Γ(W, ⊤) := by
    have : IsFinite (Spec.map f) := by rw [hf]; infer_instance
    exact (IsFinite.SpecMap_iff (f := f)).mp this
  have h2 : Algebra.Etale R Γ(W, ⊤) := by
    have : Etale (Spec.map f) := by rw [hf]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this
  let idS : Sections (G.cover n) q := ⟨𝟙 W, Category.id_comp _⟩
  let μ := G.sum n q idS idS
  have hμ : μ.val ≫ q = q := μ.property
  let ψ0 : Γ(W, ⊤) ⟶ Γ(W, ⊤) := Spec.preimage (j.inv ≫ μ.val ≫ j.hom)
  have hψ0 : Spec.map ψ0 = j.inv ≫ μ.val ≫ j.hom := Spec.map_preimage _
  have hfψ : f ≫ ψ0 = f := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ0, hf, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hμ]
  let ψ : Γ(W, ⊤) →ₐ[R] Γ(W, ⊤) := { ψ0.hom with commutes' := fun r => RingHom.congr_fun (congr_arg CommRingCat.Hom.hom hfψ) r }
  let Θ : ∀ (T : Type u) [CommRing T] (v : R →+* T), Sections (G.cover n) (Spec.map (CommRingCat.ofHom v)) ≃
        {x : Γ(W, ⊤) →+* T // ∀ r, x (algebraMap R Γ(W, ⊤) r) = v r} := fun T _ v =>
    { toFun := fun s => ⟨(Spec.preimage (R := Γ(W, ⊤)) (S := CommRingCat.of T) (s.val ≫ j.hom)).hom, fun r => by
        have h3 : f ≫ Spec.preimage (R := Γ(W, ⊤)) (S := CommRingCat.of T) (s.val ≫ j.hom) = CommRingCat.ofHom v := by
          apply Spec.map_injective
          rw [Spec.map_comp, Spec.map_preimage, hf, Category.assoc, Iso.hom_inv_id_assoc]; exact s.property
        exact RingHom.congr_fun (congr_arg CommRingCat.Hom.hom h3) r⟩
      invFun := fun x => ⟨Spec.map (CommRingCat.ofHom x.1) ≫ j.inv, by
        change (Spec.map (CommRingCat.ofHom x.1) ≫ j.inv) ≫ q = _
        rw [Category.assoc, ← hf, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; exact RingHom.ext x.2⟩
      left_inv := fun s => by
        apply Subtype.ext
        change Spec.map (Spec.preimage (s.val ≫ j.hom)) ≫ j.inv = s.val
        rw [Spec.map_preimage, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      right_inv := fun x => by
        apply Subtype.ext
        change (Spec.preimage ((Spec.map (CommRingCat.ofHom x.1) ≫ j.inv) ≫ j.hom)).hom = x.1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Spec.preimage_map]; rfl }
  refine ⟨Γ(W, ⊤), inferInstance, inferInstance, h2, h1, ψ, Θ, ?_, ?_⟩
  · intro T T' _ _ v g s s' hs z
    have h3 : Spec.preimage (R := Γ(W, ⊤)) (S := CommRingCat.of T') (s'.val ≫ j.hom) =
        Spec.preimage (R := Γ(W, ⊤)) (S := CommRingCat.of T) (s.val ≫ j.hom) ≫ CommRingCat.ofHom g := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, hs, Category.assoc]
    exact RingHom.congr_fun (congr_arg CommRingCat.Hom.hom h3) z
  · intro T _ v s z
    have hsum : (G.sum n _ s s).val = s.val ≫ μ.val := by
      have h3 := (hnat n q s.val).1 idS idS
      have key : ∀ (t : Spec (CommRingCat.of T) ⟶ Base R) (ht : s.val ≫ q = t) (s1 : Sections (G.cover n) t),
          s1.val = s.val → (G.sum n t s1 s1).val = (G.sum n (s.val ≫ q) (restrict s.val idS) (restrict s.val idS)).val := by
        intro t ht s1 hs1
        subst ht
        have : s1 = restrict s.val idS := Subtype.ext (by rw [hs1]; exact (Category.comp_id _).symm)
        rw [this]
      rw [key _ s.property s rfl, ← h3]; rfl
    have h3 : Spec.preimage (R := Γ(W, ⊤)) (S := CommRingCat.of T) ((G.sum n _ s s).val ≫ j.hom) =
        ψ0 ≫ Spec.preimage (R := Γ(W, ⊤)) (S := CommRingCat.of T) (s.val ≫ j.hom) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, hψ0, hsum]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact RingHom.congr_fun (congr_arg CommRingCat.Hom.hom h3) z

private lemma psym_sum {Y U T : Scheme.{u}} (f : Y ⟶ U) (G : Tower U) (i : ℕ) (t : T ⟶ Y) (w : Sections (G.cover i) (t ≫ f)) :
    (pullSectionsEquiv f G i t).symm (G.sum i (t ≫ f) w w) =
      (pullTower f G).sum i t ((pullSectionsEquiv f G i t).symm w) ((pullSectionsEquiv f G i t).symm w) := by
  rw [Equiv.symm_apply_eq, pullSectionsEquiv_pullTower_sum, Equiv.apply_symm_apply]

set_option maxHeartbeats 1600000 in
/-- an extension over an affine piece gives the level data -/
private lemma exists_LD {U : Scheme.{u}} (a : Base H_S.{u} ⟶ U) (G : Tower U) (hG : LocalSystem 3 G)
    (hF : ComesFrom a F_tower.{u} G) {R : Type u} [CommRing R] (ι : Base R ⟶ U) (h : H_S.{u}) (ρ : R →+* Localization.Away h)
    (hρ : Spec.map (CommRingCat.ofHom (algebraMap H_S.{u} (Localization.Away h))) ≫ a = Spec.map (CommRingCat.ofHom ρ) ≫ ι)
    (n : ℕ) : Nonempty (LD h ρ K5.{u} n (B_cov.{u} n) (fun T _ => dblT n T)) := by
  have hG' := localSystem_pullTower ι G 3 hG
  obtain ⟨B, i1, i2, i3, i4, ψ, Θ, hΘn, hΘs⟩ := level_ring (pullTower ι G) hG' n
  obtain ⟨e, he⟩ := hF
  have hsq : ∀ (T : Type u) [CommRing T] (φ : Localization.Away h →+* T),
      Spec.map (CommRingCat.ofHom (φ.comp (algebraMap H_S.{u} (Localization.Away h)))) ≫ a =
        Spec.map (CommRingCat.ofHom (φ.comp ρ)) ≫ ι := by
    intro T _ φ
    calc _ = Spec.map (CommRingCat.ofHom φ) ≫ (Spec.map (CommRingCat.ofHom (algebraMap H_S.{u} (Localization.Away h))) ≫ a) := by
          rw [← Category.assoc, ← Spec.map_comp]; rfl
      _ = Spec.map (CommRingCat.ofHom φ) ≫ (Spec.map (CommRingCat.ofHom ρ) ≫ ι) := by rw [hρ]
      _ = _ := by rw [← Category.assoc, ← Spec.map_comp]; rfl
  -- sections of F as ring maps
  let S1 : ∀ (T : Type u) [CommRing T] (φ : Localization.Away h →+* T),
      {y : B_cov.{u} n →+* T // ∀ r : H_S.{u}, y (algebraMap H_S.{u} (B_cov.{u} n) r) = φ (algebraMap H_S.{u} _ r)} ≃
        Sections (F_tower.{u}.cover n) (Spec.map (CommRingCat.ofHom (φ.comp (algebraMap H_S.{u} (Localization.Away h))))) := fun T _ φ =>
    { toFun := fun y => ⟨Spec.map (CommRingCat.ofHom y.1), by
        change Spec.map (CommRingCat.ofHom y.1) ≫ Spec.map (CommRingCat.ofHom (algebraMap H_S.{u} (B_cov.{u} n))) = _
        rw [← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; exact RingHom.ext y.2⟩
      invFun := fun s => ⟨(Spec.preimage (R := CommRingCat.of (B_cov.{u} n)) (S := CommRingCat.of T) s.val).hom, fun r => by
        have h3 : CommRingCat.ofHom (algebraMap H_S.{u} (B_cov.{u} n)) ≫
            Spec.preimage (R := CommRingCat.of (B_cov.{u} n)) (S := CommRingCat.of T) s.val =
            CommRingCat.ofHom (φ.comp (algebraMap H_S.{u} (Localization.Away h))) := by
          apply Spec.map_injective
          rw [Spec.map_comp, Spec.map_preimage]; exact s.property
        exact RingHom.congr_fun (congr_arg CommRingCat.Hom.hom h3) r⟩
      left_inv := fun y => by
        apply Subtype.ext
        change (Spec.preimage (Spec.map (CommRingCat.ofHom y.1))).hom = y.1
        rw [Spec.preimage_map]; rfl
      right_inv := fun s => by
        apply Subtype.ext
        change Spec.map (CommRingCat.ofHom (Spec.preimage s.val).hom) = s.val
        exact Spec.map_preimage _ }
  let tr : ∀ {T : Scheme.{u}} {t t' : T ⟶ U} (_ : t = t'), Sections (G.cover n) t ≃ Sections (G.cover n) t' := fun ht =>
    { toFun := fun s => ⟨s.val, s.property.trans ht⟩
      invFun := fun s => ⟨s.val, s.property.trans ht.symm⟩
      left_inv := fun s => rfl
      right_inv := fun s => rfl }
  have trsum : ∀ {T : Scheme.{u}} {t t' : T ⟶ U} (ht : t = t') (s : Sections (G.cover n) t),
      tr ht (G.sum n t s s) = G.sum n t' (tr ht s) (tr ht s) := by
    intro T t t' ht s; subst ht; rfl
  let E : ∀ (T : Type u) [CommRing T] (φ : Localization.Away h →+* T),
      {y : B_cov.{u} n →+* T // ∀ r : H_S.{u}, y (algebraMap H_S.{u} (B_cov.{u} n) r) = φ (algebraMap H_S.{u} _ r)} ≃
      {x : B →+* T // ∀ r : R, x (algebraMap R B r) = φ (ρ r)} := fun T _ φ =>
    (S1 T φ).trans ((e n _).trans ((tr (hsq T φ)).trans ((pullSectionsEquiv ι G n _).symm.trans (Θ T (φ.comp ρ)))))
  have hEdef : ∀ (T : Type u) [CommRing T] (φ : Localization.Away h →+* T) y, E T φ y =
      Θ T (φ.comp ρ) ((pullSectionsEquiv ι G n _).symm (tr (hsq T φ) (e n _ (S1 T φ y)))) := fun _ _ _ _ => rfl
  refine ⟨{ B := B, ψ := ψ, E := E, nat := ?_, dblE := ?_, lv := ?_ }⟩
  · intro T T' _ _ φ g y y' hy z
    rw [hEdef, hEdef]
    refine hΘn T T' (φ.comp ρ) g _ _ ?_ z
    -- compare the two pulled back sections
    have h1 : (e n _ (S1 T' (g.comp φ) y')).val = Spec.map (CommRingCat.ofHom g) ≫ (e n _ (S1 T φ y)).val := by
      have h2 := ((he n (Spec.map (CommRingCat.ofHom (φ.comp (algebraMap H_S.{u} (Localization.Away h)))))).2.2)
        (Spec.map (CommRingCat.ofHom g)) (S1 T φ y)
      rw [← h2]
      have key : ∀ {X : Scheme.{u}} (t t' : X ⟶ Base H_S.{u}) (_ : t = t') (s : Sections (F_tower.{u}.cover n) t)
          (s' : Sections (F_tower.{u}.cover n) t'), s.val = s'.val → (e n t s).val = (e n t' s').val := by
        intro X t t' ht s s' hs; subst ht; rw [Subtype.ext hs]
      apply key
      · rw [← Spec.map_comp]; rfl
      · change Spec.map (CommRingCat.ofHom y'.1) = Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom y.1)
        rw [← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; exact RingHom.ext hy
    change pullback.lift (e n _ (S1 T' (g.comp φ) y')).val (Spec.map (CommRingCat.ofHom ((g.comp φ).comp ρ))) _ =
      Spec.map (CommRingCat.ofHom g) ≫ pullback.lift (e n _ (S1 T φ y)).val (Spec.map (CommRingCat.ofHom (φ.comp ρ))) _
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, h1]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Spec.map_comp]; rfl
  · rintro T _ φ y y' ⟨γ, m, hγ, hγ'⟩ z
    rw [hEdef, hEdef, ← hΘs]
    have hγa : γ.comp (algebraMap H_S.{u} (A_cov.{u} n)) = φ.comp (algebraMap H_S.{u} (Localization.Away h)) := by
      apply RingHom.ext; intro r
      have := y.2 r
      rw [hγ] at this; exact this
    have h1 : S1 T φ y' = F_tower.{u}.sum n _ (S1 T φ y) (S1 T φ y) := by
      have h2 := secFromGamma_sum _ n γ hγa m m
      have h3 : S1 T φ y = secFromGamma _ n γ hγa m := Subtype.ext (by
        change Spec.map (CommRingCat.ofHom y.1) = Spec.map (CommRingCat.ofHom (secFromGammaHom n γ m)); rw [hγ])
      have h4 : S1 T φ y' = secFromGamma _ n γ hγa (m + m) := Subtype.ext (by
        change Spec.map (CommRingCat.ofHom y'.1) = Spec.map (CommRingCat.ofHom (secFromGammaHom n γ (m + m))); rw [hγ'])
      rw [h3, h4, h2]
    rw [h1, (he n _).1, trsum (hsq T φ), psym_sum]
  · intro v
    obtain ⟨r, b, hb⟩ := hG'.2.2 K5.{u} (Spec.map (CommRingCat.ofHom v))
    refine ⟨r, (Θ K5.{u} v).symm.trans (b n), fun x y hxy => ?_⟩
    have h1 : (Θ K5.{u} v).symm y = (pullTower ι G).sum n _ ((Θ K5.{u} v).symm x) ((Θ K5.{u} v).symm x) := by
      apply (Θ K5.{u} v).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext; apply RingHom.ext; intro z
      rw [hΘs, Equiv.apply_symm_apply]; exact hxy z
    change b n ((Θ K5.{u} v).symm y) = b n ((Θ K5.{u} v).symm x) + b n ((Θ K5.{u} v).symm x)
    rw [h1]; exact (hb n).1 _ _

end Geometry
section Disproof

open OMA.S_mo_230432

private lemma alg_K5 : Algebra.IsAlgebraic ℚ K5.{u} := by
  constructor
  intro x
  let x' : AlgebraicClosure (ULift.{u} ℚ) := x
  have hx : IsAlgebraic (ULift.{u} ℚ) x' := Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨p, hp0, hp⟩ := hx
  let e : ULift.{u} ℚ ≃+* ℚ := ULift.ringEquiv
  refine ⟨p.map e.toRingHom, ?_, ?_⟩
  · rw [Ne, Polynomial.map_eq_zero_iff (f := e.toRingHom) e.injective]; exact hp0
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    let am : ULift.{u} ℚ →+* AlgebraicClosure (ULift.{u} ℚ) := algebraMap _ _
    let am' : ULift.{u} ℚ →+* K5.{u} := am
    have h1 : (algebraMap ℚ K5.{u}).comp e.toRingHom = am' := by
      have h2 : am'.comp e.symm.toRingHom = algebraMap ℚ K5.{u} := Subsingleton.elim _ _
      rw [← h2]
      apply RingHom.ext; intro z
      change am' (e.symm (e z)) = _
      rw [e.symm_apply_apply]
    rw [h1]; exact hp

private lemma ft_C : (MvPolynomial.C : K5.{u} →+* A2.{u}).FiniteType := by
  have : Algebra.FiniteType K5.{u} A2.{u} := inferInstance
  exact (RingHom.finiteType_algebraMap (A := K5.{u}) (B := A2.{u})).mpr this

private theorem no_extension (hmain : type_of% @OMA.S_mo_230432.main.{u}) : False := by
  obtain ⟨U, p, a, hEt, hcomp, -, G, hG, hF⟩ := hmain K5.{u} 3 Nat.prime_three three_ne_ringChar_K5 A2.{u}
    MvPolynomial.C ft_C I_S H_S.{u} u0_S isHenselization_S r_S r_S_comp_u0 F_tower.{u} F_tower_localSystem
  let ev0 : H_S.{u} →+* K5.{u} := (Polynomial.evalRingHom 0).comp toL1
  let pt : Spec (CommRingCat.of H_S.{u}) := (⟨RingHom.ker ev0, RingHom.ker_isPrime ev0⟩ : PrimeSpectrum H_S.{u})
  obtain ⟨V0, hV0, huV, -⟩ := exists_isAffineOpen_mem_and_subset (X := U) (x := a pt) (U := ⊤) trivial
  let fs := hV0.fromSpec
  obtain ⟨q, hq⟩ : ∃ q, fs q = a pt := by
    have : a pt ∈ Set.range fs := by rw [hV0.range_fromSpec]; exact huV
    exact this
  let g0 : CommRingCat.of A2.{u} ⟶ Γ(U, V0) := Spec.preimage (fs ≫ p)
  have hg0 : Spec.map g0 = fs ≫ p := Spec.map_preimage _
  let _ : Algebra A2.{u} Γ(U, V0) := g0.hom.toAlgebra
  have hetR0 : Algebra.Etale A2.{u} Γ(U, V0) := by
    have : Etale (Spec.map g0) := by rw [hg0]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this
  let Q : PrimeSpectrum Γ(U, V0) := q
  obtain ⟨f, hfQ, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A2.{u}) (S := Γ(U, V0)) Q.asIdeal
  let R := Localization.Away f
  let jR : Spec (CommRingCat.of R) ⟶ Spec Γ(U, V0) := Spec.map (CommRingCat.ofHom (algebraMap Γ(U, V0) R))
  have hjR : IsOpenImmersion jR := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap Γ(U, V0) (Localization.Away f)))); infer_instance
  let ι : Spec (CommRingCat.of R) ⟶ U := jR ≫ fs
  have hι : IsOpenImmersion ι := inferInstance
  have hmem : a pt ∈ Set.range ι := by
    have h1 : Q ∈ Set.range (PrimeSpectrum.comap (algebraMap Γ(U, V0) R)) := by
      rw [PrimeSpectrum.localization_away_comap_range R f]; exact hfQ
    obtain ⟨q', hq'⟩ := h1
    have h9 : ∀ w : Spec (CommRingCat.of R), (jR ≫ fs) w = fs (jR w) := fun w => Scheme.Hom.comp_apply _ _ _
    exact ⟨q', (h9 q').trans ((congr_arg (fun w : Spec Γ(U, V0) => fs w) hq').trans hq)⟩
  -- a principal neighbourhood of the point in Spec H
  have hopen : IsOpen (a ⁻¹' Set.range ι) := (hι.base_open.isOpen_range).preimage a.continuous
  obtain ⟨_, ⟨h, rfl⟩, hpth, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show (pt : PrimeSpectrum H_S.{u}) ∈ (a ⁻¹' Set.range ι : Set (PrimeSpectrum H_S.{u})) from hmem) hopen
  have hh : (toL1.{u} h).eval 0 ≠ 0 := fun h0 => hpth (show h ∈ RingHom.ker ev0 from h0)
  let lc : Spec (CommRingCat.of (Localization.Away h)) ⟶ Base H_S.{u} :=
    Spec.map (CommRingCat.ofHom (algebraMap H_S.{u} (Localization.Away h)))
  have hrange : Set.range (lc ≫ a) ⊆ Set.range ι := by
    rintro _ ⟨x, rfl⟩
    have h1 : (lc x : PrimeSpectrum H_S.{u}) ∈ (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum H_S.{u})) := by
      rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away h) h]; exact ⟨x, rfl⟩
    have h2 := hsub h1
    rw [Scheme.Hom.comp_apply]; exact h2
  let ℓ : Spec (CommRingCat.of (Localization.Away h)) ⟶ Spec (CommRingCat.of R) := IsOpenImmersion.lift ι (lc ≫ a) hrange
  have hℓ : ℓ ≫ ι = lc ≫ a := IsOpenImmersion.lift_fac _ _ _
  let ρ : R →+* Localization.Away h := (Spec.preimage ℓ).hom
  have hρ' : Spec.map (CommRingCat.ofHom ρ) = ℓ := Spec.map_preimage ℓ
  have hρ : ∀ x : A2.{u}, ρ (algebraMap A2.{u} R x) = algebraMap H_S.{u} _ (u0_S x) := by
    have h1 : CommRingCat.ofHom (algebraMap A2.{u} R) ≫ CommRingCat.ofHom ρ =
        CommRingCat.ofHom u0_S.{u} ≫ CommRingCat.ofHom (algebraMap H_S.{u} (Localization.Away h)) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, hρ', ← hcomp, ← Category.assoc]
      change _ = (lc ≫ a) ≫ p
      rw [← hℓ, Category.assoc]
      congr 1
      change _ = (jR ≫ fs) ≫ p
      rw [Category.assoc, ← hg0, ← Spec.map_comp]
      congr 1
    intro x; exact RingHom.congr_fun (congr_arg CommRingCat.Hom.hom h1) x
  refine final_alg (k := K5.{u}) alg_K5 u0_S.{u} toL1 toL2 J2 J2_mul toL1_xH toL1_yH (fun c => toL1_kToH c) toL2_xH toL2_yH
    (fun c => toL2_kToH c) toL2_surj toL_eval0 h hh ρ hρ (fun n _ => ?_)
  obtain ⟨s1, s2, β, η, c, hfacts⟩ := tower_level.{u} n
  obtain ⟨D⟩ := exists_LD a G hG hF ι h ρ (by rw [hρ', hℓ]) n
  exact ⟨B_cov.{u} n, inferInstance, inferInstance, fun T _ => dblT n T, D, s1, s2, β, η, c, hfacts⟩

end Disproof

end OMA.Disproof_mo_230432

open OMA.S_mo_230432 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230432.main) := fun h => OMA.Disproof_mo_230432.no_extension h
