import OMAReductions.R_mo_429877_R2_H1_R1_H3_R1

/-!
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400309 (proofs/mo-76372.R2.H1.R1.H3.R1.H1.lean, commit d355f75be93d0275b26bd0098ad072deb13e7537)
-- Credit: @laurilehtinen (ported from proofs/mo-76372.R2.H1.R1.H3.R1.H1.lean)
-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence
-- Credit: OpenAI (openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (<= 4 levels below H1).
-/

section
section
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable (K : Type*) [Field K] [NumberField K]
public abbrev FinPlace := HeightOneSpectrum (𝓞 K)
public inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)
variable {K}
variable {L : Type*} [Field L] [NumberField L]
namespace FinPlace
variable (v : FinPlace K)
public def resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩
lemma resPrime_mem : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal := Int.absNorm_under_mem _
lemma intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff
lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]
lemma prime_mem_iff (n : ℕ) (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]
lemma under_int : v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm
public abbrev place : Place K := .fin v
public def e : ℕ := v.asIdeal.ramificationIdx ℤ
public def f : ℕ := v.asIdeal.inertiaDeg ℤ
public def deg : ℕ := v.e * v.f
lemma e_pos : 0 < v.e := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..
lemma f_pos : 0 < v.f := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..
lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos
public def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v
lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm
lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
public def abv : AbsoluteValue K ℝ where
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r : ℝ => r ^ (v.deg : ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x := Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h, inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
  add_le' _ _ := v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _)
lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'
lemma abv_pow_deg (x : K) : v.abv x ^ v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'
public def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w
omit [NumberField K] [NumberField L] in
lemma comap_asIdeal (g : K →+* L) (w : FinPlace L) :
    (w.comap g).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom g) := rfl
omit [NumberField K] [NumberField L] in
@[simp] lemma mem_comap_asIdeal (g : K →+* L) (w : FinPlace L) (x : 𝓞 K) :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl
@[simp] lemma resPrime_comap (g : K →+* L) (w : FinPlace L) :
    (w.comap g).resPrime = w.resPrime := by
  apply Subtype.ext
  have h := (w.comap g).resPrime_mem
  rw [mem_comap_asIdeal, map_natCast,
    prime_mem_iff _ _ (w.comap g).resPrime.property] at h
  exact h.symm
end FinPlace
public abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}
variable {p : ℕ}
namespace PPlace
public def place (v : PPlace K p) : Place K := .fin v.val
public def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by simpa using w.property⟩
end PPlace
namespace Place
variable (v : Place K)
public def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv
public def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg
public def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime
public def IsInf : Prop := v.base = none
public def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)
section
variable (w : InfinitePlace K) (z : FinPlace K)
@[simp] lemma abv_inf : (inf w).abv = w.val := rfl
@[simp] lemma abv_fin : (fin z).abv = z.abv := rfl
omit [NumberField K] in
@[simp] lemma deg_inf : (inf w).deg = w.mult := rfl
omit [NumberField K] in
@[simp] lemma deg_fin : (fin z).deg = z.deg := rfl
@[simp] lemma base_inf : (inf w).base = none := rfl
@[simp] lemma base_fin : (fin z).base = some z.resPrime := rfl
@[simp] lemma isInf_inf : (inf w).IsInf := rfl
@[simp] lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.place_eq : z.place = fin z := rfl
end
lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos
lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity
lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf _ => simp at h
  | fin w => exact w.isNonarchimedean
public def comap (f : K →+* L) (w : Place L) : Place K := match w with
  | .inf z => .inf (z.comap f)
  | .fin z => .fin (z.comap f)
omit [NumberField K] [NumberField L] in
lemma comap_inf (f : K →+* L) (z : InfinitePlace L) :
    (inf z).comap f = inf (z.comap f) := rfl
omit [NumberField K] [NumberField L] in
lemma comap_fin (f : K →+* L) (z : FinPlace L) :
    (fin z).comap f = fin (z.comap f) := rfl
@[simp] lemma base_comap (f : K →+* L) (w : Place L) :
    (w.comap f).base = w.base := by
  cases w <;> simp [comap]
@[simp] lemma isInf_comap (f : K →+* L) (w : Place L) :
    (w.comap f).IsInf ↔ w.IsInf := by
  simp [IsInf]
end Place
lemma FinPlace.abv_lt_one_iff (v : FinPlace K) (x : 𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal := by
  rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', v.abv_pow_deg, mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  exact FinitePlace.norm_lt_one_iff_mem K v x
namespace Place
variable (v : Place K)
lemma exists_one_lt_abv : ∃ x, 1 < v.abv x := by
  cases v with
  | inf w =>
    refine ⟨((2:ℕ):K), ?_⟩
    change 1 < w _
    rw [InfinitePlace.map_natCast]
    norm_num
  | fin w =>
    refine ⟨(w.resPrime.val : K)⁻¹, ?_⟩
    have h := (w.abv_lt_one_iff _).mpr w.resPrime_mem
    have h0 := w.resPrime.property.ne_zero
    rw [map_inv₀, one_lt_inv₀]
    · simpa using h
    · exact w.abv.pos (by exact_mod_cast h0)
public structure Completion where
  toRaw : AbsoluteValue.Completion v.abv
public def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl
public instance : NormedField v.Completion :=
  letI : NormedField v.Completion := fast_instance% v.completionEquivRaw.normedField
  let e : v.Completion ≃+* v.abv.Completion :=
    { toEquiv := v.completionEquivRaw
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f := e.symm.toRingHom.comp (algebraMap K v.abv.Completion)
  { (inferInstance : NormedField v.Completion) with
    ratCast := fun q => ⟨algebraMap K v.abv.Completion q⟩
    ratCast_def := fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul := fun q y => (⟨algebraMap K v.abv.Completion q⟩ : v.Completion) * y
    qsmul_def := fun _ _ => rfl }
public def completionEquiv : v.Completion ≃+* v.abv.Completion :=
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }
public instance : Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul := fun x y => (⟨algebraMap K v.abv.Completion x⟩ : v.Completion) * y }
public instance : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
lemma completionEquiv_isometry : Isometry v.completionEquiv :=
  Isometry.of_dist_eq fun _ _ => rfl
public instance : CompleteSpace v.Completion :=
  (v.completionEquiv_isometry.isUniformInducing.completeSpace_congr
    v.completionEquiv.surjective).mpr inferInstance
@[simp] lemma norm_algebraMap (x : K) :
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  UniformSpace.Completion.norm_coe (WithAbs.toAbs v.abv x)
lemma denseRange_algebraMap : DenseRange (algebraMap K v.Completion) := by
  let e : v.abv.Completion ≃ᵢ v.Completion :=
    ⟨v.completionEquiv.symm.toEquiv, Isometry.of_dist_eq fun _ _ => rfl⟩
  have h := e.surjective.denseRange.comp UniformSpace.Completion.denseRange_coe e.continuous
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨y, rfl⟩
  exact ⟨y.ofAbs, rfl⟩
public instance : NontriviallyNormedField v.Completion :=
  ⟨by
    obtain ⟨x, hx⟩ := v.exists_one_lt_abv
    exact ⟨algebraMap K v.Completion x, by simpa⟩⟩
lemma isUltrametricDist (h : ¬v.IsInf) : IsUltrametricDist v.Completion := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  change ∀ x y : v.Completion, ‖x+y‖ ≤ _
  intro x y
  refine v.denseRange_algebraMap.induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  · intro a b
    simpa only [← map_add, norm_algebraMap] using v.isNonarchimedean h a b
public instance (z : FinPlace K) : IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)
public instance (z : PPlace K p) : IsUltrametricDist z.place.Completion :=
  inferInstanceAs (IsUltrametricDist (fin z.val).Completion)
section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)
include hf
omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)
public def extend : v.Completion →+* F :=
  (UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous).comp v.completionEquiv.toRingHom
lemma extend_isometry : Isometry (v.extend f hf) :=
  (v.isometry_comp_withAbs f hf).completion_extension.comp v.completionEquiv_isometry
@[simp] lemma extend_apply (x : K) :
    v.extend f hf (algebraMap K v.Completion x) = f x :=
  UniformSpace.Completion.extensionHom_coe (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous (WithAbs.toAbs v.abv x)
@[simp] lemma norm_extend (x : v.Completion) :
    ‖v.extend f hf x‖ = ‖x‖ := by
  simpa using (v.extend_isometry f hf).dist_eq x 0
end
end Place
namespace PPlace
variable (v : PPlace K p)
@[simp] lemma abv_place : v.place.abv = v.val.abv := rfl
@[simp] lemma deg_place : v.place.deg = v.val.deg := rfl
@[simp] lemma base_place : v.place.base = some v.val.resPrime := rfl
@[simp] lemma not_isInf : ¬v.place.IsInf := Option.some_ne_none _
end PPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.FieldDerivation
section
variable {F K E : Type*} [Field F] [Field K] [Field E]
public def prolong [Algebra F K] [Algebra K E] (D : Derivation F K K) :
    K →+* TrivSqZeroExt E E where
  toFun x := (algebraMap K E x, algebraMap K E (D x))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by
    simp only [map_add]
    rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap K E) x y
    · change algebraMap K E (D (x * y)) =
        algebraMap K E x * algebraMap K E (D y) + algebraMap K E (D x) * algebraMap K E y
      simp [Derivation.leibniz, smul_eq_mul, mul_comm]
public def extract [Algebra F E] (f : E →+* TrivSqZeroExt E E) (fst : ∀ x, (f x).fst = x)
    (zero : ∀ a : F, (f (algebraMap F E a)).snd = 0) : Derivation F E E where
  toFun x := (f x).snd
  map_add' x y := by simp
  map_smul' c x := by simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, fst, zero]
  map_one_eq_zero' := by change (f 1).snd = 0; simp
  leibniz' x y := by
    change (f (x * y)).snd = x • (f y).snd + y • (f x).snd
    simp [TrivSqZeroExt.snd_mul, fst, smul_eq_mul, mul_comm]
end
private theorem smooth (K E : Type*) [Field K] [Field E] [Algebra K E] [CharZero E] :
    Algebra.FormallySmooth K E := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K E
  have := hx.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1
private theorem section_of_smooth {A E : Type*} [CommRing A] [Field E] [Algebra A E]
    [Algebra.FormallySmooth A E] (q : A →+* TrivSqZeroExt E E)
    (hq : ∀ a, (q a).fst = algebraMap A E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      ∀ a : A, f (algebraMap A E a) = q a := by
  let : Algebra A (TrivSqZeroExt E E) := q.toAlgebra
  let π : TrivSqZeroExt E E →ₐ[A] E :=
    { (TrivSqZeroExt.fstHom E E E).toRingHom with commutes' := hq }
  have ep : Function.Surjective π := fun x => ⟨(x, 0), rfl⟩
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, TrivSqZeroExt.kerIdeal_sq E E⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A E) π ep hn
  exact ⟨f.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply _ π ep hn, f.commutes⟩
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem lift_independent {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero E]
    {ι : Type*} {x : ι → E} (hx : AlgebraicIndependent K x) (v : ι → E)
    (d : K →+* TrivSqZeroExt E E) (hd : ∀ a, (d a).fst = algebraMap K E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      (∀ a : K, f (algebraMap K E a) = d a) ∧ ∀ i, (f (x i)).snd = v i := by
  let A := Algebra.adjoin K (Set.range x)
  let L := IntermediateField.adjoin K (Set.range x)
  have : Algebra.FormallySmooth A L := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallySmooth L E := smooth L E
  have : Algebra.FormallySmooth A E := .comp A L E
  let y : ι → TrivSqZeroExt E E := fun i => (x i, v i)
  let φ := MvPolynomial.eval₂Hom d y
  have hC (r : K) : φ (MvPolynomial.C r) = d r := MvPolynomial.eval₂Hom_C d y r
  have hX (i : ι) : φ (MvPolynomial.X i) = y i := MvPolynomial.eval₂Hom_X' d y i
  let π := (TrivSqZeroExt.fstHom E E E).toRingHom
  have hh : π.comp φ = (MvPolynomial.aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [hC, π] using hd a
    · intro i
      simp [hX, π, y]
      rfl
  let q : A →+* TrivSqZeroExt E E := φ.comp hx.aevalEquiv.symm.toRingHom
  have eval (p : MvPolynomial ι K) : q (hx.aevalEquiv p) = φ p := by
    change φ (hx.aevalEquiv.symm (hx.aevalEquiv p)) = _
    rw [AlgEquiv.symm_apply_apply]
  have hq (a : A) : (q a).fst = algebraMap A E a := by
    obtain ⟨p, rfl⟩ := hx.aevalEquiv.surjective a
    rw [eval, hx.algebraMap_aevalEquiv]
    exact DFunLike.congr_fun hh p
  obtain ⟨f, hf, hf'⟩ := section_of_smooth q hq
  have hp (p : MvPolynomial ι K) : f (MvPolynomial.aeval x p) = φ p := by
    rw [← hx.algebraMap_aevalEquiv, hf', eval]
  refine ⟨f, hf, ?_, ?_⟩
  · intro a
    simpa [hC] using hp (MvPolynomial.C a)
  · intro i
    simpa [hX, y] using congrArg TrivSqZeroExt.snd (hp (MvPolynomial.X i))
section
variable {F K E : Type*} [Field F] [Field K] [Field E] [Algebra K E] [CharZero E]
theorem extend_derivation [Algebra F K] [Algebra F E] [IsScalarTower F K E]
    {ι : Type*} {x : ι → E} (h : AlgebraicIndependent K x) (D : Derivation F K K) (v : ι → E) :
    ∃ D' : Derivation F E E, (∀ a, D' (algebraMap K E a) = algebraMap K E (D a)) ∧
      ∀ i, D' (x i) = v i := by
  obtain ⟨f, hf, hc, hi⟩ := lift_independent h v (prolong D) (fun _ => rfl)
  have extend (x : K) : (f (algebraMap K E x)).snd = algebraMap K E (D x) := by rw [hc]; rfl
  have hz (a : F) : (f (algebraMap F E a)).snd = 0 := by
    rw [IsScalarTower.algebraMap_apply F K E, extend, D.map_algebraMap, map_zero]
  exact ⟨extract f hf hz, extend, hi⟩
theorem derivation_of_independent {ι : Type*} {x : ι → E}
    (hx : AlgebraicIndependent K x) (v : ι → E) :
    ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  obtain ⟨D, _, h⟩ := extend_derivation hx (0 : Derivation K K K) v
  exact ⟨D, h⟩
variable {y : E}
theorem deriv_zero_of_isAlgebraic (D : Derivation K E E) (h : IsAlgebraic K y) :
    D y = 0 := by
  have : CharZero K := CharZero.of_module E
  have hsep := (minpoly.irreducible h.isIntegral).separable
  have hp := D.map_aeval (minpoly K y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ..))
theorem isAlgebraic_iff_deriv_zero : IsAlgebraic K y ↔ ∀ D : Derivation K E E, D y = 0 := by
  refine ⟨fun h D => deriv_zero_of_isAlgebraic D h, fun h => ?_⟩
  by_contra hy
  have hyt : AlgebraicIndependent K (fun _ : Unit => y) :=
    algebraicIndependent_unique_type_iff.mpr hy
  obtain ⟨D, hD⟩ := derivation_of_independent hyt (fun _ => 1)
  exact zero_ne_one ((h D).symm.trans (hD ()))
open IntermediateField
variable {s : Set E} {D D' : Derivation K E E}
omit [CharZero E] in
private theorem deriv_zero_adjoin (h : ∀ x ∈ s, D x = 0) (hy : y ∈ adjoin K s) :
    D y = 0 := by
  induction hy using adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact D.map_algebraMap x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  | inv x _ hx => rw [D.leibniz_inv, hx, smul_zero]
theorem deriv_zero_of_isAlgebraic_adjoin
    (hy : IsAlgebraic (adjoin K s) y) (h : ∀ x ∈ s, D x = 0) : D y = 0 := by
  let d : Derivation (adjoin K s) E E := {
    toFun := D
    map_add' := map_add D
    map_smul' := by
      intro a x
      change D (a.val * x) = a.val * D x
      rw [D.leibniz, deriv_zero_adjoin h a.property, smul_zero, add_zero, smul_eq_mul]
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  exact deriv_zero_of_isAlgebraic d hy
theorem deriv_eq_of_isAlgebraic_adjoin
    (hy : IsAlgebraic (adjoin K s) y) (h : ∀ x ∈ s, D x = D' x) : D y = D' y := by
  rw [← sub_eq_zero, ← Derivation.sub_apply]
  exact deriv_zero_of_isAlgebraic_adjoin hy fun x hx =>
    by rw [Derivation.sub_apply, sub_eq_zero, h x hx]
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem algebraicIndependent_iff_deriv {ι : Type*} {x : ι → E} :
    AlgebraicIndependent K x ↔
      ∀ v : ι → E, ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  refine ⟨derivation_of_independent, fun h => ?_⟩
  classical
  apply algebraicIndependent_of_finite_type' (algebraMap K E).injective
  intro t _ _ i hi halg
  obtain ⟨D, hD⟩ := h fun j => if j ∈ t then 0 else 1
  have hne : D (x i) ≠ 0 := by rw [hD, if_neg hi]; exact one_ne_zero
  let s := x '' t
  have his : IsAlgebraic (adjoin K s) (x i) :=
    halg.extendScalars (IsFractionRing.injective (Algebra.adjoin K s) (adjoin K s))
  apply hne
  apply deriv_zero_of_isAlgebraic_adjoin his
  rintro _ ⟨j, hj, rfl⟩
  rw [hD, if_pos hj]
theorem deriv_intertwine_of_isAlgebraic_adjoin
    {L : Type*} [Field L] [Algebra K L] {D₂ : Derivation K L L}
    (e : E ≃ₐ[K] L)
    (hy : IsAlgebraic (adjoin K s) y)
    (h : ∀ x ∈ s, e (D x) = D₂ (e x)) : e (D y) = D₂ (e y) := by
  let d : Derivation K E E := {
    toFun x := e.symm (D₂ (e x))
    map_add' := by intros; simp
    map_smul' := by intros; simp
    map_one_eq_zero' := by change e.symm (D₂ (e 1)) = 0; simp
    leibniz' := by
      intro a b
      change e.symm (D₂ (e _)) = a * e.symm (D₂ (e b)) + b * e.symm (D₂ (e a))
      simp [D₂.leibniz, smul_eq_mul] }
  apply e.symm.injective
  rw [e.symm_apply_apply]
  exact deriv_eq_of_isAlgebraic_adjoin (D' := d) hy fun x hx =>
    show D x = e.symm (D₂ (e x)) by rw [← h x hx, e.symm_apply_apply]
end
end OAI.NumberTheory.Transcendence.FieldDerivation
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix
variable {ι ν : Type} [Fintype ι]
public def act {R : Type} [CommRing R] (a x : Coord ι ν → R) : Coord ι ν → R :=
  glueCoords (block a * block x)
    (fun j => a (.inr j) * x (.inr j))
theorem act_inl {R : Type} [CommRing R] (a x : Coord ι ν → R) (i j : ι) :
    act a x (.inl (i,j)) = ∑ k, a (.inl (i,k)) * x (.inl (k,j)) := rfl
theorem act_inr {R : Type} [CommRing R] (a x : Coord ι ν → R) (j : ν) :
    act a x (.inr j) = a (.inr j) * x (.inr j) := rfl
theorem act_equivariance {R : Type} [CommRing R] (a x : Coord ι ν → R) (g : Matrix ι ι R) :
    act a (translate x g) = translate (act a x) g := by
  apply coord_ext
  · exact (Matrix.mul_assoc _ _ _).symm
  · exact fun _ => rfl
theorem act_add {R : Type} [CommRing R] (a b x : Coord ι ν → R) :
    act (a+b) x = act a x + act b x := by
  apply coord_ext
  · exact Matrix.add_mul (block a) (block b) (block x)
  · intro j
    exact add_mul _ _ _
theorem act_smul {R : Type} [CommRing R] (t : R) (a x : Coord ι ν → R) :
    act (t • a) x = t • act a x := by
  apply coord_ext
  · exact Matrix.smul_mul t (block a) (block x)
  · intro j
    exact mul_assoc _ _ _
public def actMatrix [DecidableEq ι] [DecidableEq ν] (a : Coord ι ν → ℤ) :
    Matrix (Coord ι ν) (Coord ι ν) ℤ :=
  .of fun
    | .inl (i,j), .inl (k,l) => if j = l then a (.inl (i,k)) else 0
    | .inr j, .inr l => if j = l then a (.inr j) else 0
    | _, _ => 0
theorem actMatrix_mul [Fintype ν] [DecidableEq ι] [DecidableEq ν]
    {R : Type} [CommRing R] (a : Coord ι ν → ℤ) (x : Coord ι ν → R) :
    ((actMatrix a).map (Int.castRingHom R)).mulVec x = act (fun i => ↑(a i)) x := by
  funext i
  rcases i with (⟨i,j⟩ | i)
  · simp [act_inl, actMatrix, mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, apply_ite, ite_mul]
  · simp [act_inr, actMatrix, mulVec, dotProduct, Fintype.sum_sum_type,
      apply_ite, ite_mul]
variable (x : Coord ι ν → ℂ)
public def good : AddSubmonoid (Derivation ℚ ℂ ℂ) where
  carrier := {D | ∃ a : Coord ι ν → ℤ, ∀ i, D (x i) = act (fun k => ↑(a k)) x i}
  zero_mem' := by
    refine ⟨0, ?_⟩
    rintro (⟨i,j⟩ | i) <;> simp [act_inl, act_inr]
  add_mem' := by
    rintro D E ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a+b, fun i => ?_⟩
    rw [Derivation.add_apply, ha, hb, ← Pi.add_apply, ← act_add]
    simp only [Pi.add_apply, Int.cast_add, Pi.add_def]
theorem act_zero {R : Type} [CommRing R] (x : Coord ι ν → R) : act 0 x = 0 := by
  funext i
  rcases i with (⟨i,j⟩ | i) <;> simp [act_inl, act_inr]
variable {x}
variable [DecidableEq ι]
theorem act_surj (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    (z : Coord ι ν → ℂ) :
    ∃ a, act a x = z := by
  refine ⟨glueCoords (block z * (hx'.unit⁻¹).val)
    (fun j => z (.inr j) / x (.inr j)), ?_⟩
  apply coord_ext
  · change block z * (hx'.unit⁻¹).val * hx'.unit.val = _
    rw [mul_assoc, Units.inv_mul, mul_one]
  · intro j
    exact div_mul_cancel₀ _ (hx.ne_zero _)
variable [Fintype ν]
open FieldDerivation in
theorem exists_good (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {t : ℂ} (ht : t ∉ qbar) :
    ∃ D ∈ good x, D t ≠ 0 := by
  classical
  by_contra! h
  have span (a : Coord ι ν → ℂ) :
      ∃ D : Derivation ℚ ℂ ℂ, (∀ i, D (x i) = act a x i) ∧ D t = 0 := by
    induction a using Pi.single_induction with
    | zero => exact ⟨0, by simp [act_zero], rfl⟩
    | add a b ha hb =>
      obtain ⟨D, hD, hDt⟩ := ha
      obtain ⟨E, hE, hEt⟩ := hb
      exact ⟨D + E, by simp [hD, hE, act_add], by simp [hDt, hEt]⟩
    | single i m =>
      let b : Coord ι ν → ℤ := Pi.single i 1
      let c : Coord ι ν → ℂ := fun k => ↑(b k)
      obtain ⟨D, hD⟩ := derivation_of_independent hx (act c x)
      have hz := h D ⟨b, hD⟩
      rw [show Pi.single i m = m • c by
        funext j
        by_cases i = j
        · subst j; simp [c, b]
        · simp [c, b, Ne.symm ‹i ≠ j›]]
      rw [act_smul]
      exact ⟨m • D, by simp [hD], by simp [hz]⟩
  apply ht
  rw [mem_algebraicClosure_iff]
  apply isAlgebraic_iff_deriv_zero.mpr
  intro D
  obtain ⟨a, ha⟩ := act_surj hx hx' (D ∘ x)
  obtain ⟨E, hE, hEt⟩ := span a
  have hgood : D - E ∈ good x := by
    refine ⟨0, fun i => ?_⟩
    rw [Derivation.sub_apply, hE, ha]
    simp
    exact congrFun (act_zero x).symm i
  simpa [hEt] using h _ hgood
theorem exists_good_fin (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {s : Set ℂ} (hs : s.Finite) (hs' : ∀ t ∈ s, t ∉ qbar) :
    ∃ D ∈ good x, ∀ t ∈ s, D t ≠ 0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | @insert t s _ hs ih =>
    obtain ⟨D, hD, hDs⟩ := ih fun z hz => hs' z (.inr hz)
    by_cases h : D t = 0
    · obtain ⟨E, hE, hEt⟩ := exists_good hx hx' (hs' t (.inl rfl))
      obtain ⟨n, hn⟩ :=
        ((hs.image (fun z => -E z / D z)).preimage Nat.cast_injective.injOn).exists_notMem
      refine ⟨n • D + E, add_mem ((good x).nsmul_mem hD n) hE, ?_⟩
      rintro z (rfl | hz)
      · simpa [h] using hEt
      · rw [Derivation.add_apply, Derivation.smul_apply, nsmul_eq_mul]
        intro he
        apply hn
        exact ⟨z, hz, (div_eq_iff (hDs z hz)).mpr (eq_neg_of_add_eq_zero_left he).symm⟩
    · exact ⟨D, hD, Set.forall_mem_insert.mpr ⟨h, hDs⟩⟩
omit [Fintype ν] [DecidableEq ι] in
theorem algEquiv_act (a : Coord ι ν → ℤ) (τ : ℂ ≃ₐ[ℚ] ℂ) :
    τ ∘ act (fun k => ↑(a k)) x = act (fun k => ↑(a k)) (τ ∘ x) := by
  funext k
  rcases k with (⟨i,j⟩ | j) <;> simp [act_inl, act_inr]
omit [Fintype ν] [DecidableEq ι] in
open FieldDerivation in
theorem good_intertwine {D : Derivation ℚ ℂ ℂ} (hD : D ∈ good x)
    {τ : ℂ ≃ₐ[ℚ] ℂ} {g : Matrix ι ι ℂ}
    (hg : ∀ i j, g i j ∈ qbar) (hτ : τ ∘ x = translate x g)
    {t : ℂ} (ht : IsAlgebraic (argField x) t) :
    τ (D t) = D (τ t) := by
  obtain ⟨a, ha⟩ := hD
  apply deriv_intertwine_of_isAlgebraic_adjoin τ ht
  rintro _ ⟨k, rfl⟩
  rw [ha, ← Function.comp_apply (f := τ), ← Function.comp_apply (f := τ),
    algEquiv_act, hτ, act_equivariance]
  have hgd (i j) := deriv_zero_of_isAlgebraic D (mem_algebraicClosure_iff.mp (hg i j))
  rcases k with (⟨i,j⟩ | j)
  · simp only [translate_inl, map_sum, D.leibniz, hgd, mul_zero, zero_add, smul_eq_mul, ha]
    simp [mul_comm]
  · rw [translate_inr, translate_inr, ha]
section
public def SameLine (a b : ℂ) : Prop :=
  ∃ c ∈ qbar, c ≠ 0 ∧ a = c * b
namespace SameLine
theorem refl (a : ℂ) : SameLine a a :=
  ⟨1, one_mem _, one_ne_zero, (one_mul _).symm⟩
variable {a b d : ℂ}
theorem symm (h : SameLine a b) : SameLine b a := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  exact ⟨c⁻¹, inv_mem hc, inv_ne_zero hc', (inv_mul_cancel_left₀ hc' _).symm⟩
theorem trans (h : SameLine a b) (h' : SameLine b d) : SameLine a d := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  obtain ⟨e, he, he', rfl⟩ := h'
  exact ⟨c * e, mul_mem hc he, mul_ne_zero hc' he', (mul_assoc ..).symm⟩
theorem ne (h : SameLine a b) (hb : b ≠ 0) : a ≠ 0 := by
  obtain ⟨c, _, hc, rfl⟩ := h
  exact mul_ne_zero hc hb
theorem div_mem (h : SameLine a b) : a / b ∈ qbar := by
  obtain ⟨c, hc, _, rfl⟩ := h
  by_cases hb : b = 0
  · simp [hb]
  rwa [mul_div_cancel_right₀ _ hb]
theorem of_div_mem (ha : a ≠ 0) (hb : b ≠ 0) (h : a / b ∈ qbar) : SameLine a b :=
  ⟨_, h, div_ne_zero ha hb, (div_mul_cancel₀ _ hb).symm⟩
theorem map (h : SameLine a b)
    {K : Type*} [Field K] [Algebra K ℂ] (τ : ℂ ≃ₐ[K] ℂ) :
    SameLine (τ a) (τ b) := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  refine ⟨τ c, ?_, (map_ne_zero τ).mpr hc', map_mul τ c b⟩
  rw [mem_algebraicClosure_iff] at hc ⊢
  exact hc.algHom (⟨τ.toRingEquiv.toRingHom, RingHom.map_rat_algebraMap _⟩ : ℂ →ₐ[ℚ] ℂ)
theorem of_pow {n : ℕ} (hn : 0 < n) (h : SameLine (a ^ n) (b ^ n)) :
    SameLine a b := by
  by_cases hb : b = 0
  · have ha : a = 0 := by
      by_contra hne
      exact h.symm.ne (pow_ne_zero _ hne) (by rw [hb, zero_pow hn.ne'])
    rw [ha, hb]
    exact refl _
  have ha : a ≠ 0 := fun e => h.ne (pow_ne_zero _ hb) (by rw [e, zero_pow hn.ne'])
  apply of_div_mem ha hb
  rw [mem_algebraicClosure_iff]
  apply IsAlgebraic.of_pow hn
  rw [div_pow]
  exact mem_algebraicClosure_iff.mp h.div_mem
theorem mul {a' b' : ℂ} (h : SameLine a b) (h' : SameLine a' b') :
    SameLine (a * a') (b * b') := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  obtain ⟨e, he, he', rfl⟩ := h'
  exact ⟨c * e, mul_mem hc he, mul_ne_zero hc' he', mul_mul_mul_comm ..⟩
theorem prod {ι : Type*} {s : Finset ι} {f g : ι → ℂ} (h : ∀ i ∈ s, SameLine (f i) (g i)) :
    SameLine (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refl 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem eq_of_add_one (τ : ℂ ≃ₐ[qbar] ℂ) (h : SameLine (τ a) a)
    (h' : SameLine (τ (a+1)) (a+1)) : τ a = a := by
  obtain ⟨c, hc, _, hc'⟩ := h
  obtain ⟨e, he, _, he'⟩ := h'
  rw [map_add, map_one, hc', mul_add, mul_one] at he'
  by_cases hce : c = e
  · subst e
    rw [hc', ← add_left_cancel he', one_mul]
  have ha : a = (e-1) / (c-e) := by
    apply (eq_div_iff (sub_ne_zero.mpr hce)).mpr
    linear_combination he'
  have hqa : a ∈ qbar := ha.symm ▸ qbar.div_mem (sub_mem he (one_mem _)) (sub_mem hc he)
  exact τ.commutes ⟨a, hqa⟩
theorem pow_apply {K : Type*} [Field K] [Algebra K ℂ] {τ : ℂ ≃ₐ[K] ℂ}
    (h : SameLine (τ a) a) (n : ℕ) :
    SameLine ((τ ^ n) a) a := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact refl _
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply]
    exact (ih.map τ).trans h
theorem pow_apply_of_dvd {K : Type*} [Field K] [Algebra K ℂ] {τ : ℂ ≃ₐ[K] ℂ}
    {n m : ℕ} (h : SameLine ((τ ^ n) a) a) (hn : n ∣ m) :
    SameLine ((τ ^ m) a) a := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_mul]
  exact h.pow_apply _
theorem pow_apply_of_representatives {K : Type*} [Field K] [Algebra K ℂ]
    (τ : ℂ ≃ₐ[K] ℂ) {e : ℕ} (z : Fin e → ℂ)
    (h : ∀ i : ℕ, ∃ j, SameLine ((τ ^ i) a) (z j)) :
    SameLine ((τ ^ e.factorial) a) a := by
  have h' : ∀ i : Fin (e+1), ∃ j, SameLine ((τ ^ i.val) a) (z j) := fun i => h _
  choose f hf using h'
  obtain ⟨i, j, hij, he⟩ : ∃ i j : Fin (e+1), i.val < j.val ∧ f i = f j := by
    obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨i, j, hlt, he⟩
    · exact ⟨j, i, hlt, he.symm⟩
  have hi := hf i
  rw [he] at hi
  have hji := (hf j).trans hi.symm
  have hpow : τ ^ j.val = τ ^ i.val * τ ^ (j.val - i.val) := by
    rw [← pow_add, Nat.add_sub_of_le hij.le]
  rw [hpow, AlgEquiv.mul_apply] at hji
  have hd := hji.map (τ ^ i.val).symm
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hd
  exact hd.pow_apply_of_dvd (Nat.dvd_factorial (by omega) (by omega))
end SameLine
variable {K : Type*} [Field K] [Algebra K ℂ] {y : ℂ}
theorem finite_orbit (hy : IsAlgebraic K y) :
    (Set.range fun τ : ℂ ≃ₐ[K] ℂ => τ y).Finite := by
  obtain ⟨p, hp, hp'⟩ := hy
  apply (p.rootSet_finite ℂ).subset
  rintro _ ⟨τ, rfl⟩
  rw [Polynomial.mem_rootSet, Polynomial.aeval_algHom_apply, hp', map_zero]
  exact ⟨hp, rfl⟩
theorem enum_orbit (hy : IsAlgebraic K y) :
    ∃ (e : ℕ), 0 < e ∧ ∃ z : Fin e → ℂ, Function.Injective z ∧
        Set.range z = Set.range (fun τ : ℂ ≃ₐ[K] ℂ => τ y) := by
  let s := Set.range (fun τ : ℂ ≃ₐ[K] ℂ => τ y)
  let : Fintype s := (finite_orbit hy).fintype
  have : Nonempty s := ⟨⟨y, 1, rfl⟩⟩
  let r := (Fintype.equivFin s).symm
  exact ⟨_, Fintype.card_pos, Subtype.val ∘ r, Subtype.val_injective.comp r.injective,
    show Set.range (Subtype.val ∘ r) = s by
      rw [Set.range_comp, r.surjective.range_eq, Set.image_univ, Subtype.range_val]⟩
theorem SameLine.transfer {a : ℂ} {n : ℕ} (h : SameLine a (y ^ n)) (hn : 0 < n)
    (τ : ℂ ≃ₐ[K] ℂ) (hτ : SameLine (τ a) a) : SameLine (τ y) y := by
  apply of_pow hn
  rw [← map_pow]
  exact (h.symm.map τ).trans (hτ.trans h)
theorem exists_normalized (hy : IsAlgebraic K y) :
    ∃ a : ℂ, IsAlgebraic K a ∧ (∃ n : ℕ, 0 < n ∧ SameLine a (y ^ n)) ∧
      ∀ τ σ : ℂ ≃ₐ[K] ℂ, SameLine (τ a) (σ a) → τ a = σ a := by
  let r := Set.range (fun τ : ℂ ≃ₐ[K] ℂ => τ y)
  let H : {t ∈ r | SameLine t y}.Finite :=
    (finite_orbit hy).subset (fun _ ht => ht.1)
  let s := H.toFinset
  let a := ∏ t ∈ s, t
  have mem (t : ℂ) : t ∈ s ↔ t ∈ r ∧ SameLine t y := H.mem_toFinset
  have pos : 0 < s.card := Finset.card_pos.mpr
    ⟨y, (mem y).mpr ⟨⟨1, rfl⟩, .refl _⟩⟩
  have line : SameLine a (y ^ s.card) := by
    rw [← Finset.prod_const]
    exact .prod fun t ht => ((mem t).mp ht).2
  refine ⟨a, ?_, ⟨_, pos, line⟩, ?_⟩
  · rw [← mem_algebraicClosure_iff]
    apply prod_mem
    intro t ht
    obtain ⟨τ, rfl⟩ := ((mem t).mp ht).1
    exact mem_algebraicClosure_iff.mpr (hy.algHom τ.toAlgHom)
  · have perm (ρ : ℂ ≃ₐ[K] ℂ) (h : SameLine (ρ y) y) (t : ℂ) (ht : t ∈ s) :
        ρ t ∈ s := by
      obtain ⟨⟨σ, rfl⟩, ht'⟩ := (mem t).mp ht
      exact (mem _).mpr ⟨⟨ρ * σ, rfl⟩, (ht'.map ρ).trans h⟩
    intro τ σ h
    let ρ := σ.symm * τ
    have hρ : SameLine (ρ y) y := line.transfer pos ρ <| by
      have h' := h.map σ.symm
      rw [AlgEquiv.symm_apply_apply] at h'
      exact h'
    have hρ' := hρ.symm.map ρ.symm
    rw [AlgEquiv.symm_apply_apply] at hρ'
    apply σ.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    change ρ a = a
    unfold a
    rw [map_prod]
    exact Finset.prod_bij' (fun t _ => ρ t) (fun t _ => ρ.symm t)
      (perm ρ hρ) (perm ρ.symm hρ')
      (fun _ _ => ρ.symm_apply_apply _) (fun _ _ => ρ.apply_symm_apply _) (fun _ _ => rfl)
public structure Seed (G : Subgroup (GL ι ℂ)) (x : Coord ι ν → ℂ) (y : ℂ) where
  D : Derivation ℚ ℂ ℂ
  L : Matrix (Coord ι ν) (Coord ι ν) ℤ
  D_x : D ∘ x = (L.map (Int.castRingHom ℂ)).mulVec x
  equivariance {R : Type} [CommRing R] (x' : Coord ι ν → R) (g : Matrix ι ι R) :
    (L.map (Int.castRingHom R)).mulVec (translate x' g) =
    translate ((L.map (Int.castRingHom R)).mulVec x') g
  w : ℂ
  w_eq : w = D y / y
  e : ℕ
  pos : 0 < e
  Y : Fin e → ℂ
  W : Fin e → ℂ
  injY : Function.Injective Y
  injW : Function.Injective W
  orbit : Set.range (fun i => (Y i, W i)) =
    Set.range (fun τ : ℂ ≃ₐ[argField x] ℂ => (τ y, τ w))
  moving : ∃ g ∈ G, ∃ σ : ℂ ≃ₐ[qbar] ℂ,
    σ ∘ x = translate x g.val ∧ σ w ∉ Set.range W
end
variable {G : Subgroup (GL ι ℂ)} {y : ℂ}
private theorem exists_good_log (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {s : Set ℂ} (hs : s.Finite) (hs' : ∀ a ∈ s, a ≠ 0) :
    ∃ D ∈ good x, ∀ a ∈ s, ∀ b ∈ s, D a / a = D b / b → SameLine a b := by
  let rs := Set.image2 (· / ·) s s \ (qbar : Set ℂ)
  have hrs : rs.Finite := (hs.image2 _ hs).sdiff
  obtain ⟨D, hD, hd⟩ := exists_good_fin hx hx' hrs fun _ ht => ht.2
  refine ⟨D, hD, fun a ha b hb h => ?_⟩
  have hz : D (a / b) = 0 := by
    have hcross := (div_eq_div_iff (hs' a ha) (hs' b hb)).mp h
    rw [D.leibniz_div, smul_eq_mul b, mul_comm b, hcross,
      smul_eq_mul a, mul_comm a, sub_self, smul_zero]
  apply SameLine.of_div_mem (hs' a ha) (hs' b hb)
  exact not_not.mp fun hno => hd _ ⟨⟨a, ha, b, hb, rfl⟩, hno⟩ hz
omit [Fintype ν] in
private theorem good_intertwine_orbit {D : Derivation ℚ ℂ ℂ} (hD : D ∈ good x)
    (hy : IsAlgebraic (argField x) y) (τ : ℂ ≃ₐ[argField x] ℂ) :
    τ (D y / y) = D (τ y) / τ y := by
  rw [map_div₀]
  congr 1
  refine good_intertwine hD (τ := τ.restrictScalars ℚ) (g := 1) ?_ ?_ hy
  · intro i j; rw [Matrix.one_apply]; split <;> simp
  · rw [translate_one]
    funext k
    exact τ.commutes ⟨x k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩
private theorem seed_of_line_motion (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    (hy : IsAlgebraic (argField x) y) (hy0 : y ≠ 0)
    (hsep : ∀ τ σ : ℂ ≃ₐ[argField x] ℂ, SameLine (τ y) (σ y) → τ y = σ y)
    (g : GL ι ℂ) (hg : g ∈ G) (hg' : ∀ i j, g i j ∈ qbar)
    (σ : ℂ ≃ₐ[qbar] ℂ) (hσ : σ ∘ x = translate x g.val)
    (hmove : ∀ τ : ℂ ≃ₐ[argField x] ℂ, ¬ SameLine (σ y) (τ y)) :
    Nonempty (Seed G x y) := by
  classical
  let s := insert (σ y) (Set.range fun τ : ℂ ≃ₐ[argField x] ℂ => τ y)
  have hs0 : ∀ a ∈ s, a ≠ 0 := by
    rintro _ (rfl | ⟨τ, rfl⟩) <;> exact (map_ne_zero _).mpr hy0
  obtain ⟨D, hD, hd⟩ := exists_good_log hx hx' ((finite_orbit hy).insert _) hs0
  obtain ⟨e, he, Y, hY, horbit⟩ := enum_orbit hy
  have witness (i) : ∃ τ : ℂ ≃ₐ[argField x] ℂ, τ y = Y i :=
    horbit.subset (Set.mem_range_self i)
  obtain ⟨a, ha⟩ := hD
  have hD : D ∈ good x := ⟨a, ha⟩
  refine ⟨{
    D := D, L := actMatrix a,
    D_x := by rw [actMatrix_mul]; exact funext ha,
    equivariance := by
      intro R _ x' g'
      rw [actMatrix_mul, actMatrix_mul, act_equivariance],
    w := D y / y, w_eq := rfl, e := e, pos := he, Y := Y, W := fun i => D (Y i) / Y i,
    injY := hY, injW := ?_, orbit := ?_, moving := ⟨g, hg, σ, hσ, ?_⟩ }⟩
  · intro i j h
    apply hY
    obtain ⟨τ, ht⟩ := witness i
    obtain ⟨ρ, hr⟩ := witness j
    change D (Y i) / Y i = D (Y j) / Y j at h
    rw [← ht, ← hr] at h ⊢
    exact hsep τ ρ <| hd _ (.inr ⟨τ, rfl⟩) _ (.inr ⟨ρ, rfl⟩) h
  · apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      obtain ⟨τ, ht⟩ := witness i
      exact ⟨τ, by dsimp only; rw [good_intertwine_orbit hD hy, ht]⟩
    · rintro _ ⟨τ, rfl⟩
      obtain ⟨i, hi⟩ := show τ y ∈ Set.range Y from horbit.symm ▸ Set.mem_range_self τ
      exact ⟨i, by dsimp only; rw [good_intertwine_orbit hD hy, hi]⟩
  · rintro ⟨i, hi⟩
    obtain ⟨τ, ht⟩ := witness i
    apply hmove τ
    apply hd _ (.inl rfl) _ (.inr ⟨τ, rfl⟩)
    have hint : σ (D y) = D (σ y) :=
      good_intertwine hD (τ := σ.restrictScalars ℚ) hg' hσ hy
    dsimp only at hi ⊢
    rw [ht, hi, map_div₀, hint]
omit [Fintype ν] in
theorem pow_translate
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ qbar)
    {σ : ℂ ≃ₐ[qbar] ℂ} (hσ : σ ∘ x = translate x g.val)
    (k : ℕ) :
    (σ ^ k) ∘ x = translate x (g ^ k).val ∧ ∀ i j, (g ^ k) i j ∈ qbar := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Units.val_one, translate_one]
    refine ⟨rfl, fun i j => ?_⟩
    change (1 : Matrix ι ι ℂ) i j ∈ qbar
    rw [Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Units.val_mul, translate_mul]
    constructor
    · change (σ ^ k) ∘ σ ∘ x = _
      have hm : g.val.map (σ ^ k) = g.val :=
        Matrix.ext fun i j => (σ ^ k).commutes ⟨_, hg i j⟩
      rw [hσ, map_translate, ih.1, hm]
    · intro i j
      exact sum_mem fun a _ => mul_mem (ih.2 i a) (hg a j)
section
theorem period_of_no_seed (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    (hy : IsAlgebraic (argField x) y)
    (h : ∀ (m : ℕ), 0 < m → ∀ a : ℂ, a ≠ 0 → SameLine a (y ^ m) → Seed G x a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∀ σ : ℂ ≃ₐ[qbar] ℂ, σ ∘ x = translate x g.val → SameLine ((σ ^ n) y) y := by
  by_cases hy0 : y = 0
  · subst y
    refine ⟨1, by decide, fun _ _ _ _ _ => ?_⟩
    rw [map_zero]
    exact .refl _
  obtain ⟨a, ha, ⟨m, hm, hm'⟩, hsep⟩ := exists_normalized hy
  have ha0 := hm'.ne (pow_ne_zero _ hy0)
  obtain ⟨e, _, Y, _, hY⟩ := enum_orbit ha
  refine ⟨e.factorial, Nat.factorial_pos _, fun g hg hg' σ hσ => ?_⟩
  apply hm'.transfer hm
  apply SameLine.pow_apply_of_representatives σ Y
  intro k
  obtain ⟨hσk, hgk⟩ := pow_translate hg' hσ k
  by_contra! hk
  have hs : Nonempty (Seed G x a) := by
    apply seed_of_line_motion hx hx' ha ha0 hsep (g ^ k) (G.pow_mem hg k) hgk (σ ^ k) hσk
    intro τ
    obtain ⟨i, hi⟩ := show τ a ∈ Set.range Y from hY.symm ▸ Set.mem_range_self τ
    rw [← hi]
    exact hk i
  exact h m hm a ha0 hm' hs.some
end
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix Function
section confluent
open Polynomial
variable {e : ℕ}
private theorem double_root_vanish {p : ℂ[X]} {y : Fin e → ℂ}
    (inj : Injective y) (deg : p.degree < (↑(2 * e : ℕ) : WithBot ℕ))
    (root : ∀ i, p.IsRoot (y i) ∧ (derivative p).IsRoot (y i)) :
    p = 0 := by
  classical
  by_contra hp
  have hd : p.roots.card < 2 * e := WithBot.coe_lt_coe.mp ((card_roots hp).trans_lt deg)
  let s := Finset.univ.map (⟨y, inj⟩ : Fin e ↪ ℂ)
  apply hd.not_ge
  calc
    _ = ∑ _x ∈ s, 2 := by simp [s, Nat.mul_comm]
    _ ≤ ∑ x ∈ s, p.roots.count x := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      rw [count_roots]
      exact (one_lt_rootMultiplicity_iff_isRoot hp).mpr (root i)
    _ ≤ ∑ x ∈ s ∪ p.roots.toFinset, p.roots.count x :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = _ := Multiset.sum_count_eq_card (fun _ h =>
      Finset.subset_union_right (Multiset.mem_toFinset.mpr h))
private theorem confluent_vanish {v : Fin (2 * e) → ℂ} {y : Fin e → ℂ}
    (inj : Injective y) (ne : ∀ i, y i ≠ 0)
    (h : ∀ i, ∑ a, v a * y i ^ a.val = 0)
    (h' : ∀ i, ∑ a, v a * (-(a.val : ℂ)) * y i ^ a.val = 0) :
    v = 0 := by
  let p := ∑ a, monomial a.val (v a)
  have hp : p = 0 := by
    apply double_root_vanish inj
    · simpa only [C_mul_X_pow_eq_monomial] using degree_sum_fin_lt v
    intro i
    unfold p Polynomial.IsRoot
    simp only [eval_finsetSum, map_sum, derivative_monomial, eval_monomial]
    refine ⟨h i, ?_⟩
    apply mul_right_cancel₀ (neg_ne_zero.mpr (ne i))
    rw [zero_mul, Finset.sum_mul, ← h' i]
    apply Finset.sum_congr rfl
    intro a _
    cases a.val with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one, pow_succ, mul_assoc, mul_neg, neg_mul]
  funext i
  have hc := congrArg (fun q => Polynomial.coeff q i.val) hp
  simpa [p, finsetSum_coeff, coeff_monomial, Fin.val_inj] using hc
private theorem frame_bijective
    {i₀ : Fin e} {c v : Matrix (Fin e) (Fin e) ℂ} {y : Fin e → ℂ}
    (inj : Injective y) (ne : ∀ i, y i ≠ 0) (hv : ∀ i, v i i₀ = 1)
    (hc : SemiconjBy v c (diagonal y)) :
    Bijective (bFrame i₀ c).mulVec := by
  suffices h : Injective (bFrame i₀ c).mulVecLin by
    refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp h⟩
    simp [two_mul]
  rw [injective_iff_map_eq_zero]
  intro u hu
  have eigen (i k) : y i ^ k = ∑ j, v i j * (c ^ k) j i₀ := by
    rw [← Matrix.mul_apply, (hc.pow_right k).eq, diagonal_pow, diagonal_mul, hv,
      mul_one, Pi.pow_apply]
  have reduce (z : Fin (2 * e) → ℂ)
      (hz : ∀ j, ∑ a, z a * (c ^ a.val) j i₀ = 0) (i) :
      ∑ a, z a * y i ^ a.val = 0 := by
    simp_rw [eigen, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    simp_rw [mul_left_comm _ (v i j), ← Finset.mul_sum, hz, mul_zero]
  apply confluent_vanish inj ne (reduce u ?_) (reduce _ ?_)
  · intro j
    convert! congrFun hu (.inl j) using 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro j
    convert! congrFun hu (.inr j) using 1
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).trans (mul_comm ..)
end confluent
open MvPolynomial
section denominators
section
variable {R E κ : Type*} [CommRing R] [Field E] [Finite κ]
theorem clear_of_closure (f : R →+* E) {z : κ → E}
    (hz : ∀ i, z i ∈ Subfield.closure (Set.range f)) :
    ∃ d, f d ≠ 0 ∧ ∃ c : κ → R, ∀ i, f d * z i = f (c i) := by
  classical
  let := Fintype.ofFinite κ
  have hle : Subring.closure (Set.range f) ≤ f.range :=
    Subring.closure_le.mpr Set.Subset.rfl
  have one (i : κ) : ∃ d, f d ≠ 0 ∧ ∃ c, f d * z i = f c := by
    obtain ⟨x, hx, y, hy, he⟩ := Subfield.mem_closure_iff.mp (hz i)
    obtain ⟨c, rfl⟩ := hle hx
    obtain ⟨d, rfl⟩ := hle hy
    by_cases hd : f d = 0
    · exact ⟨1, by simp, 0, by simp [← he, hd]⟩
    exact ⟨d, hd, c, by rw [← he, mul_div_cancel₀ _ hd]⟩
  choose d hd c hc using one
  refine ⟨∏ i, d i, ?_, fun i => (∏ j ∈ Finset.univ.erase i, d j) * c i, fun i => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, map_mul, mul_assoc, hc]
variable {ν : Type*}
private theorem clear_of_adjoin_aux {K : Type*} [Field K] [Algebra K E] [Algebra R E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin K (Set.range x))
    (hk : ∀ S : Subfield E, (∀ a : R, algebraMap R E a ∈ S) →
      ∀ a, algebraMap K E a ∈ S) :
    ∃ d : MvPolynomial ν R, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν R, ∀ i, aeval x d * z i = aeval x (c i) := by
  let f := aeval (R := R) x
  let S := Subfield.closure (Set.range f)
  have hR (a) : algebraMap R E a ∈ S :=
    Subfield.subset_closure ⟨_, f.commutes a⟩
  have le : IntermediateField.adjoin K (Set.range x) ≤ S.toIntermediateField (hk S hR) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact Subfield.subset_closure ⟨X i, aeval_X x i⟩
  exact clear_of_closure f.toRingHom (z := z) fun i => le (hz i)
theorem clear_of_adjoin {K : Type*} [Field K] [Algebra K E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin K (Set.range x)) :
    ∃ d : MvPolynomial ν K, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν K, ∀ i, aeval x d * z i = aeval x (c i) :=
  clear_of_adjoin_aux hz (fun _ => id)
theorem clear_of_rat_adjoin [CharZero E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ d : MvPolynomial ν ℤ, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν ℤ, ∀ i, aeval x d * z i = aeval x (c i) :=
  clear_of_adjoin_aux hz (fun S _ a => SubfieldClass.ratCast_mem S a)
end
end denominators
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
  {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
namespace Seed
variable (s : Seed G x y)
private theorem to_auto (i : Fin s.e) :
    ∃ τ : ℂ ≃ₐ[(argField x)] ℂ, τ y = s.Y i ∧ τ s.w = s.W i := by
  simpa only [Set.mem_range, Prod.mk.injEq] using s.orbit.subset (Set.mem_range_self i)
private theorem from_auto (τ : ℂ ≃ₐ[(argField x)] ℂ) :
    ∃ i, s.Y i = τ y ∧ s.W i = τ s.w := by
  simpa only [Set.mem_range, Prod.mk.injEq] using s.orbit.symm.subset (Set.mem_range_self τ)
private theorem base : ∃ i, s.Y i = y ∧ s.W i = s.w := s.from_auto 1
private theorem vdet : (vandermonde s.W).det ≠ 0 :=
  det_vandermonde_ne_zero_iff.mpr s.injW
private theorem vunit : IsUnit (vandermonde s.W) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr s.vdet)
private theorem linearIndependent :
    LinearIndependent (argField x) (fun i : Fin s.e => s.w ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  suffices h : (fun j => (g j : ℂ)) = 0 from Subtype.ext (congrFun h i)
  apply mulVec_injective_iff_isUnit.mpr s.vunit
  rw [mulVec_zero]
  ext k
  change ∑ j, s.W k ^ j.val * (g j : ℂ) = 0
  obtain ⟨τ, -, hk⟩ := s.to_auto k
  have h := congrArg τ hg
  simp only [map_sum, map_mul, AlgEquiv.commutes, map_pow, map_zero, hk, Algebra.smul_def] at h
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
private theorem interpolate
    (f : ℂ → ℂ → ℂ) (hf : ∀ a b, ∀ τ : ℂ ≃ₐ[(argField x)] ℂ, τ (f a b) = f (τ a) (τ b)) :
    ∃ v : Fin s.e → ℂ, (∀ i, v i ∈ (argField x)) ∧
      ∀ k, f (s.Y k) (s.W k) = ∑ i, v i * s.W k ^ i.val := by
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.mpr s.vunit (fun k => f (s.Y k) (s.W k))
  have hv' (k) : ∑ i, s.W k ^ i.val * v i = f (s.Y k) (s.W k) := congrFun hv k
  refine ⟨v, ?_, fun k => by rw [← hv']; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩
  intro i
  apply (Fields.fixed_iff_mem (argField x) _).mp
  intro τ
  suffices τ ∘ v = v from congrFun this i
  apply mulVec_injective_iff_isUnit.mpr s.vunit
  rw [hv]
  funext k
  obtain ⟨σ, hy, hw⟩ := s.to_auto k
  obtain ⟨j, hy', hw'⟩ := s.from_auto (τ.symm * σ)
  have h := congrArg τ (hv' j)
  simp only [map_sum, map_mul, map_pow, hf, hy', hw', AlgEquiv.mul_apply,
    AlgEquiv.apply_symm_apply, hy, hw] at h
  exact h
private theorem interpolate_clear {κ : Type} [Finite κ]
    (f : κ → ℂ → ℂ → ℂ)
    (hf : ∀ j a b, ∀ τ : ℂ ≃ₐ[(argField x)] ℂ, τ (f j a b) = f j (τ a) (τ b)) :
    ∃ d : MvPolynomial (Coord ι ν) ℤ, aeval x d ≠ 0 ∧
      ∃ u : κ → Fin s.e → MvPolynomial (Coord ι ν) ℤ,
      ∀ j k, aeval x d * f j (s.Y k) (s.W k) =
        ∑ i, aeval x (u j i) * s.W k ^ i.val := by
  choose v hv hv' using fun j => s.interpolate (f j) (hf j)
  obtain ⟨d, hd, u, hu⟩ := clear_of_rat_adjoin (z := uncurry v)
    (x := x) (fun ji => hv ji.1 ji.2)
  refine ⟨d, hd, curry u, fun j k => ?_⟩
  rw [hv', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [curry_apply, ← hu, mul_assoc]
  rfl
private theorem no_extra {d : ℂ} {u : Fin s.e → ℂ}
    (hd : d ≠ 0)
    (hu : ∀ k, d * s.W k ^ s.e = ∑ i, u i * s.W k ^ i.val)
    {w : ℂ} (nw : w ∉ Set.range s.W) :
    d * w ^ s.e ≠ ∑ i, u i * w ^ i.val := by
  intro hw
  have inj := Fin.snoc_injective_iff.mpr ⟨s.injW, nw⟩
  have eq : (Fin.snoc u (-d) : Fin _ → ℂ) = 0 := by
    apply eq_zero_of_forall_index_sum_mul_pow_eq_zero inj
    intro j
    rw [Fin.sum_univ_castSucc]
    induction j using Fin.lastCases <;> simp [← hu, ← hw]
  exact hd (by simpa using congrFun eq (Fin.last _))
variable {d : MvPolynomial (Coord ι ν) ℤ}
private theorem moves
    {u : Fin s.e → MvPolynomial (Coord ι ν) ℤ}
    (hd : aeval x d ≠ 0)
    (hu : ∀ k, aeval x d * s.W k ^ s.e = ∑ i, aeval x (u i) * s.W k ^ i.val) :
    ∃ i, ∃ g ∈ G,
      aeval x (u i) * aeval (translate x g.val) d ≠
      aeval (translate x g.val) (u i) * aeval x d := by
  obtain ⟨g, hg, σ, hσ, nw⟩ := s.moving
  by_contra! h
  have hmap (p : MvPolynomial (Coord ι ν) ℤ) :
      aeval (translate x g.val) p = σ (aeval x p) := by
    rw [← hσ]
    exact (DFunLike.congr_fun (comp_aeval x (σ.restrictScalars ℤ).toAlgHom) p).symm
  apply s.no_extra (u := fun i => aeval x (u i)) hd hu nw
  obtain ⟨k, -, hk⟩ := s.base
  have eq := congrArg σ (hu k)
  simp only [hk, map_mul, map_pow, map_sum] at eq
  apply mul_left_cancel₀ ((map_ne_zero σ).mpr hd)
  rw [mul_left_comm, eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := h i g hg
  simp only [hmap] at hi
  rw [← mul_assoc, ← mul_assoc, mul_comm (aeval x d), ← hi,
    mul_comm (aeval x (u i))]
private theorem det_frame (hy : y ≠ 0)
    {c : Matrix (Fin s.e) (Fin s.e) (MvPolynomial (Coord ι ν) ℤ)}
    (hd : aeval x d ≠ 0)
    (hc : ∀ k j, aeval x d * s.Y k * s.W k ^ j.val =
      ∑ i, aeval x (c i j) * s.W k ^ i.val) :
    c.det ≠ 0 ∧ Bijective (bFrame ⟨0, s.pos⟩ (c.map (aeval x))).mulVec := by
  let f := fun k => aeval x d * s.Y k
  have ne (k) : f k ≠ 0 := by
    obtain ⟨τ, hk, -⟩ := s.to_auto k
    unfold f
    rw [← hk]
    exact mul_ne_zero hd ((map_ne_zero τ).mpr hy)
  have h : vandermonde s.W * c.map (aeval x) = diagonal f * vandermonde s.W := by
    ext k j
    rw [diagonal_mul, vandermonde_apply]
    unfold f
    rw [hc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  constructor
  · have hdet := congrArg det h
    have hmap : aeval x c.det = (c.map (aeval x)).det := (aeval x).map_det c
    intro hz
    rw [det_mul, det_mul, ← hmap, hz, map_zero, mul_zero, det_diagonal] at hdet
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ne i) s.vdet hdet.symm
  · refine frame_bijective ?_ ne ?_ h
    · exact fun _ _ e => s.injY (mul_left_cancel₀ hd e)
    · exact fun _ => pow_zero _
include s in
theorem witness (hx : AlgebraicIndependent ℚ x) (hy : y ≠ 0) :
    Nonempty (Witness G x y) := by
  let f (j : Option (Fin s.e)) (y w : ℂ) : ℂ :=
    j.elim (w ^ s.e) fun i => y * w ^ i.val
  obtain ⟨d, hd, u, hu⟩ := s.interpolate_clear f (by
    rintro (_|i) a b τ <;> simp [f])
  let c := Matrix.of fun i j => u (some j) i
  have hc (k j) : aeval x d * s.Y k * s.W k ^ j.val =
      ∑ i, aeval x (c i j) * s.W k ^ i.val := by
    rw [mul_assoc]
    exact hu (some j) k
  obtain ⟨det_ne, frame⟩ := s.det_frame (c := c) hy hd hc
  obtain ⟨k, hyk, hwk⟩ := s.base
  exact ⟨{
    D := s.D
    L := s.L
    w := s.w
    e := s.e
    d := d
    u := u none
    c := c
    indep := hx
    y_ne := hy
    D_x := s.D_x
    equivariance := s.equivariance
    w_eq := s.w_eq
    e_pos := s.pos
    d_ne := hd
    linearIndependent := s.linearIndependent
    w_pow := by rw [← hwk]; exact hu none k
    y_mul := by
      intro j
      have h := hc k j
      rw [hyk, hwk] at h
      exact h
    moves := s.moves hd (hu none)
    det_ne := det_ne
    frame := frame
  }⟩
end Seed
section
open Groups IntermediateField
variable {K : IntermediateField ℚ ℂ}
theorem ai_qbar_iff {I : Type} {a : I → ℂ} :
    AlgebraicIndependent qbar a ↔ AlgebraicIndependent ℚ a := by
  rw [qbar, ← acl_bot, ai_acl_iff, ai_bot]
theorem translate_indep (hx : AlgebraicIndependent K x)
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ K) :
    AlgebraicIndependent K (translate x g.val) := by
  let z := translate x g.val
  let L := K.adjoinSet (Set.range z)
  have hK : K ≤ L := le_adjoinSet ..
  have hz (c) : z c ∈ L := subset_adjoinSet _ _ (Set.mem_range_self c)
  have hg' : ∀ i j, (g⁻¹) i j ∈ K := by
    rwa [← matrixField_le_iff, matrixField_inv, matrixField_le_iff]
  have he : translate z (g⁻¹).val = x := by
    rw [show z = translate x g.val from rfl, ← translate_mul, Units.mul_inv, translate_one]
  apply hx.replace_finite
  intro c
  suffices h : x c ∈ L from mem_acl.mp (le_acl _ h)
  rw [← he]
  rcases c with (⟨i,j⟩|c)
  · rw [translate_inl]
    exact sum_mem fun _ _ => mul_mem (hz _) (hK (hg' _ _))
  · exact hz (.inr c)
theorem exists_translate_auto (hx : AlgebraicIndependent K x)
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ K) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, σ ∘ x = translate x g.val := by
  obtain ⟨σ, hσ⟩ := Fields.exists_auto_ai hx (translate_indep hx hg)
  exact ⟨σ, funext hσ⟩
theorem lift_of_no_witness (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {s : Set ℂ} (hs : s.Finite) (hs' : ∀ y ∈ s, IsAlgebraic (argField x) y)
    (h : ∀ y ∈ s, ∀ (m : ℕ), 0 < m → ∀ a, SameLine a (y ^ m) → Witness G x a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, σ ∘ x = translate x (g ^ n).val ∧
        ∀ y ∈ s, SameLine (σ y) y := by
  let := hs.fintype
  choose n hn hp using fun y : s =>
    period_of_no_seed (G := G) hx hx' (hs' y y.prop) (fun m hm a ha hl seed =>
      h y y.prop m hm a hl (seed.witness hx ha).some)
  refine ⟨∏ y, n y, Finset.prod_pos fun i _ => hn i, fun g hg hg' => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_translate_auto (ai_qbar_iff.mpr hx) hg'
  refine ⟨_, (pow_translate hg' hσ _).1, fun y hy => ?_⟩
  exact (hp ⟨y,hy⟩ g hg hg' σ hσ).pow_apply_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
open Cardinal
theorem countable_field_adjoin (F : Type) [Field F] [Countable F] [Algebra F ℂ]
    {s : Set ℂ} (hs : s.Countable) :
    Countable (adjoin F s) :=
  mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le F s).trans
    (sup_le (sup_le mk_le_aleph0 hs.le_aleph0) le_rfl))
theorem exists_indep_in (F : Type) [Field F] [Countable F] [Algebra F ℂ]
    (I : Type) [Countable I] {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ a : I → ℂ, (∀ i, a i ∈ s) ∧ AlgebraicIndependent F a := by
  obtain ⟨t, sub, ind, span⟩ := exists_basis_subset F s
  have ht : ¬ t.Countable := by
    intro ht
    have := countable_field_adjoin F ht
    exact hs ((Algebraic.countable (adjoin F t) ℂ).mono fun z hz => mem_acl.mp (span hz))
  have lt : ℵ₀ < #t := by
    rwa [← not_le, mk_le_aleph0_iff, Set.countable_coe_iff]
  obtain ⟨e⟩ : Nonempty (I ↪ t) := show #I ≤ #t from mk_le_aleph0.trans lt.le
  exact ⟨_, fun i => sub (e i).prop, ind.comp e e.injective⟩
theorem isUnit_of_indep {F : Type*} [Field F] [Algebra F ℂ] {a : Matrix ι ι ℂ}
    (ha : AlgebraicIndependent F (fun ij : ι × ι => a ij.1 ij.2)) :
    IsUnit a := by
  let m : Matrix ι ι (MvPolynomial (ι × ι) F) := .of (fun i j => X (i,j))
  have eval (b : Matrix ι ι ℂ) :
      aeval (fun ij : ι × ι => b ij.1 ij.2) m.det = b.det := by
    rw [AlgHom.map_det]
    congr 1
    exact Matrix.ext fun i j => aeval_X _ (i,j)
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  have hm : m.det = 0 := ha (by rw [eval, h, map_zero])
  simpa [hm] using eval 1
private abbrev entries (p : GL ι ℂ) (ij : ι × ι) : ℂ := p ij.1 ij.2
private theorem exists_pad (p : GL ι ℂ) {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ M : GL ι ℂ, (∀ i j, M i j ∈ s) ∧ AlgebraicIndependent ℚ (entries (M*p)) := by
  have : Countable (matrixField ℚ p) :=
    countable_field_adjoin ℚ (Set.countable_range _)
  obtain ⟨a, mem, ha⟩ := exists_indep_in (matrixField ℚ p) (Coord ι Empty) hs
  have u : IsUnit (block a) := isUnit_of_indep (ha.comp Sum.inl Sum.inl_injective)
  refine ⟨u.unit, fun i j => mem (.inl (i,j)), ?_⟩
  exact ai_bot.mp (((translate_indep ha (matrixField_mem ℚ p)).comp
    Sum.inl Sum.inl_injective).mono_base bot_le)
private theorem finite_basis_for
    (K : IntermediateField ℚ ℂ) (S : Set ℂ) {s : Set ℂ}
    (fin : s.Finite) (span : s ⊆ (K.adjoinSet S).acl) :
    ∃ t ⊆ S, t.Finite ∧ AlgebraicIndependent K ((↑) : t → ℂ) ∧
      s ⊆ (K.adjoinSet t).acl := by
  obtain ⟨b, sub, ind, basis⟩ := K.exists_basis_subset' S
  have e : (K.adjoinSet S).acl ≤ (K.adjoinSet b).acl :=
    acl_le_acl.mpr (adjoinSet_le_iff.mpr
      ⟨(le_adjoinSet _ _).trans (le_acl _), basis⟩)
  have h (z) (hz : z ∈ s) : z ∈ (K.adjoinSet (Set.range ((↑) : b → ℂ))).acl := by
    rw [Subtype.range_coe]
    exact e (span hz)
  choose f hf using fun z : s => mem_acl_adjoinSet_range.mp (h z z.prop)
  let t := ⋃ z, Subtype.val '' (f z : Set b)
  have ht : t ⊆ b := by
    apply Set.iUnion_subset
    rintro z _ ⟨a, -, rfl⟩
    exact a.prop
  have := fin.to_subtype
  refine ⟨t, ht.trans sub, Set.finite_iUnion (fun z => (f z).finite_toSet.image _),
    ind.mono ht, fun z hz => ?_⟩
  let i : s := ⟨z,hz⟩
  have sub' : Subtype.val '' (f i : Set b) ⊆ t :=
    Set.subset_iUnion (fun j => Subtype.val '' (f j : Set b)) i
  exact acl_mono (adjoinSet_mono (K := K) le_rfl sub') (hf i)
variable {S : IntermediateField qbar ℂ} {M p : GL ι ℂ} {s : Set ℂ}
private theorem field_le_padded (hm : ∀ i j, M i j ∈ S) :
    (S ⊔ matrixField qbar p).restrictScalars ℚ ≤
      (matrixField ℚ (M*p)).adjoinSet S := by
  rw [← restrictScalars_sup, sup_le_iff]
  refine ⟨fun _ h => subset_adjoinSet _ _ h, ?_⟩
  have hp : matrixField ℚ p ≤ (matrixField ℚ (M*p)).adjoinSet S := by
    nth_rw 1 [← inv_mul_cancel_left M p]
    refine matrixField_mul_le ?_ (le_adjoinSet _ _)
    rw [matrixField_inv]
    exact matrixField_le_iff.mpr fun i j => subset_adjoinSet _ _ (hm i j)
  refine (restrictScalars_adjoin ℚ qbar (Set.range (entries p))).le.trans (adjoin_le_iff.mpr ?_)
  exact Set.union_subset (fun a ha => subset_adjoinSet _ _ (S.algebraMap_mem ⟨a,ha⟩))
    (adjoin_le_iff.mp hp)
private theorem lift_indep_block {s : Set ℂ} (ind : AlgebraicIndependent ℚ (entries p))
    (fin : s.Finite) (alg : s ⊆ ((matrixField ℚ p).adjoinSet S).acl)
    (h : ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ i, z i ∈ S) →
      ∀ y ∈ s, ∀ (m : ℕ), 0 < m → ∀ a, SameLine a (y ^ m) →
      Witness G (glueCoords p.val z) a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, GeneralLinearGroup.map σ.toAlgHom.toRingHom p = p * g ^ n ∧
        ∀ y ∈ s, SameLine (σ y) y := by
  obtain ⟨t, sub, ft, it, span⟩ := finite_basis_for (matrixField ℚ p) S fin alg
  let := ft.fintype
  let z : t → ℂ := Subtype.val
  let x := glueCoords p.val z
  have ix : AlgebraicIndependent ℚ x :=
    ai_sum_iff.mpr ⟨ind, it⟩
  have le : (matrixField ℚ p).adjoinSet t ≤ argField x := by
    rw [adjoinSet_le_iff, matrixField_le_iff]
    exact ⟨fun i j => subset_adjoin _ _ ⟨Sum.inl (i,j), rfl⟩,
      fun a ha => subset_adjoin _ _ ⟨Sum.inr ⟨a,ha⟩, rfl⟩⟩
  obtain ⟨n, hn, lift⟩ := lift_of_no_witness (G := G) ix p.isUnit fin
    (fun _ hy => mem_acl.mp (acl_mono le (span hy))) (h z fun i => sub i.prop)
  refine ⟨n, hn, fun g hg hg' => ?_⟩
  obtain ⟨σ, hσ, lines⟩ := lift g hg hg'
  exact ⟨σ, Units.ext (congrArg block hσ), lines⟩
theorem lift_matrix_of_no_witness
    (hS : ¬ (S : Set ℂ).Countable)
    (hy : IsAlgebraic ↥(S ⊔ matrixField qbar p) y)
    (h : ∀ M : GL ι ℂ, (∀ i j, M i j ∈ S) →
      ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ i, z i ∈ S) →
      ∀ c ∈ S, ∀ m : ℕ, Witness G (glueCoords (M*p).val z) (c * y ^ m) → False)
    (fin : s.Finite) (small : s ⊆ S) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, GeneralLinearGroup.map σ.toAlgHom.toRingHom p = p * g ^ n ∧
        SameLine (σ y) y ∧ ∀ a ∈ s, σ a = a := by
  obtain ⟨M, hm, ind⟩ := exists_pad p hS
  let t := s ∪ Set.range (entries M)
  let u := t ∪ (· + 1) '' t
  have ft := fin.union (Set.finite_range (entries M))
  have fu : (insert y u).Finite := (ft.union (ft.image _)).insert _
  have st : t ⊆ S := Set.union_subset small (Set.range_subset_iff.mpr fun i => hm i.1 i.2)
  have su : u ⊆ S := Set.union_subset st (Set.image_subset_iff.mpr
    fun _ ha => add_mem (st ha) (one_mem _))
  have alg : insert y u ⊆ ((matrixField ℚ (M*p)).adjoinSet S).acl := by
    rintro _ (rfl|ha)
    · exact acl_mono (field_le_padded hm) (mem_acl.mpr hy)
    · exact le_acl _ (subset_adjoinSet _ _ (su ha))
  obtain ⟨n, hn, lift⟩ := lift_indep_block (G := G) ind fu alg (by
    intro ν _ z hz b hb m _ a ha
    obtain ⟨c, hc, -, rfl⟩ := ha
    have cs : c ∈ S := S.algebraMap_mem ⟨c,hc⟩
    rcases hb with (rfl|hb)
    · exact h M hm z hz c cs m
    · simpa only [pow_zero, mul_one] using
        h M hm z hz _ (mul_mem cs (pow_mem (su hb) m)) 0)
  refine ⟨n, hn, fun g hg hg' => ?_⟩
  obtain ⟨σ, hp, lines⟩ := lift g hg hg'
  have fixed (a) (ha : a ∈ t) : σ a = a :=
    SameLine.eq_of_add_one σ (lines _ (.inr (.inl ha)))
      (lines _ (.inr (.inr ⟨_,ha,rfl⟩)))
  refine ⟨σ, ?_, lines _ (.inl rfl), fun a ha => fixed a (.inl ha)⟩
  have hM : GeneralLinearGroup.map σ.toAlgHom.toRingHom M = M :=
    Units.ext (Matrix.ext fun i j => fixed (M i j) (.inr ⟨(i,j), rfl⟩))
  rwa [map_mul, hM, mul_assoc, mul_right_inj] at hp
end
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix Set
variable {X Y Z : Type} [Preaffine X] [Preaffine Y] [Preaffine Z]
theorem regular_id : Regular (id : X → X) :=
  fun _ hg => hg
theorem regular_id' : Regular (fun x : X => x) := regular_id
theorem regular_const {y : Y} : Regular (fun _ : X => y) :=
  fun g _ => (coords X).algebraMap_mem (g y)
theorem Regular.comp {f : X → Y} {g : Y → Z}
    (hg : Regular g) (hf : Regular f) : Regular (g ∘ f) :=
  fun _ hp => hf (hg hp)
theorem Regular.comp' {f : X → Y} {g : Y → Z}
    (hg : Regular g) (hf : Regular f) : Regular fun x => g (f x) :=
  hg.comp hf
theorem Regular.congr {f g : X → Y} (hf : Regular f) (h : ∀ x, f x = g x) :
    Regular g :=
  funext h ▸ hf
@[simp] theorem point_apply (x : X) (f : coords X) : point x f = f.val x := rfl
@[simp] theorem Regular.pull_apply {f : X → Y} (hf : Regular f)
    (p : coords Y) (x : X) : (hf.pull p).val x = p.val (f x) :=
  rfl
theorem Regular.point_comp_pull {f : X → Y} (hf : Regular f) (x : X) :
    (point x).comp hf.pull = point (f x) :=
  rfl
theorem Regular.pull_comp {f : X → Y} {g : Y → Z}
    (hg : Regular g) (hf : Regular f) :
    (hg.comp hf).pull = hf.pull.comp hg.pull :=
  rfl
@[simp] theorem pull_id :
    (regular_id (X := X)).pull = AlgHom.id ℂ (coords X) := rfl
omit [Preaffine X] [Preaffine Y] in
@[simp] theorem functionPull_apply (f : X → Y) (g : Y → ℂ) (x : X) :
    functionPull f g x = g (f x) := rfl
theorem regular_iff_le_comap {f : X → Y} :
    Regular f ↔ coords Y ≤ (coords X).comap (functionPull f) :=
  .rfl
theorem regular_iff_map_le {f : X → Y} :
    Regular f ↔ (coords Y).map (functionPull f) ≤ coords X :=
  regular_iff_le_comap.trans Subalgebra.map_le.symm
theorem regular_iff {f : X → ℂ} : Regular f ↔ f ∈ coords X := by
  constructor
  · intro hf
    have h : (id : ℂ → ℂ) ∈ coords ℂ :=
      Algebra.subset_adjoin (mem_singleton _)
    exact hf h
  · intro hf
    apply regular_iff_le_comap.mpr
    apply Algebra.adjoin_le
    rintro _ rfl
    exact hf
theorem Regular.mem_coords {f : X → ℂ} (hf : Regular f) : f ∈ coords X :=
  regular_iff.mp hf
theorem regular_coord (f : coords X) : Regular f.val :=
  regular_iff.mpr f.property
public def Regular.coord {f : X → ℂ} (hf : Regular f) : coords X := ⟨f, hf.mem_coords⟩
@[simp] theorem Regular.coord_val {f : X → ℂ} (hf : Regular f) : hf.coord.val = f := rfl
theorem regular_of_generators {f : X → Y} {s : Set (Y → ℂ)}
    (hs : coords Y ≤ Algebra.adjoin ℂ s)
    (h : ∀ g ∈ s, Regular (fun x => g (f x))) : Regular f :=
  regular_iff_le_comap.mpr <| hs.trans <| Algebra.adjoin_le fun g hg => (h g hg).mem_coords
theorem regular_fst : Regular (Prod.fst : X × Y → X) :=
  regular_iff_map_le.mpr le_sup_left
theorem regular_snd : Regular (Prod.snd : X × Y → Y) :=
  regular_iff_map_le.mpr le_sup_right
theorem Regular.fst {f : X → Y × Z} (hf : Regular f) :
    Regular fun x => (f x).1 := regular_fst.comp hf
theorem Regular.snd {f : X → Y × Z} (hf : Regular f) :
    Regular fun x => (f x).2 := regular_snd.comp hf
theorem Regular.prodMk {f : X → Y} {g : X → Z}
    (hf : Regular f) (hg : Regular g) : Regular fun x => (f x, g x) :=
  regular_iff_le_comap.mpr <| sup_le
    (Subalgebra.map_le.mpr fun _ h => hf h)
    (Subalgebra.map_le.mpr fun _ h => hg h)
theorem regular_prod_iff {f : X → Y × Z} :
    Regular f ↔ Regular (fun x => (f x).1) ∧ Regular (fun x => (f x).2) :=
  ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prodMk h.2⟩
theorem regular_prod_swap : Regular (Prod.swap : X × Y → Y × X) :=
  regular_snd.prodMk regular_fst
section Pi
variable {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]
theorem regular_apply (i : ι) : Regular fun x : ∀ i, A i => x i :=
  regular_iff_map_le.mpr (le_iSup (fun i => (coords (A i)).map
    (functionPull (fun x : ∀ i, A i => x i))) i)
theorem Regular.apply {f : X → (∀ i, A i)} (hf : Regular f) (i : ι) :
    Regular fun x => f x i :=
  (regular_apply i).comp hf
theorem regular_pi {f : X → (∀ i, A i)} (h : ∀ i, Regular (fun x => f x i)) :
    Regular f :=
  regular_iff_le_comap.mpr <| iSup_le fun i => Subalgebra.map_le.mpr fun _ hg => h i hg
theorem regular_pi_iff {f : X → (∀ i, A i)} :
    Regular f ↔ ∀ i, Regular (fun x => f x i) :=
  ⟨fun h => h.apply, regular_pi⟩
end Pi
public def ZInducing (f : X → Y) : Prop :=
  coords X = (coords Y).map (functionPull f)
theorem ZInducing.regular {f : X → Y} (hf : ZInducing f) : Regular f :=
  regular_iff_map_le.mpr (le_of_eq hf.symm)
theorem ZInducing.exists_extend {f : X → Y} (hf : ZInducing f)
    {g : X → ℂ} (hg : Regular g) : ∃ h : Y → ℂ, Regular h ∧ h ∘ f = g := by
  have h : g ∈ (coords Y).map (functionPull f) := hf ▸ hg.mem_coords
  obtain ⟨h, hreg, heq⟩ := Subalgebra.mem_map.mp h
  exact ⟨h, regular_iff.mpr hreg, heq⟩
theorem ZInducing.surjective_pull {f : X → Y} (hf : ZInducing f) :
    Function.Surjective hf.regular.pull := by
  intro g
  obtain ⟨h, hreg, heq⟩ := hf.exists_extend (regular_coord g)
  exact ⟨hreg.coord, Subtype.ext heq⟩
theorem Regular.zInducing_iff {f : X → Y} (hf : Regular f) :
    ZInducing f ↔ Function.Surjective hf.pull := by
  refine ⟨fun h => h.surjective_pull, fun h => le_antisymm ?_ (regular_iff_map_le.mp hf)⟩
  intro g hg
  obtain ⟨p, hp⟩ := h ⟨g, hg⟩
  exact Subalgebra.mem_map.mpr ⟨p.val, p.property, congrArg Subtype.val hp⟩
theorem ZInducing.regular_iff {g : Y → Z} (hg : ZInducing g) {f : X → Y} :
    Regular f ↔ Regular (g ∘ f) := by
  refine ⟨fun h => hg.regular.comp h, fun h p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hg.exists_extend (Groups.regular_iff.mpr hp)
  exact h hq.mem_coords
theorem ZInducing.comp {f : X → Y} {g : Y → Z}
    (hg : ZInducing g) (hf : ZInducing f) : ZInducing (g ∘ f) := by
  refine (hg.regular.comp hf.regular).zInducing_iff.mpr ?_
  exact hf.surjective_pull.comp hg.surjective_pull
theorem zInducing_id : ZInducing (id : X → X) :=
  regular_id.zInducing_iff.mpr (fun x => ⟨x, rfl⟩)
theorem zInducing_subtype_val {p : X → Prop} : ZInducing (@Subtype.val X p) := rfl
theorem regular_subtype_val {p : X → Prop} : Regular (@Subtype.val X p) :=
  zInducing_subtype_val.regular
theorem Regular.subtype_mk {p : Y → Prop} {f : X → Y}
    (hf : Regular f) (h : ∀ x, p (f x)) :
    Regular fun x => (⟨f x, h x⟩ : Subtype p) :=
  zInducing_subtype_val.regular_iff.mpr hf
theorem Regular.subtype_val {p : Y → Prop} {f : X → Subtype p}
    (hf : Regular f) : Regular (fun x => (f x).val) :=
  regular_subtype_val.comp hf
theorem regular_subtype_iff {p : Y → Prop} {f : X → Subtype p} :
    Regular f ↔ Regular (fun x => (f x).val) :=
  zInducing_subtype_val.regular_iff
theorem Regular.restrict {f : X → Y} (hf : Regular f) (s : Set X) :
    Regular (s.domRestrict f) :=
  hf.comp regular_subtype_val
theorem Regular.codRestrict {f : X → Y} (hf : Regular f) {s : Set Y}
    (h : ∀ x, f x ∈ s) : Regular (s.codRestrict f h) :=
  hf.subtype_mk h
theorem Regular.mapsTo_restrict {f : X → Y} (hf : Regular f)
    {s : Set X} {t : Set Y} (h : MapsTo f s t) :
    Regular (MapsTo.restrict f s t h) :=
  regular_subtype_iff.mpr (hf.restrict s)
theorem regular_inclusion {s t : Set X} (h : s ⊆ t) :
    Regular (inclusion h) :=
  regular_subtype_iff.mpr regular_subtype_val
theorem regular_on_iff {s : Set X} {f : s → ℂ} :
    Regular f ↔ ∃ g : X → ℂ, Regular g ∧ ∀ x : s, g x.val = f x := by
  constructor
  · intro hf
    obtain ⟨g, hg, rfl⟩ := zInducing_subtype_val.exists_extend hf
    exact ⟨g, hg, fun _ => rfl⟩
  · rintro ⟨g, hg, h⟩
    exact (hg.restrict s).congr h
section Units
variable [Monoid Y]
theorem zInducing_units : ZInducing (fun x : Yˣ => ((x : Y), (↑(x⁻¹) : Y))) := rfl
theorem regular_units_iff {f : X → Yˣ} :
    Regular f ↔ Regular (fun x => (f x : Y)) ∧ Regular (fun x => (↑((f x)⁻¹) : Y)) :=
  zInducing_units.regular_iff.trans regular_prod_iff
theorem regular_units_val : Regular (fun x : Yˣ => (x : Y)) :=
  zInducing_units.regular.fst
theorem regular_units_inv : Regular (@Units.inv Y _) :=
  zInducing_units.regular.snd
theorem Regular.units_val {f : X → Yˣ} (hf : Regular f) : Regular (fun x => (f x : Y)) :=
  regular_units_val.comp hf
theorem Regular.units_mk {f g : X → Y}
    (hf : Regular f) (hg : Regular g)
    (h₁ : ∀ x, f x * g x = 1) (h₂ : ∀ x, g x * f x = 1) :
    Regular fun x => Units.mk (f x) (g x) (h₁ x) (h₂ x) :=
  regular_units_iff.mpr ⟨hf, hg⟩
end Units
public class RegularAdd (X : Type) [Preaffine X] [Add X] : Prop where
  regular_add : Regular (fun p : X × X => p.1 + p.2)
public class RegularNeg (X : Type) [Preaffine X] [Neg X] : Prop where
  regular_neg : Regular (fun x : X => -x)
public class RegularMul (X : Type) [Preaffine X] [Mul X] : Prop where
  regular_mul : Regular (fun p : X × X => p.1 * p.2)
public class RegularInv (X : Type) [Preaffine X] [Inv X] : Prop where
  regular_inv : Regular (fun x : X => x⁻¹)
public class RegularSMul (X Y : Type) [Preaffine X] [Preaffine Y] [SMul X Y] : Prop where
  regular_smul : Regular (fun p : X × Y => p.1 • p.2)
export RegularMul (regular_mul)
export RegularAdd (regular_add)
export RegularInv (regular_inv)
export RegularNeg (regular_neg)
export RegularSMul (regular_smul)
theorem Regular.mul [Mul Y] [RegularMul Y]
    {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    Regular fun x => f x * g x :=
  regular_mul.comp (hf.prodMk hg)
theorem Regular.inv [Inv Y] [RegularInv Y]
    {f : X → Y} (hf : Regular f) :
    Regular fun x => (f x)⁻¹ :=
  regular_inv.comp hf
theorem Regular.div [DivInvMonoid Y]
    [RegularMul Y] [RegularInv Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) :
    Regular fun x => f x / g x :=
  (hf.mul hg.inv).congr fun _ => (div_eq_mul_inv _ _).symm
theorem Regular.smul [SMul Y Z] [RegularSMul Y Z]
    {f : X → Y} {g : X → Z} (hf : Regular f) (hg : Regular g) :
    Regular fun x => f x • g x :=
  regular_smul.comp (hf.prodMk hg)
theorem Regular.pow [Monoid Y] [RegularMul Y]
    {f : X → Y} (hf : Regular f) (n : ℕ) :
    Regular fun x => (f x)^n := by
  induction n with
  | zero => simpa only [pow_zero] using (regular_const (X := X) (y := (1 : Y)))
  | succ _ ih => simpa only [pow_succ] using ih.mul hf
theorem Regular.zpow [DivInvMonoid Y]
    [RegularMul Y] [RegularInv Y] {f : X → Y}
    (hf : Regular f) (n : ℤ) :
    Regular fun x => (f x)^n := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hf.pow n
  | negSucc n => simpa only [zpow_negSucc] using (hf.pow (n+1)).inv
theorem regular_finsetProd
    [CommMonoid Y] [RegularMul Y] {ι : Type*} (s : Finset ι)
    {f : ι → X → Y} (hf : ∀ i ∈ s, Regular (f i)) :
    Regular fun x => ∏ i ∈ s, f i x := by
  have h := Finset.prod_induction f Regular (fun _ _ => Regular.mul) regular_const hf
  exact h.congr fun _ => Finset.prod_apply _ _ _
public instance : RegularMul ℂ where
  regular_mul := regular_iff.mpr <| (coords (ℂ × ℂ)).mul_mem
    regular_fst.mem_coords regular_snd.mem_coords
public instance : RegularSMul ℂ ℂ where
  regular_smul := regular_mul
public instance : RegularAdd ℂ where
  regular_add := regular_iff.mpr <| (coords (ℂ × ℂ)).add_mem
    regular_fst.mem_coords regular_snd.mem_coords
public instance : RegularNeg ℂ where
  regular_neg := regular_iff.mpr <| (coords ℂ).neg_mem regular_id.mem_coords
public instance [Mul X] [Mul Y] [RegularMul X] [RegularMul Y] : RegularMul (X × Y) where
  regular_mul := (regular_fst.fst.mul regular_snd.fst).prodMk
    (regular_fst.snd.mul regular_snd.snd)
public instance [Inv X] [Inv Y] [RegularInv X] [RegularInv Y] : RegularInv (X × Y) where
  regular_inv := regular_fst.inv.prodMk regular_snd.inv
public instance [SMul X Y] [SMul X Z] [RegularSMul X Y] [RegularSMul X Z] :
    RegularSMul X (Y × Z) where
  regular_smul := (regular_fst.smul regular_snd.fst).prodMk
    (regular_fst.smul regular_snd.snd)
section Pi
variable {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]
public instance [∀ i, Mul (A i)] [∀ i, RegularMul (A i)] : RegularMul (∀ i, A i) where
  regular_mul := regular_pi fun i => (regular_fst.apply i).mul (regular_snd.apply i)
public instance [∀ i, Inv (A i)] [∀ i, RegularInv (A i)] : RegularInv (∀ i, A i) where
  regular_inv := regular_pi fun i => (regular_apply i).inv
section
open OAI.NumberTheory.Transcendence.Groups
variable {X Y : Type} [Preaffine X] [Preaffine Y]
theorem _root_.OAI.NumberTheory.Transcendence.Groups.Regular.add [Add Y] [RegularAdd Y]
    {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    Regular fun x => f x + g x :=
  RegularAdd.regular_add.comp (hf.prodMk hg)
theorem _root_.OAI.NumberTheory.Transcendence.Groups.Regular.neg [Neg Y] [RegularNeg Y]
    {f : X → Y} (hf : Regular f) :
    Regular fun x => -f x :=
  RegularNeg.regular_neg.comp hf
theorem _root_.OAI.NumberTheory.Transcendence.Groups.Regular.sub [SubNegMonoid Y]
    [RegularAdd Y] [RegularNeg Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) :
    Regular fun x => f x - g x :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg _ _).symm
theorem _root_.OAI.NumberTheory.Transcendence.Groups.Regular.nsmul [AddMonoid Y] [RegularAdd Y]
    {f : X → Y} (hf : Regular f) (n : ℕ) :
    Regular fun x => n • f x := by
  induction n with
  | zero => simpa only [zero_nsmul] using (regular_const (X := X) (y := (0 : Y)))
  | succ n ih => simpa only [succ_nsmul] using ih.add hf
theorem _root_.OAI.NumberTheory.Transcendence.Groups.Regular.zsmul [SubNegMonoid Y]
    [RegularAdd Y] [RegularNeg Y] {f : X → Y} (hf : Regular f) (n : ℤ) :
    Regular fun x => n • f x := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using hf.nsmul n
  | negSucc n => simpa only [negSucc_zsmul] using (hf.nsmul (n + 1)).neg
theorem _root_.OAI.NumberTheory.Transcendence.Groups.regular_finsetSum
    [AddCommMonoid Y] [RegularAdd Y] {ι : Type*} (s : Finset ι)
    {f : ι → X → Y} (hf : ∀ i ∈ s, Regular (f i)) :
    Regular fun x => ∑ i ∈ s, f i x := by
  have h := Finset.sum_induction f Regular (fun _ _ => Regular.add) regular_const hf
  exact h.congr fun x => Finset.sum_apply x s f
public instance _instRegularAddProd [Add X] [Add Y] [RegularAdd X] [RegularAdd Y] : RegularAdd (X × Y) where
  regular_add := (regular_fst.fst.add regular_snd.fst).prodMk
    (regular_fst.snd.add regular_snd.snd)
public instance _instRegularNegProd [Neg X] [Neg Y] [RegularNeg X] [RegularNeg Y] : RegularNeg (X × Y) where
  regular_neg := regular_fst.neg.prodMk regular_snd.neg
public instance _instRegularAddForall {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]
    [∀ i, Add (A i)] [∀ i, RegularAdd (A i)] : RegularAdd (∀ i, A i) where
  regular_add := regular_pi fun i => (regular_fst.apply i).add (regular_snd.apply i)
public instance _instRegularNegForall {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]
    [∀ i, Neg (A i)] [∀ i, RegularNeg (A i)] : RegularNeg (∀ i, A i) where
  regular_neg := regular_pi fun i => (regular_apply i).neg
end
public instance [∀ i, SMul X (A i)] [∀ i, RegularSMul X (A i)] :
    RegularSMul X (∀ i, A i) where
  regular_smul := regular_pi fun i => regular_fst.smul (regular_snd.apply i)
end Pi
public instance [Monoid X] : RegularInv Xˣ where
  regular_inv := regular_units_iff.mpr
    ⟨regular_units_inv, by simpa only [inv_inv] using (regular_units_val (Y := X))⟩
public instance [Monoid X] [RegularMul X] : RegularMul Xˣ where
  regular_mul := regular_units_iff.mpr
    ⟨regular_fst.units_val.mul regular_snd.units_val,
      by simp only [_root_.mul_inv_rev, Units.val_mul]; exact (regular_units_inv.comp regular_snd).mul (regular_units_inv.comp regular_fst)⟩
public instance [Monoid X] [SMul X Y] [RegularSMul X Y] : RegularSMul Xˣ Y where
  regular_smul := regular_fst.units_val.smul regular_snd
theorem Regular.if {p : Prop} [Decidable p]
    {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    Regular fun x => if p then f x else g x := by
  split <;> assumption
theorem Regular.sumElim {ι κ : Type} {f : X → ι → Y} {g : X → κ → Y}
    (hf : Regular f) (hg : Regular g) :
    Regular fun x => Sum.elim (f x) (g x) :=
  regular_pi <| by
    rintro (i|j)
    · exact hf.apply i
    · exact hg.apply j
variable {l m n o : Type}
theorem regular_matrix_iff {A : X → Matrix m n Y} :
    Regular A ↔ ∀ i j, Regular fun x => A x i j :=
  show Regular (fun x i j => A x i j) ↔ _ by simp only [regular_pi_iff]
theorem regular_matrix {A : X → Matrix m n Y}
    (h : ∀ i j, Regular fun x => A x i j) : Regular A :=
  regular_matrix_iff.mpr h
theorem Regular.matrix_apply {A : X → Matrix m n Y} (h : Regular A)
    (i : m) (j : n) : Regular fun x => A x i j :=
  regular_matrix_iff.mp h i j
theorem Regular.matrix_of {A : X → m → n → Y} (h : Regular A) :
    Regular fun x => Matrix.of (A x) :=
  h
public instance [Add X] [RegularAdd X] : RegularAdd (Matrix m n X) :=
  inferInstanceAs (RegularAdd (m → n → X))
public instance [Neg X] [RegularNeg X] : RegularNeg (Matrix m n X) :=
  inferInstanceAs (RegularNeg (m → n → X))
public instance [SMul X Y] [RegularSMul X Y] : RegularSMul X (Matrix m n Y) :=
  inferInstanceAs (RegularSMul X (m → n → Y))
theorem Regular.matrix_transpose {A : X → Matrix m n Y}
    (h : Regular A) : Regular fun x => (A x)ᵀ :=
  regular_matrix fun i j => h.matrix_apply j i
theorem Regular.matrix_submatrix {A : X → Matrix m n Y}
    (h : Regular A) (f : l → m) (g : o → n) :
    Regular fun x => (A x).submatrix f g :=
  regular_matrix fun i j => h.matrix_apply (f i) (g j)
theorem Regular.matrix_reindex {A : X → Matrix m n Y}
    (h : Regular A) (f : m ≃ l) (g : n ≃ o) :
    Regular fun x => (A x).reindex f g :=
  h.matrix_submatrix _ _
theorem Regular.matrix_diagonal [DecidableEq n] [Zero Y]
    {d : X → n → Y} (hd : Regular d) :
    Regular fun x => Matrix.diagonal (d x) :=
  regular_matrix fun i j => by
    simp only [Matrix.diagonal_apply]
    exact (hd.apply i).if regular_const
theorem Regular.matrix_updateRow [DecidableEq m] {A : X → Matrix m n Y}
    {d : X → n → Y} (h : Regular A) (i : m) (hd : Regular d) :
    Regular fun x => (A x).updateRow i (d x) :=
  regular_matrix fun r c => by
    simp only [Matrix.updateRow_apply]
    exact (hd.apply c).if (h.matrix_apply r c)
theorem Regular.matrix_fromBlocks {A : X → Matrix l n Y} {B : X → Matrix l o Y}
    {C : X → Matrix m n Y} {D : X → Matrix m o Y}
    (hA : Regular A) (hB : Regular B) (hC : Regular C) (hD : Regular D) :
    Regular fun x => Matrix.fromBlocks (A x) (B x) (C x) (D x) :=
  regular_matrix <| by
    rintro (i|i) (j|j)
    · exact hA.matrix_apply i j
    · exact hB.matrix_apply i j
    · exact hC.matrix_apply i j
    · exact hD.matrix_apply i j
theorem Regular.matrix_kronecker [Mul Y] [RegularMul Y]
    {A : X → Matrix m n Y} {B : X → Matrix l o Y}
    (hA : Regular A) (hB : Regular B) :
    Regular fun x => Matrix.kronecker (A x) (B x) :=
  regular_matrix fun i j => (hA.matrix_apply i.1 j.1).mul (hB.matrix_apply i.2 j.2)
theorem Regular.matrix_trace [Fintype n] [AddCommMonoid Y] [RegularAdd Y]
    {A : X → Matrix n n Y} (h : Regular A) :
    Regular fun x => (A x).trace := by
  change Regular fun x => ∑ i, A x i i
  exact regular_finsetSum _ fun i _ => h.matrix_apply i i
theorem Regular.matrix_mul [Fintype n] [Mul Y] [AddCommMonoid Y]
    [RegularMul Y] [RegularAdd Y] {A : X → Matrix m n Y} {B : X → Matrix n o Y}
    (hA : Regular A) (hB : Regular B) :
    Regular fun x => A x * B x := by
  apply regular_matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact regular_finsetSum _ fun k _ => (hA.matrix_apply i k).mul (hB.matrix_apply k j)
public instance [Fintype n] [Mul X] [AddCommMonoid X] [RegularMul X] [RegularAdd X] :
    RegularMul (Matrix n n X) where
  regular_mul := regular_fst.matrix_mul regular_snd
theorem Regular.dotProduct [Fintype n] [Mul Y] [AddCommMonoid Y]
    [RegularMul Y] [RegularAdd Y] {a b : X → n → Y}
    (ha : Regular a) (hb : Regular b) :
    Regular fun x => a x ⬝ᵥ b x := by
  unfold _root_.dotProduct
  exact regular_finsetSum _ fun i _ => (ha.apply i).mul (hb.apply i)
theorem Regular.matrix_mulVec [Fintype n] [NonUnitalNonAssocSemiring Y]
    [RegularMul Y] [RegularAdd Y]
    {A : X → Matrix m n Y} {v : X → n → Y} (hA : Regular A) (hv : Regular v) :
    Regular fun x => A x *ᵥ v x :=
  regular_pi fun i => (regular_pi fun j => hA.matrix_apply i j).dotProduct hv
theorem Regular.matrix_vecMul [Fintype m] [NonUnitalNonAssocSemiring Y]
    [RegularMul Y] [RegularAdd Y]
    {v : X → m → Y} {A : X → Matrix m n Y} (hv : Regular v) (hA : Regular A) :
    Regular fun x => v x ᵥ* A x :=
  regular_pi fun j => hv.dotProduct (regular_pi fun i => hA.matrix_apply i j)
public instance [Fintype n] [DecidableEq n] [Semiring X] [RegularMul X] [RegularAdd X] :
    RegularSMul (Matrix n n X) (n → X) where
  regular_smul := regular_fst.matrix_mulVec regular_snd
section Determinant
variable [Fintype n] [DecidableEq n] [CommRing Y] [RegularMul Y] [RegularAdd Y]
theorem Regular.matrix_det {A : X → Matrix n n Y} (h : Regular A) :
    Regular fun x => (A x).det := by
  simp only [Matrix.det_apply']
  exact regular_finsetSum _ fun σ _ =>
    regular_const.mul (regular_finsetProd _ fun i _ => h.matrix_apply (σ i) i)
theorem Regular.matrix_adjugate {A : X → Matrix n n Y} (h : Regular A) :
    Regular fun x => (A x).adjugate :=
  regular_matrix fun i j => by
    simp only [Matrix.adjugate_apply]
    exact (h.matrix_updateRow j regular_const).matrix_det
theorem Regular.gl_det {A : X → GL n Y} (h : Regular A) :
    Regular fun x => GeneralLinearGroup.det (A x) := by
  refine regular_units_iff.mpr ⟨h.units_val.matrix_det, ?_⟩
  simp only [← map_inv]
  exact h.inv.units_val.matrix_det
end Determinant
theorem Regular.gl_row [Fintype n] [DecidableEq n] [Semiring Y]
    {A : X → GL n Y} (h : Regular A) (i : n) :
    Regular fun x => A x i :=
  regular_pi fun j => h.units_val.matrix_apply i j
theorem Regular.subtype_pi_apply {A : n → Type} [∀ i, Preaffine (A i)]
    {p : (∀ i, A i) → Prop} {f : X → Subtype p} (hf : Regular f) (i : n) :
    Regular fun x => (f x).val i :=
  hf.subtype_val.apply i
theorem Regular.subtype_matrix_row {p : Matrix m n Y → Prop}
    {f : X → Subtype p} (hf : Regular f) (i : m) :
    Regular fun x => (f x).val i :=
  regular_pi fun j => hf.subtype_val.matrix_apply i j
theorem Regular.units_pi_apply {A : n → Type} [∀ i, Preaffine (A i)]
    [Monoid (∀ i, A i)] {f : X → (∀ i, A i)ˣ} (hf : Regular f) (i : n) :
    Regular fun x => (f x).val i :=
  hf.units_val.apply i
theorem regular_coord' (f : coords X) : Regular fun x => f.val x := regular_coord f
section
variable [CommSemiring Y] [RegularAdd Y] [RegularMul Y]
    {R : Type*} [CommSemiring R] [Algebra R Y]
theorem Regular.aeval {f : X → Y} (hf : Regular f) (p : Polynomial R) :
    Regular fun x => Polynomial.aeval (f x) p := by
  induction p using Polynomial.induction_on with
  | C r => simpa only [Polynomial.aeval_C] using regular_const
  | add _ _ hp hq => simpa only [map_add] using hp.add hq
  | monomial n r _ =>
    simpa only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X] using
      (regular_const (y := algebraMap R Y r)).mul (hf.pow (n+1))
theorem Regular.mv_aeval {f : X → n → Y} (hf : Regular f)
    (p : MvPolynomial n R) : Regular fun x => MvPolynomial.aeval (f x) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.aeval_C] using regular_const
  | add _ _ hp hq => simpa only [map_add] using hp.add hq
  | mul_X _ i hp => simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (hf.apply i)
theorem Regular.mv_eval {f : X → n → Y} (hf : Regular f)
    (p : MvPolynomial n Y) : Regular fun x => MvPolynomial.eval (f x) p :=
  hf.mv_aeval p
theorem Regular.poly_eval {f : X → Y} (hf : Regular f)
    (p : Polynomial Y) : Regular fun x => Polynomial.eval (f x) p :=
  hf.aeval p
end
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set Matrix
variable {X Y Z : Type} [HasSigma X] [HasSigma Y] [HasSigma Z]
@[simp] theorem twist_refl_apply (x : X) : twist (.refl _) x = x :=
  twist_refl x
@[simp] theorem twist_symm_twist (σ : GalC) (x : X) :
    twist σ.symm (twist σ x) = x := by
  rw [← twist_trans, RingEquiv.self_trans_symm, twist_refl]
@[simp] theorem twist_twist_symm (σ : GalC) (x : X) :
    twist σ (twist σ.symm x) = x := by
  rw [← twist_trans, RingEquiv.symm_trans_self, twist_refl]
public def twistEquiv (σ : GalC) : X ≃ X where
  toFun := twist σ
  invFun := twist σ.symm
  left_inv := twist_symm_twist _
  right_inv := twist_twist_symm _
@[simp] theorem twistEquiv_apply (σ : GalC) (x : X) :
    twistEquiv σ x = twist σ x := rfl
@[simp] theorem twistEquiv_symm (σ : GalC) :
    (twistEquiv σ : X ≃ X).symm = twistEquiv σ.symm := by ext; rfl
theorem twist_injective (σ : GalC) : Function.Injective (twist σ : X → X) :=
  (twistEquiv σ).injective
@[simp] theorem twist_inj (σ : GalC) {x y : X} : twist σ x = twist σ y ↔ x = y :=
  (twist_injective σ).eq_iff
theorem twist_surjective (σ : GalC) : Function.Surjective (twist σ : X → X) :=
  (twistEquiv σ).surjective
@[simp] theorem twist_complex (σ : GalC) (x : ℂ) : twist σ x = σ x := rfl
@[simp] theorem twist_fst (σ : GalC) (p : X × Y) : (twist σ p).1 = twist σ p.1 := rfl
@[simp] theorem twist_snd (σ : GalC) (p : X × Y) : (twist σ p).2 = twist σ p.2 := rfl
@[simp] theorem twist_prod (σ : GalC) (x : X) (y : Y) :
    twist σ (x, y) = (twist σ x, twist σ y) := rfl
@[simp] theorem twist_pi_apply {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)]
    (σ : GalC) (f : ∀ i, A i) (i : ι) :
    twist σ f i = twist σ (f i) := rfl
@[simp] theorem twist_matrix_apply {m n : Type} (σ : GalC) (x : Matrix m n X)
    (i : m) (j : n) : twist σ x i j = twist σ (x i j) := rfl
@[simp] theorem twist_units_val (σ : GalC) (x : ℂˣ) : (twist σ x : ℂ) = σ x := rfl
@[simp] theorem twist_gl_val {n : Type} [Fintype n] [DecidableEq n] (σ : GalC) (x : GL n ℂ) :
    (twist σ x : Matrix n n ℂ) = twist σ (x : Matrix n n ℂ) := rfl
theorem twist_matrix_eq_map {m n : Type} (σ : GalC) (x : Matrix m n ℂ) :
    twist σ x = x.map σ := rfl
theorem twist_gl_eq_map {n : Type} [Fintype n] [DecidableEq n] (σ : GalC) (x : GL n ℂ) :
    twist σ x = GeneralLinearGroup.map σ.toRingHom x := rfl
public class TwistAdd (X : Type) [HasSigma X] [Add X] : Prop where
  twist_add : ∀ (σ : GalC) (x y : X), twist σ (x + y) = twist σ x + twist σ y
public class TwistMul (X : Type) [HasSigma X] [Mul X] : Prop where
  twist_mul : ∀ (σ : GalC) (x y : X), twist σ (x * y) = twist σ x * twist σ y
export TwistMul (twist_mul)
export TwistAdd (twist_add)
@[simp] theorem twist_mul_simp [Mul X] [TwistMul X] (σ : GalC) (x y : X) :
    twist σ (x * y) = twist σ x * twist σ y := twist_mul σ x y
@[simp] theorem twist_add_simp [Add X] [TwistAdd X] (σ : GalC) (x y : X) :
    twist σ (x + y) = twist σ x + twist σ y := twist_add σ x y
public def twistMulEquiv [Mul X] [TwistMul X] (σ : GalC) : X ≃* X where
  __ := twistEquiv σ
  map_mul' := twist_mul _
public def twistAddEquiv [Add X] [TwistAdd X] (σ : GalC) : X ≃+ X where
  __ := twistEquiv σ
  map_add' := twist_add _
@[simp] theorem twistMulEquiv_apply [Mul X] [TwistMul X]
    (σ : GalC) (x : X) : twistMulEquiv σ x = twist σ x := rfl
@[simp] theorem twistAddEquiv_apply [Add X] [TwistAdd X]
    (σ : GalC) (x : X) : twistAddEquiv σ x = twist σ x := rfl
public def twistRingEquiv [Add X] [Mul X] [TwistAdd X] [TwistMul X] (σ : GalC) :
    X ≃+* X where
  __ := twistMulEquiv σ
  map_add' := twist_add _
@[simp] theorem twistRingEquiv_apply [Add X] [Mul X] [TwistAdd X] [TwistMul X]
    (σ : GalC) (x : X) : twistRingEquiv σ x = twist σ x := rfl
@[simp] theorem twist_one [Monoid X] [TwistMul X] (σ : GalC) :
    twist σ (1 : X) = 1 :=
  map_one (twistMulEquiv σ : X ≃* X)
@[simp] theorem twist_zero [AddMonoid X] [TwistAdd X] (σ : GalC) :
    twist σ (0 : X) = 0 :=
  map_zero (twistAddEquiv σ : X ≃+ X)
@[simp] theorem twist_inv [Group X] [TwistMul X] (σ : GalC) (x : X) :
    twist σ x⁻¹ = (twist σ x)⁻¹ :=
  map_inv (twistMulEquiv σ) x
@[simp] theorem twist_neg [AddGroup X] [TwistAdd X] (σ : GalC) (x : X) :
    twist σ (-x) = -(twist σ x) :=
  map_neg (twistAddEquiv σ) x
@[simp] theorem twist_div [Group X] [TwistMul X] (σ : GalC) (x y : X) :
    twist σ (x / y) = twist σ x / twist σ y :=
  map_div (twistMulEquiv σ) x y
@[simp] theorem twist_sub [AddGroup X] [TwistAdd X] (σ : GalC) (x y : X) :
    twist σ (x - y) = twist σ x - twist σ y :=
  map_sub (twistAddEquiv σ) x y
@[simp] theorem twist_pow [Monoid X] [TwistMul X]
    (σ : GalC) (x : X) (n : ℕ) : twist σ (x ^ n) = twist σ x ^ n :=
  map_pow (twistMulEquiv σ) x n
@[simp] theorem twist_nsmul [AddMonoid X] [TwistAdd X]
    (σ : GalC) (x : X) (n : ℕ) : twist σ (n • x) = n • twist σ x :=
  map_nsmul (twistAddEquiv σ) n x
@[simp] theorem twist_zpow [Group X] [TwistMul X]
    (σ : GalC) (x : X) (n : ℤ) : twist σ (x ^ n) = twist σ x ^ n :=
  map_zpow (twistMulEquiv σ) x n
@[simp] theorem twist_zsmul [AddGroup X] [TwistAdd X]
    (σ : GalC) (x : X) (n : ℤ) : twist σ (n • x) = n • twist σ x :=
  map_zsmul (twistAddEquiv σ) n x
@[simp] theorem twist_finsetProd [CommMonoid X] [TwistMul X] {ι : Type*}
    (σ : GalC) (s : Finset ι) (f : ι → X) :
    twist σ (∏ i ∈ s, f i) = ∏ i ∈ s, twist σ (f i) :=
  map_prod (twistMulEquiv σ) f s
@[simp] theorem twist_finsetSum [AddCommMonoid X] [TwistAdd X] {ι : Type*}
    (σ : GalC) (s : Finset ι) (f : ι → X) :
    twist σ (∑ i ∈ s, f i) = ∑ i ∈ s, twist σ (f i) :=
  map_sum (twistAddEquiv σ) f s
public instance : TwistMul ℂ where
  twist_mul σ := map_mul σ
public instance : TwistAdd ℂ where
  twist_add σ := map_add σ
public instance [Mul X] [Mul Y] [TwistMul X] [TwistMul Y] :
    TwistMul (X × Y) where
  twist_mul σ x y := Prod.ext (twist_mul σ x.1 y.1) (twist_mul σ x.2 y.2)
public instance [Add X] [Add Y] [TwistAdd X] [TwistAdd Y] :
    TwistAdd (X × Y) where
  twist_add σ x y := Prod.ext (twist_add σ x.1 y.1) (twist_add σ x.2 y.2)
public instance {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)]
    [∀ i, Mul (A i)] [∀ i, TwistMul (A i)] : TwistMul (∀ i, A i) where
  twist_mul σ x y := funext fun i => twist_mul σ (x i) (y i)
public instance {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)]
    [∀ i, Add (A i)] [∀ i, TwistAdd (A i)] : TwistAdd (∀ i, A i) where
  twist_add σ x y := funext fun i => twist_add σ (x i) (y i)
public instance : TwistMul ℂˣ where
  twist_mul σ := map_mul (Units.map σ.toRingHom.toMonoidHom)
section Matrices
variable {l m n : Type}
public instance [Add X] [TwistAdd X] : TwistAdd (Matrix m n X) :=
  inferInstanceAs (TwistAdd (m → n → X))
@[simp] theorem twist_matrix_mul [Fintype m] [AddCommMonoid X] [Mul X]
    [TwistAdd X] [TwistMul X] (σ : GalC) (a : Matrix l m X) (b : Matrix m n X) :
    twist σ (a * b) = twist σ a * twist σ b := by
  ext
  simp only [Matrix.mul_apply, twist_matrix_apply, twist_finsetSum, twist_mul]
public instance [Fintype n] [AddCommMonoid X] [Mul X] [TwistAdd X] [TwistMul X] :
    TwistMul (Matrix n n X) where
  twist_mul := twist_matrix_mul
public instance [Fintype n] [DecidableEq n] : TwistMul (GL n ℂ) where
  twist_mul σ := map_mul (GeneralLinearGroup.map σ.toRingHom)
@[simp] theorem twist_matrix_mulVec [Fintype n] [Semiring X] [TwistAdd X] [TwistMul X]
    (σ : GalC) (a : Matrix m n X) (v : n → X) :
    twist σ (a *ᵥ v) = twist σ a *ᵥ twist σ v :=
  funext fun i => (twistRingEquiv σ).toRingHom.map_mulVec a v i
theorem twist_matrix_det [Fintype n] [DecidableEq n] [CommRing X]
    [TwistAdd X] [TwistMul X] (σ : GalC) (a : Matrix n n X) :
    twist σ a.det = (twist σ a).det :=
  (twistRingEquiv σ).toRingHom.map_det a
@[simp] theorem twist_matrix_transpose (σ : GalC) (a : Matrix m n X) :
    twist σ aᵀ = (twist σ a)ᵀ := rfl
@[simp] theorem twist_gl_smul [Fintype n] [DecidableEq n]
    (σ : GalC) (g : GL n ℂ) (v : n → ℂ) :
    twist σ (g • v) = twist σ g • twist σ v :=
  twist_matrix_mulVec σ g.val v
end Matrices
variable {K L : Type} [Field K] [Field L] [Algebra K ℂ] [Algebra L ℂ]
theorem Fixes.refl (K : Type) [Field K] [Algebra K ℂ] :
    Fixes (.refl _) K := fun _ => rfl
theorem Fixes.symm {σ : GalC} (h : Fixes σ K) : Fixes σ.symm K := by
  intro x
  exact σ.injective ((σ.apply_symm_apply _).trans (h x).symm)
theorem Fixes.trans {σ τ : GalC} (h : Fixes σ K) (h' : Fixes τ K) :
    Fixes (σ.trans τ) K := by
  intro x
  rw [RingEquiv.trans_apply, h, h']
theorem Fixes.of_range_subset {σ : GalC} (hσ : Fixes σ L)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    Fixes σ K := by
  intro x
  obtain ⟨y, hy⟩ := h ⟨x, rfl⟩
  rw [← hy]
  exact hσ y
theorem Fixes.of_tower (K : Type) [Field K] [Algebra K ℂ]
    [Algebra K L] [IsScalarTower K L ℂ] {σ : GalC} (h : Fixes σ L) :
    Fixes σ K := by
  intro x
  rw [IsScalarTower.algebraMap_apply K L ℂ]
  exact h _
@[simp] theorem Fixes.rat (σ : GalC) : Fixes σ ℚ := by
  intro x
  rw [eq_ratCast, map_ratCast]
theorem fixes_complex_iff {σ : GalC} : Fixes σ ℂ ↔ σ = .refl _ :=
  ⟨fun h => RingEquiv.ext h, by rintro rfl; exact Fixes.refl _⟩
theorem fixes_algEquiv (e : ℂ ≃ₐ[K] ℂ) : Fixes e.toRingEquiv K := e.commutes
public def Fixes.algEquiv {σ : GalC} (h : Fixes σ K) : ℂ ≃ₐ[K] ℂ where
  __ := σ
  commutes' := h
theorem IsRationalPoint.mono_range {x : X} (hx : IsRationalPoint K x)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    IsRationalPoint L x :=
  fun σ hσ => hx σ (hσ.of_range_subset h)
theorem DefinedOver.mono_range {s : Set X} (hs : DefinedOver K s)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    DefinedOver L s :=
  fun σ hσ => hs σ (hσ.of_range_subset h)
theorem EquivariantOver.mono_range {f : X → Y} (hf : EquivariantOver K f)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    EquivariantOver L f :=
  fun σ hσ => hf σ (hσ.of_range_subset h)
theorem RationalOn.mono_range {s : Set X} {f : s → Y} (hf : RationalOn K f)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    RationalOn L f :=
  fun σ hσ => hf σ (hσ.of_range_subset h)
section
variable (L) [Algebra K L] [IsScalarTower K L ℂ]
theorem IsRationalPoint.mono {x : X} (hx : IsRationalPoint K x) :
    IsRationalPoint L x :=
  fun σ hσ => hx σ (hσ.of_tower K)
theorem DefinedOver.mono {s : Set X} (hs : DefinedOver K s) :
    DefinedOver L s :=
  fun σ hσ => hs σ (hσ.of_tower K)
theorem EquivariantOver.mono {f : X → Y} (hf : EquivariantOver K f) :
    EquivariantOver L f :=
  fun σ hσ => hf σ (hσ.of_tower K)
theorem RationalOn.mono {s : Set X} {f : s → Y} (hf : RationalOn K f) :
    RationalOn L f :=
  fun σ hσ => hf σ (hσ.of_tower K)
end
theorem IsRationalPoint.of_rat (K : Type) [Field K] [Algebra K ℂ]
    {x : X} (hx : IsRationalPoint ℚ x) : IsRationalPoint K x :=
  fun σ _ => hx σ (.rat σ)
theorem DefinedOver.of_rat (K : Type) [Field K] [Algebra K ℂ]
    {s : Set X} (hs : DefinedOver ℚ s) : DefinedOver K s :=
  fun σ _ => hs σ (.rat σ)
theorem EquivariantOver.of_rat (K : Type) [Field K] [Algebra K ℂ]
    {f : X → Y} (hf : EquivariantOver ℚ f) : EquivariantOver K f :=
  fun σ _ => hf σ (.rat σ)
theorem RationalOn.of_rat (K : Type) [Field K] [Algebra K ℂ]
    {s : Set X} {f : s → Y} (hf : RationalOn ℚ f) : RationalOn K f :=
  fun σ _ => hf σ (.rat σ)
@[simp] theorem isRationalPoint_complex (x : X) : IsRationalPoint ℂ x := by
  intro σ h
  rw [fixes_complex_iff.mp h, twist_refl]
@[simp] theorem definedOver_complex (s : Set X) : DefinedOver ℂ s := by
  intro σ h x hx
  rwa [fixes_complex_iff.mp h, twist_refl]
@[simp] theorem equivariantOver_complex (f : X → Y) : EquivariantOver ℂ f := by
  intro σ h x
  rw [fixes_complex_iff.mp h, twist_refl, twist_refl]
@[simp] theorem rationalOn_complex {s : Set X} (f : s → Y) : RationalOn ℂ f := by
  intro σ h
  rw [fixes_complex_iff.mp h]
  intro x hx hx'
  rw [twist_refl]
  exact congrArg f (Subtype.ext (twist_refl _).symm)
@[simp] theorem definedOver_univ : DefinedOver K (univ : Set X) :=
  fun _ _ _ _ => mem_univ _
@[simp] theorem definedOver_empty : DefinedOver K (∅ : Set X) :=
  fun _ _ _ h => h
variable {s t : Set X}
theorem DefinedOver.twist_mem_iff (hs : DefinedOver K s) {σ : GalC} (h : Fixes σ K) {x : X} :
    twist σ x ∈ s ↔ x ∈ s :=
  ⟨fun hx => by simpa using hs σ.symm h.symm hx, fun hx => hs σ h hx⟩
theorem DefinedOver.preimage_twist (hs : DefinedOver K s) {σ : GalC} (h : Fixes σ K) :
    twist σ ⁻¹' s = s :=
  Set.ext fun _ => hs.twist_mem_iff h
theorem DefinedOver.image_twist (hs : DefinedOver K s) {σ : GalC} (h : Fixes σ K) :
    twist σ '' s = s := by
  calc
    _ = twist σ '' (twist σ ⁻¹' s) := by rw [hs.preimage_twist h]
    _ = _ := image_preimage_eq _ (twist_surjective σ)
theorem DefinedOver.compl (hs : DefinedOver K s) : DefinedOver K sᶜ :=
  fun _ h _ hx => mt (hs.twist_mem_iff h).mp hx
theorem DefinedOver.inter (hs : DefinedOver K s) (ht : DefinedOver K t) :
    DefinedOver K (s ∩ t) :=
  fun σ h _ hx => ⟨hs σ h hx.1, ht σ h hx.2⟩
theorem DefinedOver.union (hs : DefinedOver K s) (ht : DefinedOver K t) :
    DefinedOver K (s ∪ t) :=
  fun σ h _ hx => Or.imp (fun h' => hs σ h h') (fun h' => ht σ h h') hx
theorem definedOver_iInter {ι : Sort*} {u : ι → Set X} (hu : ∀ i, DefinedOver K (u i)) :
    DefinedOver K (⋂ i, u i) :=
  fun σ h _ hx => mem_iInter.mpr fun i => hu i σ h (mem_iInter.mp hx i)
theorem definedOver_iUnion {ι : Sort*} {u : ι → Set X} (hu : ∀ i, DefinedOver K (u i)) :
    DefinedOver K (⋃ i, u i) := by
  intro σ h x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i, hu i σ h hi⟩
theorem DefinedOver.prod {u : Set Y} (hs : DefinedOver K s) (hu : DefinedOver K u) :
    DefinedOver K (s ×ˢ u) :=
  fun σ h _ hx => ⟨hs σ h hx.1, hu σ h hx.2⟩
theorem DefinedOver.image {f : X → Y} (hs : DefinedOver K s) (hf : EquivariantOver K f) :
    DefinedOver K (f '' s) := by
  intro σ h
  rintro _ ⟨x, hx, rfl⟩
  rw [hf σ h]
  exact ⟨_, hs σ h hx, rfl⟩
theorem DefinedOver.preimage {f : Y → X} (hs : DefinedOver K s) (hf : EquivariantOver K f) :
    DefinedOver K (f ⁻¹' s) := by
  intro σ h y hy
  change f (twist σ y) ∈ s
  rw [← hf σ h]
  exact hs σ h hy
theorem definedOver_singleton_iff {x : X} : DefinedOver K {x} ↔ IsRationalPoint K x := by
  constructor
  · intro h σ hσ
    exact h σ hσ (mem_singleton _)
  · intro h σ hσ
    rintro _ rfl
    exact h σ hσ
theorem DefinedOver.of_isRationalPoint (h : ∀ x ∈ s, IsRationalPoint K x) : DefinedOver K s := by
  intro σ hσ x hx
  rwa [h x hx σ hσ]
theorem DefinedOver.range {f : s → Y} (hs : DefinedOver K s) (hf : RationalOn K f) :
    DefinedOver K (Set.range f) := by
  intro σ h
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  exact ⟨_, (hf σ h x hx (hs σ h hx)).symm⟩
theorem DefinedOver.preimage_on {u : Set Y} {f : s → Y} (hu : DefinedOver K u)
    (hs : DefinedOver K s) (hf : RationalOn K f) :
    DefinedOver K (Subtype.val '' (f ⁻¹' u)) := by
  intro σ h
  rintro _ ⟨⟨x, hx⟩, hx', rfl⟩
  refine ⟨⟨_, hs σ h hx⟩, ?_, rfl⟩
  rw [mem_preimage, ← hf σ h x hx]
  exact hu σ h hx'
theorem IsRationalPoint.map {f : X → Y} {x : X} (hx : IsRationalPoint K x)
    (hf : EquivariantOver K f) : IsRationalPoint K (f x) := by
  intro σ h
  rw [hf σ h, hx σ h]
theorem RationalOn.isRationalPoint {f : s → Y} (hf : RationalOn K f)
    {x : s} (hx : IsRationalPoint K x.val) : IsRationalPoint K (f x) := by
  intro σ h
  have hm : twist σ x.val ∈ s := by rw [hx σ h]; exact x.prop
  exact (hf σ h x.val x.prop hm).trans (congrArg f (Subtype.ext (hx σ h)))
theorem isRationalPoint_algebraMap (x : K) :
    IsRationalPoint K (algebraMap K ℂ x) :=
  fun _ h => h x
@[simp] theorem isRationalPoint_one [Monoid X] [TwistMul X] :
    IsRationalPoint K (1 : X) :=
  fun σ _ => twist_one σ
@[simp] theorem isRationalPoint_zero [AddMonoid X] [TwistAdd X] :
    IsRationalPoint K (0 : X) :=
  fun σ _ => twist_zero σ
theorem IsRationalPoint.mul [Mul X] [TwistMul X]
    {x y : X} (hx : IsRationalPoint K x) (hy : IsRationalPoint K y) :
    IsRationalPoint K (x * y) := by
  intro σ h
  rw [twist_mul, hx σ h, hy σ h]
theorem IsRationalPoint.add [Add X] [TwistAdd X]
    {x y : X} (hx : IsRationalPoint K x) (hy : IsRationalPoint K y) :
    IsRationalPoint K (x + y) := by
  intro σ h
  rw [twist_add, hx σ h, hy σ h]
theorem IsRationalPoint.inv [Group X] [TwistMul X] {x : X}
    (hx : IsRationalPoint K x) : IsRationalPoint K x⁻¹ := by
  intro σ h
  rw [twist_inv, hx σ h]
theorem IsRationalPoint.neg [AddGroup X] [TwistAdd X] {x : X}
    (hx : IsRationalPoint K x) : IsRationalPoint K (-x) := by
  intro σ h
  rw [twist_neg, hx σ h]
theorem isRationalPoint_prod_iff {x : X × Y} :
    IsRationalPoint K x ↔ IsRationalPoint K x.1 ∧ IsRationalPoint K x.2 :=
  ⟨fun h => ⟨fun σ hσ => congrArg Prod.fst (h σ hσ), fun σ hσ => congrArg Prod.snd (h σ hσ)⟩,
    fun h σ hσ => Prod.ext (h.1 σ hσ) (h.2 σ hσ)⟩
theorem isRationalPoint_pi_iff {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)] {x : ∀ i, A i} :
    IsRationalPoint K x ↔ ∀ i, IsRationalPoint K (x i) :=
  ⟨fun h i σ hσ => congrFun (h σ hσ) i,
    fun h σ hσ => funext fun i => h i σ hσ⟩
theorem isRationalPoint_matrix_iff {m n : Type} {a : Matrix m n X} :
    IsRationalPoint K a ↔ ∀ i j, IsRationalPoint K (a i j) :=
  isRationalPoint_pi_iff.trans (forall_congr' fun _ => isRationalPoint_pi_iff)
theorem isRationalPoint_units_iff {x : ℂˣ} :
    IsRationalPoint K x ↔ IsRationalPoint K (x : ℂ) :=
  ⟨fun h σ hσ => congrArg Units.val (h σ hσ),
    fun h σ hσ => Units.ext (h σ hσ)⟩
theorem isRationalPoint_gl_iff {n : Type} [Fintype n] [DecidableEq n] {g : GL n ℂ} :
    IsRationalPoint K g ↔ IsRationalPoint K g.val :=
  ⟨fun h σ hσ => congrArg Units.val (h σ hσ),
    fun h σ hσ => Units.ext (h σ hσ)⟩
theorem equivariantOver_id : EquivariantOver K (id : X → X) :=
  fun _ _ _ => rfl
theorem equivariantOver_const {y : Y} (hy : IsRationalPoint K y) :
    EquivariantOver K (fun _ : X => y) :=
  fun σ h _ => hy σ h
theorem EquivariantOver.comp {f : X → Y} {g : Y → Z}
    (hg : EquivariantOver K g) (hf : EquivariantOver K f) :
    EquivariantOver K (g ∘ f) :=
  fun σ h x => (hg σ h (f x)).trans (congrArg g (hf σ h x))
theorem equivariantOver_prod_iff {f : X → Y × Z} :
    EquivariantOver K f ↔ EquivariantOver K (fun x => (f x).1) ∧
      EquivariantOver K (fun x => (f x).2) :=
  ⟨fun h => ⟨fun σ hσ x => congrArg Prod.fst (h σ hσ x),
    fun σ hσ x => congrArg Prod.snd (h σ hσ x)⟩,
    fun h σ hσ x => Prod.ext (h.1 σ hσ x) (h.2 σ hσ x)⟩
theorem equivariantOver_pi_iff {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)]
    {f : X → (∀ i, A i)} :
    EquivariantOver K f ↔ ∀ i, EquivariantOver K (fun x => f x i) :=
  ⟨fun h i σ hσ x => congrFun (h σ hσ x) i,
    fun h σ hσ x => funext fun i => h i σ hσ x⟩
theorem EquivariantOver.mul [Mul Y] [TwistMul Y]
    {f g : X → Y} (hf : EquivariantOver K f) (hg : EquivariantOver K g) :
    EquivariantOver K (fun x => f x * g x) := by
  intro σ h x
  rw [twist_mul, hf σ h, hg σ h]
theorem EquivariantOver.add [Add Y] [TwistAdd Y]
    {f g : X → Y} (hf : EquivariantOver K f) (hg : EquivariantOver K g) :
    EquivariantOver K (fun x => f x + g x) := by
  intro σ h x
  rw [twist_add, hf σ h, hg σ h]
theorem EquivariantOver.inv [Group Y] [TwistMul Y]
    {f : X → Y} (hf : EquivariantOver K f) :
    EquivariantOver K (fun x => (f x)⁻¹) := by
  intro σ h x
  rw [twist_inv, hf σ h]
theorem EquivariantOver.neg [AddGroup Y] [TwistAdd Y]
    {f : X → Y} (hf : EquivariantOver K f) :
    EquivariantOver K (fun x => -(f x)) := by
  intro σ h x
  rw [twist_neg, hf σ h]
theorem EquivariantOver.restrict {f : X → Y} (hf : EquivariantOver K f) (s : Set X) :
    RationalOn K (s.domRestrict f) :=
  fun σ h x _ _ => hf σ h x
theorem rationalOn_val : RationalOn K (Subtype.val : s → X) :=
  equivariantOver_id.restrict s
theorem rationalOn_const {y : Y} (hy : IsRationalPoint K y) :
    RationalOn K (fun _ : s => y) :=
  (equivariantOver_const hy).restrict s
theorem rationalOn_iff {f : s → Y} :
    RationalOn K f ↔ ∀ σ : GalC, Fixes σ K → ∀ ⦃x x' : s⦄,
      twist σ x.val = x'.val → twist σ (f x) = f x' := by
  constructor
  · intro h σ hσ
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ (e : twist σ x = x')
    subst x'
    exact h σ hσ x hx hx'
  · intro h σ hσ x hx hx'
    exact h σ hσ rfl
theorem RationalOn.twist_eq {f : s → Y} (hf : RationalOn K f)
    {σ : GalC} (hσ : Fixes σ K) {x x' : s} (h : twist σ x.val = x'.val) :
    twist σ (f x) = f x' :=
  rationalOn_iff.mp hf σ hσ h
theorem RationalOn.comp {u : Set Y} {f : s → u} {g : u → Z}
    (hg : RationalOn K g) (hf : RationalOn K (fun x => (f x).val)) :
    RationalOn K (g ∘ f) :=
  rationalOn_iff.mpr fun _ hσ _ _ h => hg.twist_eq hσ (hf.twist_eq hσ h)
theorem RationalOn.subset {f : s → Y} (hf : RationalOn K f) (h : t ⊆ s) :
    RationalOn K (f ∘ Set.inclusion h) :=
  hf.comp rationalOn_val
theorem EquivariantOver.comp_rationalOn {f : s → Y} {g : Y → Z}
    (hg : EquivariantOver K g) (hf : RationalOn K f) :
    RationalOn K (g ∘ f) :=
  rationalOn_iff.mpr fun σ hσ x _ h =>
    (hg σ hσ (f x)).trans (congrArg g (hf.twist_eq hσ h))
theorem rationalOn_prod_iff {f : s → Y × Z} :
    RationalOn K f ↔ RationalOn K (fun x => (f x).1) ∧ RationalOn K (fun x => (f x).2) :=
  ⟨fun h => ⟨fun σ hσ x hx hx' => congrArg Prod.fst (h σ hσ x hx hx'),
    fun σ hσ x hx hx' => congrArg Prod.snd (h σ hσ x hx hx')⟩,
    fun h σ hσ x hx hx' => Prod.ext (h.1 σ hσ x hx hx') (h.2 σ hσ x hx hx')⟩
theorem rationalOn_pi_iff {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)]
    {f : s → (∀ i, A i)} :
    RationalOn K f ↔ ∀ i, RationalOn K (fun x => f x i) :=
  ⟨fun h i σ hσ x hx hx' => congrFun (h σ hσ x hx hx') i,
    fun h σ hσ x hx hx' => funext fun i => h i σ hσ x hx hx'⟩
theorem rationalOn_matrix_iff {m n : Type} {f : s → Matrix m n Y} :
    RationalOn K f ↔ ∀ i j, RationalOn K (fun x => f x i j) :=
  rationalOn_pi_iff.trans (forall_congr' fun _ => rationalOn_pi_iff)
theorem rationalOn_gl_iff {n : Type} [Fintype n] [DecidableEq n] {f : s → GL n ℂ} :
    RationalOn K f ↔ RationalOn K (fun x => (f x).val) :=
  ⟨fun h σ hσ x hx hx' => congrArg Units.val (h σ hσ x hx hx'),
    fun h σ hσ x hx hx' => Units.ext (h σ hσ x hx hx')⟩
theorem RationalOn.mul [Mul Y] [TwistMul Y]
    {f g : s → Y} (hf : RationalOn K f) (hg : RationalOn K g) :
    RationalOn K (fun x => f x * g x) := by
  intro σ h x hx hx'
  rw [twist_mul, hf σ h x hx hx', hg σ h x hx hx']
theorem RationalOn.add [Add Y] [TwistAdd Y]
    {f g : s → Y} (hf : RationalOn K f) (hg : RationalOn K g) :
    RationalOn K (fun x => f x + g x) := by
  intro σ h x hx hx'
  rw [twist_add, hf σ h x hx hx', hg σ h x hx hx']
theorem RationalOn.inv [Group Y] [TwistMul Y]
    {f : s → Y} (hf : RationalOn K f) :
    RationalOn K (fun x => (f x)⁻¹) := by
  intro σ h x hx hx'
  rw [twist_inv, hf σ h x hx hx']
theorem RationalOn.neg [AddGroup Y] [TwistAdd Y]
    {f : s → Y} (hf : RationalOn K f) :
    RationalOn K (fun x => -(f x)) := by
  intro σ h x hx hx'
  rw [twist_neg, hf σ h x hx hx']
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix Set
variable {X Y Z : Type} [Preaffine X] [Preaffine Y] [Preaffine Z]
theorem Regular.map_range_pull {f : X → Y} (hf : Regular f) :
    hf.pull.range.map (coords X).val = (coords Y).map (functionPull f) := by
  rw [← AlgHom.range_comp]
  change ((functionPull f).comp (coords Y).val).range = _
  rw [AlgHom.range_comp, Subalgebra.range_val]
theorem ZInducing.of_comp {f : X → Y} {g : Y → Z}
    (h : ZInducing (g ∘ f)) (hf : Regular f) (hg : Regular g) :
    ZInducing f :=
  hf.zInducing_iff.mpr <| Function.Surjective.of_comp
    (show Function.Surjective (hf.pull ∘ hg.pull) from h.surjective_pull)
theorem Regular.zInducing_of_leftInverse {f : X → Y} {g : Y → X}
    (hf : Regular f) (hg : Regular g) (h : Function.LeftInverse g f) :
    ZInducing f :=
  ZInducing.of_comp (by rw [h.id]; exact zInducing_id) hf hg
theorem ZInducing.comp_iff {g : Y → Z} (hg : ZInducing g) {f : X → Y} :
    ZInducing (g ∘ f) ↔ ZInducing f :=
  ⟨fun h => h.of_comp (hg.regular_iff.mpr h.regular) hg.regular, hg.comp⟩
theorem ZInducing.of_factors {f : X → Y} {g : Y → Z} {h : X → Z}
    (hh : ZInducing h) (hf : Regular f) (hg : Regular g)
    (he : ∀ x, g (f x) = h x) : ZInducing f :=
  ZInducing.of_comp ((funext he : g ∘ f = h).symm ▸ hh) hf hg
theorem ZInducing.restrict {f : X → Y} (hf : ZInducing f) (s : Set X) :
    ZInducing (s.domRestrict f) :=
  hf.comp zInducing_subtype_val
theorem zInducing_inclusion {s t : Set X} (h : s ⊆ t) :
    ZInducing (inclusion h) :=
  zInducing_subtype_val.comp_iff.mp zInducing_subtype_val
theorem ZInducing.fg {f : X → Y} (hf : ZInducing f) (hy : (coords Y).FG) :
    (coords X).FG := by
  rw [hf]
  exact hy.map _
theorem sup_range_pull_prod :
    (regular_fst (X := X) (Y := Y)).pull.range ⊔ regular_snd.pull.range = ⊤ := by
  apply Subalgebra.map_injective (f := (coords (X × Y)).val) Subtype.val_injective
  rw [Algebra.map_sup, Regular.map_range_pull, Regular.map_range_pull, Algebra.map_top,
    Subalgebra.range_val]
  rfl
variable {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]
theorem iSup_range_pull_pi :
    ⨆ i, (regular_apply (A := A) i).pull.range = ⊤ := by
  apply Subalgebra.map_injective (f := (coords (∀ i, A i)).val) Subtype.val_injective
  rw [(Subalgebra.gc_map_comap _).l_iSup, Algebra.map_top, Subalgebra.range_val]
  simp_rw [Regular.map_range_pull]
  rfl
omit [Preaffine X] in
theorem ZInducing.map_le_of_square {W : Type} [Preaffine W]
    {g : Z → W} {p : X → Z} {q : Y → W} {f : X → Y}
    (hg : ZInducing g) (hq : Regular q) (h : ∀ x, q (f x) = g (p x)) :
    (coords Z).map (functionPull p) ≤ (coords Y).map (functionPull f) := by
  apply Subalgebra.map_le.mpr
  intro a ha
  obtain ⟨b, hb, rfl⟩ := hg.exists_extend (Groups.regular_iff.mpr ha)
  exact Subalgebra.mem_map.mpr ⟨_, (hb.comp hq).mem_coords, funext fun x => congrArg b (h x)⟩
theorem ZInducing.prodMap {W : Type} [Preaffine W]
    {f : X → Z} {g : Y → W} (hf : ZInducing f) (hg : ZInducing g) :
    ZInducing (Prod.map f g) :=
  le_antisymm (sup_le
    (hf.map_le_of_square regular_fst fun _ => rfl)
    (hg.map_le_of_square regular_snd fun _ => rfl))
    (regular_iff_map_le.mp ((hf.regular.comp regular_fst).prodMk
      (hg.regular.comp regular_snd)))
theorem zInducing_piMap {B : ι → Type} [∀ i, Preaffine (B i)]
    {f : ∀ i, A i → B i} (hf : ∀ i, ZInducing (f i)) :
    ZInducing (fun x : ∀ i, A i => fun i => f i (x i)) :=
  le_antisymm (iSup_le fun i => (hf i).map_le_of_square (regular_apply i) fun _ => rfl)
    (regular_iff_map_le.mp (regular_pi fun i => (hf i).regular.comp (regular_apply i)))
theorem coords_complex : coords ℂ = Algebra.adjoin ℂ {id} := rfl
theorem coords_pi_complex :
    coords (ι → ℂ) = Algebra.adjoin ℂ (range fun i x => x i) := by
  refine le_antisymm (iSup_le fun i => ?_) (Algebra.adjoin_le ?_)
  · rw [coords_complex, AlgHom.map_adjoin_singleton]
    exact Algebra.adjoin_mono (singleton_subset_iff.mpr (mem_range.mpr ⟨i, rfl⟩))
  · rintro _ ⟨i, rfl⟩
    exact (regular_apply i).mem_coords
theorem zInducing_pi_complex_iff {g : X → ι → ℂ} :
    ZInducing g ↔ Algebra.adjoin ℂ (range fun i x => g x i) = coords X := by
  rw [ZInducing, coords_pi_complex, AlgHom.map_adjoin, ← range_comp, eq_comm]
  rfl
theorem zInducing_of_adjoin {s : Set (X → ℂ)} (hs : Algebra.adjoin ℂ s = coords X) :
    ZInducing (fun x (f : s) => f.val x) := by
  apply zInducing_pi_complex_iff.mpr
  simpa using hs
section Algebra
variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
theorem adjoin_eq_top_iff {S : Subalgebra k R} {s : Set S} :
    Algebra.adjoin k s = ⊤ ↔ Algebra.adjoin k (S.val '' s) = S := by
  rw [← (Subalgebra.map_injective (f := S.val) Subtype.val_injective).eq_iff,
    AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
theorem exists_finite_of_mem_adjoin {s : Set R} {x : R} (hx : x ∈ Algebra.adjoin k s) :
    ∃ t : Set R, t.Finite ∧ t ⊆ s ∧ x ∈ Algebra.adjoin k t := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    exact ⟨{y}, finite_singleton _, singleton_subset_iff.mpr hy,
      Algebra.subset_adjoin (mem_singleton _)⟩
  | algebraMap c =>
    exact ⟨∅, finite_empty, empty_subset _, (Algebra.adjoin k _).algebraMap_mem _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨t, ft, ht, hx⟩ := hx
    obtain ⟨u, fu, hu, hy⟩ := hy
    exact ⟨_, ft.union fu, union_subset ht hu, add_mem
      (Algebra.adjoin_mono subset_union_left hx)
      (Algebra.adjoin_mono subset_union_right hy)⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨t, ft, ht, hx⟩ := hx
    obtain ⟨u, fu, hu, hy⟩ := hy
    exact ⟨_, ft.union fu, union_subset ht hu, mul_mem
      (Algebra.adjoin_mono subset_union_left hx)
      (Algebra.adjoin_mono subset_union_right hy)⟩
theorem exists_fin_generators {S : Subalgebra k R} (hfg : S.FG)
    {s : Set R} (hs : Algebra.adjoin k s = S) :
    ∃ (n : ℕ) (f : Fin n → R), Algebra.adjoin k (range f) = S ∧ ∀ i, f i ∈ s := by
  obtain ⟨t, ht, rfl⟩ := Subalgebra.fg_def.mp hfg
  have := ht.fintype
  have h (i : t) : i.val ∈ Algebra.adjoin k s := hs.symm ▸ Algebra.subset_adjoin i.prop
  choose u fu hu hu' using fun i => exists_finite_of_mem_adjoin (h i)
  let v := ⋃ i, u i
  have hv : v ⊆ s := iUnion_subset hu
  have := (finite_iUnion fu).fintype
  let e := Fintype.equivFin v
  refine ⟨_, Subtype.val ∘ e.symm, ?_, fun _ => hv (e.symm _).prop⟩
  have he : range (Subtype.val ∘ e.symm) = v := by simp [range_comp]
  rw [he]
  refine le_antisymm ((Algebra.adjoin_mono hv).trans (le_of_eq hs)) (Algebra.adjoin_le ?_)
  exact fun x hx => Algebra.adjoin_mono (subset_iUnion u _) (hu' ⟨x, hx⟩)
end Algebra
theorem zInducing_coord_iff {f : ι → coords X} :
    ZInducing (fun x i => (f i).val x) ↔ Algebra.adjoin ℂ (range f) = ⊤ := by
  rw [adjoin_eq_top_iff, ← range_comp, zInducing_pi_complex_iff]
  rfl
theorem zInducing_coords :
    ZInducing (fun (x : X) (f : coords X) => f.val x) :=
  (zInducing_coord_iff (f := id)).mpr (by simp)
theorem coords_fg_iff :
    (coords X).FG ↔ ∃ (n : ℕ) (f : X → Fin n → ℂ), ZInducing f := by
  constructor
  · intro h
    obtain ⟨n, g, hg, -⟩ := exists_fin_generators h (Algebra.adjoin_eq _)
    exact ⟨n, fun x i => g i x, zInducing_pi_complex_iff.mpr hg⟩
  · rintro ⟨_, _, h⟩
    exact Subalgebra.fg_def.mpr ⟨_, finite_range _, zInducing_pi_complex_iff.mp h⟩
theorem ZInducing.adjoin_eq_top {g : X → ι → ℂ} (hg : ZInducing g) :
    Algebra.adjoin ℂ (range fun i => (hg.regular.apply i).coord) = ⊤ :=
  zInducing_coord_iff.mp hg
theorem zInducing_iff_surjective_aeval {f : ι → coords X} :
    ZInducing (fun x i => (f i).val x) ↔
      Function.Surjective (MvPolynomial.aeval (R := ℂ) f) := by
  rw [zInducing_coord_iff, ← MvPolynomial.aeval_range, AlgHom.range_eq_top]
theorem ZInducing.surjective_aeval {g : X → ι → ℂ} (hg : ZInducing g) :
    Function.Surjective
      (MvPolynomial.aeval (R := ℂ) fun i => (hg.regular.apply i).coord) :=
  zInducing_iff_surjective_aeval.mp hg
variable {R : Type*} [CommSemiring R] [Algebra R ℂ]
theorem coord_mv_aeval_apply (g : ι → coords X) (p : MvPolynomial ι R) (x : X) :
    (MvPolynomial.aeval g p).val x = MvPolynomial.aeval (fun i => (g i).val x) p :=
  MvPolynomial.comp_aeval_apply g ((point x).restrictScalars R) p
theorem coord_aeval_apply (g : coords X) (p : Polynomial R) (x : X) :
    (Polynomial.aeval g p).val x = Polynomial.aeval (g.val x) p :=
  (Polynomial.aeval_algHom_apply ((point x).restrictScalars R) g p).symm
theorem ZInducing.regular_iff_polynomial {g : X → ι → ℂ} (hg : ZInducing g) {f : X → ℂ} :
    Regular f ↔ ∃ p : MvPolynomial ι ℂ, ∀ x, MvPolynomial.eval (g x) p = f x := by
  constructor
  · intro hf
    obtain ⟨p, hp⟩ := hg.surjective_aeval hf.coord
    refine ⟨p, fun x => ?_⟩
    have hx := congrFun (congrArg Subtype.val hp) x
    rw [coord_mv_aeval_apply] at hx
    exact hx
  · rintro ⟨p, hp⟩
    exact (hg.regular.mv_eval p).congr hp
theorem regular_pi_complex_iff {f : (ι → ℂ) → ℂ} :
    Regular f ↔ ∃ p : MvPolynomial ι ℂ, ∀ x, MvPolynomial.eval x p = f x :=
  zInducing_id.regular_iff_polynomial
public def mvPolyEquivCoords (ι : Type) : MvPolynomial ι ℂ ≃ₐ[ℂ] coords (ι → ℂ) :=
  AlgEquiv.ofBijective
    (MvPolynomial.aeval fun i => (regular_apply i).coord)
    ⟨by
      intro p q h
      apply MvPolynomial.funext
      intro x
      have hx := congrFun (congrArg Subtype.val h) x
      rw [coord_mv_aeval_apply, coord_mv_aeval_apply] at hx
      exact hx,
    zInducing_iff_surjective_aeval.mp zInducing_id⟩
@[simp] theorem mvPolyEquivCoords_apply (p : MvPolynomial ι ℂ) (x : ι → ℂ) :
    (mvPolyEquivCoords ι p).val x = MvPolynomial.eval x p :=
  coord_mv_aeval_apply (fun i => (regular_apply i).coord) p x
@[simp] theorem mvPolyEquivCoords_X (i : ι) :
    mvPolyEquivCoords ι (MvPolynomial.X i) = (regular_apply i).coord :=
  MvPolynomial.aeval_X _ _
theorem mvPolyEquivCoords_toAlgHom :
    (mvPolyEquivCoords ι).toAlgHom = MvPolynomial.aeval fun i => (regular_apply i).coord :=
  rfl
@[simp] theorem eval_mvPolyEquivCoords_symm (f : coords (ι → ℂ)) (x : ι → ℂ) :
    MvPolynomial.eval x ((mvPolyEquivCoords ι).symm f) = f.val x := by
  rw [← mvPolyEquivCoords_apply, AlgEquiv.apply_symm_apply]
theorem adjoin_complex_coord :
    Algebra.adjoin ℂ {(regular_id (X := ℂ)).coord} = ⊤ := by
  rw [adjoin_eq_top_iff, image_singleton]
  rfl
public def polyEquivCoords : Polynomial ℂ ≃ₐ[ℂ] coords ℂ :=
  AlgEquiv.ofBijective (Polynomial.aeval regular_id.coord)
    ⟨by
      intro p q h
      apply Polynomial.funext
      intro x
      have hx := congrFun (congrArg Subtype.val h) x
      rw [coord_aeval_apply, coord_aeval_apply] at hx
      exact hx, by
      rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval]
      exact adjoin_complex_coord⟩
@[simp] theorem polyEquivCoords_apply (p : Polynomial ℂ) (x : ℂ) :
    (polyEquivCoords p).val x = p.eval x :=
  coord_aeval_apply regular_id.coord p x
@[simp] theorem polyEquivCoords_X :
    polyEquivCoords Polynomial.X = regular_id.coord :=
  Polynomial.aeval_X _
theorem polyEquivCoords_toAlgHom :
    polyEquivCoords.toAlgHom = Polynomial.aeval regular_id.coord := rfl
@[simp] theorem eval_polyEquivCoords_symm (f : coords ℂ) (x : ℂ) :
    (polyEquivCoords.symm f).eval x = f.val x := by
  rw [← polyEquivCoords_apply, AlgEquiv.apply_symm_apply]
theorem regular_complex_iff {f : ℂ → ℂ} :
    Regular f ↔ ∃ p : Polynomial ℂ, ∀ x, p.eval x = f x :=
  ⟨fun hf => ⟨_, eval_polyEquivCoords_symm hf.coord⟩,
   fun ⟨p, hp⟩ => (regular_id.poly_eval p).congr hp⟩
section
variable [HasSigma X] [HasSigma Y]
theorem Regular.map_le_adjoin_rat [RationalFrame Y]
    {f : X → Y} (hf : Regular f) (he : EquivariantOver ℚ f) :
    (coords Y).map (functionPull f) ≤
      Algebra.adjoin ℂ {g | g ∈ coords X ∧ EquivariantOver ℚ g} := by
  apply Subalgebra.map_le.mpr
  refine (RationalFrame.generated Y).trans (Algebra.adjoin_le ?_)
  rintro g ⟨hg, he'⟩
  exact Algebra.subset_adjoin ⟨hf hg, he'.comp he⟩
theorem ZInducing.rationalFrame [RationalFrame Y] {f : X → Y}
    (hf : ZInducing f) (he : EquivariantOver ℚ f) :
    RationalFrame X :=
  ⟨(le_of_eq hf).trans (hf.regular.map_le_adjoin_rat he)⟩
public instance : RationalFrame ℂ where
  generated :=
    Algebra.adjoin_mono (singleton_subset_iff.mpr ⟨regular_id.mem_coords, equivariantOver_id⟩)
public instance [RationalFrame X] [RationalFrame Y] : RationalFrame (X × Y) where
  generated := sup_le
    (regular_fst.map_le_adjoin_rat fun _ _ _ => rfl)
    (regular_snd.map_le_adjoin_rat fun _ _ _ => rfl)
public instance [∀ i, HasSigma (A i)] [∀ i, RationalFrame (A i)] :
    RationalFrame (∀ i, A i) where
  generated := iSup_le fun i => (regular_apply i).map_le_adjoin_rat fun _ _ _ => rfl
public instance {m n : Type} [RationalFrame X] : RationalFrame (Matrix m n X) :=
  inferInstanceAs (RationalFrame (m → n → X))
public instance : RationalFrame ℂˣ :=
  zInducing_units.rationalFrame fun _ _ _ => rfl
public instance {n : Type} [Fintype n] [DecidableEq n] : RationalFrame (GL n ℂ) :=
  zInducing_units.rationalFrame fun _ _ _ => rfl
variable [RationalFrame X]
theorem adjoin_rat :
    Algebra.adjoin ℂ {f | f ∈ coords X ∧ EquivariantOver ℚ f} = coords X :=
  le_antisymm (Algebra.adjoin_le fun _ hf => hf.1) (RationalFrame.generated X)
theorem exists_zInducing_rat (X : Type) [Preaffine X] [HasSigma X] [RationalFrame X] :
    ∃ (ι : Type) (f : X → ι → ℂ), ZInducing f ∧ EquivariantOver ℚ f :=
  ⟨_, _, zInducing_of_adjoin adjoin_rat, equivariantOver_pi_iff.mpr fun i => i.prop.2⟩
theorem exists_zInducing_fin_rat (hfg : (coords X).FG) :
    ∃ (n : ℕ) (f : X → Fin n → ℂ), ZInducing f ∧ EquivariantOver ℚ f := by
  obtain ⟨n, g, hg, he⟩ := exists_fin_generators hfg adjoin_rat
  exact ⟨n, fun x i => g i x, zInducing_pi_complex_iff.mpr hg,
    equivariantOver_pi_iff.mpr fun i => (he i).2⟩
theorem Regular.conjugate_scalar {f : X → ℂ} (hf : Regular f) (σ : GalC) :
    Regular (fun x => σ (f (twist σ.symm x))) := by
  replace hf := RationalFrame.generated X hf.mem_coords
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    refine (regular_iff.mpr hg.1).congr fun x => ?_
    exact ((hg.2 σ (.rat σ) _).trans (congrArg g (twist_twist_symm σ x))).symm
  | algebraMap c => exact regular_const (X := X) (y := σ c)
  | add _ _ _ _ hx hy => exact (hx.add hy).congr fun _ => (map_add σ _ _).symm
  | mul _ _ _ _ hx hy => exact (hx.mul hy).congr fun _ => (map_mul σ _ _).symm
theorem Regular.conjugate [RationalFrame Y]
    {f : X → Y} (hf : Regular f) (σ : GalC) :
    Regular (fun x => twist σ (f (twist σ.symm x))) := by
  apply regular_of_generators (RationalFrame.generated Y)
  rintro g ⟨hg, he⟩
  exact (((regular_iff.mpr hg).comp hf).conjugate_scalar σ).congr fun _ => he σ (.rat σ) _
theorem Regular.conjugate_on [RationalFrame Y] {s t : Set X} {f : s → Y} (hf : Regular f)
    (σ : GalC) (h : MapsTo (twist σ.symm) t s) :
    Regular (fun x : t => twist σ (f ⟨_, h x.prop⟩)) := by
  apply regular_of_generators (RationalFrame.generated Y)
  rintro g ⟨hg, he⟩
  obtain ⟨a, ha, ha'⟩ := regular_on_iff.mp ((regular_iff.mpr hg).comp hf)
  exact ((ha.conjugate_scalar σ).restrict t).congr fun x =>
    (congrArg σ (ha' ⟨_, h x.prop⟩)).trans (he σ (.rat σ) _)
end
public class ZFiniteType (X : Type) [Preaffine X] : Prop where
  fg (X) : (coords X).FG
public instance [ZFiniteType X] : Algebra.FiniteType ℂ (coords X) :=
  (Subalgebra.fg_iff_finiteType _).mp (ZFiniteType.fg X)
public instance [ZFiniteType X] : IsNoetherianRing (coords X) :=
  isNoetherianRing_of_fg (ZFiniteType.fg X)
public instance (priority := 100) [Affine X] : ZFiniteType X := ⟨Affine.fg X⟩
public instance : ZFiniteType ℂ :=
  ⟨Subalgebra.fg_def.mpr ⟨_, finite_singleton _, coords_complex.symm⟩⟩
public instance [ZFiniteType X] [ZFiniteType Y] : ZFiniteType (X × Y) :=
  ⟨((ZFiniteType.fg X).map _).sup ((ZFiniteType.fg Y).map _)⟩
theorem subalgebra_fg_iSup {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
    [Finite ι] {S : ι → Subalgebra k R} (h : ∀ i, (S i).FG) :
    (⨆ i, S i).FG := by
  choose t ft ht using fun i => Subalgebra.fg_def.mp (h i)
  exact Subalgebra.fg_def.mpr ⟨_, finite_iUnion ft,
    by rw [Algebra.adjoin_iUnion]; simp_rw [ht]⟩
public instance [Finite ι] [∀ i, ZFiniteType (A i)] : ZFiniteType (∀ i, A i) :=
  ⟨subalgebra_fg_iSup fun i => (ZFiniteType.fg (A i)).map _⟩
public instance {m n : Type} [Finite m] [Finite n] [ZFiniteType X] :
    ZFiniteType (Matrix m n X) :=
  inferInstanceAs (ZFiniteType (m → n → X))
theorem ZInducing.finiteType [ZFiniteType Y] {f : X → Y} (hf : ZInducing f) :
    ZFiniteType X :=
  ⟨hf.fg (ZFiniteType.fg Y)⟩
public instance [ZFiniteType X] {p : X → Prop} : ZFiniteType (Subtype p) :=
  zInducing_subtype_val.finiteType
public instance [ZFiniteType X] [Monoid X] : ZFiniteType Xˣ :=
  zInducing_units.finiteType
theorem exists_zInducing_fin (X : Type) [Preaffine X] [ZFiniteType X] :
    ∃ (n : ℕ) (f : X → Fin n → ℂ), ZInducing f :=
  coords_fg_iff.mp (ZFiniteType.fg X)
public class ZSeparated (X : Type) [Preaffine X] : Prop where
  point_injective : Function.Injective (@point X _)
export ZSeparated (point_injective)
public instance (priority := 100) [Affine X] : ZSeparated X :=
  ⟨(Affine.bijective_point X).injective⟩
@[simp] theorem point_inj [ZSeparated X] {x y : X} : point x = point y ↔ x = y :=
  point_injective.eq_iff
theorem eq_of_coords [ZSeparated X] {x y : X}
    (h : ∀ f : coords X, f.val x = f.val y) : x = y :=
  point_injective (AlgHom.ext h)
theorem ZInducing.injective [ZSeparated X] {f : X → Y} (hf : ZInducing f) :
    Function.Injective f := by
  intro x y he
  apply eq_of_coords
  intro g
  obtain ⟨p, rfl⟩ := hf.surjective_pull g
  exact congrArg p.val he
theorem Regular.congr_of_point_eq [ZSeparated Y] {f : X → Y}
    (hf : Regular f) {x y : X} (h : point x = point y) : f x = f y :=
  eq_of_coords fun g => DFunLike.congr_fun h (hf.pull g)
theorem Regular.zSeparated [ZSeparated Y] {f : X → Y}
    (hf : Regular f) (hi : Function.Injective f) : ZSeparated X :=
  ⟨fun _ _ h => hi (hf.congr_of_point_eq h)⟩
public instance : ZSeparated ℂ :=
  ⟨fun _ _ h => DFunLike.congr_fun h regular_id.coord⟩
public instance [ZSeparated X] [ZSeparated Y] : ZSeparated (X × Y) :=
  ⟨fun _ _ h => Prod.ext (regular_fst.congr_of_point_eq h)
    (regular_snd.congr_of_point_eq h)⟩
public instance [∀ i, ZSeparated (A i)] : ZSeparated (∀ i, A i) :=
  ⟨fun _ _ h => funext fun i => (regular_apply i).congr_of_point_eq h⟩
public instance {m n : Type} [ZSeparated X] : ZSeparated (Matrix m n X) :=
  inferInstanceAs (ZSeparated (m → n → X))
public instance [ZSeparated X] {p : X → Prop} : ZSeparated (Subtype p) :=
  regular_subtype_val.zSeparated Subtype.val_injective
public instance [ZSeparated X] [Monoid X] : ZSeparated Xˣ :=
  regular_units_val.zSeparated Units.val_injective
theorem Regular.ext_of_pull [ZSeparated Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) (h : hf.pull = hg.pull) : f = g :=
  funext fun x => eq_of_coords fun p =>
    congrFun (congrArg Subtype.val (DFunLike.congr_fun h p)) x
section
variable {S : Type*} [Semiring S] [Algebra ℂ S]
theorem coords_complex_hom_ext {φ ψ : coords ℂ →ₐ[ℂ] S}
    (h : φ regular_id.coord = ψ regular_id.coord) : φ = ψ :=
  AlgHom.ext_of_adjoin_eq_top adjoin_complex_coord (by rintro _ rfl; exact h)
theorem coords_prod_hom_ext {φ ψ : coords (X × Y) →ₐ[ℂ] S}
    (h₁ : φ.comp regular_fst.pull = ψ.comp regular_fst.pull)
    (h₂ : φ.comp regular_snd.pull = ψ.comp regular_snd.pull) :
    φ = ψ := by
  have h : ⊤ ≤ φ.equalizer ψ := by
    rw [← sup_range_pull_prod]
    apply sup_le
    · rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun h₁ x
    · rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun h₂ x
  exact AlgHom.ext fun _ => h Algebra.mem_top
theorem coords_pi_hom_ext {φ ψ : coords (∀ i, A i) →ₐ[ℂ] S}
    (h : ∀ i, φ.comp (regular_apply i).pull = ψ.comp (regular_apply i).pull) :
    φ = ψ := by
  have hh : ⊤ ≤ φ.equalizer ψ := by
    rw [← iSup_range_pull_pi]
    apply iSup_le
    rintro i _ ⟨x, rfl⟩
    exact DFunLike.congr_fun (h i) x
  exact AlgHom.ext fun _ => hh Algebra.mem_top
end
theorem point_surjective [Affine X] : Function.Surjective (@point X _) :=
  (Affine.bijective_point X).surjective
theorem affine_of_point_surjective [ZFiniteType X] [ZSeparated X]
    (h : Function.Surjective (@point X _)) : Affine X :=
  ⟨ZFiniteType.fg X, point_injective, h⟩
public instance : Affine ℂ :=
  affine_of_point_surjective fun φ => ⟨φ regular_id.coord, coords_complex_hom_ext rfl⟩
public instance [Affine X] [Affine Y] : Affine (X × Y) := by
  apply affine_of_point_surjective
  intro φ
  obtain ⟨x, hx⟩ := point_surjective (φ.comp regular_fst.pull)
  obtain ⟨y, hy⟩ := point_surjective (φ.comp regular_snd.pull)
  exact ⟨(x, y), coords_prod_hom_ext hx hy⟩
public instance [Finite ι] [∀ i, Affine (A i)] : Affine (∀ i, A i) := by
  apply affine_of_point_surjective
  intro φ
  choose x hx using fun i => point_surjective (φ.comp (regular_apply i).pull)
  exact ⟨x, coords_pi_hom_ext hx⟩
public instance {m n : Type} [Finite m] [Finite n] [Affine X] :
    Affine (Matrix m n X) :=
  inferInstanceAs (Affine (m → n → X))
theorem exists_regular_pull [Affine Y] (φ : coords Y →ₐ[ℂ] coords X) :
    ∃ (f : X → Y) (hf : Regular f), hf.pull = φ := by
  choose f hf using fun x => point_surjective ((point x).comp φ)
  have e (p : coords Y) : p.val ∘ f = (φ p).val :=
    funext fun x => DFunLike.congr_fun (hf x) p
  have hr : Regular f := by
    rintro p hp
    exact (e ⟨p, hp⟩).symm ▸ (φ ⟨p, hp⟩).prop
  exact ⟨f, hr, AlgHom.ext fun p => Subtype.ext (e p)⟩
public def regularPullEquiv (X Y : Type) [Preaffine X] [Preaffine Y] [Affine Y] :
    {f : X → Y // Regular f} ≃ (coords Y →ₐ[ℂ] coords X) :=
  Equiv.ofBijective (fun f => f.prop.pull)
    ⟨fun f g h => Subtype.ext (f.prop.ext_of_pull g.prop h), fun φ => by
      obtain ⟨f, hf, h⟩ := exists_regular_pull φ
      exact ⟨⟨f, hf⟩, h⟩⟩
@[simp] theorem regularPullEquiv_apply [Affine Y] (f : {f : X → Y // Regular f}) :
    regularPullEquiv X Y f = f.prop.pull := rfl
@[simp] theorem pull_regularPullEquiv_symm [Affine Y] (φ : coords Y →ₐ[ℂ] coords X) :
    ((regularPullEquiv X Y).symm φ).prop.pull = φ :=
  (regularPullEquiv X Y).apply_symm_apply φ
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set Topology TopologicalSpace
noncomputable local instance (priority := high) _lhinst_0ccb_zariski_1 : (X : Type) → [OAI.NumberTheory.Transcendence.Groups.Preaffine X] → TopologicalSpace.{0} X := @_root_.OAI.NumberTheory.Transcendence.Groups.zariski
variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable {s t : Set X} {x : X}
theorem ZOpen.isOpen (h : ZOpen s) : IsOpen s := h
theorem ZClosed.isClosed (h : ZClosed s) : IsClosed s := h
@[simp] theorem zClosed_univ : ZClosed (univ : Set X) := isClosed_univ
@[simp] theorem zClosed_empty : ZClosed (∅ : Set X) := isClosed_empty
@[simp] theorem zOpen_univ : ZOpen (univ : Set X) := isOpen_univ
@[simp] theorem zOpen_empty : ZOpen (∅ : Set X) := isOpen_empty
theorem ZClosed.compl (h : ZClosed s) : ZOpen sᶜ := h.isClosed.isOpen_compl
theorem ZOpen.compl (h : ZOpen s) : ZClosed sᶜ := h.isOpen.isClosed_compl
@[simp] theorem zClosed_compl_iff : ZClosed sᶜ ↔ ZOpen s := isClosed_compl_iff
@[simp] theorem zOpen_compl_iff : ZOpen sᶜ ↔ ZClosed s := isOpen_compl_iff
theorem ZClosed.union (hs : ZClosed s) (ht : ZClosed t) : ZClosed (s ∪ t) :=
  hs.isClosed.union ht
theorem ZClosed.inter (hs : ZClosed s) (ht : ZClosed t) : ZClosed (s ∩ t) :=
  hs.isClosed.inter ht
theorem ZOpen.union (hs : ZOpen s) (ht : ZOpen t) : ZOpen (s ∪ t) :=
  hs.isOpen.union ht
theorem ZOpen.inter (hs : ZOpen s) (ht : ZOpen t) : ZOpen (s ∩ t) :=
  hs.isOpen.inter ht
theorem ZClosed.sdiff (hs : ZClosed s) (ht : ZOpen t) : ZClosed (s \ t) :=
  hs.isClosed.sdiff ht
theorem ZOpen.sdiff (hs : ZOpen s) (ht : ZClosed t) : ZOpen (s \ t) :=
  hs.isOpen.sdiff ht
section
variable {ι : Sort*} {u : ι → Set X}
theorem zClosed_iInter (hu : ∀ i, ZClosed (u i)) : ZClosed (⋂ i, u i) :=
  isClosed_iInter hu
theorem zClosed_sInter {U : Set (Set X)} (h : ∀ t ∈ U, ZClosed t) : ZClosed (⋂₀ U) :=
  isClosed_sInter h
theorem zOpen_iUnion (hu : ∀ i, ZOpen (u i)) : ZOpen (⋃ i, u i) :=
  isOpen_iUnion hu
theorem zClosed_iUnion [Finite ι] (hu : ∀ i, ZClosed (u i)) : ZClosed (⋃ i, u i) :=
  isClosed_iUnion_of_finite hu
theorem zOpen_iInter [Finite ι] (hu : ∀ i, ZOpen (u i)) : ZOpen (⋂ i, u i) :=
  isOpen_iInter_of_finite hu
theorem zClosed_setOf_forall {p : X → ι → Prop} (hp : ∀ i, ZClosed {x | p x i}) :
    ZClosed {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact zClosed_iInter hp
end
theorem subset_zClosure : s ⊆ zClosure s := subset_closure
theorem zClosed_zClosure : ZClosed (zClosure s) := isClosed_closure
theorem ZClosed.zClosure_eq (h : ZClosed s) : zClosure s = s := h.isClosed.closure_eq
theorem zClosure_minimal (h : s ⊆ t) (ht : ZClosed t) : zClosure s ⊆ t := closure_minimal h ht
theorem zClosure_mono (h : s ⊆ t) : zClosure s ⊆ zClosure t := closure_mono h
@[simp] theorem zClosure_zClosure : zClosure (zClosure s) = zClosure s :=
  zClosed_zClosure.zClosure_eq
@[simp] theorem zClosure_empty : zClosure (∅ : Set X) = ∅ := zClosed_empty.zClosure_eq
@[simp] theorem zClosure_univ : zClosure (univ : Set X) = univ := zClosed_univ.zClosure_eq
theorem zClosure_union : zClosure (s ∪ t) = zClosure s ∪ zClosure t := closure_union
@[simp] theorem zClosure_nonempty : (zClosure s).Nonempty ↔ s.Nonempty := closure_nonempty_iff
theorem ZOpen.inter_zClosure (hs : ZOpen s) :
    s ∩ zClosure t ⊆ zClosure (s ∩ t) :=
  hs.isOpen.inter_closure
theorem isTopologicalBasis_zariski :
    IsTopologicalBasis (range fun f : coords X => {x | f.val x ≠ 0}) := by
  have h : univ ∈ range fun f : coords X => {x | f.val x ≠ 0} := by
    refine ⟨1, ?_⟩
    exact eq_univ_of_forall fun _ => (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [← insert_eq_of_mem h]
  apply isTopologicalBasis_of_subbasis_of_inter rfl
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
  exact ⟨f * g, Set.ext fun _ => mul_ne_zero_iff⟩
theorem zOpen_coord_ne_zero (f : coords X) : ZOpen {x | f.val x ≠ 0} :=
  isTopologicalBasis_zariski.isOpen (mem_range_self f)
theorem zClosed_coord_eq_zero (f : coords X) : ZClosed {x | f.val x = 0} :=
  zOpen_compl_iff.mp (zOpen_coord_ne_zero f)
theorem Regular.zClosed_eq_zero {f : X → ℂ} (hf : Regular f) : ZClosed {x | f x = 0} :=
  zClosed_coord_eq_zero hf.coord
theorem Regular.zOpen_ne_zero {f : X → ℂ} (hf : Regular f) : ZOpen {x | f x ≠ 0} :=
  zOpen_coord_ne_zero hf.coord
theorem ZOpen.exists_coord (hs : ZOpen s) (hx : x ∈ s) :
    ∃ f : coords X, f.val x ≠ 0 ∧ {x | f.val x ≠ 0} ⊆ s := by
  obtain ⟨_, ⟨f, rfl⟩, h⟩ := isTopologicalBasis_zariski.exists_subset_of_mem_open hx hs
  exact ⟨f, h⟩
theorem ZClosed.exists_coord (hs : ZClosed s) (hx : x ∉ s) :
    ∃ f : coords X, (∀ y ∈ s, f.val y = 0) ∧ f.val x ≠ 0 := by
  obtain ⟨f, hx', h⟩ := hs.compl.exists_coord hx
  exact ⟨f, fun _ hy => of_not_not fun hy' => h hy' hy, hx'⟩
theorem mem_zClosure_iff :
    x ∈ zClosure s ↔ ∀ f : coords X, (∀ y ∈ s, f.val y = 0) → f.val x = 0 := by
  constructor
  · intro hx f hf
    exact zClosure_minimal (fun y hy => hf y hy) (zClosed_coord_eq_zero f) hx
  · intro h
    by_contra hx
    obtain ⟨f, hf, hf'⟩ := zClosed_zClosure.exists_coord hx
    exact hf' (h f fun y hy => hf y (subset_zClosure hy))
theorem ZClosed.mem_iff (hs : ZClosed s) :
    x ∈ s ↔ ∀ f : coords X, (∀ y ∈ s, f.val y = 0) → f.val x = 0 := by
  rw [← mem_zClosure_iff, hs.zClosure_eq]
theorem mem_zClosure_iff_regular :
    x ∈ zClosure s ↔
      ∀ f : X → ℂ, Regular f → (∀ y ∈ s, f y = 0) → f x = 0 :=
  mem_zClosure_iff.trans
    ⟨fun h _ hf => h hf.coord, fun h f => h f.val (regular_coord f)⟩
theorem ZInducing.mem_zClosure_iff_polynomial {ι : Type} {g : X → ι → ℂ}
    (hg : ZInducing g) :
    x ∈ zClosure s ↔ ∀ p : MvPolynomial ι ℂ,
      (∀ y ∈ s, MvPolynomial.eval (g y) p = 0) → MvPolynomial.eval (g x) p = 0 := by
  rw [mem_zClosure_iff_regular]
  refine ⟨fun h p => h _ (hg.regular.mv_eval p), fun h f hf hz => ?_⟩
  obtain ⟨p, hp⟩ := hg.regular_iff_polynomial.mp hf
  exact (hp x).symm.trans (h p fun y hy => (hp y).trans (hz y hy))
theorem Regular.continuous {f : X → Y} (hf : Regular f) : Continuous f := by
  apply isTopologicalBasis_zariski.continuous_iff.mpr
  rintro _ ⟨p, rfl⟩
  exact zOpen_coord_ne_zero (hf.pull p)
theorem ZInducing.isInducing {f : X → Y} (hf : ZInducing f) : IsInducing f := by
  refine ⟨le_antisymm (continuous_iff_le_induced.mp hf.regular.continuous)
    (le_generateFrom ?_)⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨q, rfl⟩ := hf.surjective_pull p
  exact ⟨_, zOpen_coord_ne_zero q, rfl⟩
theorem zariski_subtype {p : X → Prop} :
    zariski (Subtype p) = induced Subtype.val (zariski X) :=
  zInducing_subtype_val.isInducing.eq_induced
variable {u : Set Y}
theorem ZClosed.preimage {f : X → Y} (h : ZClosed u) (hf : Regular f) :
    ZClosed (f ⁻¹' u) :=
  h.isClosed.preimage hf.continuous
theorem ZOpen.preimage {f : X → Y} (h : ZOpen u) (hf : Regular f) :
    ZOpen (f ⁻¹' u) :=
  h.isOpen.preimage hf.continuous
theorem Regular.mapsTo_zClosure {f : X → Y} (hf : Regular f) (h : MapsTo f s u) :
    MapsTo f (zClosure s) (zClosure u) :=
  h.closure hf.continuous
theorem Regular.image_zClosure_subset {f : X → Y} (hf : Regular f) :
    f '' zClosure s ⊆ zClosure (f '' s) :=
  (hf.mapsTo_zClosure (mapsTo_image _ _)).image_subset
theorem Regular.zClosure_image_zClosure {f : X → Y} (hf : Regular f) :
    zClosure (f '' zClosure s) = zClosure (f '' s) :=
  Subset.antisymm (zClosure_minimal hf.image_zClosure_subset zClosed_zClosure)
    (zClosure_mono (image_mono subset_zClosure))
theorem ZInducing.zClosure_eq {f : X → Y} (hf : ZInducing f) :
    zClosure s = f ⁻¹' zClosure (f '' s) :=
  hf.isInducing.closure_eq_preimage_closure_image _
theorem ZInducing.zClosed_iff {f : X → Y} (hf : ZInducing f) :
    ZClosed s ↔ ∃ t, ZClosed t ∧ f ⁻¹' t = s :=
  hf.isInducing.isClosed_iff
theorem ZInducing.zOpen_iff {f : X → Y} (hf : ZInducing f) :
    ZOpen s ↔ ∃ t, ZOpen t ∧ f ⁻¹' t = s :=
  hf.isInducing.isOpen_iff
theorem ZClosed.image_val (hs : ZClosed s) {v : Set s} (hv : ZClosed v) :
    ZClosed (Subtype.val '' v) :=
  zInducing_subtype_val.isInducing.isClosedMap (by simpa using hs.isClosed) v hv
theorem zClosure_subtype {v : Set s} :
    zClosure v = Subtype.val ⁻¹' zClosure (Subtype.val '' v) :=
  zInducing_subtype_val.zClosure_eq
theorem zClosure_subtype_preimage (h : t ⊆ s) :
    zClosure ((Subtype.val : s → X) ⁻¹' t) = Subtype.val ⁻¹' zClosure t := by
  rw [zClosure_subtype, image_preimage_eq_of_subset (by simpa using h)]
theorem zClosure_eq_univ_subtype_iff {v : Set s} :
    zClosure v = univ ↔ s ⊆ zClosure (Subtype.val '' v) := by
  rw [zClosure_subtype, preimage_eq_univ_iff]
  simp
theorem Regular.injective_pull_iff {f : X → Y} (hf : Regular f) :
    Function.Injective hf.pull ↔ zClosure (range f) = univ := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro hi
    apply eq_univ_of_forall
    intro y
    apply mem_zClosure_iff.mpr
    intro p hp
    have h := hi p (Subtype.ext (funext fun x => hp _ (mem_range_self x)))
    rw [h]
    rfl
  · intro hd p hp
    refine Subtype.ext (funext fun y => ?_)
    refine mem_zClosure_iff.mp (show y ∈ zClosure (range f) by rw [hd]; trivial) p ?_
    rintro _ ⟨x, rfl⟩
    exact congrFun (congrArg Subtype.val hp) x
theorem ZClosed.prod (hs : ZClosed s) (hu : ZClosed u) : ZClosed (s ×ˢ u) :=
  (hs.preimage regular_fst).inter (hu.preimage regular_snd)
theorem ZOpen.prod (hs : ZOpen s) (hu : ZOpen u) : ZOpen (s ×ˢ u) :=
  (hs.preimage regular_fst).inter (hu.preimage regular_snd)
theorem zClosure_prod : zClosure (s ×ˢ u) = zClosure s ×ˢ zClosure u := by
  refine Subset.antisymm (zClosure_minimal (prod_mono subset_zClosure subset_zClosure)
    (zClosed_zClosure.prod zClosed_zClosure)) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  refine zClosure_minimal ?_ (zClosed_zClosure.preimage
    (regular_id'.prodMk (regular_const (y := y)))) hx
  intro x' hx'
  exact ((regular_const (y := x')).prodMk regular_id').mapsTo_zClosure
    (u := s ×ˢ u) (fun _ hu => ⟨hx', hu⟩) hy
theorem ZOpen.image_fst {v : Set (X × Y)} (hv : ZOpen v) :
    ZOpen (Prod.fst '' v) := by
  have e : Prod.fst '' v = ⋃ y, (fun x => (x, y)) ⁻¹' v := by ext; simp
  rw [e]
  exact zOpen_iUnion fun _ => hv.preimage (regular_id'.prodMk regular_const)
theorem ZOpen.image_snd {v : Set (X × Y)} (hv : ZOpen v) :
    ZOpen (Prod.snd '' v) := by
  have e : Prod.snd '' v = ⋃ x, (fun y => (x, y)) ⁻¹' v := by ext; simp
  rw [e]
  exact zOpen_iUnion fun _ => hv.preimage (regular_const.prodMk regular_id')
theorem Regular.zClosed_eq [ZSeparated Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) : ZClosed {x | f x = g x} := by
  have e : {x | f x = g x} =
      {x | ∀ p : coords Y, p.val (f x) - p.val (g x) = 0} :=
    Set.ext fun _ => ⟨fun h p => sub_eq_zero.mpr (congrArg p.val h),
      fun h => eq_of_coords fun p => sub_eq_zero.mp (h p)⟩
  rw [e]
  exact zClosed_setOf_forall fun p =>
    (((regular_coord p).comp hf).sub ((regular_coord p).comp hg)).zClosed_eq_zero
@[simp] theorem zClosed_singleton [ZSeparated X] : ZClosed ({x} : Set X) :=
  regular_id.zClosed_eq regular_const
public instance [ZSeparated X] : T1Space X :=
  ⟨fun _ => zClosed_singleton⟩
theorem zClosed_of_finite [ZSeparated X] (hs : s.Finite) : ZClosed s :=
  hs.isClosed
theorem Regular.eqOn_zClosure [ZSeparated Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) (h : EqOn f g s) :
    EqOn f g (zClosure s) :=
  fun _ hx => zClosure_minimal (fun _ hy => h hy) (hf.zClosed_eq hg) hx
theorem Regular.ext_of_dense [ZSeparated Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) (hd : zClosure s = univ) (h : EqOn f g s) :
    f = g :=
  funext fun _ => hf.eqOn_zClosure hg h (by rw [hd]; trivial)
theorem ZInducing.mem_zClosure_range_iff {f : X → Y}
    (hf : ZInducing f) {y : Y} :
    y ∈ zClosure (range f) ↔
      ∃ φ : coords X →ₐ[ℂ] ℂ, φ.comp hf.regular.pull = point y := by
  rw [mem_zClosure_iff]
  constructor
  · intro h
    refine ⟨_, AlgHom.liftOfSurjective_comp _ hf.surjective_pull _ ?_⟩
    intro p hp
    apply h p
    rintro _ ⟨x, rfl⟩
    exact congrFun (congrArg Subtype.val (show hf.regular.pull p = 0 from hp)) x
  · rintro ⟨φ, e⟩ p hp
    have h : hf.regular.pull p = 0 :=
      Subtype.ext (funext fun x => hp _ (mem_range_self x))
    change point y p = 0
    rw [← e, AlgHom.comp_apply, h, map_zero]
theorem ZInducing.zClosed_range [Affine X] [ZSeparated Y] {f : X → Y}
    (hf : ZInducing f) : ZClosed (range f) := by
  have e : zClosure (range f) = range f := by
    refine Subset.antisymm ?_ subset_zClosure
    intro y hy
    obtain ⟨φ, hφ⟩ := hf.mem_zClosure_range_iff.mp hy
    obtain ⟨x, rfl⟩ := point_surjective φ
    exact ⟨x, point_injective hφ⟩
  rw [← e]
  exact zClosed_zClosure
theorem ZInducing.zClosed_image [Affine X] [ZSeparated Y] {f : X → Y}
    (hf : ZInducing f) (hs : ZClosed s) : ZClosed (f '' s) :=
  hf.isInducing.isClosedMap hf.zClosed_range _ hs
theorem ZInducing.affine [Affine Y] {f : X → Y}
    (hf : ZInducing f) (hi : Function.Injective f) (hc : ZClosed (range f)) :
    Affine X := by
  have := hf.finiteType
  have := hf.regular.zSeparated hi
  apply affine_of_point_surjective
  intro φ
  obtain ⟨y, hy⟩ := point_surjective (φ.comp hf.regular.pull)
  have h := hf.mem_zClosure_range_iff.mpr ⟨φ, hy.symm⟩
  rw [hc.zClosure_eq] at h
  obtain ⟨x, rfl⟩ := h
  exact ⟨x, (AlgHom.cancel_right hf.surjective_pull).mp hy⟩
theorem ZClosed.affine [Affine X] (h : ZClosed s) : Affine s :=
  zInducing_subtype_val.affine Subtype.val_injective (by simpa using h)
theorem zClosed_of_affine [ZSeparated X] (s : Set X) [Affine s] : ZClosed s := by
  simpa using (zInducing_subtype_val (p := fun x => x ∈ s)).zClosed_range
theorem affine_iff_zClosed [Affine X] : Affine s ↔ ZClosed s :=
  ⟨fun _ => zClosed_of_affine s, ZClosed.affine⟩
public instance [Affine X] (s : Set X) : Affine (zClosure s) :=
  zClosed_zClosure.affine
public instance [Affine X] : Affine (univ : Set X) :=
  zClosed_univ.affine
theorem affine_iff_exists_closed_embedding :
    Affine X ↔ ∃ (n : ℕ) (f : X → Fin n → ℂ),
      ZInducing f ∧ Function.Injective f ∧ ZClosed (range f) := by
  constructor
  · intro _
    obtain ⟨n, f, hf⟩ := exists_zInducing_fin X
    exact ⟨n, f, hf, hf.injective, hf.zClosed_range⟩
  · rintro ⟨_, _, hf, hi, hc⟩
    exact hf.affine hi hc
public instance [Monoid X] [RegularMul X] [Affine X] : Affine Xˣ := by
  apply zInducing_units.affine
  · exact fun _ _ h => Units.ext (congrArg Prod.fst h)
  · have e : range (fun x : Xˣ => ((x : X), (↑(x⁻¹) : X))) =
        {p | p.1 * p.2 = 1} ∩ {p | p.2 * p.1 = 1} := by
      ext p
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.val_inv, x.inv_val⟩
      · exact fun h => ⟨⟨p.1, p.2, h.1, h.2⟩, rfl⟩
    rw [e]
    exact (regular_mul.zClosed_eq regular_const).inter
      ((regular_snd.mul regular_fst).zClosed_eq regular_const)
public def ZInducing.coordsEquiv {f : X → Y} (hf : ZInducing f) (hd : zClosure (range f) = univ) :
    coords Y ≃ₐ[ℂ] coords X :=
  AlgEquiv.ofBijective hf.regular.pull ⟨hf.regular.injective_pull_iff.mpr hd, hf.surjective_pull⟩
theorem ZInducing.exists_extension {Z : Type} [Preaffine Z] [Affine Z]
    {f : X → Y} (hf : ZInducing f) (hd : zClosure (range f) = univ)
    {g : X → Z} (hg : Regular g) :
    ∃ h : Y → Z, Regular h ∧ h ∘ f = g := by
  let e := hf.coordsEquiv hd
  obtain ⟨h, hh, he⟩ := exists_regular_pull (e.symm.toAlgHom.comp hg.pull)
  refine ⟨h, hh, (hh.comp hf.regular).ext_of_pull hg ?_⟩
  rw [Regular.pull_comp hh hf.regular, he]
  exact AlgHom.ext fun _ => e.apply_symm_apply _
theorem zClosure_range_inclusion (h : s ⊆ t) :
    zClosure (range (inclusion h)) = Subtype.val ⁻¹' zClosure s := by
  rw [range_inclusion]
  exact zClosure_subtype_preimage h
theorem zClosure_range_inclusion_eq_univ (h : s ⊆ t) (h' : t ⊆ zClosure s) :
    zClosure (range (inclusion h)) = univ := by
  rw [zClosure_range_inclusion]
  exact eq_univ_of_forall fun x => h' x.prop
public def coordsZClosureEquiv (s : Set X) : coords (zClosure s) ≃ₐ[ℂ] coords s :=
  (zInducing_inclusion subset_zClosure).coordsEquiv
    (zClosure_range_inclusion_eq_univ _ (Subset.refl _))
@[simp] theorem coordsZClosureEquiv_apply (f : coords (zClosure s)) (x : s) :
    (coordsZClosureEquiv s f).val x = f.val (inclusion subset_zClosure x) := rfl
theorem Regular.exists_extension_zClosure [Affine Y] {f : s → Y} (hf : Regular f) :
    ∃ g : zClosure s → Y, Regular g ∧ g ∘ inclusion subset_zClosure = f :=
  (zInducing_inclusion subset_zClosure).exists_extension
    (zClosure_range_inclusion_eq_univ _ (Subset.refl _)) hf
variable [HasSigma X]
variable {K L : Type} [Field K] [Field L] [Algebra K ℂ] [Algebra L ℂ]
theorem zClosed_zClosureOver : ZClosed (zClosureOver K s) := zClosed_zClosure
public instance [Affine X] (K : Type) [Field K] [Algebra K ℂ] (s : Set X) :
    Affine (zClosureOver K s) :=
  zClosed_zClosureOver.affine
theorem twist_mem_zClosureOver {σ : GalC} (h : Fixes σ K) (hx : x ∈ s) :
    twist σ x ∈ zClosureOver K s :=
  subset_zClosure (mem_iUnion₂.mpr ⟨σ, h, x, hx, rfl⟩)
theorem subset_zClosureOver : s ⊆ zClosureOver K s := by
  intro x hx
  simpa only [twist_refl] using twist_mem_zClosureOver (Fixes.refl K) hx
theorem zClosure_subset_zClosureOver : zClosure s ⊆ zClosureOver K s :=
  zClosure_minimal subset_zClosureOver zClosed_zClosureOver
theorem zClosureOver_minimal (h : s ⊆ t) (hc : ZClosed t) (hd : DefinedOver K t) :
    zClosureOver K s ⊆ t :=
  zClosure_minimal (iUnion₂_subset fun σ hσ => image_subset_iff.mpr fun _ hx =>
    hd σ hσ (h hx)) hc
theorem zClosureOver_mono (h : s ⊆ t) : zClosureOver K s ⊆ zClosureOver K t :=
  zClosure_mono (iUnion_mono fun _ => iUnion_mono fun _ => image_mono h)
theorem DefinedOver.zClosureOver_eq (hs : DefinedOver K s) :
    zClosureOver K s = zClosure s :=
  Subset.antisymm (zClosure_mono (iUnion₂_subset fun σ hσ => (hs σ hσ).image_subset))
    zClosure_subset_zClosureOver
theorem ZClosed.zClosureOver_eq (hs : ZClosed s) (hd : DefinedOver K s) :
    zClosureOver K s = s :=
  hd.zClosureOver_eq.trans hs.zClosure_eq
@[simp] theorem zClosureOver_complex : zClosureOver ℂ s = zClosure s :=
  (definedOver_complex s).zClosureOver_eq
@[simp] theorem zClosureOver_univ : zClosureOver K (univ : Set X) = univ :=
  zClosed_univ.zClosureOver_eq definedOver_univ
@[simp] theorem zClosureOver_empty : zClosureOver K (∅ : Set X) = ∅ :=
  zClosed_empty.zClosureOver_eq definedOver_empty
@[simp] theorem zClosure_zClosureOver : zClosure (zClosureOver K s) = zClosureOver K s :=
  zClosed_zClosureOver.zClosure_eq
theorem zClosureOver_anti_of_fixes (h : ∀ σ : GalC, Fixes σ L → Fixes σ K) :
    zClosureOver L s ⊆ zClosureOver K s :=
  zClosure_mono (iUnion_mono fun σ => iUnion_subset fun hσ => subset_iUnion
    (fun _ => twist σ '' s) (h σ hσ))
theorem zClosureOver_anti_range
    (h : range (algebraMap K ℂ) ⊆ range (algebraMap L ℂ)) :
    zClosureOver L s ⊆ zClosureOver K s :=
  zClosureOver_anti_of_fixes fun _ hσ => hσ.of_range_subset h
theorem zClosureOver_anti [Algebra K L] [IsScalarTower K L ℂ] :
    zClosureOver L s ⊆ zClosureOver K s :=
  zClosureOver_anti_of_fixes fun _ hσ => hσ.of_tower K
theorem Regular.mapsTo_zClosureOver [HasSigma Y] {f : X → Y}
    (hf : Regular f) (he : EquivariantOver K f) (h : MapsTo f s u) :
    MapsTo f (zClosureOver K s) (zClosureOver K u) := by
  apply hf.mapsTo_zClosure
  intro x hx
  obtain ⟨σ, hσ, y, hy, rfl⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨σ, hσ, _, h hy, he σ hσ y⟩
theorem Regular.mapsTo_zClosureOver_on [HasSigma Y] {v : Set t} {f : t → Y}
    (hf : Regular f) (he : RationalOn K f) (ht : DefinedOver K t)
    (h : MapsTo f v u) :
    MapsTo f (Subtype.val ⁻¹' zClosureOver K (Subtype.val '' v)) (zClosureOver K u) := by
  let w := ⋃ σ : GalC, ⋃ (_ : Fixes σ K), twist σ '' (Subtype.val '' v)
  have hw : w ⊆ t := by
    intro x hx
    obtain ⟨σ, hσ, _, ⟨y, -, rfl⟩, rfl⟩ := mem_iUnion₂.mp hx
    exact ht σ hσ y.prop
  change MapsTo f (Subtype.val ⁻¹' zClosure w) _
  rw [← zClosure_subtype_preimage hw]
  apply hf.mapsTo_zClosure
  intro x hx
  obtain ⟨σ, hσ, _, ⟨y, hy, rfl⟩, e⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨σ, hσ, _, h hy, he.twist_eq hσ e⟩
variable [RationalFrame X]
theorem zariski_continuous_twist (σ : GalC) : Continuous (twist σ : X → X) := by
  apply isTopologicalBasis_zariski.continuous_iff.mpr
  rintro _ ⟨p, rfl⟩
  have e : twist σ ⁻¹' {x | p.val x ≠ 0} =
      {x | σ.symm (p.val (twist σ x)) ≠ 0} := by ext; simp
  rw [e]
  exact ((regular_coord p).conjugate_scalar σ.symm).zOpen_ne_zero
public def zariskiTwist (σ : GalC) : X ≃ₜ X where
  toEquiv := twistEquiv σ
  continuous_toFun := zariski_continuous_twist σ
  continuous_invFun := zariski_continuous_twist σ.symm
@[simp] theorem zariskiTwist_apply (σ : GalC) (x : X) : zariskiTwist σ x = twist σ x := rfl
theorem ZClosed.image_twist (hs : ZClosed s) (σ : GalC) : ZClosed (twist σ '' s) :=
  (zariskiTwist σ).isClosedMap s hs
theorem image_twist_zClosure (σ : GalC) : twist σ '' zClosure s = zClosure (twist σ '' s) :=
  (zariskiTwist σ).image_closure s
theorem DefinedOver.zClosure (hs : DefinedOver K s) : DefinedOver K (zClosure s) :=
  fun σ h => (hs σ h).closure (zariski_continuous_twist _)
theorem definedOver_zClosureOver : DefinedOver K (zClosureOver K s) := by
  apply DefinedOver.zClosure
  intro σ hσ x hx
  obtain ⟨τ, hτ, y, hy, rfl⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨_, hτ.trans hσ, y, hy, twist_trans _ _ _⟩
@[simp] theorem zClosureOver_zClosureOver :
    zClosureOver K (zClosureOver K s) = zClosureOver K s :=
  zClosed_zClosureOver.zClosureOver_eq definedOver_zClosureOver
@[simp] theorem zClosureOver_zClosure : zClosureOver K (zClosure s) = zClosureOver K s :=
  Subset.antisymm
    (zClosureOver_minimal zClosure_subset_zClosureOver zClosed_zClosureOver
      definedOver_zClosureOver)
    (zClosureOver_mono subset_zClosure)
theorem zClosureOver_singleton_eq_of_twist {σ : GalC} (h : Fixes σ K) :
    zClosureOver K {twist σ x} = zClosureOver K {x} := by
  apply Subset.antisymm <;>
    apply zClosureOver_minimal _ zClosed_zClosureOver definedOver_zClosureOver <;>
    apply singleton_subset_iff.mpr
  · exact twist_mem_zClosureOver h (mem_singleton _)
  · simpa only [twist_symm_twist] using twist_mem_zClosureOver h.symm (mem_singleton (twist σ x))
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
variable {X : Type} [Group X] [Preaffine X]
public def zSubgroupClosure (s : Set X) : Subgroup X :=
  sInf {G : Subgroup X | s ⊆ G ∧ ZClosed (G : Set X)}
public def zSubgroupClosureOver (K : Type) [Field K] [Algebra K ℂ] [HasSigma X]
    (s : Set X) : Subgroup X :=
  sInf {G : Subgroup X | s ⊆ G ∧ ZClosed (G : Set X) ∧ DefinedOver K (G : Set X)}
public def zIdentityComponent (G : Subgroup X) : Subgroup X :=
  Subgroup.closure (@connectedComponentIn X (zariski X) G 1)
lemma subset_zSubgroupClosure (s : Set X) : s ⊆ zSubgroupClosure s :=
  fun _ hx => Subgroup.mem_sInf.mpr fun _ h => h.1 hx
lemma zSubgroupClosure_minimal {s : Set X} {G : Subgroup X}
    (h : s ⊆ G) (hG : ZClosed (G : Set X)) :
    zSubgroupClosure s ≤ G := by
  apply sInf_le
  exact ⟨h, hG⟩
lemma zClosed_zSubgroupClosure (s : Set X) : ZClosed (zSubgroupClosure s : Set X) := by
  rw [zSubgroupClosure, Subgroup.coe_sInf]
  let := zariski X
  exact isClosed_biInter fun _ h => h.2
lemma zSubgroupClosure_mono {s t : Set X} (h : s ⊆ t) : zSubgroupClosure s ≤ zSubgroupClosure t :=
  zSubgroupClosure_minimal (h.trans (subset_zSubgroupClosure t)) (zClosed_zSubgroupClosure t)
lemma ZClosed.zSubgroupClosure_eq {G : Subgroup X} (h : ZClosed (G : Set X)) :
    zSubgroupClosure (G : Set X) = G :=
  le_antisymm (zSubgroupClosure_minimal (Subset.refl _) h) (subset_zSubgroupClosure _)
section
variable (K : Type) [Field K] [Algebra K ℂ] [HasSigma X]
lemma subset_zSubgroupClosureOver (s : Set X) : s ⊆ zSubgroupClosureOver K s :=
  fun _ hx => Subgroup.mem_sInf.mpr fun _ h => h.1 hx
variable {K} in
lemma zSubgroupClosureOver_minimal {s : Set X} {G : Subgroup X}
    (h : s ⊆ G) (hG : ZClosed (G : Set X)) (hK : DefinedOver K (G : Set X)) :
    zSubgroupClosureOver K s ≤ G := by
  apply sInf_le
  exact ⟨h, hG, hK⟩
lemma zClosed_zSubgroupClosureOver (s : Set X) : ZClosed (zSubgroupClosureOver K s : Set X) := by
  rw [zSubgroupClosureOver, Subgroup.coe_sInf]
  let := zariski X
  exact isClosed_biInter fun _ h => h.2.1
lemma definedOver_zSubgroupClosureOver (s : Set X) :
    DefinedOver K (zSubgroupClosureOver K s : Set X) := by
  intro σ hσ x hx
  exact Subgroup.mem_sInf.mpr fun G h => h.2.2 σ hσ (Subgroup.mem_sInf.mp hx G h)
lemma zSubgroupClosureOver_mono {s t : Set X} (h : s ⊆ t) :
    zSubgroupClosureOver K s ≤ zSubgroupClosureOver K t :=
  zSubgroupClosureOver_minimal (h.trans (subset_zSubgroupClosureOver K t))
    (zClosed_zSubgroupClosureOver K t) (definedOver_zSubgroupClosureOver K t)
variable {K} in
lemma ZClosed.zSubgroupClosureOver_eq {G : Subgroup X} (h : ZClosed (G : Set X))
    (hK : DefinedOver K (G : Set X)) :
    zSubgroupClosureOver K (G : Set X) = G :=
  le_antisymm (zSubgroupClosureOver_minimal (Subset.refl _) h hK) (subset_zSubgroupClosureOver ..)
lemma zSubgroupClosure_le_zSubgroupClosureOver (s : Set X) :
    zSubgroupClosure s ≤ zSubgroupClosureOver K s :=
  zSubgroupClosure_minimal (subset_zSubgroupClosureOver K s) (zClosed_zSubgroupClosureOver K s)
end
lemma zIdentityComponent_le (G : Subgroup X) : zIdentityComponent G ≤ G := by
  let := zariski X
  exact (Subgroup.closure_le G).mpr (connectedComponentIn_subset ..)
lemma zIdentityComponent_mono {G H : Subgroup X} (h : G ≤ H) :
    zIdentityComponent G ≤ zIdentityComponent H := by
  let := zariski X
  exact Subgroup.closure_mono (connectedComponentIn_mono _ h)
lemma ZConnected.subset_zIdentityComponent {s : Set X} (hs : ZConnected s) {G : Subgroup X}
    (h : s ⊆ G) (h1 : 1 ∈ s) : s ⊆ zIdentityComponent G := by
  let := zariski X
  exact (hs.2.subset_connectedComponentIn h1 h).trans Subgroup.subset_closure
lemma ZConnected.le_zIdentityComponent {G H : Subgroup X} (hG : ZConnected (G : Set X))
    (h : G ≤ H) : G ≤ zIdentityComponent H :=
  hG.subset_zIdentityComponent h G.one_mem
lemma ZConnected.zIdentityComponent_eq {G : Subgroup X} (hG : ZConnected (G : Set X)) :
    zIdentityComponent G = G :=
  le_antisymm (zIdentityComponent_le G) (hG.le_zIdentityComponent le_rfl)
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
variable {X Y Z : Type} [Preaffine X] [Preaffine Y] [Preaffine Z]
section Subgroup
variable [Group X]
public instance [RegularMul X] (G : Subgroup X) : RegularMul G where
  regular_mul := regular_subtype_iff.mpr (regular_fst.subtype_val.mul regular_snd.subtype_val)
public instance [RegularInv X] (G : Subgroup X) : RegularInv G where
  regular_inv := regular_subtype_iff.mpr regular_subtype_val.inv
public instance [SMul X Y] [RegularSMul X Y] (G : Subgroup X) : RegularSMul G Y where
  regular_smul := regular_fst.subtype_val.smul regular_snd
theorem regular_subgroup_subtype (G : Subgroup X) : Regular G.subtype :=
  regular_subtype_val
theorem regular_subgroup_inclusion {G H : Subgroup X} (h : G ≤ H) :
    Regular (Subgroup.inclusion h) :=
  regular_inclusion h
end Subgroup
section
variable [MulOneClass X] [MulOneClass Y] [MulOneClass Z]
theorem Regular.monoidHom_restrict {S : Type*} [SetLike S X] [SubmonoidClass S X]
    {f : X →* Y} (hf : Regular f) (s : S) :
    Regular (f.domRestrict s) :=
  hf.comp regular_subtype_val
theorem Regular.monoidHom_codRestrict {S : Type*} [SetLike S Y] [SubmonoidClass S Y]
    {f : X →* Y} (hf : Regular f) (s : S) (h : ∀ x, f x ∈ s) :
    Regular (f.codRestrict s h) :=
  regular_subtype_iff.mpr hf
theorem Regular.monoidHom_comp {g : Y →* Z} {f : X →* Y} (hg : Regular g) (hf : Regular f) :
    Regular (g.comp f) :=
  hg.comp hf
theorem regular_monoidHom_id : Regular (MonoidHom.id X) := regular_id
theorem regular_monoidHom_one : Regular (1 : X →* Y) := regular_const
theorem regular_monoidHom_fst : Regular (MonoidHom.fst X Y) := regular_fst
theorem regular_monoidHom_snd : Regular (MonoidHom.snd X Y) := regular_snd
theorem regular_monoidHom_inl : Regular (MonoidHom.inl X Y) :=
  regular_id.prodMk regular_const
theorem regular_monoidHom_inr : Regular (MonoidHom.inr X Y) :=
  regular_const.prodMk regular_id
theorem Regular.monoidHom_prod {f : X →* Y} {g : X →* Z} (hf : Regular f) (hg : Regular g) :
    Regular (f.prod g) :=
  hf.prodMk hg
theorem Regular.monoidHom_prodMap {W : Type} [Preaffine W] [MulOneClass W]
    {f : X →* Y} {g : W →* Z} (hf : Regular f) (hg : Regular g) :
    Regular (f.prodMap g) :=
  (hf.comp regular_fst).prodMk (hg.comp regular_snd)
theorem regular_monoidHom_pi {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]
    [∀ i, MulOneClass (A i)] {f : ∀ i, X →* (A i)}
    (hf : ∀ i, Regular (f i)) :
    Regular (MonoidHom.pi f) :=
  regular_pi hf
end
theorem Regular.monoidHom_mul [MulOneClass X] [CommMonoid Y] [RegularMul Y]
    {f g : X →* Y} (hf : Regular f) (hg : Regular g) :
    Regular (f * g : X →* Y) :=
  hf.mul hg
theorem Regular.monoidHom_inv [MulOneClass X] [CommGroup Y] [RegularInv Y]
    {f : X →* Y} (hf : Regular f) :
    Regular (f⁻¹ : X →* Y) :=
  hf.inv
section
variable [Group X] [Group Y]
theorem Regular.subgroupMap {f : X →* Y} (hf : Regular f) (G : Subgroup X) :
    Regular (f.subgroupMap G) :=
  regular_subtype_iff.mpr (hf.comp regular_subtype_val)
theorem Regular.subgroupComap {f : X →* Y} (hf : Regular f) (G : Subgroup Y) :
    Regular (f.subgroupComap G) :=
  regular_subtype_iff.mpr (hf.comp regular_subtype_val)
theorem Regular.monoidHom_rangeRestrict {f : X →* Y} (hf : Regular f) :
    Regular f.rangeRestrict :=
  regular_subtype_iff.mpr hf
end
theorem Regular.mulEquiv_toMonoidHom [MulOneClass X] [MulOneClass Y]
    {f : X ≃* Y} (hf : Regular f) : Regular (f : X →* Y) :=
  hf
section
variable [Group Y] [RegularMul Y] [RegularInv Y]
theorem Regular.mulAut_conj {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    Regular fun x => MulAut.conj (f x) (g x) :=
  (hf.mul hg).mul hf.inv
theorem Regular.mulAut_conjNormal {H : Subgroup Y} [H.Normal] {f : X → Y} {g : X → H}
    (hf : Regular f) (hg : Regular g) :
    Regular fun x => MulAut.conjNormal (f x) (g x) :=
  regular_subtype_iff.mpr (hf.mulAut_conj hg.subtype_val)
open scoped commutatorElement in
theorem Regular.commutatorElement {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    Regular fun x => ⁅f x, g x⁆ :=
  ((hf.mul hg).mul hf.inv).mul hg.inv
end
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix MvPolynomial
variable {n : Type*} [DecidableEq n] [Fintype n]
variable {R S : Type*} [CommRing R] [CommRing S]
public def glEntries (g : GL n R) : Bool × n × n → R
  | (false, i, j) => g.val i j
  | (true, i, j) => (g⁻¹).val i j
@[simp] lemma glEntries_false (g : GL n R) (i j : n) : glEntries g (false,i,j) = g.val i j := rfl
@[simp] lemma glEntries_true (g : GL n R) (i j : n) :
    glEntries g (true,i,j) = (g⁻¹).val i j := rfl
lemma glEntries_map (φ : R →+* S) (g : GL n R) :
    glEntries (GeneralLinearGroup.map φ g) = φ ∘ glEntries g := by
  funext ⟨b, i, j⟩
  cases b <;> rfl
lemma aeval_glEntries_map {K : Type*} [CommRing K] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (g : GL n R) (p : MvPolynomial (Bool × n × n) K) :
    aeval (glEntries (GeneralLinearGroup.map φ.toRingHom g)) p = φ (aeval (glEntries g) p) := by
  rw [glEntries_map, comp_aeval_apply]
  rfl
lemma aeval_glEntries_map_int (φ : R →+* S) (g : GL n R)
    (p : MvPolynomial (Bool × n × n) ℤ) :
    aeval (glEntries (GeneralLinearGroup.map φ g)) p = φ (aeval (glEntries g) p) :=
  aeval_glEntries_map φ.toIntAlgHom g p
public def GLRelations (K : Type*) [CommRing K] [Algebra K ℂ] (s : Set (GL n ℂ)) :
    Ideal (MvPolynomial (Bool × n × n) K) where
  carrier := {p | ∀ g ∈ s, aeval (glEntries g) p = 0}
  add_mem' ha hb g hg := by rw [_root_.map_add, ha g hg, hb g hg, add_zero]
  zero_mem' g _ := _root_.map_zero _
  smul_mem' p _ h g hg := by rw [smul_eq_mul, _root_.map_mul, h g hg, mul_zero]
lemma mem_GLRelations {K : Type*} [CommRing K] [Algebra K ℂ] {s : Set (GL n ℂ)}
    {p : MvPolynomial (Bool × n × n) K} :
    p ∈ GLRelations K s ↔ ∀ g ∈ s, aeval (glEntries g) p = 0 := .rfl
lemma comap_GLRelations (K L : Type*) [CommRing K] [CommRing L]
    [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (s : Set (GL n ℂ)) :
    (GLRelations L s).comap (MvPolynomial.map (algebraMap K L)) = GLRelations K s := by
  ext p
  simp only [Ideal.mem_comap, mem_GLRelations, aeval_def, eval₂_map,
    IsScalarTower.algebraMap_eq K L ℂ]
public def IsModelPoint (s : Set (GL n ℂ)) (x : GL n R) : Prop :=
  ∀ p ∈ GLRelations ℤ s, aeval (glEntries x) p = 0
lemma isModelPoint_of_mem {s : Set (GL n ℂ)} {x : GL n ℂ} (hx : x ∈ s) :
    IsModelPoint s x :=
  fun _ hp => mem_GLRelations.mp hp x hx
lemma IsModelPoint.map {s : Set (GL n ℂ)} {x : GL n R} (hx : IsModelPoint s x) (f : R →+* S) :
    IsModelPoint s (GeneralLinearGroup.map f x) := by
  intro p hp
  rw [aeval_glEntries_map_int, hx p hp, _root_.map_zero]
lemma IsModelPoint.of_map {s : Set (GL n ℂ)} {x : GL n R} (f : R →+* S) (hf : Function.Injective f)
    (hx : IsModelPoint s (GeneralLinearGroup.map f x)) : IsModelPoint s x := by
  intro p hp
  apply hf
  rw [← aeval_glEntries_map_int, hx p hp, _root_.map_zero]
section
variable (n R)
public def glVars (b : Bool) : Matrix n n (MvPolynomial (Bool × n × n) R) :=
  of fun i j => X (b,i,j)
variable {n} [Algebra R ℂ]
lemma glVars_mul_mem_GLRelations (s : Set (GL n ℂ)) (b : Bool) (i j : n) :
    (glVars n R b * glVars n R (!b) - 1) i j ∈ GLRelations R s := by
  intro g _
  cases b
  · have h := congrArg (fun x : Matrix n n ℂ => x i j) g.mul_inv
    simpa [mul_apply, glVars, one_apply, sub_eq_zero] using h
  · have h := congrArg (fun x : Matrix n n ℂ => x i j) g.inv_mul
    simpa [mul_apply, glVars, one_apply, sub_eq_zero] using h
end
lemma isRadical_GLRelations [Algebra R ℂ] (s : Set (GL n ℂ)) :
    (GLRelations R s).IsRadical := by
  rintro p ⟨k, h⟩ g hg
  specialize h g hg
  rw [_root_.map_pow] at h
  by_contra h'
  exact pow_ne_zero _ h' h
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open MvPolynomial
section Degree
variable {σ : Type*} {R : Type*} [CommSemiring R]
lemma restrictTotalDegree_le_pow {S : Submodule R (MvPolynomial σ R)}
    (hX : ∀ i, X i ∈ S) (h1 : (1 : MvPolynomial σ R) ∈ S) (d : ℕ) :
    restrictTotalDegree σ R d ≤ S ^ d := by
  classical
  intro p hp
  rw [mem_restrictTotalDegree] at hp
  rw [p.as_sum]
  refine sum_mem fun i hi => ?_
  rw [monomial_eq, ← smul_eq_C_mul]
  apply Submodule.smul_mem
  apply pow_le_pow_right' (Submodule.one_le.mpr h1) ((le_totalDegree hi).trans hp)
  unfold Finsupp.prod Finsupp.sum
  induction i.support using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, pow_add]
    exact Submodule.mul_mem_mul (S.pow_mem_pow (hX x) _) ih
lemma pow_le_restrictTotalDegree {S : Submodule R (MvPolynomial σ R)}
    (h : S ≤ restrictTotalDegree σ R 1) (d : ℕ) :
    S ^ d ≤ restrictTotalDegree σ R d := by
  induction d with
  | zero => simp [Submodule.one_le, mem_restrictTotalDegree]
  | succ d ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    rw [mem_restrictTotalDegree]
    exact (totalDegree_mul x y).trans (Nat.add_le_add
      ((mem_restrictTotalDegree ..).mp (ih hx)) ((mem_restrictTotalDegree ..).mp (h hy)))
lemma restrictTotalDegree_eq_span_pow (d : ℕ) :
    restrictTotalDegree σ R d =
      Submodule.span R (insert 1 (Set.range (X (σ := σ)))) ^ d := by
  refine le_antisymm (restrictTotalDegree_le_pow
    (fun i => Submodule.subset_span (Or.inr (Set.mem_range_self i)))
    (Submodule.subset_span (Set.mem_insert ..)) d)
    (pow_le_restrictTotalDegree (Submodule.span_le.mpr ?_) d)
  rintro x (rfl | ⟨i, rfl⟩)
  · exact (mem_restrictTotalDegree ..).mpr (by simp)
  · rcases subsingleton_or_nontrivial R with h | h
    · erw [Subsingleton.elim (X (R := R) i) 0]
      exact Submodule.zero_mem _
    · exact (mem_restrictTotalDegree ..).mpr (by simp)
lemma restrictTotalDegree_mul (i j : ℕ) :
    restrictTotalDegree σ R i * restrictTotalDegree σ R j =
      restrictTotalDegree σ R (i + j) := by
  rw [restrictTotalDegree_eq_span_pow, restrictTotalDegree_eq_span_pow,
    restrictTotalDegree_eq_span_pow, pow_add]
end Degree
open Matrix
public structure Moment (n : Type) [DecidableEq n] [Fintype n] where
  e : TensorExpr
  p : e.idx n → MvPolynomial (Bool × n × n) ℤ
variable {n : Type} [DecidableEq n] [Fintype n]
variable {R S : Type*} [CommRing R] [CommRing S]
namespace Moment
variable (μ ν : Moment n)
public abbrev idx := μ.e.idx n
public def value (g : GL n R) : μ.idx → R :=
  fun i => aeval (glEntries g) (μ.p i)
lemma value_map (f : R →+* S) (g : GL n R) :
    μ.value (GeneralLinearGroup.map f g) = f ∘ μ.value g :=
  funext fun i => aeval_glEntries_map_int f g (μ.p i)
public def input : μ.idx → ℤ := μ.value 1
lemma value_one : μ.value (1 : GL n R) = fun i => (μ.input i : R) := by
  have h := μ.value_map (Int.castRingHom R) 1
  rw [_root_.map_one] at h
  exact h
public def Works (g : GL n R) : Prop :=
  (μ.e.eval g).val *ᵥ μ.value 1 = μ.value g
lemma Works.input_eq {μ : Moment n} {g : GL n R} (h : μ.Works g) :
    (μ.e.eval g).val *ᵥ (fun i => (μ.input i : R)) = μ.value g := by
  rw [← value_one]
  exact h
public def poly (T : Type*) [CommRing T] : μ.idx → MvPolynomial (Bool × n × n) T :=
  fun i => MvPolynomial.map (Int.castRingHom T) (μ.p i)
lemma poly_int : μ.poly ℤ = μ.p := by
  ext1 i
  simp [poly, MvPolynomial.map_id, show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim _ _]
lemma poly_map (f : R →+* S) (i) :
    MvPolynomial.map f (μ.poly R i) = μ.poly S i := by
  simp [poly, MvPolynomial.map_map, show f.comp (Int.castRingHom R) = Int.castRingHom S from Subsingleton.elim _ _]
lemma aeval_poly [Algebra R S] (g : GL n S) (i) :
    aeval (glEntries g) (μ.poly R i) = μ.value g i :=
  aeval_map_algebraMap R (glEntries g) (μ.p i)
public def one : Moment n := ⟨.one, fun _ => 1⟩
lemma value_one_moment (g : GL n R) : one.value g = fun _ => 1 :=
  funext fun _ => _root_.map_one (aeval (glEntries g))
lemma works_one (g : GL n R) : one.Works g := by
  rw [Works, value_one_moment, value_one_moment]
  exact one_mulVec _
public def plus : Moment n := ⟨μ.e.plus ν.e, Sum.elim μ.p ν.p⟩
lemma value_plus (g : GL n R) :
    (μ.plus ν).value g = Sum.elim (μ.value g) (ν.value g) :=
  funext fun i => by cases i <;> rfl
variable {μ ν} in
lemma Works.plus {g : GL n R} (hμ : μ.Works g) (hν : ν.Works g) : (μ.plus ν).Works g := by
  rw [Works, value_plus, value_plus]
  exact (fromBlocks_mulVec_sumElim_diag ..).trans (congrArg₂ Sum.elim hμ hν)
public def tens : Moment n := ⟨μ.e.tens ν.e, fun i => μ.p i.1 * ν.p i.2⟩
lemma value_tens (g : GL n R) :
    (μ.tens ν).value g = vecTensor (μ.value g) (ν.value g) :=
  funext fun _ => _root_.map_mul (aeval (glEntries g)) _ _
variable {μ ν} in
lemma Works.tens {g : GL n R} (hμ : μ.Works g) (hν : ν.Works g) : (μ.tens ν).Works g := by
  rw [Works, value_tens, value_tens]
  exact (kronecker_mulVec_vecTensor ..).trans
    (congrArg₂ (fun x y => vecTensor x y) hμ hν)
lemma poly_tens (i : μ.idx) (j : ν.idx) :
    (μ.tens ν).poly R (i,j) = μ.poly R i * ν.poly R j :=
  _root_.map_mul (MvPolynomial.map (Int.castRingHom R)) _ _
public def span (T : Type*) [CommRing T] : Submodule T (MvPolynomial (Bool × n × n) T) :=
  Submodule.span T (Set.range (μ.poly T))
open scoped Pointwise in
lemma span_tens :
    (μ.tens ν).span R = μ.span R * ν.span R := by
  unfold span
  rw [Submodule.span_mul_span]
  have h : Set.range ((μ.tens ν).poly R) =
      Set.range (μ.poly R) * Set.range (ν.poly R) := by
    ext x
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, (poly_tens ..).symm⟩
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨(i,j), poly_tens ..⟩
  rw [h]
lemma range_one_poly :
    Set.range ((one (n := n)).poly R) = {1} := by
  change Set.range (fun _ : Unit => MvPolynomial.map _ 1) = _
  simp
lemma span_one : (one (n := n)).span R = 1 := by
  rw [span, range_one_poly]
  exact Submodule.one_eq_span.symm
public def col (j : n) : Moment n := ⟨.x, fun i => X (false,i,j)⟩
public def dualCol (j : n) : Moment n := ⟨.dual .x, fun i => X (true,j,i)⟩
lemma value_col (g : GL n R) (j : n) :
    (col j).value g = g.val.col j :=
  funext fun i => aeval_X (glEntries g) (false,i,j)
lemma value_dualCol (g : GL n R) (j : n) :
    (dualCol j).value g = (glDual g).val.col j :=
  funext fun i => aeval_X (glEntries g) (true,j,i)
lemma works_col (g : GL n R) (j : n) : (col j).Works g := by
  rw [Works, value_col, value_col, Units.val_one]
  exact congrArg (fun M : Matrix n n R => M.col j) (_root_.mul_one g.val)
lemma works_dualCol (g : GL n R) (j : n) : (dualCol j).Works g := by
  rw [Works, value_dualCol, value_dualCol, _root_.map_one, Units.val_one]
  exact congrArg (fun M : Matrix n n R => M.col j) (_root_.mul_one (glDual g).val)
public def seed (l : List n) : Moment n :=
  l.foldr (fun j ν => ((col j).plus (dualCol j)).plus ν) one
lemma works_seed (g : GL n R) (l : List n) : (seed l).Works g := by
  induction l with
  | nil => exact works_one g
  | cons j l ih => exact ((works_col g j).plus (works_dualCol g j)).plus ih
open Set in
lemma range_seed_poly_aux (l : List n) :
    range ((seed l).poly R) =
      insert 1 (⋃ j ∈ l, range (fun i => X (false,i,j)) ∪ range (fun i => X (true,j,i))) := by
  induction l with
  | nil => simpa [seed] using (range_one_poly (n := n) (R := R))
  | cons j l ih =>
    have hadd (a b : Moment n) :
        range ((a.plus b).poly R) = range (a.poly R) ∪ range (b.poly R) := by
      ext x
      exact ⟨fun ⟨i, hi⟩ => by
        cases i with
        | inl i => exact .inl ⟨i, hi⟩
        | inr i => exact .inr ⟨i, hi⟩,
        fun h => by
          rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
          · exact ⟨.inl i, hi⟩
          · exact ⟨.inr i, hi⟩⟩
    change range ((((col j).plus (dualCol j)).plus (seed l)).poly R) = _
    rw [hadd, hadd, ih, union_insert]
    unfold poly
    simp [col, dualCol]
open Set in
lemma range_seed_poly {l : List n} (hl : ∀ i, i ∈ l) :
    range ((seed l).poly R) = insert 1 (range X) := by
  rw [range_seed_poly_aux]
  apply congrArg
  ext q
  simp only [mem_iUnion, mem_union, mem_range]
  constructor
  · rintro ⟨j, _, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ <;> exact ⟨_, rfl⟩
  · rintro ⟨⟨b, i, j⟩, rfl⟩
    cases b
    · exact ⟨j, hl _, .inl ⟨i, rfl⟩⟩
    · exact ⟨i, hl _, .inr ⟨j, rfl⟩⟩
public def full (l : List n) : ℕ → Moment n
  | 0 => one
  | d+1 => (full l d).tens (seed l)
theorem works_full (g : GL n R) (l : List n) (d : ℕ) :
    (full l d).Works g := by
  induction d with
  | zero => exact works_one _
  | succ d ih => exact ih.tens (works_seed ..)
theorem span_full {l : List n} (hl : ∀ i, i ∈ l) (d : ℕ) :
    (full l d).span R = restrictTotalDegree (Bool × n × n) R d := by
  rw [restrictTotalDegree_eq_span_pow]
  induction d with
  | zero => rw [full, span_one, pow_zero]
  | succ d ih => rw [full, span_tens, ih, pow_succ, span, range_seed_poly hl]
public def expand : (μ.idx → R) →ₗ[R] MvPolynomial (Bool × n × n) R :=
  Fintype.linearCombination R (μ.poly R)
theorem expand_apply (v : μ.idx → R) :
    μ.expand v = ∑ i, v i • μ.poly R i :=
  Fintype.linearCombination_apply ..
theorem range_expand :
    (μ.expand (R := R)).range = μ.span R :=
  Fintype.range_linearCombination ..
theorem map_expand (f : R →+* S) (v : μ.idx → R) :
    MvPolynomial.map f (μ.expand v) = μ.expand (f ∘ v) := by
  simp only [expand_apply, smul_eq_C_mul, _root_.map_sum, _root_.map_mul, map_C,
    Function.comp_apply, poly_map]
theorem aeval_expand [Algebra R S] (g : GL n S) (v : μ.idx → R) :
    aeval (glEntries g) (μ.expand v) = (algebraMap R S ∘ v) ⬝ᵥ μ.value g := by
  simp only [expand_apply, smul_eq_C_mul, _root_.map_sum, _root_.map_mul, aeval_C,
    aeval_poly, dotProduct, Function.comp_apply]
theorem exists_expand_full_iff {l : List n} (hl : ∀ i, i ∈ l) (d : ℕ)
    (p : MvPolynomial (Bool × n × n) R) :
    (∃ v, (full l d).expand v = p) ↔ p.totalDegree ≤ d := by
  rw [← LinearMap.mem_range, range_expand, span_full hl, mem_restrictTotalDegree]
end Moment
theorem exists_coeff_polys (n : Type) [DecidableEq n] [Fintype n] (d : ℕ) :
    ∃ (e : TensorExpr) (u : e.idx n → ℤ),
      ∀ (K : Type*) [CommRing K] (p : MvPolynomial (Bool × n × n) K),
        p.totalDegree ≤ d → ∃ v : e.idx n → K,
          ∀ (L : Type*) [CommRing L] [Algebra K L] (g : GL n L),
            aeval (glEntries g) p =
              (algebraMap K L ∘ v) ⬝ᵥ ((e.eval g).val *ᵥ (fun i => (u i : L))) := by
  let l : List n := Finset.univ.toList
  let μ := Moment.full l d
  refine ⟨μ.e, μ.input, ?_⟩
  intro K _ p hp
  have hl : ∀ i, i ∈ l := by simp [l]
  obtain ⟨v, rfl⟩ := (Moment.exists_expand_full_iff hl d p).mpr hp
  refine ⟨v, ?_⟩
  intro L _ _ g
  rw [Moment.aeval_expand, ← (Moment.works_full g l d).input_eq]
universe u v in
theorem exists_coeff_poly {K : Type u} [CommRing K] (p : MvPolynomial (Bool × n × n) K) :
    ∃ (e : TensorExpr) (u v : e.idx n → K),
      ∀ (L : Type v) [CommRing L] [Algebra K L] (g : GL n L),
        aeval (glEntries g) p =
          (algebraMap K L ∘ v) ⬝ᵥ ((e.eval g).val *ᵥ (algebraMap K L ∘ u)) := by
  obtain ⟨e, u, h⟩ := exists_coeff_polys.{u,v} n p.totalDegree
  obtain ⟨w, hw⟩ := h K p le_rfl
  refine ⟨e, fun i => (u i : K), w, ?_⟩
  intro L _ _ g
  rw [hw L g, show algebraMap K L ∘ (fun i => (u i : K)) = (fun i => (u i : L)) from
    funext fun _ => _root_.map_intCast _ _]
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Groups Arith Matrix Set
variable {ι : Type} [Fintype ι] [DecidableEq ι]
section
public structure CharacterGroupInputs (ι : Type) [Fintype ι] [DecidableEq ι] : Prop where
  equations (K : IntermediateField qbar ℂ) (s : Set (GL ι ℂ)) (x : GL ι ℂ) :
    (∀ f ∈ GLRelations K s, MvPolynomial.aeval (glEntries x) f = 0) →
      x ∈ zClosureOver K s
  powers (G : Subgroup (GL ι ℂ)) :
    ZClosed (G : Set (GL ι ℂ)) → ZConnected (G : Set (GL ι ℂ)) →
    DefinedOver qbar (G : Set (GL ι ℂ)) →
    ∀ n : ℕ, 0 < n →
      (G : Set (GL ι ℂ)) ⊆ zClosure ((fun g => g ^ n) ''
        {g : GL ι ℂ | g ∈ G ∧ IsRationalPoint qbar g})
  closure_subgroup (H : Subgroup (GL ι ℂ × ℂˣ)) :
    ∃ H' : Subgroup (GL ι ℂ × ℂˣ), (H' : Set (GL ι ℂ × ℂˣ)) = zClosure (H : Set (GL ι ℂ × ℂˣ))
  fst_closed (H : Subgroup (GL ι ℂ × ℂˣ)) :
    ZClosed (H : Set (GL ι ℂ × ℂˣ)) → ZClosed (Prod.fst '' (H : Set (GL ι ℂ × ℂˣ)))
  descend (H : Subgroup (GL ι ℂ × ℂˣ)) (G : Subgroup (GL ι ℂ))
      (f : H →* G) (g : H →* ℂˣ) :
    ZClosed (H : Set (GL ι ℂ × ℂˣ)) → ZClosed (G : Set (GL ι ℂ)) →
    Regular f → Regular g → Function.Surjective f → f.ker ≤ g.ker →
    ∃ χ : G →* ℂˣ, Regular χ ∧ ∀ x, χ (f x) = g x
public structure CharacterInputs : Prop where
  groups (ι : Type) [Fintype ι] [DecidableEq ι] : CharacterGroupInputs ι
  uncountable (σ : Scale) : ¬ (σ.S : Set ℂ).Countable
end
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
section
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
local instance instPrimesFact (p : Nat.Primes) : Fact p.val.Prime := primes_fact p
public abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val
public abbrev completedAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => ℂ_[p.val]
section
variable (p : Option Nat.Primes)
public instance : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance
public instance : NontriviallyNormedField (completedAt p) := by cases p <;> infer_instance
public instance : CharZero (closureAt p) := by cases p <;> infer_instance
public instance : CharZero (completedAt p) := by cases p <;> infer_instance
public instance : IsAlgClosed (closureAt p) := by cases p <;> infer_instance
public instance : IsAlgClosed (completedAt p) := by cases p <;> infer_instance
public instance : CompleteSpace (completedAt p) := by cases p <;> infer_instance
public instance : NormedAlgebra (closureAt p) (completedAt p) := by cases p <;> infer_instance
lemma closureAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (closureAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma completedAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (completedAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma closureAt.denseRange_algebraMap : DenseRange (algebraMap (closureAt p) (completedAt p)) := by
  cases p with
  | none => exact denseRange_id
  | some _ => exact UniformSpace.Completion.denseRange_coe
end
public structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base
namespace Emb
variable {K L : Type*} [Field K] [Field L] (v : Emb K)
public def cHom : K →+* completedAt v.base :=
  (algebraMap _ _).comp v.hom
lemma cHom_apply (x : K) : v.cHom x = algebraMap _ _ (v.hom x) := rfl
public def abv : AbsoluteValue K ℝ := NumberField.place v.hom
@[simp] lemma norm_hom (x : K) : ‖v.hom x‖ = v.abv x := rfl
@[simp] lemma norm_cHom (x : K) : ‖v.cHom x‖ = v.abv x := by
  rw [cHom_apply, norm_algebraMap', norm_hom]
lemma isNonarchimedean (h : v.base ≠ none) : IsNonarchimedean v.abv := by
  have := closureAt.isUltrametricDist h
  intro x y
  rw [← norm_hom, ← norm_hom, ← norm_hom, map_add]
  exact IsUltrametricDist.norm_add_le_max ..
public def arch (c : ℝ) : ℝ := if v.base = none then c else 0
@[simp] lemma arch_zero : v.arch 0 = 0 := by simp [arch]
lemma arch_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ v.arch c := by
  unfold arch
  split
  · exact h
  · exact le_rfl
lemma arch_le {c : ℝ} (h : 0 ≤ c) : v.arch c ≤ c := by
  unfold arch
  split
  · exact le_rfl
  · exact h
lemma arch_add (a b : ℝ) : v.arch (a + b) = v.arch a + v.arch b := by
  unfold arch
  split <;> simp
lemma arch_mono : Monotone v.arch := by
  intro a b h
  unfold arch
  split
  · exact h
  · exact le_rfl
public def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩
section
variable (f : K →+* L) (w : Emb L)
@[simp] lemma base_comap : (w.comap f).base = w.base := rfl
lemma hom_comap : (w.comap f).hom = w.hom.comp f := rfl
lemma cHom_comap : (w.comap f).cHom = w.cHom.comp f := rfl
@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl
@[simp] lemma arch_comap (c : ℝ) : (w.comap f).arch c = w.arch c := rfl
end
public def light (f : Emb K → ℝ) : Prop :=
  ∃ g : Option Nat.Primes → ℝ, Summable g ∧ ∀ w, |f w| ≤ g w.base
end Emb
end
namespace Emb
open Filter Topology
section
variable {ι : Type*} (l : Filter ι) [l.NeBot]
lemma exists_limLinear :
    ∃ m : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f l (𝓝 x) → m f = x := by
  let C : Submodule ℝ (ι → ℝ) :=
    { carrier := {f | ∃ x, Tendsto f l (𝓝 x)}
      zero_mem' := ⟨_, tendsto_const_nhds⟩
      add_mem' := by
        rintro f g ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨_, hx.add hy⟩
      smul_mem' := by
        rintro c f ⟨x, hx⟩
        exact ⟨_, hx.const_smul c⟩ }
  choose m₀ hm₀ using (fun f : C ↦ show ∃ x, Tendsto f.val l (𝓝 x) from f.property)
  let m₁ : C →ₗ[ℝ] ℝ :=
    { toFun := m₀
      map_add' := fun f g ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).add (hm₀ g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).const_smul c) }
  obtain ⟨m, hm⟩ := m₁.exists_extend
  refine ⟨m, fun f x h ↦ ?_⟩
  have h' : f ∈ C := ⟨_, h⟩
  exact (LinearMap.congr_fun hm ⟨f, h'⟩).trans (tendsto_nhds_unique (hm₀ _) h)
public def limLinear : (ι → ℝ) →ₗ[ℝ] ℝ := (exists_limLinear l).choose
lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h
lemma limLinear_mem (U : Ultrafilter ι) {f : ι → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ i, f i ∈ S) : limLinear (U : Filter ι) f ∈ S := by
  obtain ⟨x, hx, ht⟩ := hS.ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ i in (U : Filter ι), f i ∈ S from .of_forall h)
  rw [limLinear_eq _ (x := x) ht]
  exact hx
end
open scoped BigOperators
section
variable {E F A : Type*} [Field E] [Field F] [Field A]
lemma exists_comp_eq [CharZero E] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed A]
    (i : E →+* F) (σ : E →+* A) : ∃ τ : F →+* A, τ.comp i = σ := by
  let := i.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let τ : F →ₐ[E] A := IsAlgClosed.lift
  exact ⟨τ.toRingHom, τ.comp_algebraMap⟩
lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]
variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]
lemma expect_comp (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]
end
variable (K : Type*) [Field K] [CharZero K]
public structure Stage where
  field : IntermediateField ℚ K
  fd : FiniteDimensional ℚ field
namespace Stage
variable {K}
public instance (s : Stage K) : NumberField s.field :=
  @NumberField.mk _ _ _ s.fd
public instance : Nonempty (Stage K) := ⟨⟨⊥, inferInstance⟩⟩
public instance : Preorder (Stage K) := Preorder.lift field
public instance : IsDirectedOrder (Stage K) :=
  ⟨fun s t ↦ ⟨⟨s.field ⊔ t.field, inferInstance⟩,
    show s.field ≤ s.field ⊔ t.field from le_sup_left,
    show t.field ≤ s.field ⊔ t.field from le_sup_right⟩⟩
lemma eventually_contains {E : Type*} [Field E] [NumberField E] (i : E →+* K) :
    ∀ᶠ s : Stage K in atTop, ∀ x, i x ∈ s.field := by
  let j := i.toRatAlgHom
  let s₀ : Stage K := ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
  exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
    (show j.fieldRange ≤ _ from hs) (show i x ∈ j.fieldRange from ⟨x, rfl⟩)
variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]
public def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose
lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x
variable [CharZero A]
public def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 τ, f (s.lift τ)
  map_add' f g := Finset.expect_add_distrib _ (fun τ ↦ f (s.lift τ)) (fun τ ↦ g (s.lift τ))
  map_smul' a f := (Finset.smul_expect a Finset.univ (fun τ ↦ f (s.lift τ))).symm
lemma approx_mem_Icc {f : (K →+* A) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : s.approx f ∈ Set.Icc a b :=
  ⟨Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (h _).1),
   Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ (h _).2)⟩
lemma approx_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* A) → ℝ) (h : ∀ x, i x ∈ s.field) :
    s.approx (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  let j := i.codRestrict s.field h
  rw [← expect_comp j f]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
  exact RingHom.ext fun x ↦ s.lift_apply τ (j x)
end Stage
variable [Algebra.IsAlgebraic ℚ K]
public def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear (Ultrafilter.of (atTop : Filter (Stage K)) : Filter _)).comp
    (LinearMap.pi (fun s : Stage K ↦ s.approx))
variable {K} {p : Option Nat.Primes}
lemma localMean_mem_Icc {f : (K →+* closureAt p) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : localMean K p f ∈ Set.Icc a b :=
  limLinear_mem _ isCompact_Icc (fun s : Stage K ↦ s.approx_mem_Icc h)
lemma localMean_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* closureAt p) → ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  rw [localMean, LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm
public def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))
lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl
variable (K) in
public def mean : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear atTop).comp (LinearMap.pi (fun s : Finset (Option Nat.Primes) ↦
    ∑ p ∈ s, contribution p))
lemma mean_eq_of_hasSum {f : Emb K → ℝ} {x : ℝ}
    (h : HasSum (fun p ↦ contribution p f) x) : mean K f = x := by
  rw [mean, LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s : Finset _ ↦ ∑ p ∈ s, contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)
end Emb
end OAI.NumberTheory.Transcendence.Arith
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Emb
variable {K L : Type*} [Field K] [Field L]
section
variable [CharZero K] [CharZero L] [Algebra.IsAlgebraic ℚ L]
lemma base_surjective : Function.Surjective (base (K := L)) :=
  fun p ↦ ⟨⟨p, Classical.ofNonempty⟩, rfl⟩
public instance : Nonempty (Emb L) := base_surjective.nonempty
lemma comap_surjective (i : K →+* L) : Function.Surjective (comap i) := by
  rintro ⟨p, σ⟩
  obtain ⟨τ, ht⟩ := exists_comp_eq i σ
  exact ⟨⟨p, τ⟩, congrArg (mk p) ht⟩
end
section
variable {ι : Type*} {f g : Emb K → ℝ}
lemma light.mono (hg : light g) (h : ∀ v, |f v| ≤ |g v|) : light f := by
  obtain ⟨G, hG, hb⟩ := hg
  exact ⟨G, hG, fun v ↦ (h v).trans (hb v)⟩
lemma light.of_nonneg_of_le (hg : light g) (hf : ∀ v, 0 ≤ f v) (h : ∀ v, f v ≤ g v) :
    light f :=
  hg.mono fun v ↦ ((abs_of_nonneg (hf v)).trans_le (h v)).trans (le_abs_self _)
lemma light.comp_base {g : Option Nat.Primes → ℝ} (hg : Summable g) :
    light (fun v : Emb K ↦ g v.base) :=
  ⟨_, hg.abs, fun _ ↦ le_rfl⟩
lemma light_zero : light (fun _ : Emb K ↦ (0 : ℝ)) := light.comp_base summable_zero
lemma light.add (hf : light f) (hg : light g) : light (fun v ↦ f v + g v) := by
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨G, hG, hG'⟩ := hg
  exact ⟨_, hF.add hG, fun v ↦
    (abs_add_le _ _).trans (add_le_add (hF' v) (hG' v))⟩
lemma light.neg (hf : light f) : light (fun v ↦ -f v) :=
  hf.mono fun _ ↦ (abs_neg _).le
lemma light.abs (hf : light f) : light (fun v ↦ |f v|) :=
  hf.mono fun _ ↦ (abs_abs _).le
lemma light.sub (hf : light f) (hg : light g) : light (fun v ↦ f v - g v) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg
lemma light.const_mul (hf : light f) (a : ℝ) : light (fun v ↦ a * f v) := by
  obtain ⟨F, hF, hb⟩ := hf
  refine ⟨_, hF.mul_left |a|, fun v ↦ ?_⟩
  rw [abs_mul]
  gcongr
  exact hb v
lemma light_sum {s : Finset ι} {f : ι → Emb K → ℝ} (h : ∀ i ∈ s, light (f i)) :
    light (fun v ↦ ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact light_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun _ hi ↦ h _ (Finset.mem_insert_of_mem hi)))
lemma light_squeeze {h : Emb K → ℝ} (hf : light f) (hg : light g)
    (hl : ∀ v, f v ≤ h v) (hr : ∀ v, h v ≤ g v) : light h := by
  apply (hf.abs.add hg.abs).mono
  intro v
  exact le_trans (abs_le'.mpr ⟨(hr v).trans ((le_abs_self _).trans
      (le_add_of_nonneg_left (abs_nonneg _))),
    (neg_le_neg (hl v)).trans ((neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _)))⟩)
    (le_abs_self _)
lemma light.max (hf : light f) (hg : light g) : light (fun v ↦ max (f v) (g v)) :=
  light_squeeze hf (hf.abs.add hg.abs) (fun _ ↦ le_max_left ..)
    (fun _ ↦ max_le ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))
lemma light.indicator (hf : light f) (s : Set (Emb K)) : light (s.indicator f) := by
  exact hf.mono (fun v ↦ norm_indicator_le_norm_self (s := s) f v)
lemma light.comap (hf : light f) (i : K →+* L) : light (fun w ↦ f (w.comap i)) := by
  obtain ⟨F, hF, hb⟩ := hf
  exact ⟨F, hF, fun w ↦ hb (w.comap i)⟩
lemma light_of_supported (p : Option Nat.Primes) (c : ℝ) (hb : ∀ v, |f v| ≤ c)
    (h : ∀ v, v.base ≠ p → f v = 0) : light f := by
  refine ⟨(fun q ↦ if q = p then c else 0), ?_, ?_⟩
  · exact (hasSum_single p (fun q hq ↦ if_neg hq)).summable
  · intro v
    beta_reduce
    split
    · exact hb v
    · rename_i hv
      rw [h v hv, abs_zero]
lemma light_arch (c : ℝ) : light (fun v : Emb K ↦ v.arch c) := by
  refine light_of_supported none |c| ?_ (fun _ h ↦ if_neg h)
  intro v
  unfold arch
  split
  · exact le_rfl
  · simp
lemma light.bounded (hf : light f) : ∃ C, ∀ v, |f v| ≤ C := by
  obtain ⟨F, hF, hb⟩ := hf
  exact ⟨_, fun v ↦ (hb v).trans ((le_abs_self _).trans
    (hF.abs.le_tsum _ (fun _ _ ↦ abs_nonneg _)))⟩
end
section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}
section
variable {f g : (K →+* closureAt p) → ℝ}
lemma localMean_mono (hf : ∃ a, ∀ σ, a ≤ f σ) (hg : ∃ b, ∀ σ, g σ ≤ b)
    (h : ∀ σ, f σ ≤ g σ) :
    localMean K p f ≤ localMean K p g := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  rw [← sub_nonneg, ← map_sub]
  exact (localMean_mem_Icc (b := b - a) (fun σ ↦
    ⟨sub_nonneg.mpr (h σ), sub_le_sub (hb σ) (ha σ)⟩)).1
lemma localMean_abs_le {b : ℝ} (h : ∀ σ, |f σ| ≤ b) : |localMean K p f| ≤ b :=
  abs_le.mpr (localMean_mem_Icc (fun σ ↦ abs_le.mp (h σ)))
@[simp] lemma localMean_const (a : ℝ) : localMean K p (fun _ ↦ a) = a :=
  let h := localMean_mem_Icc (p := p) (K := K) (f := fun _ ↦ a) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  le_antisymm h.2 h.1
end
variable {f g : Emb K → ℝ}
lemma light.hasSum (hf : light f) : HasSum (fun p ↦ contribution p f) (mean K f) := by
  obtain ⟨F, hF, hb⟩ := hf
  have hs : Summable (fun p ↦ contribution p f) :=
    hF.of_norm_bounded (fun p ↦ localMean_abs_le (fun σ ↦ hb ⟨p, σ⟩))
  rw [mean_eq_of_hasSum hs.hasSum]
  exact hs.hasSum
lemma contribution_nonneg (hf : light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ contribution p f := by
  obtain ⟨c, hc⟩ := hf.bounded
  rw [contribution_apply]
  exact (localMean_mem_Icc (b := c) (fun σ ↦
    ⟨h ⟨p, σ⟩, (le_abs_self _).trans (hc ⟨p, σ⟩)⟩)).1
lemma mean_nonneg (hf : light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ mean K f :=
  hf.hasSum.nonneg (fun _ ↦ contribution_nonneg hf h)
lemma mean_mono (hf : light f) (hg : light g) (h : ∀ v, f v ≤ g v) :
    mean K f ≤ mean K g := by
  rw [← sub_nonneg, ← map_sub]
  exact mean_nonneg (hg.sub hf) (fun v ↦ sub_nonneg.mpr (h v))
lemma contribution_le_mean (p : Option Nat.Primes) (hf : light f) (h : ∀ v, 0 ≤ f v) :
    contribution p f ≤ mean K f :=
  le_hasSum hf.hasSum _ (fun _ _ ↦ contribution_nonneg hf h)
lemma mean_eq_of_supported (p : Option Nat.Primes) (h : ∀ v, v.base ≠ p → f v = 0) :
    mean K f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := by
  rw [← contribution_apply]
  refine mean_eq_of_hasSum (hasSum_single p (fun q hq ↦ ?_))
  rw [contribution_apply, show (fun σ ↦ f ⟨q, σ⟩) = 0 from funext (fun _ ↦ h _ hq), map_zero]
@[simp] lemma mean_arch (c : ℝ) : mean K (fun v ↦ v.arch c) = c := by
  rw [mean_eq_of_supported (f := fun v : Emb K ↦ v.arch c) none (fun _ h ↦ if_neg h)]
  exact localMean_const c
lemma mean_add (f g : Emb K → ℝ) :
    mean K (fun v ↦ f v + g v) = mean K f + mean K g := map_add _ f g
lemma mean_neg (f : Emb K → ℝ) : mean K (fun v ↦ -f v) = -mean K f := map_neg _ f
lemma mean_sub (f g : Emb K → ℝ) :
    mean K (fun v ↦ f v - g v) = mean K f - mean K g := map_sub _ f g
lemma mean_const_mul (c : ℝ) (f : Emb K → ℝ) :
    mean K (fun v ↦ c * f v) = c * mean K f := map_smul (mean K) c f
lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → Emb K → ℝ) :
    mean K (fun v ↦ ∑ i ∈ s, f i v) = ∑ i ∈ s, mean K (f i) := by
  simp only [← map_sum, ← Finset.sum_apply]
end
section
open scoped BigOperators
variable [NumberField K] [CharZero L] [Algebra.IsAlgebraic ℚ L]
lemma localMean_eq_expect (p : Option Nat.Primes) (f : (K →+* closureAt p) → ℝ) :
    localMean K p f = 𝔼 σ, f σ := localMean_comp (RingHom.id K) f
lemma contribution_comap (i : K →+* L) (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p (fun w ↦ f (w.comap i)) = contribution p f := by
  rw [contribution_apply _ f, localMean_eq_expect]
  exact localMean_comp i (fun σ ↦ f ⟨p, σ⟩)
lemma mean_comap (i : K →+* L) {f : Emb K → ℝ} (hf : light f) :
    mean L (fun w ↦ f (w.comap i)) = mean K f := by
  apply mean_eq_of_hasSum
  simp only [contribution_comap]
  exact hf.hasSum
end
section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K] (p : Option Nat.Primes)
public def completedEquiv : (K →+* closureAt p) ≃ (K →+* completedAt p) :=
  (RingHom.equivRatAlgHom K (closureAt p)).trans
    ((Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits _ _ (fun _ ↦ IsAlgClosed.splits _)).trans
      (RingHom.equivRatAlgHom K (completedAt p)).symm)
public abbrev ofCompleted (κ : K →+* completedAt p) : Emb K :=
  ⟨p, (completedEquiv p).symm κ⟩
lemma completedEquiv_eq (σ : K →+* closureAt p) :
    completedEquiv p σ = (mk p σ).cHom := by
  ext x
  rfl
lemma cHom_ofCompleted (κ : K →+* completedAt p) : (ofCompleted p κ).cHom = κ := by
  unfold ofCompleted
  rw [← completedEquiv_eq, Equiv.apply_symm_apply]
lemma ofCompleted_cHom (v : Emb K) : ofCompleted v.base v.cHom = v := by
  obtain ⟨p, σ⟩ := v
  unfold ofCompleted
  rw [← completedEquiv_eq]
  change mk p ((completedEquiv p).symm _) = _
  rw [Equiv.symm_apply_apply]
end
end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
variable {ι κ : Type*}
section
variable {α β γ : Type*} {x : ι → α}
lemma finiteRange_map (hx : (Set.range x).Finite) (f : α → β) :
    (Set.range (fun i ↦ f (x i))).Finite := by
  rw [← Function.comp_def, Set.range_comp]
  exact hx.image _
lemma finiteRange_map_iff {f : α → β} (hf : Function.Injective f) :
    (Set.range (fun i ↦ f (x i))).Finite ↔ (Set.range x).Finite := by
  refine ⟨fun h ↦ ?_, fun hx ↦ finiteRange_map hx _⟩
  rw [← Function.comp_def, Set.range_comp] at h
  exact h.of_finite_image hf.injOn
lemma finiteRange_comp (hx : (Set.range x).Finite) (f : κ → ι) :
    (Set.range (fun i ↦ x (f i))).Finite :=
  hx.subset (Set.range_comp_subset_range _ _)
lemma finiteRange_option (hx : (Set.range x).Finite) (a : α) :
    (Set.range (fun i ↦ Option.elim i a x)).Finite := by
  rw [Option.range_elim]
  exact hx.insert _
lemma finiteRange_sumElim {y : κ → α} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    (Set.range (Sum.elim x y)).Finite := by
  rw [Set.Sum.elim_range]
  exact hx.union hy
lemma finiteRange_map₂ {y : ι → β} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite)
    (f : α → β → γ) :
    (Set.range (fun i ↦ f (x i) (y i))).Finite := by
  refine (hx.image2 f hy).subset ?_
  rintro _ ⟨i, rfl⟩
  exact Set.mem_image2_of_mem (Set.mem_range_self _) (Set.mem_range_self _)
end
open IntermediateField
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
  {x : ι → K} {y : κ → K}
public def jointField (x : ι → K) : IntermediateField ℚ K := adjoin ℚ (Set.range x)
lemma jointDegree_eq (x : ι → K) : jointDegree x = Module.finrank ℚ (jointField x) := rfl
lemma mem_jointField (x : ι → K) (i : ι) : x i ∈ jointField x :=
  subset_adjoin ℚ _ ⟨i, rfl⟩
lemma jointField_le {F : IntermediateField ℚ K} :
    jointField x ≤ F ↔ ∀ i, x i ∈ F :=
  adjoin_le_iff.trans Set.range_subset_iff
lemma jointField_mono (h : Set.range x ⊆ Set.range y) :
    jointField x ≤ jointField y :=
  adjoin.mono ℚ _ _ h
public def jointRep (x : ι → K) (i : ι) : jointField x := ⟨x i, mem_jointField x i⟩
@[simp] lemma coe_jointRep (x : ι → K) (i : ι) : (jointRep x i : K) = x i := rfl
lemma finiteRange_jointRep (h : (Set.range x).Finite) :
    (Set.range (jointRep x)).Finite :=
  (finiteRange_map_iff Subtype.val_injective).mp h
lemma jointField_sumElim (x : ι → K) (y : κ → K) :
    jointField (Sum.elim x y) = jointField x ⊔ jointField y := by
  rw [jointField, Set.Sum.elim_range, adjoin_union]
  rfl
lemma jointDegree_sumElim_le (x : ι → K) (y : κ → K) :
    jointDegree (Sum.elim x y) ≤ jointDegree x * jointDegree y := by
  rw [jointDegree_eq, jointField_sumElim]
  exact finrank_sup_le _ _
lemma jointField_const [Nonempty ι] (x : K) :
    jointField (fun _ : ι ↦ x) = ℚ⟮x⟯ := by
  rw [jointField, Set.range_const]
lemma jointDegree_const_of_isAlgebraic [Nonempty ι] {x : K} (hx : IsAlgebraic ℚ x) :
    jointDegree (fun _ : ι ↦ x) = (minpoly ℚ x).natDegree := by
  rw [jointDegree_eq, jointField_const, adjoin.finrank hx.isIntegral]
lemma jointField_map (f : K →ₐ[ℚ] L) (x : ι → K) :
    jointField (fun i ↦ f (x i)) = (jointField x).map f := by
  rw [jointField, ← Function.comp_def, Set.range_comp]
  exact (adjoin_map ℚ _ _).symm
lemma jointDegree_map {F : Type*} [FunLike F K L] [RingHomClass F K L]
    (f : F) (x : ι → K) :
    jointDegree (fun i ↦ f (x i)) = jointDegree x := by
  let g := (RingHomClass.toRingHom f).toRatAlgHom
  change jointDegree (fun i ↦ g (x i)) = _
  rw [jointDegree_eq, jointField_map]
  exact ((jointField x).equivMap g).toLinearEquiv.finrank_eq.symm
lemma jointDegree_pos_iff : 0 < jointDegree x ↔ NumberField (jointField x) := by
  rw [jointDegree_eq]
  refine ⟨fun h ↦ ?_, fun _ ↦ Module.finrank_pos⟩
  exact @NumberField.mk _ _ _ (Module.finite_of_finrank_pos h)
lemma jointDegree_one_iff : jointDegree x = 1 ↔ ∀ i, x i ∈ (⊥ : IntermediateField ℚ K) :=
  finrank_adjoin_eq_one_iff.trans Set.range_subset_iff
@[simp] lemma jointDegree_rat (x : ι → ℚ) : jointDegree x = 1 :=
  jointDegree_one_iff.mpr fun i ↦ (⊥ : IntermediateField ℚ ℚ).algebraMap_mem (x i)
@[simp] lemma jointDegree_ratCast (x : ι → ℚ) : jointDegree (fun i ↦ (x i : K)) = 1 :=
  jointDegree_one_iff.mpr fun i ↦ (⊥ : IntermediateField ℚ K).algebraMap_mem (x i)
@[simp] lemma jointDegree_zero : jointDegree (0 : ι → K) = 1 :=
  jointDegree_one_iff.mpr fun _ ↦ zero_mem _
@[simp] lemma jointDegree_one : jointDegree (1 : ι → K) = 1 :=
  jointDegree_one_iff.mpr fun _ ↦ one_mem _
lemma jointDegree_pos_iff_of_finite (hx : (Set.range x).Finite) :
    0 < jointDegree x ↔ ∀ i, IsAlgebraic ℚ (x i) := by
  rw [jointDegree_pos_iff]
  refine ⟨fun _ i ↦ ?_, fun h ↦ ?_⟩
  · exact (Algebra.IsAlgebraic.isAlgebraic (jointRep x i)).algHom (jointField x).val
  · have := hx.to_subtype
    exact @NumberField.mk _ _ _ <| finiteDimensional_adjoin <| by
      rintro _ ⟨i, rfl⟩
      exact (h i).isIntegral
lemma jointDegree_le_of_mem (F : IntermediateField ℚ K) [NumberField F]
    (h : ∀ i, x i ∈ F) :
    jointDegree x ≤ Module.finrank ℚ F :=
  finrank_le_of_le_right (jointField_le.mpr h)
lemma jointDegree_le [NumberField K] (x : ι → K) :
    jointDegree x ≤ Module.finrank ℚ K := by
  rw [jointDegree_eq, ← finrank_top' (E := K)]
  exact finrank_le_of_le_right le_top
lemma jointDegree_mono_of_pos (hy : 0 < jointDegree y) (h : ∀ i, x i ∈ jointField y) :
    jointDegree x ≤ jointDegree y :=
  have := jointDegree_pos_iff.mp hy
  jointDegree_le_of_mem (jointField y) h
variable [Algebra.IsAlgebraic ℚ K]
lemma jointDegree_const [Nonempty ι] (x : K) :
    jointDegree (fun _ : ι ↦ x) = (minpoly ℚ x).natDegree :=
  jointDegree_const_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x)
lemma jointDegree_pos (hx : (Set.range x).Finite) : 0 < jointDegree x :=
  (jointDegree_pos_iff_of_finite hx).mpr fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _
lemma numberField_jointField (hx : (Set.range x).Finite) : NumberField (jointField x) :=
  jointDegree_pos_iff.mp (jointDegree_pos hx)
lemma jointDegree_mono (hy : (Set.range y).Finite) (h : ∀ i, x i ∈ jointField y) :
    jointDegree x ≤ jointDegree y :=
  jointDegree_mono_of_pos (jointDegree_pos hy) h
lemma jointDegree_le_of_subset (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    jointDegree x ≤ jointDegree y :=
  jointDegree_mono hy (jointField_le.mp (jointField_mono h))
lemma jointDegree_comp_le (hx : (Set.range x).Finite) (f : κ → ι) :
    jointDegree (fun i ↦ x (f i)) ≤ jointDegree x :=
  jointDegree_mono hx fun i ↦ mem_jointField x (f i)
lemma minpoly_degree_le_jointDegree (hx : (Set.range x).Finite) (i : ι) :
    (minpoly ℚ (x i)).natDegree ≤ jointDegree x := by
  rw [← jointDegree_const (ι := Unit)]
  exact jointDegree_comp_le hx (fun _ ↦ i)
end OAI.NumberTheory.Transcendence.Arith
end
end
section
section
noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}
namespace FinPlace
variable (v : FinPlace K)
public def step : ℝ := (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹
lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))
lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step
lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'
lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]
lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step
public def valToReal : ℤᵐ⁰ → ℝ :=
  fun z => (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z : ℝ≥0)
lemma valToReal_nonneg (z) : 0 ≤ v.valToReal z := NNReal.coe_nonneg _
lemma valToReal_strictMono : StrictMono v.valToReal :=
  fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h
private lemma toNNReal_exp {b : ℝ≥0} (hb : b ≠ 0) (n : ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b : ℝ) ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp), NNReal.coe_zpow]
  simp [WithZero.exp]
@[simp] lemma valToReal_zero : v.valToReal 0 = 0 := rfl
@[simp] lemma valToReal_one : v.valToReal 1 = 1 := by simp [valToReal]
@[simp] lemma valToReal_exp (n : ℤ) : v.valToReal (exp n) = v.step ^ n :=
  toNNReal_exp v.one_lt_step_nn.ne_zero n
lemma abv_eq_val (x : K) : v.abv x = v.valToReal (v.valuation K x) := by
  apply (pow_left_inj₀ (v.abv.nonneg _) (v.valToReal_nonneg _) v.deg_pos.ne').mp
  rw [abv_pow_deg, mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation K x = z
  by_cases hz : z = 0
  · simp [hz, zero_pow v.deg_pos.ne']
  rw [← exp_log hz, toNNReal_exp, valToReal_exp, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, step_pow_deg, NNReal.coe_natCast]
lemma abv_eq_step {x : K} (hx : x ≠ 0) :
    v.abv x = v.step ^ log (v.valuation K x) := by
  rw [abv_eq_val, ← valToReal_exp, exp_log (by simpa)]
lemma abv_eq_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.injective.eq_iff]
lemma abv_le_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x ≤ v.step ^ n ↔ v.valuation K x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.le_iff_le]
lemma exists_abv_eq_step_zpow (n : ℤ) : ∃ x, v.abv x = v.step ^ n := by
  simp_rw [abv_eq_step_zpow_iff]
  exact v.valuation_surjective K _
lemma abv_le_iff (x y : K) : v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y := by
  rw [abv_eq_val, abv_eq_val, v.valToReal_strictMono.le_iff_le]
lemma abv_le_one_iff (x : K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using v.abv_le_iff x 1
lemma abv_le_one (x : 𝓞 K) : v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.valuation_le_one x)
lemma abv_eq_one_iff (x : 𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff, not_lt, (v.abv_le_one x).ge_iff_eq]
lemma mem_pow_iff (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.abv (x:K) ≤ v.step ^ (-(n:ℤ)) := by
  rw [abv_le_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]
lemma isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, ?_⟩
  intro h
  have hval : ∀ v : FinPlace K, v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property
lemma valuation_resPrime :
    v.valuation K v.resPrime.val = exp (-(v.e : ℤ)) := by
  have hp := v.resPrime.property.ne_zero
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [under_int]
    simpa
  rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp), he]
lemma abv_resPrime :
    v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  rw [abv_eq_val, valuation_resPrime, valToReal_exp, zpow_neg, zpow_natCast, step_pow_e]
lemma abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.resPrime.property.one_lt)
lemma isNontrivial : v.abv.IsNontrivial :=
  ⟨_, by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩
end FinPlace
lemma abv_le_one_of_isIntegral {R : Type*} [CommRing R] [Nontrivial R]
    {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w)
    {x : R} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  let u : Valuation R ℝ≥0 :=
    { toFun := fun x => ⟨w x, w.nonneg x⟩
      map_zero' := Subtype.ext (map_zero w)
      map_one' := Subtype.ext (map_one w)
      map_mul' := fun x y => Subtype.ext (map_mul w x y)
      map_add_le_max' := fun x y => by
        rcases le_max_iff.mp (hw x y) with h | h
        · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
        · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h)) }
  exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top
namespace FinPlace
variable (v : FinPlace K)
lemma isEquiv_iff {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) :
    v.abv.IsEquiv w ↔ ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ w x < 1 := by
  refine ⟨fun h x => (v.abv_lt_one_iff x).symm.trans h.lt_one_iff, ?_⟩
  intro h
  refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial ?_
  intro x hx
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp hx.le)
  change x * (b.val:K) = a at e
  have hb : b.val ∉ v.asIdeal := b.property
  have ha : a ∈ v.asIdeal := by
    rw [← abv_lt_one_iff, ← e, map_mul, (v.abv_eq_one_iff _).mpr hb, mul_one]
    exact hx
  have bw : w (b.val:K) = 1 :=
    (abv_le_one_of_isIntegral hw b.val.property).antisymm
      (not_lt.mp ((h _).not.mp hb))
  have aw := (h _).mp ha
  rw [← e, map_mul, bw, mul_one] at aw
  exact aw
lemma eq_of_equiv {v v' : FinPlace K} (h : v.abv.IsEquiv v'.abv) : v = v' := by
  apply HeightOneSpectrum.ext
  exact Ideal.ext fun x =>
    (v.abv_lt_one_iff x).symm.trans (h.lt_one_iff.trans (v'.abv_lt_one_iff x))
lemma abv_injective : Function.Injective (abv (K := K)) := fun _ _ h =>
  eq_of_equiv (h ▸ AbsoluteValue.IsEquiv.rfl)
lemma exists_equiv {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) (hn : w.IsNontrivial) :
    ∃ v : FinPlace K, v.abv.IsEquiv w := by
  have hle (x : 𝓞 K) := abv_le_one_of_isIntegral hw x.property
  let I : Ideal (𝓞 K) :=
    { carrier := {x | w x < 1}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change w _ < 1
        exact (hw x y).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro a x hx
        change w (↑a * ↑x) < 1
        rw [map_mul]
        exact (mul_le_of_le_one_left (w.nonneg _) (hle a)).trans_lt hx }
  have prime : I.IsPrime := by
    constructor
    · exact ((Ideal.eq_top_iff_one I).not).mpr (show ¬w ((1:𝓞 K) : K) < 1 by simp)
    · intro x y h
      change w (↑x * ↑y) < 1 at h
      rw [map_mul] at h
      by_contra! e
      exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp e.1) (not_lt.mp e.2))
  have bot : I ≠ ⊥ := by
    intro he
    have aux (x : 𝓞 K) (hx : x ≠ 0) : w x = 1 := by
      refine (hle x).antisymm (not_lt.mp ?_)
      change x ∉ I
      rwa [he, Ideal.mem_bot]
    obtain ⟨z, hz, wz⟩ := hn
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
    rw [map_div₀, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      aux, aux, div_one] at wz
    · exact wz rfl
    · rintro rfl; simp at hz
    · rintro rfl; simp at hz
  let v : FinPlace K := ⟨I, prime, bot⟩
  exact ⟨v, (v.isEquiv_iff hw).mpr fun _ => Iff.rfl⟩
lemma abv_eq_of_equiv {w : AbsoluteValue K ℝ} (h : v.abv.IsEquiv w)
    (hp : w v.resPrime.val = (v.resPrime.val : ℝ)⁻¹) : v.abv = w := by
  obtain ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr : r = 1 := by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    rw [Real.rpow_one]
    exact (congrFun e _).trans (hp.trans v.abv_resPrime.symm)
  subst r
  ext x
  simpa using congrFun e x
@[simp] lemma abv_comap (f : K →+* L) (w : FinPlace L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  let u := w.abv.comp f.injective
  have hu : IsNonarchimedean u := by
    intro x y
    change w.abv (f (x+y)) ≤ _
    rw [map_add]
    exact w.isNonarchimedean ..
  have e : (w.comap f).abv = u := by
    apply abv_eq_of_equiv
    · rw [isEquiv_iff _ hu]
      intro y
      rw [mem_comap_asIdeal, ← abv_lt_one_iff]
      rfl
    · rw [resPrime_comap]
      change w.abv (f _) = _
      rw [map_natCast, abv_resPrime]
  rw [e]
  rfl
end FinPlace
namespace PPlace
lemma abv_p (v : PPlace K p) : v.val.abv p = (p : ℝ)⁻¹ := by
  simpa only [v.property] using v.val.abv_resPrime
@[simp] lemma abv_comap (f : K →+* L) (w : PPlace L p) (x : K) :
    (w.comap f).val.abv x = w.val.abv (f x) :=
  FinPlace.abv_comap ..
lemma exists_abv_eq {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (h : p.Prime) (hp : w p = (p : ℝ)⁻¹) :
    ∃ v : PPlace K p, v.val.abv = w := by
  have hl : w p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  obtain ⟨v, hv⟩ := FinPlace.exists_equiv hw ⟨p, by exact_mod_cast h.ne_zero, hl.ne⟩
  have e : v.resPrime.val = p := by
    rw [← v.prime_mem_iff p h, ← FinPlace.abv_lt_one_iff, hv.lt_one_iff]
    simpa
  exact ⟨⟨v, e⟩, v.abv_eq_of_equiv hv (by rwa [e])⟩
lemma abv_injective :
    Function.Injective (fun v : PPlace K p => v.val.abv) :=
  FinPlace.abv_injective.comp Subtype.val_injective
end PPlace
lemma FinPlace.rat_resPrime_injective : Function.Injective (resPrime (K := ℚ)) := by
  intro v w h
  apply HeightOneSpectrum.ext
  refine Ideal.ext fun x => ?_
  let n := Rat.ringOfIntegersEquiv x
  have e : x = (n : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by rw [map_intCast]; rfl)
  rw [e, intCast_mem, intCast_mem, h]
public instance : Subsingleton (PPlace ℚ p) :=
  ⟨fun v w => Subtype.ext (FinPlace.rat_resPrime_injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩
namespace Place
variable (v : Place K)
@[simp] lemma abv_comap (f : K →+* L) (w : Place L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  cases w with
  | inf _ => rfl
  | fin _ => exact FinPlace.abv_comap ..
lemma isNontrivial : v.abv.IsNontrivial := by
  obtain ⟨x, hx⟩ := v.exists_one_lt_abv
  exact ⟨x, v.abv.pos_iff.mp (zero_lt_one.trans hx), hx.ne'⟩
lemma not_isEquiv_fin_inf (w : FinPlace K) (z : InfinitePlace K) :
    ¬w.abv.IsEquiv z.val := by
  intro h
  have hp : z w.resPrime.val < 1 := h.lt_one_iff.mp w.abv_resPrime_lt_one
  rw [InfinitePlace.map_natCast] at hp
  exact hp.not_ge (by exact_mod_cast w.resPrime.property.one_lt.le)
lemma isEquiv_iff_eq (w : Place K) : v.abv.IsEquiv w.abv ↔ v = w := by
  refine ⟨fun h => ?_, by rintro rfl; exact AbsoluteValue.IsEquiv.rfl⟩
  cases v <;> cases w
  · exact congrArg inf (InfinitePlace.eq_iff_isEquiv.mpr h)
  · exact False.elim (not_isEquiv_fin_inf _ _ h.symm)
  · exact False.elim (not_isEquiv_fin_inf _ _ h)
  · exact congrArg fin (FinPlace.eq_of_equiv h)
lemma abv_injective : Function.Injective (abv (K := K)) :=
  fun v w h => (v.isEquiv_iff_eq w).mp (h ▸ AbsoluteValue.IsEquiv.rfl)
lemma ext {v w : Place K} (h : ∀ x, v.abv x = w.abv x) : v = w :=
  abv_injective (AbsoluteValue.ext h)
@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  ext (by simp)
lemma comap_comp {M : Type*} [Field M] [NumberField M]
    (f : L →+* K) (g : M →+* L) : v.comap (f.comp g) = (v.comap f).comap g :=
  ext (by simp)
lemma rat_base_injective : Function.Injective (base (K := ℚ)) := by
  intro v w h
  cases v <;> cases w <;> simp at h
  · exact congrArg inf (Subsingleton.elim ..)
  · exact congrArg fin (FinPlace.rat_resPrime_injective h)
lemma finite_isInf : {v : Place K | v.IsInf}.Finite := by
  apply (Set.finite_range (inf (K := K))).subset
  intro v h
  cases v
  · exact ⟨_,rfl⟩
  · exact False.elim (not_isInf_fin _ h)
open Filter
lemma eventually_not_isInf : ∀ᶠ v : Place K in cofinite, ¬v.IsInf := by
  simpa [eventually_cofinite] using finite_isInf (K := K)
lemma eventually_iff_fin {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ w in cofinite, P (fin w) := by
  rw [eventually_cofinite, eventually_cofinite]
  refine ⟨fun h => h.preimage (f := fin) (fun _ _ _ _ => fin.inj), fun h => ?_⟩
  apply (finite_isInf.union (h.image fin)).subset
  intro v hv
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_, hv, rfl⟩
lemma eventually_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  rw [eventually_iff_fin]
  have h : ∀ᶠ w : FinPlace K in cofinite, w.mathlib x = 1 := by
    rw [eventually_cofinite]
    exact ((FinitePlace.hasFiniteMulSupport hx : {w : FinitePlace K | w x ≠ 1}.Finite).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  filter_upwards [h] with w hw
  apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
  rwa [abv_fin, w.abv_pow_deg, one_pow]
lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)
lemma eventually_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (eventually_one hx).mono fun _ h => h.le
lemma eventually_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]
lemma hasFiniteSupport_log (x : K) :
    Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)
end Place
lemma FinPlace.abv_lt_step_iff (v : FinPlace K) (x : K) :
    v.abv x < v.step ↔ v.abv x ≤ 1 := by
  refine ⟨?_, fun h => h.trans_lt v.one_lt_step⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [v.abv_eq_step hx]
  generalize log (v.valuation K x) = n
  intro h
  rw [← zpow_zero v.step, zpow_le_zpow_iff_right₀ v.one_lt_step]
  exact Int.le_of_lt_add_one ((zpow_lt_zpow_iff_right₀ v.one_lt_step).mp (by simpa using h))
lemma FinPlace.finite_resPrime (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    {v : FinPlace K | v.resPrime.val = p}.Finite := by
  by_cases h : p.Prime
  · have hf := Place.eventually_iff_fin.mp
      (Place.eventually_one (x := (p : K)) (by exact_mod_cast h.ne_zero))
    apply (Filter.eventually_cofinite.mp hf).subset
    rintro v rfl
    exact v.abv_resPrime_lt_one.ne
  · apply Set.finite_empty.subset
    rintro v rfl
    exact (h v.resPrime.property).elim
public instance : Fintype (PPlace K p) :=
  (FinPlace.finite_resPrime K p).fintype
lemma Place.finite_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    {v : Place K | v.base = b}.Finite := by
  cases b with
  | none => exact finite_isInf
  | some p =>
    apply ((FinPlace.finite_resPrime K p.val).image fin).subset
    rintro (_ | w) h
    · cases h
    · exact ⟨w, congrArg Subtype.val (Option.some.inj h), rfl⟩
public instance (b : Option Nat.Primes) : Finite {v : Place K // v.base = b} :=
  (Place.finite_base K b).to_subtype
lemma Place.finite_comap (f : K →+* L) (v : Place K) :
    {w : Place L | w.comap f = v}.Finite := by
  apply (finite_base L v.base).subset
  rintro w rfl
  exact (w.base_comap f).symm
public instance : Countable (Place K) :=
  Countable.of_equiv _ (Equiv.sigmaFiberEquiv Place.base)
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
section
noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace PPlace
variable (p : ℕ) [Fact p.Prime]
variable {F : Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]
lemma exists_place (σ : K →+* F) :
    ∃ v : PPlace K p, v.val.abv = NumberField.place σ := by
  refine exists_abv_eq ?_ Fact.out ?_
  · intro x y
    change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..
  · change ‖σ p‖ = _
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
public def ofHom (σ : K →+* F) : PPlace K p :=
  (exists_place p σ).choose
@[simp] lemma abv_ofHom (σ : K →+* F) (x) :
    (ofHom p σ).val.abv x = ‖σ x‖ := by
  change _ = NumberField.place σ x
  rw [ofHom, (exists_place p σ).choose_spec]
variable {p}
lemma ofHom_eq_iff (σ : K →+* F) (v : PPlace K p) :
    ofHom p σ = v ↔ ∀ x, ‖σ x‖ = v.val.abv x := by
  refine ⟨?_, fun h => abv_injective (AbsoluteValue.ext (by simpa))⟩
  rintro rfl
  simp
@[simp] lemma comap_ofHom (σ : L →+* F) (f : K →+* L) :
    (ofHom p σ).comap f = ofHom p (σ.comp f) :=
  ((ofHom_eq_iff _ _).mpr (by simp)).symm
public abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ
public instance : Nonempty (PPlace K p) := ⟨ofEmb (Classical.arbitrary _)⟩
variable (v : PPlace K p)
lemma abv_ratCast (x : ℚ) : v.val.abv x = ‖(x : ℚ_[p])‖ := by
  have h : v.comap (Rat.castHom K) = ofHom p (Rat.castHom ℚ_[p]) := Subsingleton.elim ..
  simpa using ((ofHom_eq_iff _ _).mp h.symm x).symm
lemma exists_padicMap :
    ∃ f : ℚ_[p] →+* v.place.Completion, ∀ x, ‖f x‖ = ‖x‖ := by
  let w := v.comap (Rat.castHom K)
  let f := Rat.castHom ℚ_[p]
  let g := (algebraMap K v.place.Completion).comp (Rat.castHom K)
  have hf (x : ℚ) : ‖f x‖ = w.place.abv x := (v.abv_ratCast x).symm.trans
    (v.abv_comap (Rat.castHom K) x).symm
  have hg (x : ℚ) : ‖g x‖ = w.place.abv x := by simp only [w, g, RingHom.comp_apply,
    Place.norm_algebraMap, abv_place, abv_comap]
  have surj : Function.Surjective (w.place.extend f hf) := by
    intro x
    apply (w.place.extend_isometry f hf).isClosedEmbedding.isClosed_range.closure_subset
    apply closure_mono _ (Padic.denseRange_ratCast p x)
    rintro _ ⟨q, rfl⟩
    exact ⟨_, w.place.extend_apply f hf q⟩
  let e := RingEquiv.ofBijective _ ⟨(w.place.extend f hf).injective, surj⟩
  refine ⟨(w.place.extend g hg).comp e.symm.toRingHom, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  change ‖w.place.extend g hg (e.symm (e y))‖ = _
  rw [RingEquiv.symm_apply_apply, Place.norm_extend]
  exact (w.place.norm_extend f hf y).symm
public instance : NormedAlgebra ℚ_[p] v.place.Completion where
  toAlgebra := v.exists_padicMap.choose.toAlgebra
  norm_smul_le x y := by
    change ‖v.exists_padicMap.choose x * y‖ ≤ _
    rw [norm_mul, v.exists_padicMap.choose_spec]
variable (p) in
open IntermediateField in
omit [IsUltrametricDist F] in
lemma exists_intermediate (σ : K →+* F) :
    ∃ E : IntermediateField ℚ_[p] F, FiniteDimensional ℚ_[p] E ∧ ∀ x, σ x ∈ E := by
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have h : IsIntegral ℚ_[p] (σ α) :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) α).map σ.toRatAlgHom).tower_top
  let E := ℚ_[p]⟮σ α⟯
  refine ⟨E, adjoin.finiteDimensional h, fun x => ?_⟩
  have he : ⊤ ≤ (E.restrictScalars ℚ).comap σ.toRatAlgHom := by
    rw [← hα, adjoin_le_iff, Set.singleton_subset_iff]
    exact mem_adjoin_simple_self _ _
  exact he (show x ∈ (⊤ : IntermediateField ℚ K) from mem_top)
public instance : FiniteDimensional ℚ_[p] v.place.Completion := by
  obtain ⟨E, fd, h⟩ := exists_intermediate p (algebraMap K v.place.Completion)
  let ι := E.val.toLinearMap
  apply FiniteDimensional.of_surjective ι
  intro x
  refine v.place.denseRange_algebraMap.induction_on (p := fun x => x ∈ ι.range) x ?_ ?_
  · exact ι.range.closed_of_finiteDimensional
  · intro y
    exact ⟨⟨_, h y⟩, rfl⟩
public instance proper : ProperSpace v.place.Completion :=
  FiniteDimensional.proper ℚ_[p] _
lemma continuous_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) : Continuous τ :=
  τ.toLinearMap.continuous_of_finiteDimensional
lemma exists_extension (σ : K →+* F) (h : ofHom p σ = v) :
    ∃ τ : v.place.Completion →ₐ[ℚ_[p]] F, ∀ x, τ (algebraMap K _ x) = σ x := by
  obtain ⟨E, fd, hE⟩ := exists_intermediate p σ
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] _
  let f := σ.codRestrict E hE
  have hf (x) : ‖f x‖ = v.place.abv x := ((ofHom_eq_iff σ v).mp h x)
  let g := E.val.toRingHom.comp (v.place.extend f hf)
  have hg : Continuous g :=
    continuous_subtype_val.comp (v.place.extend_isometry f hf).continuous
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  have comm (r : ℚ_[p]) : g (algebraMap ℚ_[p] _ r) = algebraMap ℚ_[p] F r := by
    refine (Padic.denseRange_ratCast p).induction_on r ?_ ?_
    · exact isClosed_eq (hg.comp (continuous_algebraMap ..)) (continuous_algebraMap ..)
    · intro q
      simp
  refine ⟨{ g with commutes' := comm }, fun x => ?_⟩
  exact congrArg Subtype.val (v.place.extend_apply f hf x)
lemma ofHom_restrict (τ : v.place.Completion →ₐ[ℚ_[p]] F) :
    ofHom p (τ.toRingHom.comp (algebraMap K _)) = v := by
  symm
  apply Subtype.ext
  apply FinPlace.eq_of_equiv
  apply AbsoluteValue.isEquiv_of_lt_one_imp v.val.isNontrivial
  intro x hx
  have hy : ‖algebraMap K v.place.Completion x‖ < 1 := by simpa
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hy
  rw [abv_ofHom, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa [Function.comp_def] using ((v.continuous_algHom τ).tendsto 0).comp hy
lemma norm_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) (y) : ‖τ y‖ = ‖y‖ := by
  refine v.place.denseRange_algebraMap.induction_on y ?_ ?_
  · exact isClosed_eq (v.continuous_algHom τ).norm continuous_norm
  · intro x
    rw [Place.norm_algebraMap]
    exact (ofHom_eq_iff _ _).mp (v.ofHom_restrict τ) x
lemma algHom_ext {τ₁ τ₂ : v.place.Completion →ₐ[ℚ_[p]] F}
    (h : ∀ x : K, τ₁ (algebraMap K _ x) = τ₂ (algebraMap K _ x)) :
    τ₁ = τ₂ :=
  DFunLike.coe_injective <| v.place.denseRange_algebraMap.equalizer
    (v.continuous_algHom _) (v.continuous_algHom _) (funext h)
public def extension (σ : K →+* F) (h : ofHom p σ = v) :
    v.place.Completion →ₐ[ℚ_[p]] F :=
  (v.exists_extension σ h).choose
@[simp] lemma extension_apply (σ : K →+* F) (h : ofHom p σ = v) (x) :
    v.extension σ h (algebraMap K _ x) = σ x :=
  (v.exists_extension σ h).choose_spec x
variable (F) in
public def extensionEquiv :
    {σ : K →+* F // ofHom p σ = v} ≃ (v.place.Completion →ₐ[ℚ_[p]] F) where
  toFun σ := v.extension σ.val σ.property
  invFun τ := ⟨_, v.ofHom_restrict τ⟩
  left_inv _ := Subtype.ext (RingHom.ext (v.extension_apply _ _))
  right_inv _ := v.algHom_ext (v.extension_apply _ _)
public def embedding : K →+* PadicAlgCl p :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).val
@[simp] lemma ofHom_embedding : ofHom p v.embedding = v :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).property
@[simp] lemma ofEmb_embedding : ofEmb v.embedding = v := v.ofHom_embedding
@[simp] lemma norm_embedding (x : K) : ‖v.embedding x‖ = v.val.abv x :=
  (ofHom_eq_iff _ _).mp v.ofHom_embedding x
lemma ofHom_postcomp {F' : Type*} [NormedField F'] [NormedAlgebra ℚ_[p] F']
    [IsUltrametricDist F'] (σ : K →+* F) (f : F →ₐ[ℚ_[p]] F') :
    ofHom p (f.toRingHom.comp σ) = ofHom p σ := by
  let u := ofHom p σ
  let τ := f.comp (u.extension σ rfl)
  have : f.toRingHom.comp σ = τ.toRingHom.comp (algebraMap K _) := by
    ext x
    change f (σ x) = f (u.extension σ _ _)
    rw [extension_apply]
  rw [this]
  exact u.ofHom_restrict τ
lemma ofHom_eq_iff_exists_aut [Normal ℚ_[p] F] (σ τ : K →+* F) :
    ofHom p σ = ofHom p τ ↔ ∃ g : Gal(F/ℚ_[p]), ∀ x, g (σ x) = τ x := by
  refine ⟨fun h => ?_, ?_⟩
  · let u := ofHom p τ
    let a := u.extension σ h
    let b := u.extension τ rfl
    let : Algebra u.place.Completion F := a.toRingHom.toAlgebra
    let : IsScalarTower ℚ_[p] u.place.Completion F :=
      IsScalarTower.of_algebraMap_eq (fun x => (a.commutes x).symm)
    let f := b.liftNormal F
    refine ⟨AlgEquiv.ofBijective f (AlgHom.normal_bijective _ _ _ _), fun x => ?_⟩
    have e := b.liftNormal_commutes F (algebraMap K _ x)
    change f (a _) = b _ at e
    rw [show a _ = σ x from u.extension_apply .., show b _ = τ x from u.extension_apply ..] at e
    exact e
  · rintro ⟨g,h⟩
    rw [show τ = g.toAlgHom.toRingHom.comp σ from (RingHom.ext h).symm,
      ofHom_postcomp]
end PPlace
namespace FinPlace
open scoped nonZeroDivisors
theorem exists_common_principal_pow (K : Type*) [Field K] [NumberField K] :
    ∃ n : ℕ, 0 < n ∧ ∀ w : FinPlace K, ∃ x : 𝓞 K, Ideal.span {x} = w.asIdeal ^ n := by
  let : Fintype (ClassGroup (𝓞 K)) :=
    ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
  let n := Fintype.card (ClassGroup (𝓞 K))
  refine ⟨n, Fintype.card_pos, fun w => ?_⟩
  let I : (Ideal (𝓞 K))⁰ := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have : Submodule.IsPrincipal (w.asIdeal ^ n) := by
    apply (ClassGroup.mk0_eq_one_iff (I ^ n).property).mp
    change ClassGroup.mk0 (I ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x,h⟩ := Submodule.IsPrincipal.principal (w.asIdeal ^ n)
  exact ⟨x,h.symm⟩
open IsDedekindDomain
lemma abv_of_span_eq_pow (v : FinPlace K) {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) :
    v.abv x = (v.step ^ n)⁻¹ := by
  have hx : x ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (h.symm ▸ pow_ne_zero _ v.ne_bot)
  rw [← zpow_natCast, ← zpow_neg, abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx,
    h, multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]
lemma abv_of_span_eq_pow_ne {v w : FinPlace K} {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) (hw : w ≠ v) :
    w.abv x = 1 := by
  rw [abv_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, h]
  exact fun hle => hw.symm (HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))
end FinPlace
namespace PPlace
variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)
lemma card_fiber (F : Type*) [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] :
    Nat.card {σ : K →+* F // ofHom p σ = v} = v.val.deg := by
  have : CharZero F :=
    (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨x, hx⟩ := h v.val
  have hp : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
  have hq : ‖(v.val.asIdeal.absNorm : F)‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [v.val.absNorm_eq, v.property, Nat.cast_pow, Nat.cast_pow, norm_pow, hp, inv_pow]
  have hz (z : ℤ) : ‖(z : F)‖ = ‖(z.natAbs : F)‖ := by
    rcases Int.natAbs_eq z with h | h
    · exact congrArg norm (by conv => lhs; rw [h, Int.cast_natCast])
    · calc ‖(z : F)‖ = ‖-(z.natAbs : F)‖ := congrArg norm (by
              conv => lhs; rw [h, Int.cast_neg, Int.cast_natCast])
           _ = _ := norm_neg _
  rw [Nat.card_eq_fintype_card]
  refine (pow_right_strictAnti₀ (a := v.val.abv x) ?_ ?_).injective ?_
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_pos.mpr (pow_pos v.val.step_pos n)
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.val.one_lt_step hn.ne')
  calc
    _ = ∏ _ : {σ : K →+* F // ofHom p σ = v}, v.val.abv x := by simp
    _ = ∏ σ : K →+* F, ‖σ x‖ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ => ofHom p σ = v)]
      have h1 (σ : {σ : K →+* F // ofHom p σ = v}) : ‖σ.val x‖ = v.val.abv x :=
        (ofHom_eq_iff _ _).mp σ.property x
      have h2 (σ : {σ : K →+* F // ¬ofHom p σ = v}) : ‖σ.val x‖ = 1 := by
        rw [← abv_ofHom p]
        exact FinPlace.abv_of_span_eq_pow_ne hx fun h => σ.property (Subtype.ext h)
      simp_rw [h1, h2, Finset.prod_const_one, mul_one]
    _ = ‖algebraMap ℚ F (Algebra.norm ℚ (x:K))‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod,
        ← Equiv.prod_comp (RingHom.equivRatAlgHom K F)]
      rfl
    _ = _ := by
      rw [← Algebra.coe_norm_int, map_intCast, hz, ← Ideal.absNorm_span_singleton, hx, map_pow,
        Nat.cast_pow, norm_pow, hq, v.val.abv_of_span_eq_pow hx, inv_pow, inv_pow,
        ← v.val.step_pow_deg, ← pow_mul, ← pow_mul, mul_comm]
lemma finrank : Module.finrank ℚ_[p] v.place.Completion = v.val.deg := by
  rw [← v.card_fiber (PadicAlgCl p), Nat.card_congr (v.extensionEquiv _),
    Nat.card_eq_fintype_card, AlgHom.card]
end PPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
section
noncomputable section
open NumberField
open scoped Classical BigOperators
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Place
omit [NumberField K] in
lemma inf_injective : Function.Injective (inf (K := K)) := fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective : Function.Injective (fin (K := K)) := fun _ _ => fin.inj
lemma finprod_split {M : Type*} [CommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w : InfinitePlace K, f (inf w)) * ∏ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finprod_mem_univ f, ← he, finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finprod_mem_range inf_injective, finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]
lemma finsum_split {M : Type*} [AddCommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteSupport f) :
    ∑ᶠ v, f v = (∑ w : InfinitePlace K, f (inf w)) + ∑ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall; rintro (_ | _)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  rw [← finsum_mem_univ f, ← he, finsum_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finsum_mem_range inf_injective, finsum_mem_range fin_injective,
    finsum_eq_sum_of_fintype]
lemma finprod_abv_pow_deg {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, v.abv x ^ v.deg = 1 := by
  have h : Function.HasFiniteMulSupport (fun v : Place K => v.abv x ^ v.deg) := by
    refine (hasFiniteMulSupport hx).subset ?_
    exact fun v hv (e : v.abv x = 1) => hv (by change v.abv x ^ _ = _; rw [e, one_pow])
  have hf : (∏ᶠ v : FinPlace K, v.mathlib x) = ∏ᶠ v : FinitePlace K, v x :=
    finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v x)
  rw [finprod_split h]
  simp_rw [abv_fin, deg_fin, FinPlace.abv_pow_deg]
  rw [hf]
  exact prod_abs_eq_one hx
lemma product_formula (x : K) :
    ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one, Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v : Place K, Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [weight, Real.log_pow]
          ring
    _ = 0 := by rw [h, zero_mul]
end Place
open Function
section
variable {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
variable (p : α → β) {f : α → M}
lemma finsum_fiber (hf : HasFiniteSupport f) :
    ∑ᶠ b, ∑ᶠ a, (if p a = b then f a else 0) = ∑ᶠ a, f a := by
  rw [finsum_eq_sum f hf, ← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))
lemma hasFiniteSupport_fiber (hf : HasFiniteSupport f) :
    HasFiniteSupport fun b => ∑ᶠ a, if p a = b then f a else 0 := by
  refine (hf.image p).subset ?_
  intro b h
  by_contra! hb
  apply h
  refine finsum_eq_zero_of_forall_eq_zero ?_
  intro a
  split
  · exact not_not.mp fun h0 => hb ⟨a,h0,by assumption⟩
  · rfl
lemma hasSum_finsum [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum f (∑ᶠ a, f a) := by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))
lemma hasSum_fiber [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum (fun b => ∑ᶠ a, if p a = b then f a else 0) (∑ᶠ a, f a) := by
  rw [← finsum_fiber p hf]
  exact hasSum_finsum (hasFiniteSupport_fiber p hf)
end
namespace Emb
local instance instPrimesFact (p : Nat.Primes) : Fact p.val.Prime := primes_fact p
public def place : Emb K → Place K
  | ⟨none, σ⟩ => .inf (.mk σ)
  | ⟨some _, σ⟩ => (PPlace.ofEmb σ).place
lemma place_none (σ : K →+* ℂ) : place ⟨none, σ⟩ = .inf (.mk σ) := rfl
lemma place_some (p : Nat.Primes) (σ : K →+* PadicAlgCl p.val) :
    place ⟨some p, σ⟩ = (PPlace.ofEmb σ).place := rfl
@[simp] lemma base_place (σ : Emb K) : σ.place.base = σ.base := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact congrArg some (Subtype.ext (PPlace.ofEmb σ).property)
@[simp] lemma place_abv (σ : Emb K) : σ.place.abv = σ.abv := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact AbsoluteValue.ext (PPlace.abv_ofHom p.val σ)
lemma place_comap (f : K →+* L) (σ : Emb L) :
    (σ.comap f).place = σ.place.comap f :=
  Place.ext (by simp)
lemma card_place_fiber (v : Place K) :
    Nat.card {σ : K →+* closureAt v.base // place ⟨v.base,σ⟩ = v} = v.deg := by
  cases v with
  | inf w =>
    have h : Nat.card {σ : K →+* ℂ // InfinitePlace.mk σ = w} = w.mult := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact w.card_filter_mk_eq
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => Place.inf.injEq _ _ |>.to_iff)).trans h
  | fin w =>
    let u : PPlace K w.resPrime.val := ⟨w,rfl⟩
    refine Eq.trans ?_ (u.card_fiber (PadicAlgCl w.resPrime.val))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq _ _).to_iff
lemma place_surjective : Surjective (place (K := K)) := by
  intro v
  have h := card_place_fiber v
  have : 0 < _ := h.symm ▸ v.deg_pos
  obtain ⟨σ⟩ := (Nat.card_pos_iff.mp this).1
  exact ⟨_, σ.property⟩
lemma expect_place (b : Option Nat.Primes) (f : Place K → ℝ) :
    (𝔼 σ : K →+* closureAt b, f (place ⟨b,σ⟩)) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter (fun σ => place ⟨b,σ⟩), finsum_mul]
  refine finsum_congr fun v => ?_
  split
  · rename_i h
    subst b
    have h := card_place_fiber v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [Finset.sum_congr rfl (g := fun _ => f v), Finset.sum_const, h, nsmul_eq_mul,
      Place.weight]
    · ring
    · intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
  · rename_i h
    rw [Finset.sum_eq_zero, zero_mul]
    intro σ hσ
    exact (h ((congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans
      (base_place _))).elim
variable {E : Type*} [Field E]
lemma light_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ : Emb E => f (σ.comap i).place := by
  have h : HasFiniteSupport fun v => |f v| :=
    hf.subset fun v hv h0 => hv (by simp [h0])
  refine ⟨_, (hasSum_fiber Place.base h).summable, fun σ => ?_⟩
  refine le_trans ?_ (single_le_finsum (σ.comap i).place ?_ ?_)
  · simp
  · exact hf.subset fun v hv h0 => hv (by simp [h0])
  · intro v
    split <;> simp
lemma light_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ => f σ.place :=
  light_comp_place (RingHom.id K) f hf
variable [CharZero E] [Algebra.IsAlgebraic ℚ E]
lemma contribution_comp_place (i : K →+* E) (f : Place K → ℝ) (b) :
    contribution b (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 :=
  (localMean_comp i (fun σ => f (place ⟨b,σ⟩))).trans (expect_place b f)
lemma mean_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean E (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, v.weight * f v := by
  apply mean_eq_of_hasSum
  simp_rw [contribution_comp_place]
  exact hasSum_fiber Place.base (hf.mul_right Place.weight)
lemma mean_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean K (fun σ => f σ.place) = ∑ᶠ v, v.weight * f v :=
  mean_comp_place (RingHom.id K) f hf
end Emb
namespace Place
lemma hasFiniteSupport_comap (i : K →+* L) {M : Type*} [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun w : Place L => f (w.comap i)) :=
  hf.preimage' fun v _ => finite_comap i v
lemma weighted_comap (i : K →+* L) {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ w : Place L, w.weight * f (w.comap i)) = ∑ᶠ v, v.weight * f v := by
  rw [← Emb.mean_comp_place i f hf]
  simp_rw [Emb.place_comap]
  exact (Emb.mean_place _ (hasFiniteSupport_comap i hf)).symm
lemma sum_weight_comap [DecidableEq (Place K)] (i : K →+* L) (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have hf : HasFiniteSupport (fun u => if u = v then (1 : ℝ) else 0) :=
    (Set.finite_singleton v).subset fun u hu =>
      of_not_not fun h => hu (if_neg (show u ≠ v from h))
  have hh := weighted_comap i hf
  rw [finsum_eq_single (fun v' : Place K => _) v (by intros; simp_all)] at hh
  simpa [mul_ite] using hh
lemma comap_surjective (i : K →+* L) : Surjective (comap i) := by
  intro v
  by_contra! hv
  exact v.weight_pos.ne' (by simpa [hv] using (sum_weight_comap i v).symm)
lemma sum_weight_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  simpa [Finset.expect_const] using (Emb.expect_place b (fun _ : Place K => 1)).symm
lemma base_surjective : Surjective (base (K := K)) := by
  intro b
  by_contra! h
  simpa [h] using sum_weight_base K b
lemma hasFiniteSupport_base {M : Type*} [Zero M] {f : Option Nat.Primes → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun v : Place K => f v.base) :=
  hf.preimage' fun b _ => finite_base K b
lemma weighted_base (K : Type*) [Field K] [NumberField K]
    {f : Option Nat.Primes → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ v : Place K, v.weight * f v.base) = ∑ᶠ b, f b := by
  rw [← finsum_fiber (f := fun v : Place K => v.weight * f v.base) base
    ((hasFiniteSupport_base (K := K) hf).mul_right weight)]
  refine finsum_congr fun b => ?_
  calc _ = (∑ᶠ v : Place K, if v.base = b then v.weight else 0) * f b := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          change (if _ then v.weight * _ else _) = _
          split <;> simp_all
       _ = _ := by rw [sum_weight_base, one_mul]
lemma weight_le_one (v : Place K) : v.weight ≤ 1 := by
  rw [← sum_weight_base K v.base]
  refine le_trans ?_ (single_le_finsum v ?_ ?_)
  · simp
  · exact (finite_base K v.base).subset fun u hu => of_not_not fun h => hu (if_neg h)
  · intro u
    split
    · exact u.weight_pos.le
    · exact le_rfl
lemma inv_finrank_le_weight (v : Place K) : (Module.finrank ℚ K : ℝ)⁻¹ ≤ v.weight := by
  rw [weight, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast v.deg_pos) (by positivity)
lemma deg_le_finrank (v : Place K) : v.deg ≤ Module.finrank ℚ K := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact_mod_cast (div_le_one hd).mp v.weight_le_one
@[simp] lemma rat_deg (v : Place ℚ) : v.deg = 1 :=
  Nat.le_antisymm (by simpa using v.deg_le_finrank) v.deg_pos
@[simp] lemma rat_weight (v : Place ℚ) : v.weight = 1 := by simp [weight]
lemma sum_weight_inf (K : Type*) [Field K] [NumberField K] :
    (∑ v : InfinitePlace K, (inf v).weight) = 1 := by
  have hf : HasFiniteSupport (fun w : Place K => if w.base = none then w.weight else 0) :=
    (finite_base K none).subset fun w hw => of_not_not fun h => hw (if_neg h)
  rw [← sum_weight_base K none, finsum_split hf]
  simp
end Place
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Emb
open Real
variable {K L ι : Type*} [Field K] [Field L] (v : Emb K)
section
variable {x y : K} {a b : ℝ}
lemma abv_mul_le (hx : v.abv x ≤ exp a) (hy : v.abv y ≤ exp b) :
    v.abv (x * y) ≤ exp (a + b) := by
  rw [map_mul, exp_add]
  exact mul_le_mul hx hy (v.abv.nonneg _) (exp_pos _).le
lemma abv_pow_le (hx : v.abv x ≤ exp a) (n : ℕ) :
    v.abv (x ^ n) ≤ exp (n * a) := by
  rw [map_pow, exp_nat_mul]
  exact pow_le_pow_left₀ (v.abv.nonneg _) hx _
lemma abv_prod_le {s : Finset ι} {f : ι → K} {g : ι → ℝ}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp (g i)) :
    v.abv (∏ i ∈ s, f i) ≤ exp (∑ i ∈ s, g i) := by
  rw [map_prod, exp_sum]
  exact Finset.prod_le_prod (fun _ _ ↦ v.abv.nonneg _) h
lemma abv_prod_le_const {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp a) :
    v.abv (∏ i ∈ s, f i) ≤ exp (s.card * a) := by
  simpa using v.abv_prod_le (g := fun _ ↦ a) h
lemma abv_div_le (hx : v.abv x ≤ exp a) (y : K) :
    v.abv (x / y) ≤ exp (a - log (v.abv y)) := by
  rw [map_div₀, div_eq_mul_inv, sub_eq_add_neg, ← log_inv, exp_add]
  exact mul_le_mul hx (le_exp_log _) (inv_nonneg.mpr (v.abv.nonneg _)) (exp_pos _).le
lemma abv_add_le (hx : v.abv x ≤ exp a) (hy : v.abv y ≤ exp a) :
    v.abv (x + y) ≤ exp (v.arch (log 2) + a) := by
  unfold arch
  split
  · rw [exp_add, exp_log (by norm_num), two_mul]
    exact (v.abv.add_le ..).trans (add_le_add hx hy)
  · rename_i hv
    rw [zero_add]
    exact (v.isNonarchimedean hv x y).trans (max_le hx hy)
lemma abv_sub_le (hx : v.abv x ≤ exp a) (hy : v.abv y ≤ exp a) :
    v.abv (x - y) ≤ exp (v.arch (log 2) + a) := by
  rw [sub_eq_add_neg]
  exact v.abv_add_le hx (by rwa [v.abv.map_neg])
lemma abv_sum_le_of_card {s : Finset ι} {f : ι → K} (hb : s.card ≤ exp b)
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp a) :
    v.abv (∑ i ∈ s, f i) ≤ exp (v.arch b + a) := by
  unfold arch
  split
  · rw [exp_add]
    refine (v.abv.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hb (exp_pos _).le
  · rename_i hv
    rw [zero_add]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [Finset.sum_empty, map_zero]
      exact (exp_pos _).le
    · exact ((v.isNonarchimedean hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
lemma abv_sum_le {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp a) :
    v.abv (∑ i ∈ s, f i) ≤ exp (v.arch (log s.card) + a) :=
  v.abv_sum_le_of_card (le_exp_log _) h
lemma abv_intCast_of_base (hv : v.base = none) (z : ℤ) : v.abv z = |(z : ℝ)| := by
  rcases v with ⟨_ | p, σ⟩
  · change ‖(σ z : ℂ)‖ = _
    rw [map_intCast]
    exact Complex.norm_intCast z
  · cases hv
lemma abv_intCast_le {z : ℤ} (hz : |(z : ℝ)| ≤ exp a) : v.abv z ≤ exp (v.arch a) := by
  unfold arch
  split <;> rename_i hv
  · rwa [v.abv_intCast_of_base hv]
  · rw [exp_zero]
    exact (v.isNonarchimedean hv).apply_intCast_le_one
end
section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
private lemma log_pair (a : K) :
    light (fun v ↦ log (v.abv a)) ∧ mean K (fun v ↦ log (v.abv a)) = 0 := by
  let x : Unit → K := fun _ ↦ a
  let F := jointField x
  have : NumberField F := numberField_jointField (Set.finite_range x)
  let y : F := jointRep x ()
  let i := algebraMap F K
  have h : (fun v : Emb K ↦ log (v.abv a)) =
      (fun v ↦ log ((v.comap i).place.abv y)) := by
    funext v
    rw [place_abv]; rfl
  rw [h]
  have hf := Place.hasFiniteSupport_log y
  exact ⟨light_comp_place i _ hf, (mean_comp_place i _ hf).trans (Place.product_formula y)⟩
lemma light_log (x : K) : light (fun v ↦ log (v.abv x)) :=
  (log_pair x).1
lemma product_formula (x : K) : mean K (fun v ↦ log (v.abv x)) = 0 :=
  (log_pair x).2
lemma isIntegral_iff (a : K) :
    IsIntegral ℤ a ↔ ∀ v : Emb K, v.base ≠ none → v.abv a ≤ 1 := by
  refine ⟨fun ha v hv ↦ abv_le_one_of_isIntegral (v.isNonarchimedean hv) ha, fun h ↦ ?_⟩
  let x : Unit → K := fun _ ↦ a
  let F := jointField x
  have : NumberField F := numberField_jointField (Set.finite_range x)
  let y : F := jointRep x ()
  let i := algebraMap F K
  suffices hy : IsIntegral ℤ y from hy.map i.toIntAlgHom
  refine (FinPlace.isIntegral_iff y).mpr fun w ↦ ?_
  obtain ⟨v, hv⟩ := place_surjective (Place.fin w)
  obtain ⟨v, rfl⟩ := comap_surjective i v
  rw [← Place.abv_fin, ← hv, place_abv]
  apply h v
  rw [← base_comap i, ← base_place, hv]
  exact Option.some_ne_none _
end
public def logs (x : ι → K) : ℝ := log (⨆ i, v.abv (x i))
public def logsAff (x : ι → K) : ℝ := v.logs (fun o ↦ Option.elim o 1 x)
lemma logs_comap (w : Emb L) (f : K →+* L) (x : ι → K) :
    (w.comap f).logs x = w.logs (fun i ↦ f (x i)) := rfl
lemma logsAff_comap (w : Emb L) (f : K →+* L) (x : ι → K) :
    (w.comap f).logsAff x = w.logsAff (fun i ↦ f (x i)) := by
  rw [logsAff, logs_comap]
  refine congrArg w.logs (funext ?_)
  rintro (_ | i)
  · exact map_one _
  · rfl
variable {x : ι → K}
lemma abv_le_exp_logs (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (v.logs x) :=
  (le_ciSup (finiteRange_map hx v.abv).bddAbove i).trans (le_exp_log _)
lemma logs_le (hne : x ≠ 0) {a : ℝ} (h : ∀ i, v.abv (x i) ≤ exp a) :
    v.logs x ≤ a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have : Nonempty ι := ⟨i⟩
  have hbd : BddAbove (Set.range (fun j ↦ v.abv (x j))) :=
    ⟨_, Set.forall_mem_range.mpr h⟩
  exact (log_le_iff_le_exp ((v.abv.pos hi).trans_le (le_ciSup hbd i))).mpr (ciSup_le h)
@[simp] lemma logs_zero : v.logs (0 : ι → K) = 0 := by
  cases isEmpty_or_nonempty ι <;> simp [logs]
lemma abv_le_exp_logsAff (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (v.logsAff x) :=
  v.abv_le_exp_logs (finiteRange_option hx 1) (some i)
lemma logsAff_nonneg (hx : (Set.range x).Finite) : 0 ≤ v.logsAff x :=
  by simpa [logsAff] using v.abv_le_exp_logs (finiteRange_option hx 1) none
lemma logsAff_le {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, v.abv (x i) ≤ exp a) :
    v.logsAff x ≤ a := by
  refine v.logs_le (Function.ne_iff.mpr ⟨none, one_ne_zero⟩) ?_
  rintro (_ | i)
  · exact (map_one _).trans_le (one_le_exp_iff.mpr ha)
  · exact h i
@[simp] lemma logsAff_zero : v.logsAff (0 : ι → K) = 0 :=
  le_antisymm (v.logsAff_le le_rfl (by simp)) (v.logsAff_nonneg Set.finite_range_const)
lemma logs_const [Nonempty ι] (a : K) :
    v.logs (fun _ : ι ↦ a) = log (v.abv a) := by simp [logs]
end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
section
section
noncomputable section
open NumberField Function Filter
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K] {ι : Type*}
namespace Place
variable (v : Place K)
public def abvMax (x : ι → K) : ℝ := ⨆ i, v.abv (x i)
lemma abvMax_nonneg (x : ι → K) : 0 ≤ v.abvMax x :=
  Real.iSup_nonneg (fun _ => v.abv.nonneg _)
@[simp] lemma abvMax_zero : v.abvMax (0 : ι → K) = 0 := by
  simp only [abvMax, Pi.zero_apply, map_zero, Real.iSup_const_zero]
variable {x : ι → K}
lemma le_abvMax (hx : (Set.range x).Finite) (i : ι) : v.abv (x i) ≤ v.abvMax x :=
  le_ciSup (show BddAbove (Set.range (v.abv ∘ x)) from (by
    rw [Set.range_comp]; exact (hx.image _).bddAbove)) i
lemma abvMax_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, v.abv (x i) ≤ r) : v.abvMax x ≤ r :=
  Real.iSup_le h hr
lemma abvMax_pos (hx : (Set.range x).Finite) (hx0 : x ≠ 0) : 0 < v.abvMax x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  exact (v.abv.pos hi).trans_le (v.le_abvMax hx i)
lemma exists_eq_abvMax [Nonempty ι] (hx : (Set.range x).Finite) :
    ∃ i, v.abv (x i) = v.abvMax x := by
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := Set.exists_max_image _ v.abv hx (Set.range_nonempty x)
  exact ⟨i, (v.le_abvMax hx i).antisymm (v.abvMax_le (v.abv.nonneg _) (fun j => h _ ⟨j,rfl⟩))⟩
lemma eventually_abvMax_le_one (hx : (Set.range x).Finite) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x ≤ 1 := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ z ∈ Set.range x, v.abv z ≤ 1 :=
    hx.eventually_all.mpr (fun z _ => eventually_le_one z)
  exact h.mono (fun v hv => v.abvMax_le zero_le_one (fun i => hv _ ⟨i,rfl⟩))
lemma eventually_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  filter_upwards [eventually_abvMax_le_one hx, eventually_one hi] with v hv hv'
  exact hv.antisymm (hv'.symm.le.trans (v.le_abvMax hx i))
lemma hasFiniteMulSupport_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x :=
  eventually_cofinite.mp (eventually_abvMax hx hx0)
lemma hasFiniteSupport_log_abvMax (hx : (Set.range x).Finite) :
    HasFiniteSupport fun v : Place K => Real.log (v.abvMax x) := by
  apply (eventually_cofinite (p := fun v : Place K => Real.log (v.abvMax x) = 0)).mp
  by_cases hx0 : x = 0
  · simp [hx0]
  filter_upwards [eventually_abvMax hx hx0] with v hv
  rw [hv, Real.log_one]
lemma abvMax_fin_pow [Nonempty ι] (w : FinPlace K) (hx : (Set.range x).Finite) :
    (fin w).abvMax x ^ w.deg = ⨆ i, w.mathlib (x i) := by
  obtain ⟨i, hi⟩ := (fin w).exists_eq_abvMax hx
  have h j : w.mathlib (x j) ≤ (fin w).abvMax x ^ w.deg := by
    rw [← w.abv_pow_deg]
    exact pow_le_pow_left₀ (w.abv.nonneg _) ((fin w).le_abvMax hx j) _
  refine le_antisymm ?_ (ciSup_le h)
  rw [← hi, abv_fin, w.abv_pow_deg]
  exact le_ciSup (f := fun j => w.mathlib (x j))
    ⟨(fin w).abvMax x ^ w.deg, by rintro _ ⟨j,rfl⟩; exact h j⟩ i
lemma hasFiniteMulSupport_abvMax_pow (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x ^ v.deg := by
  refine (hasFiniteMulSupport_abvMax hx hx0).subset ?_
  intro v hv (he : v.abvMax x = 1)
  exact hv (by simp [he])
lemma mulHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Height.mulHeight x = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  have : Nonempty ι := (Function.ne_iff.mp hx0).nonempty
  rw [finprod_split (hasFiniteMulSupport_abvMax_pow hx hx0), NumberField.mulHeight_eq hx0]
  refine congrArg₂ _ rfl ?_
  simp_rw [deg_fin, abvMax_fin_pow _ hx]
  exact (finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w => ⨆ i, w (x i))).symm
lemma logHeight_eq_finsum (hx : (Set.range x).Finite) :
    Height.logHeight x = ∑ᶠ v : Place K, v.deg * Real.log (v.abvMax x) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  rw [Height.logHeight, mulHeight_eq hx hx0,
    Real.log_finprod (fun v => pow_pos (v.abvMax_pos hx hx0) _)]
  simp_rw [Real.log_pow]
lemma logHeight_eq (x : ι → K) (hx : (Set.range x).Finite) :
    Height.logHeight x / Module.finrank ℚ K =
      ∑ᶠ v : Place K, v.weight * Real.log (⨆ i, v.abv (x i)) := by
  rw [logHeight_eq_finsum hx, div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun v => ?_
  rw [weight, abvMax]
  ring
end Place
lemma dvd_finprod {M : Type*} [CommMonoid M] {f : ι → M}
    (hf : HasFiniteMulSupport f) (i : ι) : f i ∣ ∏ᶠ j, f j := by
  by_cases hi : f i = 1
  · rw [hi]; exact one_dvd _
  rw [finprod_eq_prod f hf]
  exact Finset.dvd_prod_of_mem f (hf.mem_toFinset.mpr hi)
namespace FinPlace
variable (w : FinPlace K)
lemma exists_nat_pow {x : K} (hx : 1 ≤ w.abv x) : ∃ n : ℕ, w.abv x = w.step ^ n := by
  have hx0 : x ≠ 0 := w.abv.pos_iff.mp (zero_lt_one.trans_le hx)
  rw [w.abv_eq_step hx0] at hx ⊢
  have hn := (one_le_zpow_iff_right₀ w.one_lt_step).mp hx
  exact ⟨_, by rw [← zpow_natCast, Int.toNat_of_nonneg hn]⟩
lemma exists_nat_denom {r : ℝ} (hr : 1 ≤ r) (hx : ∃ x, w.abv x = r) :
    ∃ d : ℕ, (d:ℝ) = r ^ w.deg ∧ w.abv d * r ≤ 1 := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨n, hn⟩ := w.exists_nat_pow hr
  have hd : w.abv x ^ w.deg = ((w.resPrime.val : ℝ) ^ w.f) ^ n := by
    rw [hn, ←pow_mul, Nat.mul_comm, pow_mul, step_pow_deg, absNorm_eq, Nat.cast_pow]
  refine ⟨(w.resPrime.val ^ w.f) ^ n, by rw [hd, Nat.cast_pow, Nat.cast_pow], ?_⟩
  rw [Nat.cast_pow, Nat.cast_pow, map_pow, map_pow, abv_resPrime,
    inv_pow, inv_pow, ← hd]
  rw [inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le hr) _), mul_one]
  exact le_self_pow₀ hr w.deg_pos.ne'
lemma exists_nat_denom_all {R : FinPlace K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ w, 1 ≤ R w)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R w) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) = ∏ᶠ w, R w ^ w.deg ∧
      ∀ w : FinPlace K, w.abv D * R w ≤ 1 := by
  choose d hd hd' using fun w => exists_nat_denom w (hR w) (hx w)
  have hdF : HasFiniteMulSupport d := by
    refine hf.subset ?_
    intro w hw (he : R w = 1)
    exact hw (by simpa [he] using hd w)
  have e : ((∏ᶠ w, d w):ℕ) = (∏ᶠ w, R w ^ w.deg : ℝ) := by
    rw [Nat.cast_finprod']
    exact finprod_congr hd
  refine ⟨_, ?_, e, fun w => ?_⟩
  · have h : 1 ≤ ∏ᶠ w, R w ^ w.deg :=
      one_le_finprod (fun w => one_le_pow₀ (hR w))
    exact_mod_cast e.symm ▸ zero_lt_one.trans_le h
  · obtain ⟨n, hn⟩ := dvd_finprod hdF w
    rw [hn, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_left (w.abv.nonneg _) (hd' w)).trans
      (w.isNonarchimedean.apply_natCast_le_one)
end FinPlace
namespace Place
lemma exists_nat_denom {R : Place K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ v, 1 ≤ R v)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R (fin w)) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * R (inf z) ≤ ∏ᶠ v, R v ^ v.deg) ∧
      ∀ w : FinPlace K, w.abv D * R (fin w) ≤ 1 := by
  obtain ⟨D,hD,e,h⟩ := FinPlace.exists_nat_denom_all
    (hf.comp_of_injective fin_injective) (fun w => hR (fin w)) hx
  refine ⟨D, hD, fun z => ?_, h⟩
  have hfp : HasFiniteMulSupport fun v => R v ^ v.deg :=
    hf.subset fun v hv (he : R v = 1) => hv (by simp [he])
  change _ = ∏ᶠ w, R (fin w) ^ (fin w).deg at e
  rw [finprod_split hfp, ← e, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)]
  exact (le_self_pow₀ (hR _) (inf z).deg_pos.ne').trans
    (le_mul_of_one_le_right ((one_le_pow₀ (hR _)).trans' zero_le_one)
      (Finset.one_le_prod fun _ _ => one_le_pow₀ (hR _)))
variable (v : Place K) {x : ι → K}
lemma log_abvMax_le_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    Real.log (v.abvMax x) ≤ Height.logHeight x := by
  rw [logHeight_eq_finsum hx]
  have h' (w : Place K) := Real.log_nonneg (h w)
  refine le_trans ?_ (single_le_finsum v
    ((hasFiniteSupport_log_abvMax hx).mul_right fun w => (w.deg : ℝ))
    (fun w => mul_nonneg (by positivity) (h' w)))
  exact le_mul_of_one_le_left (h' v) (by exact_mod_cast v.deg_pos)
lemma abvMax_le_exp_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    v.abvMax x ≤ Real.exp (Height.logHeight x) :=
  (Real.log_le_iff_le_exp (zero_lt_one.trans_le (h v))).mp
    (v.log_abvMax_le_logHeight hx h)
lemma exp_logHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Real.exp (Height.logHeight x) = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  rw [Height.logHeight, mulHeight_eq hx hx0, Real.exp_log]
  rw [finprod_eq_prod _ (hasFiniteMulSupport_abvMax_pow hx hx0)]
  exact Finset.prod_pos fun v _ => pow_pos (v.abvMax_pos hx hx0) _
lemma exists_denominator' [Nonempty ι] (hx : (Set.range x).Finite)
    (h : ∀ v : Place K, 1 ≤ v.abvMax x) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * (inf z).abvMax x ≤ Real.exp (Height.logHeight x)) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply not_le_of_gt (zero_lt_one (α := ℝ))
    simpa using h (inf (Classical.ofNonempty : InfinitePlace K))
  obtain ⟨D,hD,h₁,h₂⟩ := exists_nat_denom (hasFiniteMulSupport_abvMax hx hx0) h (by
    intro w
    obtain ⟨i,hi⟩ := (fin w).exists_eq_abvMax hx
    exact ⟨_,hi⟩)
  rw [exp_logHeight_eq hx hx0]
  refine ⟨D, hD, h₁, fun i => ?_⟩
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left ((fin w).le_abvMax hx i) (w.abv.nonneg _)).trans (h₂ w)
omit [Field K] [NumberField K] in
lemma finite_range_elim (hx : (Set.range x).Finite) (a : K) :
    (Set.range fun o => Option.elim o a x).Finite := by
  apply (hx.insert a).subset
  rintro _ ⟨(_|i),rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,rfl⟩
lemma one_le_abvMax_elim (hx : (Set.range x).Finite) :
    1 ≤ v.abvMax fun o => Option.elim o 1 x := by
  simpa using v.le_abvMax (finite_range_elim hx 1) none
lemma abv_le_exp_logHeight (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) :=
  (v.le_abvMax (finite_range_elim hx 1) (some i)).trans
    (v.abvMax_le_exp_logHeight (finite_range_elim hx 1) (fun w => w.one_le_abvMax_elim hx))
lemma exists_denominator (x : ι → K) (hx : (Set.range x).Finite) :
    ∃ D : ℕ, 0 < D ∧
      (D:ℝ) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  obtain ⟨D,hD,h₁,h₂⟩ := exists_denominator' (finite_range_elim hx 1)
    (fun v => v.one_le_abvMax_elim hx)
  refine ⟨D, hD, ?_, fun i => h₂ (some i)⟩
  exact (le_mul_of_one_le_right (Nat.cast_nonneg D) (one_le_abvMax_elim _ hx)).trans
    (h₁ Classical.ofNonempty)
end Place
variable {x : ι → K}
namespace Emb
variable {E : Type*} [Field E]
lemma light_log_abvMax (i : K →+* E) (hx : (Set.range x).Finite) :
    light fun σ => Real.log (⨆ j, σ.abv (i (x j))) := by
  simpa only [Place.abvMax, place_abv, abv_comap] using
    light_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)
lemma mean_log_abvMax [CharZero E] [Algebra.IsAlgebraic ℚ E]
    (i : K →+* E) (hx : (Set.range x).Finite) :
    mean E (fun σ => Real.log (⨆ j, σ.abv (i (x j)))) =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [Place.logHeight_eq x hx]
  simpa only [Place.abvMax, place_abv, abv_comap] using
    mean_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)
end Emb
lemma Place.normalized_logHeight_comp {L : Type*} [Field L] [NumberField L]
    (i : K →+* L) (hx : (Set.range x).Finite) :
    Height.logHeight (i ∘ x) / Module.finrank ℚ L =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [← Emb.mean_log_abvMax i hx]
  exact (Emb.mean_log_abvMax (RingHom.id L) (x := i ∘ x)
    (by rw [Set.range_comp]; exact hx.image _)).symm
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real
variable {ι K L : Type*} [Field K] [Field L]
section
variable [CharZero K] {x : ι → K}
lemma projectiveHeight_joint [NumberField (jointField x)] (hx : (Set.range x).Finite) :
    projectiveHeight x =
      Height.logHeight (jointRep x) / Module.finrank ℚ (jointField x) := by
  have h : NumberField (IntermediateField.adjoin ℚ (Set.range x)) := ‹NumberField (jointField x)›
  simp only [projectiveHeight, dif_pos (And.intro hx h)]
  rfl
lemma projectiveHeight_junk (hx : ¬ ((Set.range x).Finite ∧ 0 < jointDegree x)) :
    projectiveHeight x = 0 := by
  rw [jointDegree_pos_iff] at hx
  unfold jointField at hx
  simp only [projectiveHeight, dif_neg hx]
variable [CharZero L] {F : Type*} [FunLike F K L] [RingHomClass F K L]
lemma projectiveHeight_map (f : F) (x : ι → K) :
    projectiveHeight (fun i ↦ f (x i)) = projectiveHeight x := by
  by_cases hx : (Set.range x).Finite ∧ 0 < jointDegree x
  case neg =>
    rw [projectiveHeight_junk hx, projectiveHeight_junk]
    have hf : Function.Injective f := (RingHomClass.toRingHom f).injective
    rwa [jointDegree_map, finiteRange_map_iff hf]
  let y i := f (x i)
  have hy : 0 < jointDegree y := (jointDegree_map f x).symm ▸ hx.2
  have := jointDegree_pos_iff.mp hx.2
  have := jointDegree_pos_iff.mp hy
  let g := (RingHomClass.toRingHom f).toRatAlgHom
  have h : (jointField x).map g ≤ jointField y := (jointField_map g x).symm.le
  let i := (IntermediateField.inclusion h).comp ((jointField x).equivMap g).toAlgHom
  rw [projectiveHeight_joint hx.1, projectiveHeight_joint (show (Set.range y).Finite
    from finiteRange_map hx.1 f)]
  exact Place.normalized_logHeight_comp i.toRingHom (finiteRange_jointRep hx.1)
lemma affineHeight_map (f : F) (x : ι → K) :
    affineHeight (fun i ↦ f (x i)) = affineHeight x := by
  unfold affineHeight
  rw [← projectiveHeight_map f]
  refine congrArg projectiveHeight (funext ?_)
  rintro (_ | i)
  · exact (map_one f).symm
  · rfl
lemma height_map (f : F) (a : K) : height (f a) = height a :=
  affineHeight_map f (fun _ : Unit ↦ a)
end
section
variable [NumberField K] {x : ι → K}
lemma projectiveHeight_eq (hx : (Set.range x).Finite) :
    projectiveHeight x = Height.logHeight x / Module.finrank ℚ K := by
  have := numberField_jointField hx
  rw [projectiveHeight_joint hx]
  exact (Place.normalized_logHeight_comp (algebraMap (jointField x) K)
    (finiteRange_jointRep hx)).symm
lemma affineHeight_eq (hx : (Set.range x).Finite) :
    affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 x) / Module.finrank ℚ K :=
  projectiveHeight_eq (finiteRange_option hx 1)
lemma height_eq (a : K) : height a = Height.logHeight₁ a / Module.finrank ℚ K := by
  let e : Option Unit ≃ Fin 2 :=
    ⟨fun o ↦ o.elim 1 (fun _ ↦ 0), ![some (), none], by rintro (_|_) <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  rw [height, affineHeight_eq Set.finite_range_const, Height.logHeight₁_eq_logHeight,
    ← Height.logHeight_comp_equiv e]
  exact congrArg (fun x : Option Unit → K ↦ Height.logHeight x / Module.finrank ℚ K)
    (funext (by rintro (_|_) <;> rfl))
end
variable [CharZero K]
namespace Emb
variable [Algebra.IsAlgebraic ℚ K] {x : ι → K}
lemma light_logs (hx : (Set.range x).Finite) : light (fun v ↦ v.logs x) := by
  have := numberField_jointField hx
  rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl]
  unfold logs
  exact light_log_abvMax (algebraMap (jointField x) K) (finiteRange_jointRep hx)
lemma light_logsAff (hx : (Set.range x).Finite) : light (fun v ↦ v.logsAff x) :=
  light_logs (finiteRange_option hx 1)
lemma mean_logs (hx : (Set.range x).Finite) :
    mean K (fun v ↦ v.logs x) = projectiveHeight x := by
  have := numberField_jointField hx
  rw [projectiveHeight_joint hx]
  conv_lhs =>
    rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl]
    unfold logs
  exact mean_log_abvMax (algebraMap (jointField x) K) (finiteRange_jointRep hx)
lemma mean_logsAff (hx : (Set.range x).Finite) :
    mean K (fun v ↦ v.logsAff x) = affineHeight x :=
  mean_logs (finiteRange_option hx 1)
lemma projectiveHeight_le (hx : (Set.range x).Finite) (hne : x ≠ 0)
    {f : Emb K → ℝ} (hf : light f)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    projectiveHeight x ≤ mean K f := by
  rw [← mean_logs hx]
  exact mean_mono (light_logs hx) hf fun v ↦ v.logs_le hne (h v)
lemma affineHeight_le (hx : (Set.range x).Finite)
    {f : Emb K → ℝ} (hf : light f) (hn : ∀ v, 0 ≤ f v)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ mean K f := by
  rw [← mean_logsAff hx]
  exact mean_mono (light_logsAff hx) hf fun v ↦ v.logsAff_le (hn v) (h v)
lemma height_le {a : K}
    {f : Emb K → ℝ} (hf : light f) (hn : ∀ v, 0 ≤ f v)
    (h : ∀ v : Emb K, v.abv a ≤ exp (f v)) :
    height a ≤ mean K f :=
  affineHeight_le Set.finite_range_const hf hn (fun v _ ↦ h v)
private lemma nonneg (hx : (Set.range x).Finite) : 0 ≤ projectiveHeight x := by
  rw [← mean_logs hx]
  by_cases h : x = 0
  · subst x
    simp
    exact (map_zero (mean K)).ge
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [← product_formula (x i)]
    refine mean_mono (light_log _) (light_logs hx) fun v ↦ ?_
    exact (log_le_iff_le_exp (v.abv.pos hi)).mpr (v.abv_le_exp_logs hx i)
end Emb
lemma projectiveHeight_nonneg (x : ι → K) : 0 ≤ projectiveHeight x := by
  by_cases hx : (Set.range x).Finite ∧ 0 < jointDegree x
  · have := jointDegree_pos_iff.mp hx.2
    rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl,
      projectiveHeight_map]
    exact Emb.nonneg (finiteRange_jointRep hx.1)
  · exact (projectiveHeight_junk hx).ge
lemma affineHeight_nonneg (x : ι → K) : 0 ≤ affineHeight x := projectiveHeight_nonneg _
lemma height_nonneg (x : K) : 0 ≤ height x := affineHeight_nonneg _
lemma Emb.affineHeight_le' [Algebra.IsAlgebraic ℚ K] {x : ι → K}
    {f : Emb K → ℝ} (hf : Emb.light f) (hn : ∀ v, 0 ≤ f v)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ Emb.mean K f := by
  by_cases hx : (Set.range x).Finite
  · exact Emb.affineHeight_le hx hf hn h
  · rw [affineHeight, projectiveHeight_junk]
    · exact Emb.mean_nonneg hf hn
    · rw [Option.range_elim]
      exact fun h' ↦ hx (h'.1.subset (Set.subset_insert _ _))
variable [Algebra.IsAlgebraic ℚ K] {x : ι → K}
private lemma rel_affineHeight (hx : (Set.range x).Finite) [NumberField (jointField x)] :
    jointDegree x * affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 (jointRep x)) := by
  have ha : affineHeight x = affineHeight (jointRep x) :=
    affineHeight_map (algebraMap (jointField x) K) (jointRep x)
  rw [ha, affineHeight_eq (finiteRange_jointRep hx), jointDegree_eq]
  exact mul_div_cancel₀ _ (by exact_mod_cast (jointDegree_pos hx).ne')
lemma Emb.abv_le_affineHeight (v : Emb K) (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (jointDegree x * affineHeight x) := by
  have := numberField_jointField hx
  rw [rel_affineHeight hx]
  have h := (v.comap (algebraMap (jointField x) K)).place.abv_le_exp_logHeight
    (finiteRange_jointRep hx) i
  rw [Emb.place_abv] at h
  exact h
lemma Emb.abv_le (v : Emb K) (a : K) :
    v.abv a ≤ exp ((minpoly ℚ a).natDegree * height a) := by
  rw [← jointDegree_const (ι := Unit)]
  exact v.abv_le_affineHeight Set.finite_range_const ()
lemma norm_map_le (f : K →+* ℂ) (a : K) :
    ‖f a‖ ≤ exp ((minpoly ℚ a).natDegree * height a) :=
  Emb.abv_le ⟨none, f⟩ a
lemma exists_nat_denom (hx : (Set.range x).Finite) :
    ∃ d : ℕ, 0 < d ∧ d ≤ exp (jointDegree x * affineHeight x) ∧
      ∀ i, IsIntegral ℤ ((d : K) * x i) := by
  have := numberField_jointField hx
  rw [rel_affineHeight hx]
  obtain ⟨d, hd, hd', hd''⟩ := Place.exists_denominator (jointRep x) (finiteRange_jointRep hx)
  refine ⟨d, hd, hd', fun i ↦ ?_⟩
  have h := (hd'' i).map (algebraMap (jointField x) K).toIntAlgHom
  rw [map_mul, map_natCast] at h
  exact h
lemma exists_nat_denom_single (a : K) :
    ∃ d : ℕ, 0 < d ∧ d ≤ exp ((minpoly ℚ a).natDegree * height a) ∧
      IsIntegral ℤ ((d : K) * a) := by
  obtain ⟨d, hd, hd', hd''⟩ := exists_nat_denom (Set.finite_range (fun _ : Unit ↦ a))
  rw [jointDegree_const] at hd'
  exact ⟨d, hd, hd', hd'' ()⟩
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real NumberField
variable {ι : Type*}
private theorem logHeight_intCast {F : Type*} [Field F] [NumberField F]
    (x : ι → ℤ) (i : ι) (hi : x i = 1) :
    Height.logHeight (fun j => (x j : F)) =
      Module.finrank ℚ F * log (⨆ j, ‖x j‖) := by
  have hx : (fun j => (x j : F)) ≠ 0 := by intro h; simpa [hi] using congrFun h i
  have : Nonempty ι := ⟨i⟩
  have hna (v : FinitePlace F) : (⨆ j, v (x j : F)) = 1 := by
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    have hb (j : ι) : v (x j : F) ≤ 1 := hv.apply_intCast_le_one
    refine le_antisymm (ciSup_le hb) ?_
    have H : BddAbove (Set.range (fun j => v (x j : F))) :=
      ⟨1, by rintro _ ⟨j, rfl⟩; exact hb j⟩
    simpa [hi] using le_ciSup H i
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rw [finprod_eq_one_of_forall_eq_one hna, mul_one]
  simp only [InfinitePlace.map_intCast, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq, Real.log_pow]
variable (K : Type*) [Field K] [CharZero K]
private lemma adjoin_intCast (x : ι → ℤ) :
    IntermediateField.adjoin ℚ (Set.range fun j => (x j : K)) = ⊥ := by
  rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact IntermediateField.intCast_mem _ _
theorem jointDegree_intCast (x : ι → ℤ) : jointDegree (fun j => (x j : K)) = 1 := by
  rw [jointDegree, adjoin_intCast, IntermediateField.finrank_bot]
theorem projectiveHeight_intCast_of_one {x : ι → ℤ} (hx : (Set.range x).Finite)
    (i : ι) (hi : x i = 1) :
    projectiveHeight (fun j => (x j : K)) = log (⨆ j, ‖x j‖) := by
  let F := IntermediateField.adjoin ℚ (Set.range fun j => (x j : K))
  have fd : FiniteDimensional ℚ F := by unfold F; rw [adjoin_intCast]; infer_instance
  have : NumberField F := @NumberField.mk _ _ _ fd
  rw [projectiveHeight]
  have hx' : (Set.range fun j => (x j : K)).Finite := by
    simpa [← Set.range_comp] using! hx.image (Int.cast : ℤ → K)
  rw [dif_pos ⟨hx', this⟩, jointDegree_intCast]
  change Height.logHeight (fun j => (x j : F)) / _ = _
  have hf : Module.finrank ℚ F = 1 := jointDegree_intCast K x
  rw [logHeight_intCast x i hi, hf, Nat.cast_one, div_one, one_mul]
theorem affineHeight_intCast {x : ι → ℤ} (hx : (Set.range x).Finite) :
    affineHeight (fun i => (x i : K)) = log (max 1 (⨆ i, ‖x i‖)) := by
  let y (i : Option ι) := i.elim 1 x
  have hy : (Set.range y).Finite :=
    (hx.insert 1).subset (by rintro _ ⟨(_|i), rfl⟩; exact .inl rfl; exact .inr ⟨_, rfl⟩)
  rw [affineHeight, show (fun i : Option ι => i.elim 1 (fun j => (x j : K))) =
    (fun i => (y i : K)) by ext (_|i) <;> simp [y]]
  rw [projectiveHeight_intCast_of_one K hy none rfl]
  congr 1
  have hx' : BddAbove (Set.range fun i => ‖x i‖) := by
    simpa only [← Set.range_comp] using! (hx.image norm).bddAbove
  have hy' : BddAbove (Set.range fun i => ‖y i‖) := by
    simpa only [← Set.range_comp] using! (hy.image norm).bddAbove
  have h1 : (1 : ℝ) ≤ ⨆ i, ‖y i‖ := by simpa [y] using le_ciSup hy' none
  refine le_antisymm (ciSup_le ?_)
    (max_le h1 (Real.iSup_le (fun i => le_ciSup hy' (some i)) (zero_le_one.trans h1)))
  rintro (_|i)
  · simp [y]
  exact (le_ciSup hx' i).trans (le_max_right ..)
theorem affineHeight_intCast_le {x : ι → ℤ} {H : ℝ} (hH : 0 ≤ H)
    (hx : ∀ i, ‖x i‖ ≤ exp H) : affineHeight (fun i => (x i : K)) ≤ H := by
  have hf : (Set.range x).Finite :=
    (isCompact_closedBall (0 : ℤ) (exp H)).finite_of_discrete.subset (by
      rintro _ ⟨i, rfl⟩; simpa using hx i)
  rw [affineHeight_intCast K hf, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hH) (Real.iSup_le hx (exp_pos _).le)
theorem height_intCast (x : ℤ) :
    height (x : K) = log (max 1 ‖x‖) := by
  simpa [height] using affineHeight_intCast K (Set.finite_range (fun _ : Unit => x))
end OAI.NumberTheory.Transcendence.Arith
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
@[simp] lemma projectiveHeight_zero : projectiveHeight (0 : ι → K) = 0 := by
  rw [← mean_logs (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logs_zero]
  exact map_zero (mean K)
@[simp] lemma affineHeight_zero : affineHeight (0 : ι → K) = 0 := by
  rw [← mean_logsAff (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logsAff_zero]
  exact map_zero (mean K)
@[simp] lemma height_zero : height (0 : K) = 0 := affineHeight_zero
section Reindex
variable {x : ι → K} {y : κ → K}
lemma projectiveHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    projectiveHeight x ≤ projectiveHeight y := by
  by_cases h0 : x = 0
  · rw [h0, projectiveHeight_zero]
    exact projectiveHeight_nonneg _
  · rw [← mean_logs hy]
    refine projectiveHeight_le (hy.subset h) h0 (light_logs hy) fun v i ↦ ?_
    obtain ⟨j, e⟩ := h (Set.mem_range_self i)
    rw [← e]
    exact v.abv_le_exp_logs hy j
lemma projectiveHeight_congr (h : Set.range x = Set.range y) :
    projectiveHeight x = projectiveHeight y := by
  by_cases hx : (Set.range x).Finite
  · exact le_antisymm (projectiveHeight_mono (h ▸ hx) h.le) (projectiveHeight_mono hx h.ge)
  · rw [projectiveHeight_junk (fun hx' ↦ hx hx'.1),
      projectiveHeight_junk (fun hy ↦ hx (h.symm ▸ hy.1))]
lemma affineHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    affineHeight x ≤ affineHeight y := by
  apply projectiveHeight_mono (finiteRange_option hy 1)
  rw [Option.range_elim, Option.range_elim]
  exact Set.insert_subset_insert h
lemma affineHeight_congr (h : Set.range x = Set.range y) :
    affineHeight x = affineHeight y := by
  apply projectiveHeight_congr
  rw [Option.range_elim, Option.range_elim, h]
lemma affineHeight_comp_le (hx : (Set.range x).Finite) (f : κ → ι) :
    affineHeight (fun i ↦ x (f i)) ≤ affineHeight x :=
  affineHeight_mono hx (Set.range_comp_subset_range _ _)
lemma affineHeight_comp_surjective (x : ι → K) {f : κ → ι} (hf : Function.Surjective f) :
    affineHeight (fun i ↦ x (f i)) = affineHeight x := by
  apply affineHeight_congr
  rw [← Function.comp_def, Set.range_comp, hf.range_eq, Set.image_univ]
lemma affineHeight_const [Nonempty ι] (a : K) :
    affineHeight (fun _ : ι ↦ a) = height a := by
  unfold height
  exact affineHeight_congr (by simp)
lemma affineHeight_const_le (a : K) : affineHeight (fun _ : ι ↦ a) ≤ height a :=
  affineHeight_comp_le Set.finite_range_const (fun _ ↦ ())
lemma height_le_affineHeight (hx : (Set.range x).Finite) (i : ι) :
    height (x i) ≤ affineHeight x :=
  affineHeight_comp_le hx (fun _ ↦ i)
lemma projectiveHeight_le_affineHeight (x : ι → K) :
    projectiveHeight x ≤ affineHeight x := by
  by_cases hx : (Set.range x).Finite
  · exact projectiveHeight_mono (finiteRange_option hx 1)
      (by rw [Option.range_elim]; exact Set.subset_insert _ _)
  · rw [projectiveHeight_junk (fun h ↦ hx h.1)]
    exact affineHeight_nonneg _
lemma affineHeight_of_one (h : 1 ∈ Set.range x) :
    affineHeight x = projectiveHeight x := by
  apply projectiveHeight_congr
  rw [Option.range_elim, Set.insert_eq_of_mem h]
lemma projectiveHeight_const (a : K) : projectiveHeight (fun _ : ι ↦ a) = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [show (fun _ : ι ↦ a) = 0 from Subsingleton.elim _ _, projectiveHeight_zero]
  | inr _ =>
    rw [← mean_logs Set.finite_range_const]
    simp_rw [logs_const]
    exact product_formula a
@[simp] lemma height_one : height (1 : K) = 0 :=
  (affineHeight_of_one ⟨(), rfl⟩).trans (projectiveHeight_const 1)
@[simp] lemma affineHeight_one : affineHeight (1 : ι → K) = 0 :=
  le_antisymm ((affineHeight_const_le 1).trans_eq height_one) (affineHeight_nonneg _)
end Reindex
section Scaling
variable {x : ι → K}
lemma projectiveHeight_mul_le (hx : (Set.range x).Finite) (a : K) :
    projectiveHeight (fun i ↦ a * x i) ≤ projectiveHeight x := by
  by_cases h : (fun i ↦ a * x i) = 0
  · rw [h, projectiveHeight_zero]
    exact projectiveHeight_nonneg x
  have hb := projectiveHeight_le (finiteRange_map hx (a * ·)) h
    ((light_log a).add (light_logs hx))
    (fun v i ↦ v.abv_mul_le (le_exp_log _) (v.abv_le_exp_logs hx i))
  rwa [mean_add, product_formula, zero_add, mean_logs hx] at hb
lemma projectiveHeight_mul (hx : (Set.range x).Finite) {a : K} (ha : a ≠ 0) :
    projectiveHeight (fun i ↦ a * x i) = projectiveHeight x := by
  refine le_antisymm (projectiveHeight_mul_le hx a) ?_
  simpa only [inv_mul_cancel_left₀ ha] using projectiveHeight_mul_le
    (finiteRange_map hx (a * ·)) a⁻¹
lemma affineHeight_ratios (hx : (Set.range x).Finite) {i : ι} (h : x i ≠ 0) :
    affineHeight (fun j ↦ x j / x i) = projectiveHeight x := by
  rw [affineHeight_of_one ⟨i, div_self h⟩]
  simp_rw [div_eq_inv_mul]
  exact projectiveHeight_mul hx (inv_ne_zero h)
end Scaling
section Powers
@[simp] lemma height_inv (a : K) : height a⁻¹ = height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_inv₀,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_inv]
lemma height_pow (a : K) (n : ℕ) : height (a ^ n) = n * height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_pow,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_pow, mul_div_assoc]
lemma height_eq_zero_of_pow_eq_one {a : K} {n : ℕ} (hn : n ≠ 0) (ha : a ^ n = 1) :
    height a = 0 := by
  have h := height_pow a n
  rw [ha, height_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hn)
end Powers
namespace Emb
public structure Budget (f : Emb K → ℝ) (a : ℝ) : Prop where
  light : Emb.light f
  nonneg (v) : 0 ≤ f v
  cost : mean K f ≤ a
namespace Budget
variable {f g : Emb K → ℝ} {a b : ℝ}
lemma mono (hf : Budget f a) (h : a ≤ b) : Budget f b :=
  ⟨hf.light, hf.nonneg, hf.cost.trans h⟩
lemma add (hf : Budget f a) (hg : Budget g b) :
    Budget (fun v ↦ f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, fun v ↦ add_nonneg (hf.nonneg v) (hg.nonneg v),
    (mean_add f g).trans_le (add_le_add hf.cost hg.cost)⟩
lemma mul (hf : Budget f a) (hb : 0 ≤ b) :
    Budget (fun v ↦ b * f v) (b * a) :=
  ⟨hf.light.const_mul b, fun v ↦ mul_nonneg hb (hf.nonneg v),
    (mean_const_mul b f).trans_le (mul_le_mul_of_nonneg_left hf.cost hb)⟩
lemma sum {s : Finset ι} {f : ι → Emb K → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Budget (f i) (a i)) :
    Budget (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, a i) :=
  ⟨light_sum (fun i hi ↦ (hf i hi).light), fun v ↦ Finset.sum_nonneg
    (fun i hi ↦ (hf i hi).nonneg v),
    (mean_sum s f).trans_le (Finset.sum_le_sum fun i hi ↦ (hf i hi).cost)⟩
lemma aff (hf : Budget f a) {x : ι → K}
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ a :=
  (affineHeight_le' hf.light hf.nonneg h).trans hf.cost
end Budget
lemma budget_arch {a : ℝ} (ha : 0 ≤ a) : Budget (fun v : Emb K ↦ v.arch a) a :=
  ⟨light_arch _, fun v ↦ v.arch_nonneg ha, (mean_arch _).le⟩
lemma budget_logsAff {x : ι → K} (hx : (Set.range x).Finite) :
    Budget (fun v ↦ v.logsAff x) (affineHeight x) :=
  ⟨light_logsAff hx, fun v ↦ v.logsAff_nonneg hx, (mean_logsAff hx).le⟩
end Emb
section Arithmetic
variable {x y : ι → K}
lemma affineHeight_sumElim_le {y : κ → K} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (Sum.elim x y) ≤ affineHeight x + affineHeight y := by
  refine ((budget_logsAff hx).add (budget_logsAff hy)).aff ?_
  rintro v (i | i)
  · exact (v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy)))
  · exact (v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
      (v.logsAff_nonneg hx)))
lemma affineHeight_mul_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i * y i) ≤ affineHeight x + affineHeight y :=
  ((budget_logsAff hx).add (budget_logsAff hy)).aff fun v i ↦
    v.abv_mul_le (v.abv_le_exp_logsAff hx i) (v.abv_le_exp_logsAff hy i)
lemma affineHeight_add_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i + y i) ≤ log 2 + (affineHeight x + affineHeight y) :=
  ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add
    ((budget_logsAff hx).add (budget_logsAff hy))).aff fun v i ↦
    v.abv_add_le ((v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy))))
      ((v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
        (v.logsAff_nonneg hx))))
lemma affineHeight_neg (hx : (Set.range x).Finite) :
    affineHeight (fun i ↦ -x i) = affineHeight x := by
  have h {z : ι → K} (hz : (Set.range z).Finite) :
      affineHeight (fun i ↦ -z i) ≤ affineHeight z := by
    refine (budget_logsAff hz).aff fun v i ↦ ?_
    rw [v.abv.map_neg]
    exact v.abv_le_exp_logsAff hz i
  exact le_antisymm (h hx) (by simpa using h (finiteRange_map hx (- ·)))
lemma affineHeight_sub_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i - y i) ≤ log 2 + (affineHeight x + affineHeight y) := by
  simp_rw [sub_eq_add_neg]
  rw [← affineHeight_neg hy]
  exact affineHeight_add_le hx (finiteRange_map hy _)
lemma height_mul_le (a b : K) : height (a * b) ≤ height a + height b :=
  affineHeight_mul_le Set.finite_range_const Set.finite_range_const
lemma height_div_le (a b : K) : height (a / b) ≤ height a + height b := by
  rw [div_eq_mul_inv, ← height_inv b]
  exact height_mul_le a _
lemma height_add_le (a b : K) :
    height (a + b) ≤ log 2 + (height a + height b) :=
  affineHeight_add_le Set.finite_range_const Set.finite_range_const
@[simp] lemma height_neg (a : K) : height (-a) = height a :=
  affineHeight_neg Set.finite_range_const
lemma height_sub_le (a b : K) :
    height (a - b) ≤ log 2 + (height a + height b) :=
  affineHeight_sub_le Set.finite_range_const Set.finite_range_const
lemma affineHeight_pow_le (hx : (Set.range x).Finite) (n : ℕ) :
    affineHeight (fun i ↦ x i ^ n) ≤ n * affineHeight x :=
  ((budget_logsAff hx).mul (Nat.cast_nonneg n)).aff fun v i ↦
    v.abv_pow_le (v.abv_le_exp_logsAff hx i) _
lemma affineHeight_prod_le {s : Finset κ} {x : κ → ι → K}
    (hx : ∀ j ∈ s, (Set.range (x j)).Finite) :
    affineHeight (fun i ↦ ∏ j ∈ s, x j i) ≤ ∑ j ∈ s, affineHeight (x j) :=
  (Budget.sum (fun j hj ↦ budget_logsAff (hx j hj))).aff fun v i ↦
    v.abv_prod_le fun j hj ↦ v.abv_le_exp_logsAff (hx j hj) i
lemma affineHeight_sum_le {s : Finset κ} {x : κ → ι → K}
    (hx : ∀ j ∈ s, (Set.range (x j)).Finite) :
    affineHeight (fun i ↦ ∑ j ∈ s, x j i) ≤ log s.card + ∑ j ∈ s, affineHeight (x j) :=
  ((budget_arch (log_natCast_nonneg s.card)).add
    (Budget.sum (fun j hj ↦ budget_logsAff (hx j hj)))).aff fun v i ↦
    v.abv_sum_le fun j hj ↦
      (v.abv_le_exp_logsAff (hx j hj) i).trans (exp_le_exp.mpr (Finset.single_le_sum
        (f := fun k ↦ v.logsAff (x k)) (fun k hk ↦ v.logsAff_nonneg (hx k hk)) hj))
lemma height_prod_le (s : Finset ι) (x : ι → K) :
    height (∏ i ∈ s, x i) ≤ ∑ i ∈ s, height (x i) :=
  affineHeight_prod_le (fun _ _ ↦ Set.finite_range_const)
lemma height_sum_le (s : Finset ι) (x : ι → K) :
    height (∑ i ∈ s, x i) ≤ log s.card + ∑ i ∈ s, height (x i) :=
  affineHeight_sum_le (fun _ _ ↦ Set.finite_range_const)
lemma affineHeight_sum_le_joint {x : ι → κ → K}
    (hx : (Set.range (Function.uncurry x)).Finite) (s : Finset κ) :
    affineHeight (fun i ↦ ∑ j ∈ s, x i j) ≤ log s.card + affineHeight (Function.uncurry x) :=
  ((budget_arch (log_natCast_nonneg s.card)).add (budget_logsAff hx)).aff fun v i ↦
    v.abv_sum_le (fun j _ ↦ v.abv_le_exp_logsAff hx (i, j))
lemma height_sum_le_joint (hx : (Set.range x).Finite) (s : Finset ι) :
    height (∑ i ∈ s, x i) ≤ log s.card + affineHeight x :=
  ((budget_arch (log_natCast_nonneg s.card)).add (budget_logsAff hx)).aff fun v _ ↦
    v.abv_sum_le (fun i _ ↦ v.abv_le_exp_logsAff hx i)
lemma affineHeight_le_sum_of_cover {J : κ → Type*} {y : ∀ j, J j → K}
    {s : Finset κ} (hy : ∀ j ∈ s, (Set.range (y j)).Finite)
    (h : ∀ i, ∃ j ∈ s, x i ∈ Set.range (y j)) :
    affineHeight x ≤ ∑ j ∈ s, affineHeight (y j) := by
  refine (Budget.sum (fun j hj ↦ budget_logsAff (hy j hj))).aff fun v i ↦ ?_
  obtain ⟨j, hj, k, hk⟩ := h i
  rw [← hk]
  exact (v.abv_le_exp_logsAff (hy j hj) k).trans (exp_le_exp.mpr (Finset.single_le_sum
    (f := fun l ↦ v.logsAff (y l)) (fun l hl ↦ v.logsAff_nonneg (hy l hl)) hj))
lemma affineHeight_sigma_le [Fintype κ] {J : κ → Type*} {x : (Σ j, J j) → K}
    (hx : (Set.range x).Finite) :
    affineHeight x ≤ ∑ j, affineHeight (fun i ↦ x ⟨j, i⟩) :=
  affineHeight_le_sum_of_cover (fun j _ ↦ finiteRange_comp hx (Sigma.mk j))
    (fun i ↦ ⟨_, Finset.mem_univ _, i.2, rfl⟩)
lemma affineHeight_le_sum [Fintype ι] (x : ι → K) :
    affineHeight x ≤ ∑ i, height (x i) :=
  affineHeight_le_sum_of_cover (fun _ _ ↦ Set.finite_range_const)
    (fun i ↦ ⟨i, Finset.mem_univ _, (), rfl⟩)
end Arithmetic
section
variable (v : Emb K)
lemma Emb.le_abv {a : K} (ha : a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ v.abv a := by
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (v.abv.pos ha), ← map_inv₀, ← height_inv a]
  refine (v.abv_le _).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (height_nonneg _)))
  rw [← jointDegree_const (ι := Unit), ← jointDegree_const (ι := Unit)]
  exact jointDegree_mono Set.finite_range_const fun i ↦ inv_mem (mem_jointField _ i)
lemma Emb.abs_log_abv_le (a : K) :
    |log (v.abv a)| ≤ (minpoly ℚ a).natDegree * height a := by
  by_cases h : a = 0
  · simp [h]
  · rw [abs_le, le_log_iff_exp_le (v.abv.pos h), log_le_iff_le_exp (v.abv.pos h)]
    exact ⟨v.le_abv h, v.abv_le a⟩
lemma Emb.le_abv_affineHeight {x : ι → K} (hx : (Set.range x).Finite) {i : ι} (hi : x i ≠ 0) :
    exp (-(jointDegree x * affineHeight x)) ≤ v.abv (x i) :=
  (exp_le_exp.mpr (neg_le_neg (mul_le_mul (Nat.cast_le.mpr
    (minpoly_degree_le_jointDegree hx i)) (height_le_affineHeight hx i)
      (height_nonneg _) (Nat.cast_nonneg _)))).trans (v.le_abv hi)
lemma le_norm_map (f : K →+* ℂ) {a : K} (ha : a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ ‖f a‖ :=
  Emb.le_abv ⟨none, f⟩ ha
lemma abs_log_norm_map_le (f : K →+* ℂ) (a : K) :
    |log ‖f a‖| ≤ (minpoly ℚ a).natDegree * height a :=
  Emb.abs_log_abv_le ⟨none, f⟩ a
end
lemma affineHeight_le_of_integral {x : ι → K} {a : ℝ} (ha : 0 ≤ a)
    (hint : ∀ i, IsIntegral ℤ (x i))
    (h : ∀ (σ : K →+* ℂ) (i), ‖σ (x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  refine (budget_arch ha).aff ?_
  rintro ⟨_ | p, σ⟩ i
  · rw [arch, if_pos rfl]
    exact h σ i
  · have ne : (Emb.mk (some p) σ).base ≠ none := Option.some_ne_none _
    rw [arch, if_neg ne, exp_zero]
    exact (Emb.isIntegral_iff _).mp (hint i) _ ne
lemma affineHeight_le_of_denom {x : ι → K} (hx : (Set.range x).Finite) {a : ℝ} (ha : 0 ≤ a)
    {d : K} (hd : d ≠ 0) (hdint : IsIntegral ℤ d)
    (hdarch : ∀ σ : K →+* ℂ, ‖σ d‖ ≤ exp a)
    (hint : ∀ i, IsIntegral ℤ (d * x i))
    (h : ∀ (σ : K →+* ℂ) i, ‖σ (d * x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  rw [affineHeight, ← projectiveHeight_mul (finiteRange_option hx 1) hd]
  refine (projectiveHeight_le_affineHeight _).trans (affineHeight_le_of_integral ha ?_ ?_)
  · rintro (_|i)
    · simpa using hdint
    · exact hint i
  · rintro σ (_|i)
    · simpa using hdarch σ
    · exact h σ i
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real Polynomial
section Normed
variable {K : Type*} [NormedField K] {P : K[X]} {x : K}
lemma norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) {a : ℝ}
    (h : ∀ i, ‖P.coeff i‖ ≤ a * ‖P.leadingCoeff‖) :
    ‖x‖ ≤ 2 * a := by
  have hl : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  have ha : 1 ≤ a := (mul_le_mul_iff_left₀ hl).mp (by
    rw [one_mul]; exact h P.natDegree)
  have hc : ‖x‖ < (P.cauchyBound : ℝ) := hx.norm_lt_cauchyBound hp
  refine hc.le.trans ?_
  rw [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, two_mul]
  refine add_le_add ((div_le_iff₀ hl).mpr ?_) ha
  have hnn := mul_nonneg (zero_le_one.trans ha) hl.le
  exact (NNReal.coe_le_coe (r₂ := ⟨_, hnn⟩)).mpr
    (Finset.sup_le (fun i _ ↦ h i))
private lemma log_norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) (hx0 : x ≠ 0) {a : ℝ}
    (h : ∀ i, P.coeff i ≠ 0 → |log ‖P.coeff i‖| ≤ a) :
    log ‖x‖ ≤ 2 * a + log 2 := by
  rw [log_le_iff_le_exp (norm_pos_iff.mpr hx0), add_comm, exp_add, exp_log (by norm_num)]
  refine norm_root_le hp hx fun i ↦ ?_
  have hl := leadingCoeff_ne_zero.mpr hp
  rw [← exp_log (norm_pos_iff.mpr hl), ← exp_add]
  by_cases hi : P.coeff i = 0
  · simp [hi, (exp_pos _).le]
  · rw [← log_le_iff_le_exp (norm_pos_iff.mpr hi)]
    refine (abs_le.mp (h i hi)).2.trans ?_
    have h' : -a ≤ log ‖P.leadingCoeff‖ := (abs_le.mp (h _ hl)).1
    linarith
lemma abs_log_norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) (hx0 : x ≠ 0) {a : ℝ}
    (h : ∀ i, P.coeff i ≠ 0 → |log ‖P.coeff i‖| ≤ a) :
    |log ‖x‖| ≤ 2 * a + log 2 := by
  refine abs_le.mpr ⟨?_, log_norm_root_le hp hx hx0 h⟩
  rw [neg_le, ← log_inv, ← norm_inv]
  refine log_norm_root_le (mt reverse_eq_zero.mp hp) ?_ (inv_ne_zero hx0) ?_
  · let := invertibleOfNonzero hx0
    rw [← invOf_eq_inv]
    exact (eval₂_reverse_eq_zero_iff (RingHom.id K) x P).mpr hx
  · simp_rw [coeff_reverse]
    exact fun i ↦ h _
end Normed
variable {K ι : Type*} [Field K] {P : K[X]}
lemma abv_root_le (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) {a : ℝ}
    (h : ∀ i, v (P.coeff i) ≤ a * v P.leadingCoeff) :
    v x ≤ a := by
  have hl := v.pos (leadingCoeff_ne_zero.mpr hp)
  have ha : 1 ≤ a := (mul_le_mul_iff_left₀ hl).mp (by
    rw [one_mul]; exact h P.natDegree)
  by_contra! hxgt
  have hxone := ha.trans hxgt.le
  have hxpos := zero_lt_one.trans_le hxone
  have he : v (P.eval x) = v (P.leadingCoeff * x ^ P.natDegree) := by
    rw [eval_eq_sum_range]
    refine hv.apply_sum_eq_of_lt (fun a => (v.map_neg a).symm)
      (k := P.natDegree) (by simp) ?_
    intro i hi hne
    simp only [map_mul, map_pow]
    calc
      _ < (v x * v P.leadingCoeff) * v x ^ i :=
        (mul_lt_mul_iff_left₀ (pow_pos hxpos _)).mpr
          ((h i).trans_lt ((mul_lt_mul_iff_left₀ hl).mpr hxgt))
      _ = v P.leadingCoeff * v x ^ (i + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hxone (by rw [Finset.mem_range] at hi; omega)) hl.le
  rw [show P.eval x = 0 from hx, map_zero, map_mul, map_pow] at he
  exact (mul_pos hl (pow_pos hxpos _)).ne he
lemma Emb.abv_root_le (v : Emb K) (hp : P ≠ 0) {x : K} (hx : P.IsRoot x)
    {a : ℝ} (h : ∀ i, v.abv (P.coeff i) ≤ exp a * v.abv P.leadingCoeff) :
    v.abv x ≤ exp (v.arch (log 2) + a) := by
  unfold Emb.arch
  split
  · rw [exp_add, exp_log (by norm_num), ← v.norm_hom]
    refine norm_root_le (P := P.map v.hom) (by simpa using hp) hx.map (fun i ↦ ?_)
    rw [coeff_map, leadingCoeff_map]
    exact h i
  · rename_i hv
    rw [zero_add]
    exact Arith.abv_root_le _ (v.isNonarchimedean hv) hp hx h
variable [CharZero K]
section Height
open Emb
variable [Algebra.IsAlgebraic ℚ K]
lemma affineHeight_roots_le (hp : P ≠ 0) {x : ι → K} (hx : ∀ i, P.IsRoot (x i)) :
    affineHeight x ≤ log 2 + projectiveHeight P.coeff := by
  have hl := leadingCoeff_ne_zero.mpr hp
  have h := finiteRange_map P.finite_range_coeff (· / P.leadingCoeff)
  rw [← affineHeight_ratios P.finite_range_coeff (i := P.natDegree) hl]
  refine ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add (budget_logsAff h)).aff
    (fun v i ↦ v.abv_root_le hp (hx i) (fun j ↦ ?_))
  rw [← div_le_iff₀ (v.abv.pos hl), ← map_div₀]
  exact v.abv_le_exp_logsAff h j
lemma height_root_le (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) :
    height x ≤ log 2 + projectiveHeight P.coeff :=
  affineHeight_roots_le hp (fun _ ↦ hx)
end Height
open IntermediateField
private lemma via_field (E F : Type*) [Field E] [Field F] [CharZero E] [CharZero F]
    [Algebra E F] : Module.finrank ℚ E * Module.finrank E F = Module.finrank ℚ F :=
  Module.finrank_mul_finrank ℚ E F
lemma exists_numberField_root (E : IntermediateField ℚ K) [NumberField E]
    (h : ∀ i, P.coeff i ∈ E) (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) :
    ∃ F : IntermediateField ℚ K, NumberField F ∧ E ≤ F ∧ x ∈ F ∧
      Module.finrank ℚ F ≤ Module.finrank ℚ E * P.natDegree := by
  obtain ⟨Q, rfl⟩ : ∃ Q : Polynomial E, Q.map (algebraMap E K) = P :=
    (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr
      fun i ↦ ⟨⟨_, h i⟩, rfl⟩)
  have hQ : Q ≠ 0 := by simpa using hp
  have hx' : aeval x Q = 0 := by rw [aeval_def, ← eval_map]; exact hx
  have hxalg : IsAlgebraic E x := ⟨Q, hQ, hx'⟩
  let F := E⟮x⟯
  have : FiniteDimensional E F := adjoin.finiteDimensional hxalg.isIntegral
  have : NumberField F := NumberField.of_module_finite E F
  refine ⟨F.restrictScalars ℚ, this,
    fun y hy ↦ F.algebraMap_mem (⟨y, hy⟩ : E), mem_adjoin_simple_self E x, ?_⟩
  change Module.finrank ℚ F ≤ _
  refine (via_field E F).ge.trans ?_
  rw [natDegree_map,
    show Module.finrank E F = _ from adjoin.finrank hxalg.isIntegral]
  exact Nat.mul_le_mul_left _ (natDegree_le_of_dvd (minpoly.dvd _ _ hx') hQ)
lemma root_bounds (hp : P ≠ 0) (h : ∀ i, IsAlgebraic ℚ (P.coeff i))
    {x : K} (hx : P.IsRoot x) :
    IsAlgebraic ℚ x ∧
      (minpoly ℚ x).natDegree ≤ jointDegree P.coeff * P.natDegree ∧
      height x ≤ log 2 + projectiveHeight P.coeff := by
  have hE := jointDegree_pos_iff.mp ((jointDegree_pos_iff_of_finite P.finite_range_coeff).mpr h)
  obtain ⟨F, _, hF, hxF, hd⟩ := exists_numberField_root _ (mem_jointField P.coeff) hp hx
  let y : F := ⟨x, hxF⟩
  have hy := (Algebra.IsAlgebraic.isAlgebraic y).algHom F.val
  refine ⟨hy, ?_, ?_⟩
  · rw [← jointDegree_const_of_isAlgebraic (ι := Unit) (show IsAlgebraic ℚ x from hy)]
    exact (jointDegree_le_of_mem F (fun _ ↦ hxF)).trans hd
  · obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial F, Q.map (algebraMap F K) = P :=
      (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr
        fun i ↦ ⟨⟨_, hF (mem_jointField P.coeff i)⟩, rfl⟩)
    have he : Q.IsRoot y := by
      unfold Polynomial.IsRoot
      apply (algebraMap F K).injective
      rw [map_zero, ← eval_map_apply, hQ]
      exact hx
    have hc : P.coeff = fun i ↦ algebraMap F K (Q.coeff i) := by
      rw [← hQ]
      exact funext fun _ ↦ coeff_map ..
    have hQne : Q ≠ 0 := by
      rw [← hQ] at hp
      simpa using hp
    rw [show x = algebraMap F K y from rfl, height_map, hc, projectiveHeight_map]
    exact height_root_le hQne he
lemma minpoly_degree_root_le [Algebra.IsAlgebraic ℚ K] (hp : P ≠ 0)
    {x : K} (hx : P.IsRoot x) :
    (minpoly ℚ x).natDegree ≤ jointDegree P.coeff * P.natDegree :=
  (root_bounds hp (fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _) hx).2.1
section
variable [Algebra.IsAlgebraic ℚ K]
open Emb
lemma affineHeight_coeff_one : affineHeight (1 : K[X]).coeff = 0 := by
  refine le_antisymm ((budget_arch (le_refl (0 : ℝ))).aff ?_) (affineHeight_nonneg _)
  rintro v (_|n) <;> simp [coeff_one]
lemma affineHeight_coeff_mul_X_sub_C_le (P : K[X]) (x : K) :
    affineHeight (P * (X - C x)).coeff ≤ log 2 + (affineHeight P.coeff + height x) := by
  have hp := P.finite_range_coeff
  have hx := Set.finite_range (fun _ : Unit ↦ x)
  refine ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add
    ((budget_logsAff hp).add (budget_logsAff hx))).aff fun v i ↦ ?_
  rw [mul_sub, coeff_sub, coeff_mul_C]
  refine v.abv_sub_le ?_ (v.abv_mul_le (v.abv_le_exp_logsAff hp i) (v.abv_le_exp_logsAff hx ()))
  cases i with
  | zero =>
    rw [coeff_mul_X_zero, map_zero]
    exact (exp_pos _).le
  | succ j =>
    rw [coeff_mul_X]
    exact (v.abv_le_exp_logsAff hp j).trans
      (exp_le_exp.mpr (le_add_of_nonneg_right (v.logsAff_nonneg hx)))
lemma affineHeight_coeff_prod_X_sub_C_le (s : Multiset K) :
    affineHeight ((s.map (fun x ↦ X - C x)).prod).coeff ≤
      s.card * log 2 + (s.map height).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [affineHeight_coeff_one]
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one, mul_comm (X - C x)]
    exact (affineHeight_coeff_mul_X_sub_C_le _ x).trans (by linarith)
lemma affineHeight_coeff_le_of_splits (hs : P.Splits) (hm : P.Monic) :
    affineHeight P.coeff ≤ P.natDegree * log 2 + (P.roots.map height).sum := by
  rw [hs.natDegree_eq_card_roots]
  conv_lhs => rw [hs.eq_prod_roots_of_monic hm]
  exact affineHeight_coeff_prod_X_sub_C_le _
end
lemma affineHeight_coeff_map {L : Type*} [Field L] [CharZero L]
    (f : K →+* L) (P : K[X]) :
    affineHeight (P.map f).coeff = affineHeight P.coeff := by
  rw [show (P.map f).coeff = fun i ↦ f (P.coeff i) from funext (fun _ ↦ coeff_map ..)]
  exact affineHeight_map ..
lemma affineHeight_minpoly_le [Normal ℚ K] (x : K) :
    affineHeight (minpoly ℚ x).coeff ≤
      (minpoly ℚ x).natDegree * (log 2 + height x) := by
  have hx := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
  let P := (minpoly ℚ x).map (algebraMap ℚ K)
  have hs : P.Splits := Normal.splits' x
  have he : P.roots.map height = P.roots.map (fun _ ↦ height x) := by
    refine Multiset.map_congr rfl fun y hy ↦ ?_
    obtain ⟨g, hg⟩ := ((isConjRoot_iff_mem_minpoly_aroots hx).mpr hy).exists_algEquiv
    exact (height_map g y).symm.trans (congrArg height hg)
  rw [← affineHeight_coeff_map (algebraMap ℚ K), ← natDegree_map (algebraMap ℚ K)]
  refine (affineHeight_coeff_le_of_splits hs ((minpoly.monic hx).map _)).trans_eq ?_
  change _ = (P.natDegree : ℝ) * _
  rw [he, hs.natDegree_eq_card_roots, mul_add]
  simp
lemma finrank_iSup_le {F L : Type*} [Field F] [Field L] [Algebra F L]
    (s : Finset ι) (f : ι → IntermediateField F L) :
    Module.finrank F ↥(⨆ i ∈ s, f i) ≤ ∏ i ∈ s, Module.finrank F (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have he : ⨆ i ∈ (∅ : Finset ι), f i = ⊥ :=
      bot_unique (iSup₂_le fun i hi ↦ (Finset.notMem_empty i hi).elim)
    rw [he]
    simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.iSup_insert]
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ih)
lemma jointDegree_le_prod_of_mem {κ : Type*} {x : κ → K} (s : Finset ι)
    (f : ι → IntermediateField ℚ K) (hf : ∀ i ∈ s, NumberField (f i))
    (h : ∀ j, x j ∈ ⨆ i ∈ s, f i) :
    jointDegree x ≤ ∏ i ∈ s, Module.finrank ℚ (f i) := by
  have : NumberField ↥(⨆ i ∈ s, f i) := by
    have : FiniteDimensional ℚ ↥(⨆ i ∈ s, f i) :=
      finiteDimensional_iSup_of_finset' (fun i hi ↦ by have := hf i hi; infer_instance)
    exact NumberField.of_module_finite ℚ _
  exact (jointDegree_le_of_mem _ h).trans (finrank_iSup_le _ _)
variable [Algebra.IsAlgebraic ℚ K]
lemma jointDegree_le_prod [Fintype ι] (x : ι → K) :
    jointDegree x ≤ ∏ i, (minpoly ℚ (x i)).natDegree := by
  simp_rw [← jointDegree_const (ι := Unit), jointDegree_eq]
  refine jointDegree_le_prod_of_mem _ _
    (fun _ _ ↦ numberField_jointField Set.finite_range_const) (fun j ↦ ?_)
  exact (le_iSup₂ (f := fun i _ ↦ jointField (fun _ : Unit ↦ x i))
    j (Finset.mem_univ j)) (mem_jointField _ ())
lemma jointDegree_sigma_le [Fintype ι] {J : ι → Type*} {x : (Σ i, J i) → K}
    (hx : (Set.range x).Finite) :
    jointDegree x ≤ ∏ i, jointDegree (fun j ↦ x ⟨i, j⟩) := by
  refine jointDegree_le_prod_of_mem _ (fun i ↦ jointField (fun j ↦ x ⟨i, j⟩))
    (fun i _ ↦ numberField_jointField (finiteRange_comp hx (Sigma.mk i))) ?_
  rintro ⟨i, j⟩
  exact (le_iSup₂ (f := fun i _ ↦ jointField (fun j ↦ x ⟨i, j⟩))
    i (Finset.mem_univ i)) (mem_jointField _ j)
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open Cardinal
variable (p : ℕ) [Fact p.Prime]
theorem mk_padic_le_continuum : #(ℚ_[p]) ≤ 𝔠 := by
  let f : ℚ_[p] → ℚ → ℝ := fun x q => dist x q
  have hf : Function.Injective f := by
    intro x y h
    have H : dist x = dist y :=
      (Padic.denseRange_ratCast p).equalizer (by fun_prop) (by fun_prop) h
    exact dist_eq_zero.mp ((congrFun H y).trans (dist_self _))
  apply (mk_le_of_injective hf).trans
  rw [mk_arrow, mk_real, Cardinal.mkRat, lift_id, lift_id, continuum_power_aleph0]
private theorem embed_domain {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (h : #R = 𝔠) : ∃ f : R →+* ℂ, Function.Injective f := by
  let F := FractionRing R
  have hF : #F = 𝔠 := (mk_fractionRing R).trans h
  let L := AlgebraicClosure F
  have hi := (algebraMap F L).injective
  have hL : #L = 𝔠 := by
    apply le_antisymm _ (hF.ge.trans (mk_le_of_injective hi))
    exact (Algebra.IsAlgebraic.cardinalMk_le_max F L).trans
      (max_le hF.le aleph0_le_continuum)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := L) (L := ℂ)
    (aleph0_lt_continuum.trans_eq hL.symm)
    (Cardinal.eq.mp (hL.trans mk_complex.symm))
  exact ⟨e.toRingHom.comp ((algebraMap F L).comp (algebraMap R F)),
    e.injective.comp (hi.comp (IsFractionRing.injective R F))⟩
private theorem exists_emb :
    ∃ σ : ℚ_[p] →+* ℂ,
      ∃ f : MvPolynomial ℂ ℚ_[p] →+* ℂ,
        Function.Injective f ∧ f.comp MvPolynomial.C = σ := by
  have h : #(MvPolynomial ℂ ℚ_[p]) = 𝔠 := by
    rw [MvPolynomial.cardinalMk_eq_max, mk_complex, sup_eq_right.mpr (mk_padic_le_continuum p),
      sup_eq_left.mpr aleph0_le_continuum]
  obtain ⟨f, hf⟩ := embed_domain h
  exact ⟨_, f, hf, rfl⟩
section
public def stdEmb : ℚ_[p] →+* ℂ := (exists_emb p).choose
theorem exists_injective_mvPolynomial_stdEmb :
    ∃ f : MvPolynomial ℂ ℚ_[p] →+* ℂ, Function.Injective f ∧ f.comp MvPolynomial.C = stdEmb p :=
  (exists_emb p).choose_spec
public def stdEmbInt : ℤ_[p] →+* ℂ :=
  (stdEmb p).comp (algebraMap _ _)
theorem stdEmbInt_apply (x : ℤ_[p]) : stdEmbInt p x = stdEmb p ↑x := rfl
theorem stdEmbInt_injective : Function.Injective (stdEmbInt p) :=
  (stdEmb p).injective.comp Subtype.val_injective
end
end OAI.NumberTheory.Transcendence.Arith.Local
end
end
section
section
noncomputable section
open Asymptotics Filter Real
namespace OAI.NumberTheory.Transcendence
public structure ExpScale (ι : Type*) where
  U : Ultrafilter ι
  B : ι → ℝ
  tendsto : Tendsto B U atTop
namespace ExpScale
variable {ι : Type*} (s : ExpScale ι) {E F : Type*}
section Norm
variable [Norm E] [Norm F]
public def Mild (f : ι → E) : Prop :=
  ∃ c : ℝ, f =O[↑s.U] fun i => exp (c * s.B i)
public def Tiny (f : ι → E) : Prop :=
  ∀ c : ℝ, f =O[↑s.U] fun i => exp (c * s.B i)
lemma little_exp {a b : ℝ} (h : a < b) :
    (fun i => exp (a * s.B i)) =o[↑s.U] fun i => exp (b * s.B i) := by
  apply isLittleO_exp_comp_exp_comp.mpr
  simp_rw [← sub_mul]
  exact s.tendsto.const_mul_atTop (by exact sub_pos.mpr h)
lemma big_exp {a b : ℝ} (h : a ≤ b) :
    (fun i => exp (a * s.B i)) =O[↑s.U] fun i => exp (b * s.B i) := by
  rcases h.eq_or_lt with rfl|h
  · exact isBigO_refl ..
  · exact (s.little_exp h).isBigO
lemma eventually_lt_exp {a b : ℝ} {f : ι → E}
    (hf : f =O[↑s.U] fun i => exp (a * s.B i)) (h : a < b) :
    ∀ᶠ i in s.U, ‖f i‖ < exp (b * s.B i) := by
  filter_upwards [(hf.trans_isLittleO (s.little_exp h)).bound (show (0:ℝ) < 1 / 2 by norm_num)]
    with i hi
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)] at hi
  linarith [exp_pos (b * s.B i)]
lemma big_of_eventually {c : ℝ} {f : ι → E} (h : ∀ᶠ i in s.U, ‖f i‖ ≤ exp (c * s.B i)) :
    f =O[↑s.U] fun i => exp (c * s.B i) := by
  exact .of_bound' <| h.mono fun i hi => hi.trans (le_abs_self _)
lemma mild_iff {f : ι → E} :
    s.Mild f ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in s.U, ‖f i‖ ≤ exp (c * s.B i) := by
  refine ⟨?_, fun ⟨c, _, h⟩ => ⟨c, s.big_of_eventually h⟩⟩
  rintro ⟨a, h⟩
  obtain ⟨c, hc⟩ := exists_gt (max a 0)
  exact ⟨c, (le_max_right ..).trans_lt hc,
    (s.eventually_lt_exp h ((le_max_left ..).trans_lt hc)).mono fun _ => le_of_lt⟩
lemma tiny_iff {f : ι → E} :
    s.Tiny f ↔ ∀ c : ℝ, ∀ᶠ i in s.U, ‖f i‖ ≤ exp (-c * s.B i) := by
  constructor
  · intro h c
    obtain ⟨a, ha⟩ := exists_lt (-c)
    exact (s.eventually_lt_exp (h a) ha).mono fun _ => le_of_lt
  · intro h c
    simpa only [neg_neg] using s.big_of_eventually (h (-c))
lemma tiny_iff_pos {f : ι → E} :
    s.Tiny f ↔ ∀ c : ℝ, 0 < c → ∀ᶠ i in s.U, ‖f i‖ < exp (-c * s.B i) := by
  constructor
  · intro h c _
    obtain ⟨a, ha⟩ := exists_lt (-c)
    exact s.eventually_lt_exp (h a) ha
  · intro h c
    obtain ⟨a, ha, ha'⟩ := exists_gt (max (-c) 0) |>.imp fun _ => max_lt_iff.mp
    exact (s.big_of_eventually <| (h a ha').mono fun _ => le_of_lt).trans
      (s.big_exp (by linarith))
lemma not_tiny_iff {f : ι → E} :
    ¬ s.Tiny f ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in s.U, exp (-c * s.B i) ≤ ‖f i‖ := by
  rw [tiny_iff_pos]
  simp only [not_forall, ← Ultrafilter.eventually_not, not_lt, exists_prop]
variable {s} {f g : ι → E}
lemma Mild.congr' (h : s.Mild f) (he : f =ᶠ[↑s.U] g) : s.Mild g :=
  h.imp fun _ hc => hc.congr' he (EventuallyEq.refl ..)
lemma Tiny.congr' (h : s.Tiny f) (he : f =ᶠ[↑s.U] g) : s.Tiny g :=
  fun c => (h c).congr' he (EventuallyEq.refl ..)
lemma Mild.congr (h : s.Mild f) (he : ∀ i, f i = g i) : s.Mild g :=
  h.congr' (.of_forall he)
lemma Tiny.congr (h : s.Tiny f) (he : ∀ i, f i = g i) : s.Tiny g :=
  h.congr' (.of_forall he)
lemma Tiny.mild (h : s.Tiny f) : s.Mild f := ⟨0, h _⟩
lemma mild_const (s : ExpScale ι) (x : E) : s.Mild fun _ => x :=
  ⟨0, by simpa using isBigO_const_one ℝ x (s.U : Filter ι)⟩
end Norm
section Add
variable {s} [SeminormedAddCommGroup E] {f g : ι → E}
lemma Mild.mono [Norm F] (hf : s.Mild f) {g : ι → F} (hg : g =O[↑s.U] f) :
    s.Mild g :=
  hf.imp fun _ hc => hg.trans hc
lemma Tiny.mono [Norm F] (hf : s.Tiny f) {g : ι → F} (hg : g =O[↑s.U] f) :
    s.Tiny g :=
  fun c => hg.trans (hf c)
lemma mild_norm : (s.Mild fun i => ‖f i‖) ↔ s.Mild f := by simp [Mild]
lemma tiny_norm : (s.Tiny fun i => ‖f i‖) ↔ s.Tiny f := by simp [Tiny]
alias ⟨_, Mild.norm⟩ := mild_norm
alias ⟨_, Tiny.norm⟩ := tiny_norm
lemma tiny_zero (s : ExpScale ι) : s.Tiny fun _ => (0 : E) :=
  fun _ => isBigO_zero ..
lemma Mild.add (hf : s.Mild f) (hg : s.Mild g) : s.Mild fun i => f i + g i := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨max a b, (ha.trans (s.big_exp (le_max_left ..))).add
    (hb.trans (s.big_exp (le_max_right ..)))⟩
lemma Tiny.add (hf : s.Tiny f) (hg : s.Tiny g) : s.Tiny fun i => f i + g i :=
  fun c => (hf c).add (hg c)
lemma Mild.neg (hf : s.Mild f) : s.Mild fun i => -f i :=
  hf.imp fun _ h => h.neg_left
lemma Tiny.neg (hf : s.Tiny f) : s.Tiny fun i => -f i :=
  fun c => (hf c).neg_left
lemma Mild.sub (hf : s.Mild f) (hg : s.Mild g) : s.Mild fun i => f i - g i := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
lemma Tiny.sub (hf : s.Tiny f) (hg : s.Tiny g) : s.Tiny fun i => f i - g i := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
lemma mild_sum {J : Type*} {f : ι → J → E} {t : Finset J} (h : ∀ j ∈ t, s.Mild fun i => f i j) :
    s.Mild fun i => ∑ j ∈ t, f i j := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using s.mild_const (0:E)
  | @insert j t hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun j' hj' => h j' (Finset.mem_insert_of_mem hj')))
lemma tiny_sum {J : Type*} {f : ι → J → E} {t : Finset J} (h : ∀ j ∈ t, s.Tiny fun i => f i j) :
    s.Tiny fun i => ∑ j ∈ t, f i j := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact s.tiny_zero
  | @insert j t hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun j' hj' => h j' (Finset.mem_insert_of_mem hj')))
open Topology in
lemma Tiny.tendsto (hf : s.Tiny f) : Tendsto f s.U (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (hf.norm (-1)).trans_tendsto
  simpa only [neg_one_mul, Function.comp_def] using tendsto_exp_neg_atTop_nhds_zero.comp s.tendsto
end Add
lemma tiny_const [NormedAddCommGroup E] (x : E) :
    (s.Tiny fun _ => x) ↔ x = 0 :=
  ⟨fun h => tendsto_nhds_unique tendsto_const_nhds h.tendsto, fun h => h ▸ s.tiny_zero⟩
section Pi
variable {s} {J : Type*} [Fintype J] {G : J → Type*} [∀ j, SeminormedAddCommGroup (G j)]
variable {f : ι → ∀ j, G j}
lemma mild_pi : s.Mild f ↔ ∀ j, s.Mild fun i => f i j := by
  refine ⟨fun ⟨c, h⟩ j => ⟨c, isBigO_pi.mp h j⟩, ?_⟩
  intro h
  choose c hc using h
  obtain ⟨d, hd⟩ := (Set.finite_range c).bddAbove
  exact ⟨d, isBigO_pi.mpr fun j => (hc j).trans (s.big_exp (hd (Set.mem_range_self j)))⟩
lemma tiny_pi : s.Tiny f ↔ ∀ j, s.Tiny fun i => f i j :=
  ⟨fun h j c => isBigO_pi.mp (h c) j, fun h c => isBigO_pi.mpr fun j => h j c⟩
alias ⟨Mild.apply, _⟩ := mild_pi
alias ⟨Tiny.apply, _⟩ := tiny_pi
end Pi
section SMul
variable {s} [SeminormedRing E] [SeminormedAddCommGroup F] [Module E F] [IsBoundedSMul E F]
variable {f : ι → E} {g : ι → F}
lemma Mild.smul (hf : s.Mild f) (hg : s.Mild g) : s.Mild fun i => f i • g i := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, by simpa only [add_mul, exp_add, smul_eq_mul] using ha.smul hb⟩
lemma Tiny.smul_mild (hf : s.Tiny f) (hg : s.Mild g) : s.Tiny fun i => f i • g i := by
  obtain ⟨b, hb⟩ := hg
  intro c
  obtain ⟨a, rfl⟩ : ∃ a, c = a + b := ⟨_, (sub_add_cancel c b).symm⟩
  simpa only [add_mul, exp_add, smul_eq_mul] using (hf a).smul hb
lemma Mild.smul_tiny (hf : s.Mild f) (hg : s.Tiny g) : s.Tiny fun i => f i • g i := by
  obtain ⟨a, ha⟩ := hf
  intro c
  obtain ⟨b, rfl⟩ : ∃ b, c = a + b := ⟨_, (add_sub_cancel a c).symm⟩
  simpa only [add_mul, exp_add, smul_eq_mul] using ha.smul (hg b)
end SMul
section Mul
variable {s} [SeminormedRing E] {f g : ι → E}
lemma Mild.mul (hf : s.Mild f) (hg : s.Mild g) : s.Mild fun i => f i * g i :=
  hf.smul hg
lemma Tiny.mul_mild (hf : s.Tiny f) (hg : s.Mild g) : s.Tiny fun i => f i * g i :=
  hf.smul_mild hg
lemma Mild.mul_tiny (hf : s.Mild f) (hg : s.Tiny g) : s.Tiny fun i => f i * g i :=
  hf.smul_tiny hg
lemma Tiny.mul (hf : s.Tiny f) (hg : s.Tiny g) : s.Tiny fun i => f i * g i :=
  hf.mul_mild hg.mild
lemma Mild.pow (hf : s.Mild f) (n : ℕ) : s.Mild fun i => f i ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using s.mild_const (1 : E)
  | succ n ih => simpa only [pow_succ] using ih.mul hf
end Mul
variable {s} in
lemma mild_prod [SeminormedCommRing E] {J : Type*} {f : ι → J → E} {t : Finset J}
    (h : ∀ j ∈ t, s.Mild fun i => f i j) :
    s.Mild fun i => ∏ j ∈ t, f i j := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using s.mild_const (1:E)
  | @insert j t hj ih =>
    simp_rw [Finset.prod_insert hj]
    exact (h j (by simp)).mul (ih (fun j' hj' => h j' (Finset.mem_insert_of_mem hj')))
lemma ne_zero_of_not_tiny [SeminormedAddCommGroup E] {f : ι → E}
    (h : ¬s.Tiny f) : ∀ᶠ i in s.U, f i ≠ 0 := by
  rw [Ultrafilter.eventually_not]
  exact fun h' => h (s.tiny_zero.congr' (h'.mono fun _ => Eq.symm))
section Inv
variable [NormedDivisionRing E] {f g : ι → E}
lemma mild_inv (h : ¬s.Tiny f) : s.Mild fun i => (f i)⁻¹ := by
  obtain ⟨c, _, hc⟩ := s.not_tiny_iff.mp h
  refine ⟨c, s.big_of_eventually ?_⟩
  filter_upwards [hc] with i hi
  simpa only [norm_inv, neg_mul, exp_neg, inv_inv, one_div] using
    one_div_le_one_div_of_le (exp_pos _) hi
lemma not_tiny_iff_inv :
    ¬s.Tiny f ↔ (∀ᶠ i in s.U, f i ≠ 0) ∧ s.Mild (fun i => (f i)⁻¹) := by
  refine ⟨fun h => ⟨s.ne_zero_of_not_tiny h, s.mild_inv h⟩, ?_⟩
  rintro ⟨h1,h2⟩ h
  exact one_ne_zero ((s.tiny_const 1).mp <| (h.mul_mild h2).congr'
    (h1.mono fun _ => mul_inv_cancel₀))
lemma tiny_const_mul_iff (c : E) (hc : c ≠ 0) : (s.Tiny fun i => c * f i) ↔ s.Tiny f := by
  refine ⟨fun h => ?_, fun h => (s.mild_const c).mul_tiny h⟩
  exact ((s.mild_const c⁻¹).mul_tiny h).congr fun i => inv_mul_cancel_left₀ hc _
end Inv
lemma tiny_iff_superpolynomialDecay [SeminormedAddCommGroup E] {f : ι → E} :
    s.Tiny f ↔
      SuperpolynomialDecay s.U (fun i => exp (s.B i)) (fun i => ‖f i‖) := by
  have h (x : ℝ) (z : ℤ) : exp (z * x) = exp x ^ z := by
    apply Complex.ofReal_injective
    simp [Complex.exp_int_mul]
  have ht : Tendsto (fun i => exp (s.B i)) s.U atTop := tendsto_exp_atTop.comp s.tendsto
  rw [superpolynomialDecay_iff_isBigO _ ht]
  simp only [← h, isBigO_norm_left]
  refine ⟨fun hf z => hf z, fun hf c => ?_⟩
  obtain ⟨z, hz⟩ := exists_int_lt c
  exact (hf z).trans (s.big_exp hz.le)
end ExpScale
end OAI.NumberTheory.Transcendence
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Real Filter
namespace ExpScale
variable {ι : Type*} (s : ExpScale ι)
public def mildRing : Subalgebra qbar (ι → ℂ) where
  carrier := {x | s.Mild x}
  algebraMap_mem' a := s.mild_const (a : ℂ)
  add_mem' := Mild.add
  mul_mem' := Mild.mul
lemma mem_mildRing (x : ι → ℂ) : x ∈ s.mildRing ↔ s.Mild x := Iff.rfl
public def mildSpec (i : ι) : s.mildRing →ₐ[qbar] ℂ :=
  (Pi.evalAlgHom _ _ i).comp s.mildRing.val
public def mildConst : ℂ →ₐ[qbar] s.mildRing :=
  (Pi.constAlgHom _ _ _).codRestrict _ (fun a ↦ s.mild_const a)
@[simp] lemma mildSpec_const (i : ι) (a : ℂ) : s.mildSpec i (s.mildConst a) = a := rfl
lemma mildSpec_mild (x : s.mildRing) : s.Mild (fun i ↦ s.mildSpec i x) := x.2
lemma mildSpec_ext {x y : s.mildRing} (h : ∀ i, s.mildSpec i x = s.mildSpec i y) : x = y :=
  Subtype.ext (funext h)
variable {s}
lemma mild_star {x : ι → ℂ} : s.Mild (fun i ↦ star (x i)) ↔ s.Mild x := by
  simp only [mild_iff, norm_star]
lemma tiny_star {x : ι → ℂ} : s.Tiny (fun i ↦ star (x i)) ↔ s.Tiny x := by
  simp only [tiny_iff, norm_star]
alias ⟨_, Mild.star⟩ := mild_star
alias ⟨_, Tiny.star⟩ := tiny_star
lemma mild_map_inv {x y : s.mildRing}
    (h : ∀ i, s.mildSpec i y = (s.mildSpec i x)⁻¹)
    {L : Type*} [Field L] (f : s.mildRing →+* L) :
    f y = (f x)⁻¹ := by
  have hx : x * y * x = x := s.mildSpec_ext fun i ↦ by simp [h]
  have hy : y * x * y = y := s.mildSpec_ext fun i ↦ by
    by_cases hx : s.mildSpec i x = 0 <;> simp [h, hx]
  by_cases h : f x = 0
  · simpa only [map_mul, h, mul_zero, zero_mul, inv_zero] using congrArg f hy.symm
  · exact eq_inv_of_mul_eq_one_right <| mul_right_cancel₀ h <| by
      simpa only [map_mul, one_mul] using congrArg f hx
end ExpScale
namespace Arith
section Given
variable (u : Ultrafilter ℕ) {h : ℕ → ℕ} (t : Tendsto h u atTop)
public def natScale (_t : Tendsto h u atTop) : ExpScale ℕ :=
  ⟨u, _, tendsto_natCast_atTop_atTop.comp _t⟩
lemma natScale_B (n) : (natScale u t).B n = h n := rfl
lemma mild_natScale {x : ℕ → ℂ} :
    (natScale u t).Mild x ↔ ScaleModerate h u x := by
  simp only [ExpScale.mild_iff, natScale_B, ScaleModerate,
    Real.rpow_def_of_pos (show (0:ℝ) < 2 by norm_num), ← mul_assoc]
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨?_, fun ⟨c, hc, h⟩ ↦ ⟨_, mul_pos h2 hc, h⟩⟩
  rintro ⟨c, hc, h⟩
  exact ⟨c / log 2, div_pos hc h2, by rw [mul_div_cancel₀ _ h2.ne']; exact h⟩
lemma tiny_natScale {x : ℕ → ℂ} :
    (natScale u t).Tiny x ↔ ScaleNegligible h u x := by
  simp only [ExpScale.tiny_iff_pos, natScale_B, ScaleNegligible,
    Real.rpow_def_of_pos (show (0:ℝ) < 2 by norm_num), ← mul_assoc, mul_neg]
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨fun h c hc ↦ h _ (mul_pos h2 hc), ?_⟩
  intro h c hc
  simpa only [mul_div_cancel₀ _ h2.ne'] using! h (c / log 2) (div_pos hc h2)
end Given
namespace Scale
variable (σ : Scale)
public def s : ExpScale ℕ :=
  natScale σ.ultra (σ.tends.mono_left σ.ultra_free)
@[simp] lemma s_U : σ.s.U = σ.ultra := rfl
@[simp] lemma s_B (n) : σ.s.B n = σ.h n := rfl
variable {x y : ℕ → ℂ} {a b : ℂ}
lemma mild_iff : σ.s.Mild x ↔ σ.Moderate x := mild_natScale ..
lemma tiny_iff : σ.s.Tiny x ↔ σ.Negligible x := tiny_natScale ..
lemma exists_rep (a : ℂ) : ∃ x, σ.Rep x a := σ.valSeq_surj a
lemma rep_const (a : ℂ) : σ.Rep (fun _ ↦ a) (σ.ι a) :=
  ⟨σ.mild_iff.mp (σ.s.mild_const a), σ.valSeq_const a⟩
lemma ι_qbar (a : qbar) : σ.ι a = a := σ.ι.commutes a
lemma rep_qbar (a : qbar) : σ.Rep (fun _ ↦ a) a :=
  by simpa only [ι_qbar] using σ.rep_const a
lemma rep_zero : σ.Rep (fun _ ↦ 0) 0 := σ.rep_qbar 0
lemma rep_one : σ.Rep (fun _ ↦ 1) 1 := σ.rep_qbar 1
lemma moderate_const (a : ℂ) : σ.Moderate (fun _ ↦ a) := (σ.rep_const a).1
variable {σ}
lemma Moderate.mild (hx : σ.Moderate x) : σ.s.Mild x := σ.mild_iff.mpr hx
lemma Negligible.tiny (hx : σ.Negligible x) : σ.s.Tiny x := σ.tiny_iff.mpr hx
lemma Negligible.moderate (hx : σ.Negligible x) : σ.Moderate x :=
  σ.mild_iff.mp hx.tiny.mild
lemma Moderate.add (hx : σ.Moderate x) (hy : σ.Moderate y) :
    σ.Moderate (fun n ↦ x n + y n) :=
  σ.mild_iff.mp (hx.mild.add hy.mild)
lemma Moderate.neg (hx : σ.Moderate x) :
    σ.Moderate (fun n ↦ -x n) :=
  σ.mild_iff.mp hx.mild.neg
lemma Moderate.sub (hx : σ.Moderate x) (hy : σ.Moderate y) :
    σ.Moderate (fun n ↦ x n - y n) :=
  σ.mild_iff.mp (hx.mild.sub hy.mild)
lemma Moderate.mul (hx : σ.Moderate x) (hy : σ.Moderate y) :
    σ.Moderate (fun n ↦ x n * y n) :=
  σ.mild_iff.mp (hx.mild.mul hy.mild)
lemma Moderate.star (hx : σ.Moderate x) : σ.Moderate (fun n ↦ star (x n)) :=
  σ.mild_iff.mp hx.mild.star
lemma Moderate.congr' (hx : σ.Moderate x) (h : x =ᶠ[↑σ.ultra] y) : σ.Moderate y :=
  σ.mild_iff.mp (hx.mild.congr' h)
lemma Moderate.rep (hx : σ.Moderate x) : σ.Rep x (σ.valSeq x) := ⟨hx, rfl⟩
lemma Rep.moderate (hx : σ.Rep x a) : σ.Moderate x := hx.1
lemma Rep.mild (hx : σ.Rep x a) : σ.s.Mild x := hx.1.mild
lemma Rep.eq (hx : σ.Rep x a) (hy : σ.Rep x b) : a = b := hx.2.symm.trans hy.2
lemma Rep.add (hx : σ.Rep x a) (hy : σ.Rep y b) :
    σ.Rep (fun n ↦ x n + y n) (a + b) :=
  ⟨hx.1.add hy.1, (σ.valSeq_add hx.1 hy.1).trans (congrArg₂ _ hx.2 hy.2)⟩
lemma Rep.mul (hx : σ.Rep x a) (hy : σ.Rep y b) :
    σ.Rep (fun n ↦ x n * y n) (a * b) :=
  ⟨hx.1.mul hy.1, (σ.valSeq_mul hx.1 hy.1).trans (congrArg₂ _ hx.2 hy.2)⟩
lemma Rep.neg (hx : σ.Rep x a) :
    σ.Rep (fun n ↦ -x n) (-a) := by
  simpa only [map_neg, map_one, neg_one_mul] using (σ.rep_const (-1)).mul hx
lemma Rep.sub (hx : σ.Rep x a) (hy : σ.Rep y b) :
    σ.Rep (fun n ↦ x n - y n) (a - b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg
lemma Rep.pow (hx : σ.Rep x a) (k : ℕ) :
    σ.Rep (fun n ↦ x n ^ k) (a ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using σ.rep_one
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul hx
lemma Rep.star (hx : σ.Rep x a) :
    σ.Rep (fun n ↦ star (x n)) (σ.conj a) :=
  ⟨hx.1.star, (σ.conj_spec hx.1).symm.trans (congrArg _ hx.2)⟩
lemma Rep.eq_zero (hx : σ.Rep x a) : a = 0 ↔ σ.Negligible x :=
  hx.2 ▸ σ.valSeq_eq_zero hx.1
lemma Rep.eq_zero_tiny (hx : σ.Rep x a) : a = 0 ↔ σ.s.Tiny x :=
  hx.eq_zero.trans σ.tiny_iff.symm
lemma Negligible.rep (hx : σ.Negligible x) : σ.Rep x 0 :=
  ⟨hx.moderate, (σ.valSeq_eq_zero hx.moderate).mpr hx⟩
lemma Rep.eq_iff (hx : σ.Rep x a) (hy : σ.Rep y b) :
    a = b ↔ σ.Negligible (fun n ↦ x n - y n) :=
  sub_eq_zero.symm.trans (hx.sub hy).eq_zero
lemma Rep.eq_iff_tiny (hx : σ.Rep x a) (hy : σ.Rep y b) :
    a = b ↔ σ.s.Tiny (fun n ↦ x n - y n) :=
  sub_eq_zero.symm.trans (hx.sub hy).eq_zero_tiny
lemma Rep.eq_of_eq (hx : σ.Rep x a) (hy : σ.Rep y b)
    (h : x =ᶠ[↑σ.ultra] y) : a = b :=
  (hx.eq_iff_tiny hy).mpr (σ.s.tiny_zero.congr' (h.mono fun _ he ↦ (sub_eq_zero.mpr he).symm))
lemma Rep.congr' (hx : σ.Rep x a) (h : x =ᶠ[↑σ.ultra] y) : σ.Rep y a :=
  let hy := hx.1.congr' h
  ⟨hy, (hx.eq_of_eq hy.rep h).symm⟩
lemma Rep.congr (hx : σ.Rep x a) (h : ∀ n, x n = y n) : σ.Rep y a :=
  hx.congr' (.of_forall h)
lemma Rep.ne_zero (hx : σ.Rep x a) (ha : a ≠ 0) :
    ∀ᶠ n in σ.ultra, x n ≠ 0 :=
  σ.s.ne_zero_of_not_tiny (mt hx.eq_zero_tiny.mpr ha)
lemma Rep.ne (hx : σ.Rep x a) (hy : σ.Rep y b) (h : a ≠ b) :
    ∀ᶠ n in σ.ultra, x n ≠ y n :=
  Ultrafilter.eventually_not.mpr fun h' ↦ h (hx.eq_of_eq hy h')
variable (σ)
public def residue : σ.s.mildRing →ₐ[qbar] ℂ where
  toFun x := σ.valSeq x
  map_add' x y := σ.valSeq_add (σ.mild_iff.mp x.2) (σ.mild_iff.mp y.2)
  map_mul' x y := σ.valSeq_mul (σ.mild_iff.mp x.2) (σ.mild_iff.mp y.2)
  map_zero' := σ.rep_zero.2
  map_one' := σ.rep_one.2
  commutes' a := (σ.rep_qbar a).2
lemma rep_residue (x : σ.s.mildRing) :
    σ.Rep (fun i ↦ σ.s.mildSpec i x) (σ.residue x) :=
  ⟨σ.mild_iff.mp x.2, rfl⟩
lemma residue_surjective : Function.Surjective σ.residue := by
  intro a
  obtain ⟨x, hx⟩ := σ.exists_rep a
  exact ⟨⟨x, hx.mild⟩, hx.2⟩
lemma conj_ι (a : ℂ) : σ.conj (σ.ι a) = σ.ι (star a) :=
  (σ.rep_const a).star.eq (σ.rep_const _)
lemma conj_conj (a : ℂ) : σ.conj (σ.conj a) = a := by
  obtain ⟨x, hx⟩ := σ.exists_rep a
  exact (hx.star.star.congr (fun _ ↦ star_star _)).eq hx
variable {σ}
lemma Rep.inv' (hx : σ.Rep x a) (hi : σ.Moderate (fun n ↦ (x n)⁻¹)) :
    σ.Rep (fun n ↦ (x n)⁻¹) a⁻¹ := by
  refine ⟨hi, ?_⟩
  rw [← hx.2]
  exact ExpScale.mild_map_inv (x := ⟨x, hx.mild⟩) (y := ⟨_, hi.mild⟩)
    (fun _ ↦ rfl) σ.residue.toRingHom
lemma Rep.inv (hx : σ.Rep x a) (ha : a ≠ 0) :
    σ.Rep (fun n ↦ (x n)⁻¹) a⁻¹ :=
  hx.inv' (σ.mild_iff.mp (σ.s.mild_inv (mt hx.eq_zero_tiny.mpr ha)))
lemma Rep.div (hx : σ.Rep x a) (hy : σ.Rep y b) (hb : b ≠ 0) :
    σ.Rep (fun n ↦ x n / y n) (a / b) := by
  simpa only [div_eq_mul_inv] using hx.mul (hy.inv hb)
variable {ι : Type*} {x : ℕ → ι → ℂ} {a : ι → ℂ} {t : Finset ι}
lemma rep_sum (h : ∀ i ∈ t, σ.Rep (fun n ↦ x n i) (a i)) :
    σ.Rep (fun n ↦ ∑ i ∈ t, x n i) (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact σ.rep_zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
lemma rep_prod (h : ∀ i ∈ t, σ.Rep (fun n ↦ x n i) (a i)) :
    σ.Rep (fun n ↦ ∏ i ∈ t, x n i) (∏ i ∈ t, a i) := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact σ.rep_one
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
open MvPolynomial
lemma rep_eval₂ {R : Type*} [CommSemiring R] {f : ℕ → R →+* ℂ} {g : R →+* ℂ}
    (hf : ∀ r, σ.Rep (fun n ↦ f n r) (g r)) (hx : ∀ i, σ.Rep (fun n ↦ x n i) (a i))
    (p : MvPolynomial ι R) :
    σ.Rep (fun n ↦ eval₂ (f n) (x n) p) (eval₂ g a p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [eval₂_C]
    exact hf r
  | add p q hp hq =>
    simp only [eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X]
    exact hp.mul (hx i)
lemma rep_aeval (hx : ∀ i, σ.Rep (fun n ↦ x n i) (a i)) (p : MvPolynomial ι qbar) :
    σ.Rep (fun n ↦ aeval (x n) p) (aeval a p) :=
  rep_eval₂ (f := fun _ ↦ algebraMap qbar ℂ) (g := algebraMap qbar ℂ)
    σ.rep_qbar hx p
end Scale
end Arith
end OAI.NumberTheory.Transcendence
end
end
end
section
section
noncomputable section
open Filter Asymptotics Real
namespace OAI.NumberTheory.Transcendence.ExpScale
open Arith
variable {ι K L F : Type*} (s : ExpScale ι)
variable [Field K] [CharZero K] [Field L] [CharZero L]
variable [FunLike F K L] [RingHomClass F K L]
public def HeightO (x : ι → K) : Prop :=
  (fun i => height (x i)) =O[↑s.U] s.B
public structure OfLight (E : IntermediateField ℚ K) (x : ι → K) : Prop where
  mem : ∀ i, x i ∈ E
  height : s.HeightO x
lemma isBigO_const {V : Type*} [Norm V] (v : V) : (fun _ => v) =O[↑s.U] s.B :=
  .of_bound' ((s.tendsto.eventually (eventually_ge_atTop ‖v‖)).mono fun _ hi =>
    hi.trans (le_abs_self _))
lemma isBigO_smaller {x y : ι → ℝ} (hy : y =O[↑s.U] s.B)
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) : x =O[↑s.U] s.B :=
  (isBigO_of_le _ fun i => by
    rw [Real.norm_of_nonneg (hx i)]
    exact (hxy i).trans (le_abs_self _)).trans hy
lemma HeightO.bound {s : ExpScale ι} {x : ι → K} (hx : s.HeightO x) :
    (fun i => Arith.height (x i)) =O[↑s.U] s.B := hx
lemma isBigO_B_iff {V : Type*} [Norm V] {x : ι → V} :
    x =O[↑s.U] s.B ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in s.U, ‖x i‖ ≤ c * s.B i := by
  refine ⟨?_, fun ⟨c, hc, h⟩ => .of_bound c (h.mono fun _ hi =>
    hi.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc.le))⟩
  intro h
  obtain ⟨c, hc, h⟩ := h.exists_pos
  refine ⟨c, hc, ?_⟩
  filter_upwards [h.bound, s.tendsto.eventually (eventually_ge_atTop 0)] with i hi hi'
  rwa [Real.norm_of_nonneg hi'] at hi
lemma heightO_iff {x : ι → K} :
    s.HeightO x ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in s.U, height (x i) ≤ c * s.B i := by
  simp only [HeightO, isBigO_B_iff, Real.norm_of_nonneg (height_nonneg _)]
lemma heightO_const (a : K) : s.HeightO fun _ => a :=
  s.isBigO_const _
lemma ofLight_const {E : IntermediateField ℚ K} {a : K} (ha : a ∈ E) :
    s.OfLight E fun _ => a :=
  ⟨fun _ => ha, s.heightO_const a⟩
lemma heightO_map (f : F) (x : ι → K) : s.HeightO (fun i => f (x i)) ↔ s.HeightO x := by
  simp only [HeightO, height_map]
lemma ofLight_iff (E : IntermediateField ℚ K) (x : ι → K) :
    s.OfLight E x ↔ ∃ y : ι → E, s.HeightO y ∧ (fun i => (y i : K)) = x := by
  constructor
  · intro h
    exact ⟨fun i => ⟨_, h.mem i⟩, (s.heightO_map E.val _).mp h.height, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun i => (y i).2, (s.heightO_map E.val _).mpr hy⟩
section Algebra
variable [Algebra.IsAlgebraic ℚ K] {s}
variable {x y : ι → K}
lemma HeightO.add (hx : s.HeightO x) (hy : s.HeightO y) :
    s.HeightO (fun i => x i + y i) :=
  s.isBigO_smaller ((s.isBigO_const (log 2)).add (hx.bound.add hy.bound))
    (fun _ => height_nonneg _) fun _ => height_add_le _ _
lemma HeightO.mul (hx : s.HeightO x) (hy : s.HeightO y) :
    s.HeightO (fun i => x i * y i) :=
  s.isBigO_smaller (hx.bound.add hy.bound) (fun _ => height_nonneg _) fun _ =>
    height_mul_le _ _
lemma HeightO.neg (hx : s.HeightO x) : s.HeightO (fun i => -x i) := by
  simpa only [HeightO, height_neg]
lemma HeightO.inv (hx : s.HeightO x) : s.HeightO (fun i => (x i)⁻¹) := by
  simpa only [HeightO, height_inv]
lemma affineHeightO {J : Type*} [Fintype J] {x : ι → J → K}
    (hx : ∀ j, s.HeightO fun i => x i j) :
    (fun i => affineHeight (x i)) =O[↑s.U] s.B := by
  refine s.isBigO_smaller (.sum (s := Finset.univ) (fun j _ => (hx j).bound))
    (fun _ => affineHeight_nonneg _) (fun i => ?_)
  simpa only [Finset.sum_apply] using affineHeight_le_sum (x i)
end Algebra
section Light
variable {s} {E : IntermediateField ℚ K} [Algebra.IsAlgebraic ℚ E] {x y : ι → K}
lemma OfLight.add (hx : s.OfLight E x) (hy : s.OfLight E y) :
    s.OfLight E (fun i => x i + y i) := by
  obtain ⟨_, hx', rfl⟩ := (s.ofLight_iff ..).mp hx
  obtain ⟨_, hy', rfl⟩ := (s.ofLight_iff ..).mp hy
  exact (s.ofLight_iff ..).mpr ⟨_, hx'.add hy', rfl⟩
lemma OfLight.mul (hx : s.OfLight E x) (hy : s.OfLight E y) :
    s.OfLight E (fun i => x i * y i) := by
  obtain ⟨_, hx', rfl⟩ := (s.ofLight_iff ..).mp hx
  obtain ⟨_, hy', rfl⟩ := (s.ofLight_iff ..).mp hy
  exact (s.ofLight_iff ..).mpr ⟨_, hx'.mul hy', rfl⟩
lemma OfLight.neg (hx : s.OfLight E x) :
    s.OfLight E (fun i => -x i) := by
  obtain ⟨_, hx', rfl⟩ := (s.ofLight_iff ..).mp hx
  exact (s.ofLight_iff ..).mpr ⟨_, hx'.neg, rfl⟩
lemma OfLight.inv (hx : s.OfLight E x) :
    s.OfLight E (fun i => (x i)⁻¹) := by
  obtain ⟨_, hx', rfl⟩ := (s.ofLight_iff ..).mp hx
  exact (s.ofLight_iff ..).mpr ⟨_, hx'.inv, rfl⟩
lemma OfLight.sub (hx : s.OfLight E x) (hy : s.OfLight E y) :
    s.OfLight E (fun i => x i - y i) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg
lemma ofLight_sum {J : Type*} {t : Finset J} {x : ι → J → K}
    (hx : ∀ j ∈ t, s.OfLight E fun i => x i j) :
    s.OfLight E fun i => ∑ j ∈ t, x i j := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using s.ofLight_const (zero_mem E)
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hx j (by simp)).add (ih (fun j' hj' => hx j' (Finset.mem_insert_of_mem hj')))
end Light
variable {s} in
lemma HeightO.mild [NumberField K] (f : K →+* ℂ) {x : ι → K} (hx : s.HeightO x) :
    s.Mild fun i => f (x i) := by
  obtain ⟨c, _, h⟩ := s.heightO_iff.mp hx
  refine ⟨(Module.finrank ℚ K : ℝ) * c, s.big_of_eventually (h.mono fun i hi =>
    (norm_map_le _ _).trans (exp_le_exp.mpr ?_))⟩
  rw [mul_assoc]
  refine mul_le_mul ?_ hi (height_nonneg _) (by positivity)
  rw [← jointDegree_const (ι := Unit)]
  exact_mod_cast jointDegree_le _
variable {s} {E : IntermediateField ℚ ℂ} [NumberField E] {x : ι → ℂ}
lemma OfLight.mild (hx : s.OfLight E x) : s.Mild x := by
  obtain ⟨y, hy, rfl⟩ := (s.ofLight_iff ..).mp hx
  exact hy.mild E.val.toRingHom
lemma OfLight.tiny_iff (hx : s.OfLight E x) :
    s.Tiny x ↔ ∀ᶠ i in s.U, x i = 0 := by
  rw [← not_iff_not, not_tiny_iff_inv, ← Ultrafilter.eventually_not]
  exact and_iff_left hx.inv.mild
end OAI.NumberTheory.Transcendence.ExpScale
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Filter Real Asymptotics
namespace Arith
lemma degree_map {K L F : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    [FunLike F K L] [RingHomClass F K L]
    (f : F) (x : K) :
    (minpoly ℚ (f x)).natDegree = (minpoly ℚ x).natDegree :=
  congrArg _ (minpoly.algHom_eq (RingHomClass.toRingHom f).toRatAlgHom
    (RingHomClass.toRingHom f).injective x)
lemma degree_subfield {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (x y : K) {z : K}
    (h : ∀ F : IntermediateField ℚ K, x ∈ F → y ∈ F → z ∈ F) :
    (minpoly ℚ z).natDegree ≤ (minpoly ℚ x).natDegree * (minpoly ℚ y).natDegree := by
  simp only [← jointDegree_const (ι := Unit)]
  refine le_trans ?_ (jointDegree_sumElim_le _ _)
  refine jointDegree_mono (Set.finite_range _) fun _ ↦ h _ ?_ ?_
  · exact mem_jointField (Sum.elim (fun _ : Unit ↦ x) (fun _ : Unit ↦ y)) (.inl ())
  · exact mem_jointField (Sum.elim (fun _ : Unit ↦ x) (fun _ : Unit ↦ y)) (.inr ())
end Arith
namespace ExpScale
open Arith
variable {ι : Type*} (s : ExpScale ι)
public structure Portable (x : ι → qbar) : Prop where
  height : s.HeightO x
  degree : ∃ d, ∀ i, (minpoly ℚ (x i)).natDegree ≤ d
lemma portable_const (a : qbar) : s.Portable (fun _ ↦ a) :=
  ⟨s.heightO_const a, _, fun _ ↦ le_rfl⟩
namespace Portable
variable {s} {x y z : ι → qbar}
private lemma binary (hx : s.Portable x) (hy : s.Portable y) (hz : s.HeightO z)
    (h : ∀ i (F : IntermediateField ℚ qbar), x i ∈ F → y i ∈ F → z i ∈ F) :
    s.Portable z := by
  obtain ⟨d, hd⟩ := hx.degree
  obtain ⟨e, he⟩ := hy.degree
  exact ⟨hz, d * e, fun i ↦ (degree_subfield _ _ (h i)).trans (Nat.mul_le_mul (hd i) (he i))⟩
lemma add (hx : s.Portable x) (hy : s.Portable y) : s.Portable (fun i ↦ x i + y i) :=
  hx.binary hy (hx.height.add hy.height) (fun _ _ ↦ add_mem)
lemma mul (hx : s.Portable x) (hy : s.Portable y) : s.Portable (fun i ↦ x i * y i) :=
  hx.binary hy (hx.height.mul hy.height) (fun _ _ ↦ mul_mem)
lemma neg (hx : s.Portable x) : s.Portable (fun i ↦ -x i) :=
  hx.binary hx hx.height.neg (fun _ _ h _ ↦ neg_mem h)
lemma inv (hx : s.Portable x) : s.Portable (fun i ↦ (x i)⁻¹) :=
  hx.binary hx hx.height.inv (fun _ _ h _ ↦ inv_mem h)
lemma map (hx : s.Portable x) (f : qbar →+* qbar) : s.Portable (fun i ↦ f (x i)) :=
  ⟨(s.heightO_map f x).mpr hx.height, by simpa only [degree_map] using hx.degree⟩
lemma mild (hx : s.Portable x) : s.Mild (fun i ↦ (x i : ℂ)) := by
  obtain ⟨d, hd⟩ := hx.degree
  obtain ⟨c, _, hc⟩ := s.heightO_iff.mp hx.height
  refine ⟨d * c, s.big_of_eventually ?_⟩
  filter_upwards [hc] with i hi
  refine (norm_map_le (algebraMap qbar ℂ) (x i)).trans (exp_le_exp.mpr ?_)
  rw [mul_assoc]
  exact mul_le_mul (by exact_mod_cast hd i) hi (height_nonneg _) (by positivity)
end Portable
public def portableAlg : Subalgebra qbar (ι → qbar) where
  carrier := {x | s.Portable x}
  algebraMap_mem' := s.portable_const
  add_mem' := Portable.add
  mul_mem' := Portable.mul
lemma mem_portableAlg {x : ι → qbar} : x ∈ s.portableAlg ↔ s.Portable x := Iff.rfl
public def portableSpec (i : ι) : s.portableAlg →ₐ[qbar] qbar :=
  (Pi.evalAlgHom _ _ i).comp s.portableAlg.val
lemma portableSpec_portable (x : s.portableAlg) :
    s.Portable (fun i ↦ s.portableSpec i x) := x.2
lemma portableSpec_ext {x y : s.portableAlg}
    (h : ∀ i, s.portableSpec i x = s.portableSpec i y) : x = y :=
  Subtype.ext (funext h)
public def portableToMild : s.portableAlg →ₐ[qbar] s.mildRing where
  toFun x := ⟨_, (s.portableSpec_portable x).mild⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl
lemma mildSpec_portable (x : s.portableAlg) (i : ι) :
    s.mildSpec i (s.portableToMild x) = s.portableSpec i x := rfl
lemma portable_bounds_finite {κ : Type*} [Finite κ] (x : κ → s.portableAlg) :
    (∃ d, ∀ i, jointDegree (fun j ↦ s.portableSpec i (x j)) ≤ d) ∧
      (fun i ↦ affineHeight (fun j ↦ s.portableSpec i (x j))) =O[↑s.U] s.B := by
  let := Fintype.ofFinite κ
  refine ⟨?_, affineHeightO (fun j ↦ (s.portableSpec_portable (x j)).height)⟩
  choose d hd using fun j ↦ (s.portableSpec_portable (x j)).degree
  exact ⟨∏ j, d j, fun i ↦ (jointDegree_le_prod _).trans
    (Finset.prod_le_prod' (fun j _ ↦ hd j i))⟩
lemma portable_bounds {κ : Type*} {x : κ → s.portableAlg}
    (hx : (Set.range x).Finite) :
    (∃ d, ∀ i, jointDegree (fun j ↦ s.portableSpec i (x j)) ≤ d) ∧
      (fun i ↦ affineHeight (fun j ↦ s.portableSpec i (x j))) =O[↑s.U] s.B := by
  have := hx.to_subtype
  obtain ⟨⟨d, hd⟩, hh⟩ := s.portable_bounds_finite (fun j : Set.range x ↦ j.1)
  let f := Set.rangeFactorization x
  have hr (i) := Set.finite_range (fun j : Set.range x ↦ s.portableSpec i j.1)
  have e (i : ι) : (fun j ↦ s.portableSpec i (x j)) =
      (fun j : Set.range x ↦ s.portableSpec i j.1) ∘ f := rfl
  simp_rw [e, Function.comp_def]
  exact ⟨⟨d, fun i ↦ (jointDegree_comp_le (hr i) f).trans (hd i)⟩,
    s.isBigO_smaller hh (fun _ ↦ affineHeight_nonneg _)
      (fun i ↦ affineHeight_comp_le (hr i) f)⟩
open Polynomial
lemma portable_root {x : ι → qbar} {p : Polynomial s.portableAlg}
    (hp : p.Monic) (h : ∀ i, (p.map (s.portableSpec i).toRingHom).IsRoot (x i)) :
    s.Portable x := by
  let q (i : ι) := p.map (s.portableSpec i).toRingHom
  have hq (i) : q i ≠ 0 := (hp.map _).ne_zero
  have hc (i) : (q i).coeff = fun j ↦ s.portableSpec i (p.coeff j) :=
    funext fun _ ↦ coeff_map ..
  obtain ⟨⟨d, hd⟩, hh⟩ := s.portable_bounds p.finite_range_coeff
  constructor
  · refine s.isBigO_smaller ((s.isBigO_const (log 2)).add hh)
      (fun _ ↦ height_nonneg _) (fun i ↦ ?_)
    rw [← hc]
    exact (height_root_le (hq i) (h i)).trans
      (add_le_add le_rfl (projectiveHeight_le_affineHeight _))
  · refine ⟨d * p.natDegree, fun i ↦ ?_⟩
    refine (minpoly_degree_root_le (hq i) (h i)).trans ?_
    rw [hc]
    exact Nat.mul_le_mul (hd i) ((hp.natDegree_map _).le)
public def Floating (x : ι → ℂ) : Prop :=
  s.HeightO x ∧ ∃ d, ∀ᶠ i in s.U, IsAlgebraic ℚ (x i) ∧ (minpoly ℚ (x i)).natDegree ≤ d
public def Moored (x : ι → ℂ) : Prop :=
  s.HeightO x ∧ ∃ F : IntermediateField ℚ ℂ, NumberField F ∧ ∀ᶠ i in s.U, x i ∈ F
variable {s} {x y : ι → ℂ}
lemma HeightO.congr' {K : Type*} [Field K] [CharZero K] {x y : ι → K}
    (hx : s.HeightO x) (h : x =ᶠ[↑s.U] y) : s.HeightO y :=
  hx.bound.congr' (h.fun_comp height) (EventuallyEq.refl _ _)
lemma Floating.congr' (hx : s.Floating x) (h : x =ᶠ[↑s.U] y) : s.Floating y := by
  obtain ⟨hx, d, hd⟩ := hx
  exact ⟨hx.congr' h, d, (hd.and h).mono (fun _ ⟨hx, he⟩ ↦ he ▸ hx)⟩
lemma Moored.congr' (hx : s.Moored x) (h : x =ᶠ[↑s.U] y) : s.Moored y := by
  obtain ⟨hx, F, hF, hd⟩ := hx
  exact ⟨hx.congr' h, F, hF, (hd.and h).mono (fun _ ⟨hx, he⟩ ↦ he ▸ hx)⟩
lemma Portable.floating {x : ι → qbar} (hx : s.Portable x) :
    s.Floating (fun i ↦ (x i : ℂ)) := by
  obtain ⟨d, hd⟩ := hx.degree
  exact ⟨(s.heightO_map qbar.val x).mpr hx.height,
    d, .of_forall fun i ↦ ⟨mem_algebraicClosure_iff.mp (x i).2, (degree_map qbar.val _).le.trans (hd i)⟩⟩
lemma Floating.portable (hx : s.Floating x) :
    ∃ y : ι → qbar, s.Portable y ∧ (fun i ↦ (y i : ℂ)) =ᶠ[↑s.U] x := by
  classical
  obtain ⟨hh, d, hd⟩ := hx
  let y (i) : qbar := if h : IsAlgebraic ℚ (x i) ∧ (minpoly ℚ (x i)).natDegree ≤ d
    then ⟨_, mem_algebraicClosure_iff.mpr h.1⟩ else 0
  have he : (fun i ↦ (y i : ℂ)) =ᶠ[↑s.U] x := hd.mono fun i h ↦ by simp [y, h]
  refine ⟨y, ⟨(s.heightO_map qbar.val y).mp (hh.congr' he.symm),
    max d (minpoly ℚ (0 : qbar)).natDegree, fun i ↦ ?_⟩, he⟩
  unfold y
  split
  · rename_i h
    rw [← degree_map qbar.val]
    exact h.2.trans (le_max_left ..)
  · exact le_max_right ..
lemma Floating.mild (hx : s.Floating x) : s.Mild x :=
  let ⟨_, h, he⟩ := hx.portable
  h.mild.congr' he
namespace Floating
lemma add (hx : s.Floating x) (hy : s.Floating y) : s.Floating (fun i ↦ x i + y i) :=
  let ⟨_, hx, he⟩ := hx.portable
  let ⟨_, hy, he'⟩ := hy.portable
  (hx.add hy).floating.congr' (he.add he')
lemma mul (hx : s.Floating x) (hy : s.Floating y) : s.Floating (fun i ↦ x i * y i) :=
  let ⟨_, hx, he⟩ := hx.portable
  let ⟨_, hy, he'⟩ := hy.portable
  (hx.mul hy).floating.congr' (he.mul he')
lemma neg (hx : s.Floating x) : s.Floating (fun i ↦ -x i) :=
  let ⟨_, hx, he⟩ := hx.portable
  hx.neg.floating.congr' he.neg
lemma inv (hx : s.Floating x) : s.Floating (fun i ↦ (x i)⁻¹) :=
  let ⟨_, hx, he⟩ := hx.portable
  hx.inv.floating.congr' he.inv
lemma map (hx : s.Floating x) (f : ℂ →+* ℂ) : s.Floating (fun i ↦ f (x i)) :=
  let ⟨d, hd⟩ := hx.2
  ⟨(s.heightO_map f x).mpr hx.1, d, hd.mono fun _ h ↦
    ⟨h.1.algHom f.toRatAlgHom, (degree_map f _).le.trans h.2⟩⟩
lemma tiny_iff (hx : s.Floating x) :
    s.Tiny x ↔ ∀ᶠ i in s.U, x i = 0 := by
  rw [← not_iff_not, not_tiny_iff_inv, ← Ultrafilter.eventually_not]
  exact and_iff_left hx.inv.mild
end Floating
lemma OfLight.moored {F : IntermediateField ℚ ℂ} [NumberField F] (hx : s.OfLight F x) :
    s.Moored x :=
  ⟨hx.height, F, inferInstance, .of_forall hx.mem⟩
lemma HeightO.ofLight {F : IntermediateField ℚ ℂ} (hx : s.HeightO x)
    (h : ∀ᶠ i in s.U, x i ∈ F) :
    ∃ y, s.OfLight F y ∧ y =ᶠ[↑s.U] x := by
  classical
  let y (i) := if x i ∈ F then x i else 0
  have he : y =ᶠ[↑s.U] x := h.mono fun _ hi ↦ if_pos hi
  refine ⟨y, ⟨fun i ↦ ?_, hx.congr' he.symm⟩, he⟩
  unfold y
  split
  · assumption
  · exact zero_mem _
lemma moored_const (s : ExpScale ι) (a : qbar) : s.Moored (fun _ ↦ (a : ℂ)) := by
  let F := IntermediateField.adjoin ℚ {(a : ℂ)}
  have : FiniteDimensional ℚ F :=
    IntermediateField.adjoin.finiteDimensional (mem_algebraicClosure_iff'.mp a.2)
  have : NumberField F := NumberField.of_module_finite ℚ _
  exact (s.ofLight_const (E := F) (IntermediateField.mem_adjoin_simple_self ℚ (a : ℂ))).moored
namespace Moored
lemma floating (hx : s.Moored x) : s.Floating x := by
  obtain ⟨hx, F, hF, h⟩ := hx
  refine ⟨hx, Module.finrank ℚ F, h.mono fun i hi ↦ ?_⟩
  have ha := mem_algebraicClosure_iff.mp (nf_le_qbar F hi)
  rw [← jointDegree_const_of_isAlgebraic (ι := Unit) ha]
  exact ⟨ha, jointDegree_le_of_mem F (fun _ ↦ hi)⟩
private lemma binary (hx : s.Moored x) (hy : s.Moored y) {z : ι → ℂ}
    (hz : s.Floating z)
    (h : ∀ i (F : IntermediateField ℚ ℂ), x i ∈ F → y i ∈ F → z i ∈ F) :
    s.Moored z := by
  obtain ⟨F, hF, hx⟩ := hx.2
  obtain ⟨G, hG, hy⟩ := hy.2
  have hf : F ≤ F ⊔ G := le_sup_left
  have hg : G ≤ F ⊔ G := le_sup_right
  exact ⟨hz.1, F ⊔ G, inferInstance, (hx.and hy).mono fun _ hi ↦
    h _ _ (hf hi.1) (hg hi.2)⟩
lemma add (hx : s.Moored x) (hy : s.Moored y) : s.Moored (fun i ↦ x i + y i) :=
  hx.binary hy (hx.floating.add hy.floating) (fun _ _ ↦ add_mem)
lemma mul (hx : s.Moored x) (hy : s.Moored y) : s.Moored (fun i ↦ x i * y i) :=
  hx.binary hy (hx.floating.mul hy.floating) (fun _ _ ↦ mul_mem)
lemma neg (hx : s.Moored x) : s.Moored (fun i ↦ -x i) :=
  hx.binary hx hx.floating.neg (fun _ _ h _ ↦ neg_mem h)
lemma inv (hx : s.Moored x) : s.Moored (fun i ↦ (x i)⁻¹) :=
  hx.binary hx hx.floating.inv (fun _ _ h _ ↦ inv_mem h)
lemma map (hx : s.Moored x) (f : ℂ →+* ℂ) : s.Moored (fun i ↦ f (x i)) :=
  let ⟨F, _hF, h⟩ := hx.2
  ⟨(s.heightO_map f _).mpr hx.1, F.map f.toRatAlgHom, inferInstance,
    h.mono fun _ hi ↦ ⟨_, hi, rfl⟩⟩
end Moored
end ExpScale
namespace Arith
variable (u : Ultrafilter ℕ) {h : ℕ → ℕ} (t : Tendsto h u atTop) {x : ℕ → ℂ}
lemma floating_natScale :
    (natScale u t).Floating x ↔ ScaleLight' h u x := by
  rw [ExpScale.Floating, ExpScale.heightO_iff]
  constructor
  · rintro ⟨⟨c, hc, h⟩, d, hd⟩
    exact ⟨d, c, hc, (hd.and h).mono (fun _ ⟨⟨ha, hd⟩, hh⟩ ↦ ⟨ha, hd, hh⟩)⟩
  · rintro ⟨d, c, hc, h⟩
    exact ⟨⟨c, hc, h.mono fun _ h ↦ h.2.2⟩, d, h.mono fun _ h ↦ ⟨h.1, h.2.1⟩⟩
lemma moored_natScale :
    (natScale u t).Moored x ↔ ScaleLight h u x := by
  rw [ExpScale.Moored, ExpScale.heightO_iff]
  constructor
  · rintro ⟨⟨c, hc, h⟩, F, hF, hd⟩
    exact ⟨F, hF, c, hc, hd.and h⟩
  · rintro ⟨F, hF, c, hc, h⟩
    exact ⟨⟨c, hc, h.mono fun _ h ↦ h.2⟩, F, hF, h.mono fun _ h ↦ h.1⟩
end Arith
end OAI.NumberTheory.Transcendence
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scale
open Real Filter
variable (σ : Scale) {x y : ℕ → ℂ}
lemma floating_iff : σ.s.Floating x ↔ σ.Light' x := floating_natScale ..
lemma moored_iff : σ.s.Moored x ↔ σ.Light x := moored_natScale ..
lemma light_qbar (a : qbar) : σ.Light (fun _ ↦ a) :=
  σ.moored_iff.mp (σ.s.moored_const a)
lemma light_zero : σ.Light (fun _ ↦ 0) := σ.light_qbar 0
lemma light_one : σ.Light (fun _ ↦ 1) := σ.light_qbar 1
variable {σ}
lemma Light'.floating (hx : σ.Light' x) : σ.s.Floating x := σ.floating_iff.mpr hx
lemma Light.moored (hx : σ.Light x) : σ.s.Moored x := σ.moored_iff.mpr hx
lemma Light.light' (hx : σ.Light x) : σ.Light' x := σ.floating_iff.mp hx.moored.floating
lemma Light'.moderate (hx : σ.Light' x) : σ.Moderate x := σ.mild_iff.mp hx.floating.mild
lemma Light.moderate (hx : σ.Light x) : σ.Moderate x := hx.light'.moderate
namespace Light
lemma height (hx : σ.Light x) : σ.s.HeightO x := hx.moored.1
lemma add (hx : σ.Light x) (hy : σ.Light y) : σ.Light (fun i ↦ x i + y i) :=
  σ.moored_iff.mp (hx.moored.add hy.moored)
lemma mul (hx : σ.Light x) (hy : σ.Light y) : σ.Light (fun i ↦ x i * y i) :=
  σ.moored_iff.mp (hx.moored.mul hy.moored)
lemma neg (hx : σ.Light x) : σ.Light (fun i ↦ -x i) :=
  σ.moored_iff.mp hx.moored.neg
lemma sub (hx : σ.Light x) (hy : σ.Light y) : σ.Light (fun i ↦ x i - y i) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg
lemma inv (hx : σ.Light x) : σ.Light (fun i ↦ (x i)⁻¹) :=
  σ.moored_iff.mp hx.moored.inv
lemma map (hx : σ.Light x) (f : ℂ →+* ℂ) : σ.Light (fun i ↦ f (x i)) :=
  σ.moored_iff.mp (hx.moored.map f)
lemma star (hx : σ.Light x) : σ.Light (fun i ↦ star (x i)) :=
  hx.map (starRingEnd ℂ)
lemma congr' (hx : σ.Light x) (h : x =ᶠ[↑σ.ultra] y) : σ.Light y :=
  σ.moored_iff.mp (hx.moored.congr' h)
end Light
namespace Light'
lemma height (hx : σ.Light' x) : σ.s.HeightO x := hx.floating.1
lemma add (hx : σ.Light' x) (hy : σ.Light' y) : σ.Light' (fun i ↦ x i + y i) :=
  σ.floating_iff.mp (hx.floating.add hy.floating)
lemma mul (hx : σ.Light' x) (hy : σ.Light' y) : σ.Light' (fun i ↦ x i * y i) :=
  σ.floating_iff.mp (hx.floating.mul hy.floating)
lemma neg (hx : σ.Light' x) : σ.Light' (fun i ↦ -x i) :=
  σ.floating_iff.mp hx.floating.neg
lemma sub (hx : σ.Light' x) (hy : σ.Light' y) : σ.Light' (fun i ↦ x i - y i) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg
lemma inv (hx : σ.Light' x) : σ.Light' (fun i ↦ (x i)⁻¹) :=
  σ.floating_iff.mp hx.floating.inv
lemma map (hx : σ.Light' x) (f : ℂ →+* ℂ) : σ.Light' (fun i ↦ f (x i)) :=
  σ.floating_iff.mp (hx.floating.map f)
lemma star (hx : σ.Light' x) : σ.Light' (fun i ↦ star (x i)) :=
  hx.map (starRingEnd ℂ)
lemma congr' (hx : σ.Light' x) (h : x =ᶠ[↑σ.ultra] y) : σ.Light' y :=
  σ.floating_iff.mp (hx.floating.congr' h)
end Light'
variable {a b : ℂ}
lemma Light'.negligible_iff (hx : σ.Light' x) :
    σ.Negligible x ↔ ∀ᶠ i in σ.ultra, x i = 0 :=
  σ.tiny_iff.symm.trans hx.floating.tiny_iff
lemma Rep.eq_light' (hx : σ.Rep x a) (hy : σ.Rep y b)
    (hx' : σ.Light' x) (hy' : σ.Light' y) :
    a = b ↔ x =ᶠ[↑σ.ultra] y := by
  rw [hx.eq_iff hy, (hx'.sub hy').negligible_iff]
  simp only [sub_eq_zero]
  rfl
lemma Rep.eq_light (hx : σ.Rep x a) (hy : σ.Rep y b)
    (hx' : σ.Light x) (hy' : σ.Light y) :
    a = b ↔ x =ᶠ[↑σ.ultra] y :=
  hx.eq_light' hy hx'.light' hy'.light'
lemma mem_S : a ∈ σ.S ↔ ∃ x, σ.Light x ∧ σ.Rep x a :=
  σ.S_spec _
lemma mem_S' : a ∈ σ.S' ↔ ∃ x, σ.Light' x ∧ σ.Rep x a :=
  σ.S'_spec _
lemma S_le (σ : Scale) : σ.S ≤ σ.S' := by
  intro a ha
  obtain ⟨x, hx, hxa⟩ := mem_S.mp ha
  exact mem_S'.mpr ⟨_, hx.light', hxa⟩
lemma conj_mem_S (h : a ∈ σ.S) : σ.conj a ∈ σ.S :=
  let ⟨_, hx, hxa⟩ := mem_S.mp h
  mem_S.mpr ⟨_, hx.star, hxa.star⟩
lemma conj_mem_S' (h : a ∈ σ.S') : σ.conj a ∈ σ.S' :=
  let ⟨_, hx, hxa⟩ := mem_S'.mp h
  mem_S'.mpr ⟨_, hx.star, hxa.star⟩
variable (σ)
lemma light'_portable (x : σ.s.portableAlg) :
    σ.Light' (fun i ↦ σ.s.portableSpec i x) :=
  σ.floating_iff.mp (σ.s.portableSpec_portable x).floating
public def portableResidue : σ.s.portableAlg →ₐ[qbar] σ.S' :=
  (σ.residue.comp σ.s.portableToMild).codRestrict σ.S'.toSubalgebra fun x ↦
    mem_S'.mpr ⟨_, σ.light'_portable x, σ.rep_residue (σ.s.portableToMild x)⟩
lemma rep_portable (x : σ.s.portableAlg) :
    σ.Rep (fun i ↦ σ.s.portableSpec i x) (σ.portableResidue x) :=
  σ.rep_residue (σ.s.portableToMild x)
lemma portable_surjective : Function.Surjective σ.portableResidue := by
  intro a
  obtain ⟨x, hx, hxa⟩ := mem_S'.mp a.2
  obtain ⟨y, hy, he⟩ := hx.floating.portable
  exact ⟨⟨y, hy⟩, Subtype.ext ((σ.rep_portable ⟨y, hy⟩).eq_of_eq hxa he)⟩
lemma portable_zero (x : σ.s.portableAlg) :
    σ.portableResidue x = 0 ↔ ∀ᶠ i in σ.ultra, σ.s.portableSpec i x = 0 := by
  rw [Subtype.ext_iff, IntermediateField.coe_zero, (σ.rep_portable x).eq_zero,
    (σ.light'_portable x).negligible_iff]
  simp
variable (K : IntermediateField ℚ ℂ)
public def Sover : IntermediateField ℚ ℂ where
  carrier := {a | ∃ x, σ.Light x ∧ σ.Rep x a ∧ ∀ᶠ i in σ.ultra, x i ∈ K}
  add_mem' := by
    rintro _ _ ⟨x, hx, hxa, h⟩ ⟨y, hy, hyb, h'⟩
    exact ⟨_, hx.add hy, hxa.add hyb, (h.and h').mono fun _ hi ↦ add_mem hi.1 hi.2⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, hxa, h⟩ ⟨y, hy, hyb, h'⟩
    exact ⟨_, hx.mul hy, hxa.mul hyb, (h.and h').mono fun _ hi ↦ mul_mem hi.1 hi.2⟩
  inv_mem' := by
    rintro _ ⟨x, hx, hxa, h⟩
    exact ⟨_, hx.inv, hxa.inv' hx.inv.moderate, h.mono fun _ ↦ inv_mem⟩
  algebraMap_mem' r :=
    ⟨_, σ.light_qbar ⟨_, qbar.algebraMap_mem r⟩, σ.rep_qbar _, .of_forall fun _ ↦ K.algebraMap_mem r⟩
variable {σ K}
lemma mem_Sover :
    a ∈ σ.Sover K ↔ ∃ x, σ.Light x ∧ σ.Rep x a ∧ ∀ᶠ i in σ.ultra, x i ∈ K :=
  Iff.rfl
lemma Sover_subset (h : a ∈ σ.Sover K) : a ∈ σ.S :=
  let ⟨_, hx, hxa, _⟩ := mem_Sover.mp h
  mem_S.mpr ⟨_, hx, hxa⟩
lemma Sover_mono (σ : Scale) : Monotone σ.Sover :=
  fun _ _ h _ ha ↦
    let ⟨_, hx, hxa, hK⟩ := mem_Sover.mp ha
    mem_Sover.mpr ⟨_, hx, hxa, hK.mono fun _ ha ↦ h ha⟩
lemma S_over (h : a ∈ σ.S) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ a ∈ σ.Sover K :=
  let ⟨_, hx, hxa⟩ := mem_S.mp h
  let ⟨K, hK, h⟩ := hx.moored.2
  ⟨K, hK, mem_Sover.mpr ⟨_, hx, hxa, h⟩⟩
lemma finite_over {t : Set ℂ} (ht : t.Finite) (h : ∀ a ∈ t, a ∈ σ.S) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ ∀ a ∈ t, a ∈ σ.Sover K := by
  induction t, ht using Set.Finite.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp⟩
  | @insert a t _ _ ih =>
    obtain ⟨K, _, hK⟩ := ih fun b hb ↦ h b (Set.mem_insert_of_mem a hb)
    obtain ⟨L, _, hL⟩ := S_over (h a (Set.mem_insert a t))
    refine ⟨K ⊔ L, inferInstance, ?_⟩
    rintro b (rfl | hb)
    · exact σ.Sover_mono le_sup_right hL
    · exact σ.Sover_mono le_sup_left (hK b hb)
lemma Rep.mem_Sover_iff (hx : σ.Rep x a) (hx' : σ.Light x) :
    a ∈ σ.Sover K ↔ ∀ᶠ i in σ.ultra, x i ∈ K := by
  refine ⟨?_, fun h ↦ mem_Sover.mpr ⟨_, hx', hx, h⟩⟩
  intro h
  obtain ⟨y, hy', hy, h⟩ := mem_Sover.mp h
  filter_upwards [h, (hx.eq_light hy hx' hy').mp rfl] with i hi he
  rwa [he]
lemma light_ofLight [NumberField K] (hx : σ.s.OfLight K x) : σ.Light x :=
  σ.moored_iff.mp hx.moored
lemma mem_Sover_ofLight [NumberField K] :
    a ∈ σ.Sover K ↔ ∃ x, σ.s.OfLight K x ∧ σ.Rep x a := by
  constructor
  · intro h
    obtain ⟨x, hx, hxa, h⟩ := mem_Sover.mp h
    obtain ⟨y, hy, he⟩ := hx.height.ofLight h
    exact ⟨_, hy, hxa.congr' he.symm⟩
  · rintro ⟨x, hx, hxa⟩
    exact mem_Sover.mpr ⟨_, light_ofLight hx, hxa, .of_forall hx.mem⟩
lemma ι_mem_Sover (σ : Scale) [NumberField K] (ha : a ∈ K) : σ.ι a ∈ σ.Sover K :=
  mem_Sover_ofLight.mpr ⟨_, σ.s.ofLight_const ha, σ.rep_const a⟩
variable (σ K)
lemma light_floor (t : ℝ) : σ.Light (fun i ↦ (⌊t * σ.h i⌋ : ℂ)) := by
  refine ⟨⊥, inferInstance, |t| + 1, by positivity, .of_forall fun i ↦ ⟨intCast_mem _ _, ?_⟩⟩
  rw [height_intCast, log_le_iff_le_exp (by positivity), Int.norm_eq_abs]
  refine le_trans (max_le (by simp only [le_add_iff_nonneg_left]; positivity) ?_)
    (add_one_le_exp _)
  have h : |t * σ.h i| = |t| * σ.h i := by simp
  rw [abs_le]
  constructor
  · linarith [Int.lt_floor_add_one (t * σ.h i), neg_le_abs (t * σ.h i)]
  · linarith [Int.floor_le (t * σ.h i), le_abs_self (t * σ.h i)]
public instance : Uncountable (σ.Sover K) := by
  let f (t : ℝ) : σ.Sover K := ⟨_, mem_Sover.mpr
    ⟨_, σ.light_floor t, (σ.light_floor t).moderate.rep, .of_forall fun _ ↦ intCast_mem _ _⟩⟩
  suffices ∀ x y : ℝ, f x = f y → x ≤ y from
    Function.Injective.uncountable (f := f)
      fun x y h ↦ le_antisymm (this x y h) (this y x h.symm)
  intro x y h
  have he := ((σ.light_floor x).moderate.rep.eq_light (σ.light_floor y).moderate.rep
    (σ.light_floor x) (σ.light_floor y)).mp (congrArg Subtype.val h)
  by_contra! hlt
  have hl : ∀ᶠ i in σ.ultra, 1 ≤ (x - y) * σ.h i :=
    (σ.s.tendsto.const_mul_atTop (sub_pos.mpr hlt)).eventually (eventually_ge_atTop 1)
  obtain ⟨i, hi, hl⟩ := (he.and hl).exists
  have hx := Int.lt_floor_add_one (x * σ.h i)
  rw [Int.cast_injective hi] at hx
  linarith [Int.floor_le (y * σ.h i)]
public instance : Uncountable σ.S :=
  Function.Injective.uncountable (f := fun x : σ.Sover ⊥ ↦
    (⟨x, Sover_subset x.2⟩ : σ.S)) fun _ _ h ↦ Subtype.ext (congrArg (fun y : σ.S ↦ y.1) h)
public instance : Uncountable σ.S' :=
  (IntermediateField.inclusion σ.S_le).injective.uncountable
end OAI.NumberTheory.Transcendence.Arith.Scale
end
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set Topology TopologicalSpace
noncomputable local instance (priority := high) _lhinst_d60f_zariski_1 : (X : Type) → [OAI.NumberTheory.Transcendence.Groups.Preaffine X] → TopologicalSpace.{0} X := @_root_.OAI.NumberTheory.Transcendence.Groups.zariski
variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable {s t u : Set X} {x : X}
public instance : IsReduced (coords X) := by
  constructor
  rintro f ⟨n, hn⟩
  refine Subtype.ext (funext fun x => ?_)
  change point x f = 0
  exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow, hn, map_zero]⟩
public def coordsRestrict (s : Set X) : coords X →ₐ[ℂ] coords s := regular_subtype_val.pull
@[simp] theorem coordsRestrict_apply (f : coords X) (x : s) :
    (coordsRestrict s f).val x = f.val x.val := rfl
theorem coordsRestrict_surjective (s : Set X) : Function.Surjective (coordsRestrict s) :=
  zInducing_subtype_val.surjective_pull
public def vanishingIdeal (s : Set X) : Ideal (coords X) := RingHom.ker (coordsRestrict s)
theorem mem_vanishingIdeal {f : coords X} :
    f ∈ vanishingIdeal s ↔ ∀ x ∈ s, f.val x = 0 :=
  ⟨fun h x hx => congrFun (congrArg Subtype.val (show coordsRestrict s f = 0 from h)) ⟨x, hx⟩,
    fun h => Subtype.ext (funext fun x => h x.val x.prop)⟩
theorem vanishingIdeal_anti (h : s ⊆ t) : vanishingIdeal t ≤ vanishingIdeal s :=
  fun _ hf => mem_vanishingIdeal.mpr fun x hx => mem_vanishingIdeal.mp hf x (h hx)
theorem isRadical_vanishingIdeal (s : Set X) : (vanishingIdeal s).IsRadical :=
  Ideal.isRadical_bot.comap (coordsRestrict s)
theorem vanishingIdeal_singleton (x : X) :
    vanishingIdeal {x} = RingHom.ker (point x) := by
  ext
  simp [mem_vanishingIdeal, RingHom.mem_ker]
@[simp] theorem vanishingIdeal_univ : vanishingIdeal (univ : Set X) = ⊥ :=
  eq_bot_iff.mpr fun _ hf =>
    Subtype.ext (funext fun x => mem_vanishingIdeal.mp hf x (mem_univ _))
@[simp] theorem vanishingIdeal_eq_top_iff : vanishingIdeal s = ⊤ ↔ s = ∅ := by
  rw [Ideal.eq_top_iff_one, mem_vanishingIdeal, eq_empty_iff_forall_notMem]
  simp
@[simp] theorem vanishingIdeal_empty : vanishingIdeal (∅ : Set X) = ⊤ :=
  vanishingIdeal_eq_top_iff.mpr rfl
theorem vanishingIdeal_union :
    vanishingIdeal (s ∪ t) = vanishingIdeal s ⊓ vanishingIdeal t := by
  ext
  simp [or_imp, forall_and, mem_vanishingIdeal]
@[simp] theorem vanishingIdeal_zClosure : vanishingIdeal (zClosure s) = vanishingIdeal s :=
  le_antisymm (vanishingIdeal_anti subset_zClosure) fun f hf =>
    mem_vanishingIdeal.mpr fun _ hx => mem_zClosure_iff.mp hx f (mem_vanishingIdeal.mp hf)
theorem Regular.vanishingIdeal_image {f : X → Y} (hf : Regular f) (s : Set X) :
    vanishingIdeal (f '' s) = (vanishingIdeal s).comap hf.pull := by
  ext
  simp [mem_vanishingIdeal]
theorem Regular.vanishingIdeal_range {f : X → Y} (hf : Regular f) :
    vanishingIdeal (range f) = RingHom.ker hf.pull := by
  rw [← image_univ, hf.vanishingIdeal_image, vanishingIdeal_univ]
  rfl
public def quotientVanishingIdealEquiv (s : Set X) :
    ((coords X) ⧸ vanishingIdeal s) ≃ₐ[ℂ] coords s :=
  Ideal.quotientKerAlgEquivOfSurjective (coordsRestrict_surjective s)
@[simp] theorem quotientVanishingIdealEquiv_mk (s : Set X) (f : coords X) :
    quotientVanishingIdealEquiv s (Ideal.Quotient.mk _ f) = coordsRestrict s f :=
  rfl
public def zeroLocus (I : Ideal (coords X)) : Set X := {x | ∀ f ∈ I, f.val x = 0}
variable {I J : Ideal (coords X)}
theorem mem_zeroLocus : x ∈ zeroLocus I ↔ ∀ f ∈ I, f.val x = 0 := .rfl
theorem mem_zeroLocus_iff : x ∈ zeroLocus I ↔ I ≤ RingHom.ker (point x) := .rfl
theorem zClosed_zeroLocus : ZClosed (zeroLocus I) :=
  zClosed_setOf_forall fun f => zClosed_setOf_forall fun _ => zClosed_coord_eq_zero f
public instance [Affine X] (I : Ideal (coords X)) : Affine (zeroLocus I) :=
  zClosed_zeroLocus.affine
theorem zeroLocus_anti (h : I ≤ J) : zeroLocus J ⊆ zeroLocus I :=
  fun _ hx f hf => hx f (h hf)
theorem le_vanishingIdeal_iff : I ≤ vanishingIdeal s ↔ s ⊆ zeroLocus I :=
  ⟨fun h x hx _ hf => mem_vanishingIdeal.mp (h hf) x hx,
    fun h f hf => mem_vanishingIdeal.mpr fun _ hx => h hx f hf⟩
@[simp] theorem zeroLocus_vanishingIdeal : zeroLocus (vanishingIdeal s) = zClosure s := by
  ext
  simp only [mem_zeroLocus, mem_vanishingIdeal, mem_zClosure_iff]
theorem vanishingIdeal_le_iff : vanishingIdeal s ≤ vanishingIdeal t ↔ t ⊆ zClosure s := by
  rw [le_vanishingIdeal_iff, zeroLocus_vanishingIdeal]
@[simp] theorem zeroLocus_bot : zeroLocus (⊥ : Ideal (coords X)) = univ :=
  eq_univ_of_forall fun _ => mem_zeroLocus_iff.mpr bot_le
@[simp] theorem zeroLocus_top : zeroLocus (⊤ : Ideal (coords X)) = ∅ := by
  rw [← vanishingIdeal_empty, zeroLocus_vanishingIdeal, zClosure_empty]
theorem vanishingIdeal_eq_bot_iff : vanishingIdeal s = ⊥ ↔ zClosure s = univ := by
  rw [eq_bot_iff, ← vanishingIdeal_univ, vanishingIdeal_le_iff, univ_subset_iff]
theorem zeroLocus_sup : zeroLocus (I ⊔ J) = zeroLocus I ∩ zeroLocus J := by
  ext
  simp [mem_zeroLocus_iff]
@[simp] theorem zeroLocus_radical : zeroLocus I.radical = zeroLocus I :=
  Subset.antisymm (zeroLocus_anti Ideal.le_radical)
    (le_vanishingIdeal_iff.mp ((Ideal.radical_mono (le_vanishingIdeal_iff.mpr (Subset.refl _))).trans
      (le_of_eq (isRadical_vanishingIdeal _).radical)))
theorem zeroLocus_span (S : Set (coords X)) :
    zeroLocus (Ideal.span S) = {x | ∀ f ∈ S, f.val x = 0} :=
  Set.ext fun _ => mem_zeroLocus_iff.trans Ideal.span_le
theorem Regular.zeroLocus_map {f : Y → X} (hf : Regular f) (I : Ideal (coords X)) :
    zeroLocus (I.map hf.pull) = f ⁻¹' zeroLocus I :=
  Set.ext fun _ => mem_zeroLocus_iff.trans Ideal.map_le_iff_le_comap
theorem ZClosed.vanishingIdeal_lt (hs : ZClosed s) (h : s ⊂ t) :
    vanishingIdeal t < vanishingIdeal s :=
  lt_of_le_not_ge (vanishingIdeal_anti h.1) (by
    rw [vanishingIdeal_le_iff, hs.zClosure_eq]
    exact h.2)
public instance [ZFiniteType X] : NoetherianSpace X :=
  ((noetherianSpace_TFAE X).out 0 1).mpr <|
    StrictAnti.wellFoundedLT (f := fun s : Closeds X => vanishingIdeal (s : Set X))
      (fun s _ h => ZClosed.vanishingIdeal_lt s.isClosed h)
section
variable [ZFiniteType X]
theorem isCompact_zariski (s : Set X) : IsCompact s :=
  noetherianSpace_iff_isCompact.mp inferInstance s
theorem ZClosed.induction {P : Set X → Prop} (hs : ZClosed s)
    (step : ∀ s, ZClosed s → (∀ t, ZClosed t → t ⊂ s → P t) → P s) :
    P s := by
  let S : Closeds X := ⟨s, hs⟩
  exact wellFounded_lt.induction (C := fun s : Closeds X => P s) S fun t ih =>
    step t t.isClosed (fun u hu => ih ⟨u, hu⟩)
theorem exists_minimal_zClosed {ι : Sort*} [Nonempty ι] {f : ι → Set X}
    (hf : ∀ i, ZClosed (f i)) :
    ∃ i, ∀ j, f j ⊆ f i → f i ⊆ f j := by
  let g (i : ι) : Closeds X := ⟨f i, hf i⟩
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := wellFounded_lt.has_min (range g) (range_nonempty g)
  exact ⟨i, fun j hj => of_not_not fun hj' => h (g j) (mem_range_self j) ⟨hj, hj'⟩⟩
theorem exists_least_zClosed {ι : Sort*} [Nonempty ι] {f : ι → Set X}
    (hf : ∀ i, ZClosed (f i)) (h : Directed (· ⊇ ·) f) :
    ∃ i, ∀ j, f i ⊆ f j := by
  obtain ⟨i, hi⟩ := exists_minimal_zClosed hf
  refine ⟨i, fun j => ?_⟩
  obtain ⟨k, hk, hk'⟩ := h i j
  exact (hi k hk).trans hk'
theorem exists_finite_iInter_zClosed {ι : Type*} {f : ι → Set X}
    (hf : ∀ i, ZClosed (f i)) :
    ∃ t : Finset ι, (⋂ i ∈ t, f i) = ⋂ i, f i := by
  obtain ⟨t, ht⟩ := (isCompact_zariski (⋂ i, f i)ᶜ).elim_finite_subfamily_closed f hf
    (Set.disjoint_iff_inter_eq_empty.mp disjoint_compl_left)
  refine ⟨t, Subset.antisymm ?_ (subset_iInter₂ fun i _ => iInter_subset f i)⟩
  intro x hx
  by_contra hx'
  exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr ht) hx' hx
theorem ZClosed.finite_equations (hs : ZClosed s) :
    ∃ t : Finset (coords X), s = {x | ∀ f ∈ t, f.val x = 0} := by
  obtain ⟨t, ht⟩ := Ideal.fg_of_isNoetherianRing (vanishingIdeal s)
  change Ideal.span (t : Set (coords X)) = vanishingIdeal s at ht
  refine ⟨t, (hs.zClosure_eq).symm.trans ?_⟩
  rw [← zeroLocus_vanishingIdeal, ← ht, zeroLocus_span]
  rfl
end
theorem ZConnected.isConnected (h : ZConnected s) : IsConnected s := h
theorem ZConnected.nonempty (h : ZConnected s) : s.Nonempty := h.isConnected.nonempty
theorem ZConnected.image (h : ZConnected s) {f : X → Y} (hf : Regular f) :
    ZConnected (f '' s) :=
  h.isConnected.image f hf.continuous.continuousOn
theorem ZConnected.zClosure (h : ZConnected s) : ZConnected (zClosure s) :=
  h.isConnected.closure
theorem ZInducing.zConnected_image {f : X → Y} (hf : ZInducing f) :
    ZConnected (f '' s) ↔ ZConnected s :=
  ⟨fun h => ⟨image_nonempty.mp h.nonempty,
      hf.isInducing.isPreconnected_image.mp h.isConnected.isPreconnected⟩,
    fun h => h.image hf.regular⟩
theorem ZConnected.prod {t : Set Y} (hs : ZConnected s) (ht : ZConnected t) :
    ZConnected (s ×ˢ t) := by
  refine ⟨hs.nonempty.prod ht.nonempty, isPreconnected_of_forall_pair ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩
  refine ⟨(fun a => (a, y)) '' s ∪ (fun b => (x', b)) '' t, ?_,
    Or.inl ⟨_, hx, rfl⟩, Or.inr ⟨_, hy', rfl⟩, ?_⟩
  · exact union_subset (image_subset_iff.mpr fun _ ha => ⟨ha, hy⟩)
      (image_subset_iff.mpr fun _ hb => ⟨hx', hb⟩)
  · refine IsPreconnected.union (x', y) ⟨_, hx', rfl⟩ ⟨_, hy, rfl⟩ ?_ ?_
    · exact (hs.image (regular_id'.prodMk regular_const)).isConnected.isPreconnected
    · exact (ht.image (regular_const.prodMk regular_id')).isConnected.isPreconnected
theorem ZIrreducible.isIrreducible (h : ZIrreducible s) : IsIrreducible s := h
theorem ZIrreducible.nonempty (h : ZIrreducible s) : s.Nonempty := h.isIrreducible.nonempty
theorem ZIrreducible.zConnected (h : ZIrreducible s) : ZConnected s :=
  h.isIrreducible.isConnected
theorem ZIrreducible.image (h : ZIrreducible s) {f : X → Y} (hf : Regular f) :
    ZIrreducible (f '' s) :=
  h.isIrreducible.image f hf.continuous.continuousOn
@[simp] theorem zIrreducible_zClosure_iff :
    ZIrreducible (zClosure s) ↔ ZIrreducible s :=
  isIrreducible_iff_closure
theorem ZIrreducible.zClosure (h : ZIrreducible s) : ZIrreducible (zClosure s) :=
  zIrreducible_zClosure_iff.mpr h
@[simp] theorem zIrreducible_singleton : ZIrreducible ({x} : Set X) :=
  isIrreducible_singleton
theorem ZIrreducible.nonempty_inter (hs : ZIrreducible s) (ht : ZOpen t) (hu : ZOpen u)
    (h : (s ∩ t).Nonempty) (h' : (s ∩ u).Nonempty) :
    (s ∩ (t ∩ u)).Nonempty :=
  hs.isIrreducible.isPreirreducible t u ht hu h h'
theorem ZIrreducible.zClosure_inter (hs : ZIrreducible s) (ht : ZOpen t)
    (h : (s ∩ t).Nonempty) :
    Groups.zClosure (s ∩ t) = Groups.zClosure s :=
  Subset.antisymm (zClosure_mono inter_subset_left)
    (zClosure_minimal
      (subset_closure_inter_of_isPreirreducible_of_isOpen
        hs.isIrreducible.isPreirreducible ht h) zClosed_zClosure)
theorem ZIrreducible.inter (hs : ZIrreducible s) (ht : ZOpen t)
    (h : (s ∩ t).Nonempty) : ZIrreducible (s ∩ t) := by
  rwa [← zIrreducible_zClosure_iff, hs.zClosure_inter ht h, zIrreducible_zClosure_iff]
theorem zIrreducible_iff_union :
    ZIrreducible s ↔ s.Nonempty ∧
      ∀ t u : Set X, ZClosed t → ZClosed u → s ⊆ t ∪ u → s ⊆ t ∨ s ⊆ u :=
  and_congr_right' isPreirreducible_iff_isClosed_union_isClosed
theorem ZIrreducible.subset_union (hs : ZIrreducible s) (ht : ZClosed t) (hu : ZClosed u)
    (h : s ⊆ t ∪ u) : s ⊆ t ∨ s ⊆ u :=
  (zIrreducible_iff_union.mp hs).2 t u ht hu h
theorem ZIrreducible.subset_sUnion (hs : ZIrreducible s) {S : Set (Set X)} (hf : S.Finite)
    (hS : ∀ t ∈ S, ZClosed t) (h : s ⊆ ⋃₀ S) : ∃ t ∈ S, s ⊆ t := by
  simpa using isIrreducible_iff_sUnion_isClosed.mp hs hf.toFinset
    (fun t ht => hS t (by simpa using ht)) (by simpa using h)
theorem ZIrreducible.subset_iUnion (hs : ZIrreducible s)
    {ι : Type*} [Finite ι] {S : ι → Set X} (hS : ∀ i, ZClosed (S i))
    (h : s ⊆ ⋃ i, S i) : ∃ i, s ⊆ S i := by
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hs.subset_sUnion (finite_range S)
    (by rintro _ ⟨i, rfl⟩; exact hS i) h
  exact ⟨i, hi⟩
theorem ZInducing.zIrreducible_image {f : X → Y} (hf : ZInducing f) :
    ZIrreducible (f '' s) ↔ ZIrreducible s := by
  refine ⟨fun hs => zIrreducible_iff_union.mpr ⟨image_nonempty.mp hs.nonempty, ?_⟩,
    fun hs => hs.image hf.regular⟩
  intro t u ht hu h
  obtain ⟨t, ht', rfl⟩ := hf.zClosed_iff.mp ht
  obtain ⟨u, hu', rfl⟩ := hf.zClosed_iff.mp hu
  exact (hs.subset_union ht' hu' (image_subset_iff.mpr h)).imp
    image_subset_iff.mp image_subset_iff.mp
theorem zIrreducible_univ_subtype_iff :
    ZIrreducible (univ : Set s) ↔ ZIrreducible s := by
  rw [← zInducing_subtype_val.zIrreducible_image, image_univ, Subtype.range_val]
theorem ZIrreducible.prod {t : Set Y} (hs : ZIrreducible s) (ht : ZIrreducible t) :
    ZIrreducible (s ×ˢ t) := by
  refine ⟨hs.nonempty.prod ht.nonempty, ?_⟩
  rintro u v (hu : ZOpen u) (hv : ZOpen v)
    ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ ⟨⟨x', y'⟩, ⟨hx', hy'⟩, h'⟩
  obtain ⟨a, ha, hay, hay'⟩ := hs.nonempty_inter
    (hu.preimage (regular_id'.prodMk (regular_const (y := y))))
    (hv.preimage (regular_id'.prodMk (regular_const (y := y'))))
    ⟨x, hx, h⟩ ⟨x', hx', h'⟩
  obtain ⟨b, hb, hab, hab'⟩ := ht.nonempty_inter
    (hu.preimage ((regular_const (y := a)).prodMk regular_id'))
    (hv.preimage ((regular_const (y := a)).prodMk regular_id'))
    ⟨y, hy, hay⟩ ⟨y', hy', hay'⟩
  exact ⟨(a, b), ⟨ha, hb⟩, hab, hab'⟩
theorem ZIrreducible.image_twist [HasSigma X] [RationalFrame X]
    (hs : ZIrreducible s) (σ : GalC) : ZIrreducible (twist σ '' s) :=
  hs.isIrreducible.image _ (zariski_continuous_twist σ).continuousOn
theorem zIrreducible_iff_isPrime :
    ZIrreducible s ↔ (vanishingIdeal s).IsPrime := by
  constructor
  · intro hs
    refine ⟨mt vanishingIdeal_eq_top_iff.mp hs.nonempty.ne_empty, ?_⟩
    intro f g h
    rw [mem_vanishingIdeal, mem_vanishingIdeal]
    rcases hs.subset_union (zClosed_coord_eq_zero f) (zClosed_coord_eq_zero g)
      (fun x hx => mul_eq_zero.mp (mem_vanishingIdeal.mp h x hx)) with hf|hg
    · exact .inl fun _ hx => hf hx
    · exact .inr fun _ hx => hg hx
  · intro hs
    refine ⟨nonempty_iff_ne_empty.mpr (mt vanishingIdeal_eq_top_iff.mpr hs.ne_top), ?_⟩
    rintro u v (hu : ZOpen u) (hv : ZOpen v) ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
    obtain ⟨f, hfx, hf⟩ := hu.exists_coord hx'
    obtain ⟨g, hgy, hg⟩ := hv.exists_coord hy'
    have hfg : f * g ∉ vanishingIdeal s := fun h =>
      (hs.mem_or_mem h).elim (fun h => hfx (mem_vanishingIdeal.mp h _ hx))
        (fun h => hgy (mem_vanishingIdeal.mp h _ hy))
    rw [mem_vanishingIdeal] at hfg
    push Not at hfg
    obtain ⟨z, hz, he⟩ := hfg
    obtain ⟨hfz, hgz⟩ := mul_ne_zero_iff.mp (show f.val z * g.val z ≠ 0 from he)
    exact ⟨z, hz, hf hfz, hg hgz⟩
theorem zIrreducible_iff_isDomain :
    ZIrreducible s ↔ IsDomain (coords s) := by
  rw [zIrreducible_iff_isPrime, ← Ideal.Quotient.isDomain_iff_prime]
  exact (quotientVanishingIdealEquiv s).toMulEquiv.isDomain_iff
theorem ZIrreducible.isDomain (hs : ZIrreducible s) : IsDomain (coords s) :=
  zIrreducible_iff_isDomain.mp hs
public def coordsUnivEquiv (X : Type) [Preaffine X] :
    coords X ≃ₐ[ℂ] coords (univ : Set X) :=
  zInducing_subtype_val.coordsEquiv (by simp)
theorem zIrreducible_univ_iff_isDomain :
    ZIrreducible (univ : Set X) ↔ IsDomain (coords X) :=
  zIrreducible_iff_isDomain.trans (coordsUnivEquiv X).toMulEquiv.isDomain_iff.symm
theorem zIrreducible_univ_complex : ZIrreducible (univ : Set ℂ) :=
  zIrreducible_univ_iff_isDomain.mpr
    (polyEquivCoords.toMulEquiv.isDomain_iff.mp inferInstance)
theorem zIrreducible_univ_pi_complex {ι : Type} : ZIrreducible (univ : Set (ι → ℂ)) :=
  zIrreducible_univ_iff_isDomain.mpr
    ((mvPolyEquivCoords ι).toMulEquiv.isDomain_iff.mp inferInstance)
theorem Regular.zIrreducible_of_dense_image {f : X → Y} (hf : Regular f)
    (hs : ZIrreducible s) {t : Set Y} (h : MapsTo f s t) (hd : t ⊆ zClosure (f '' s)) :
    ZIrreducible t := by
  have e : zClosure t = zClosure (f '' s) :=
    Subset.antisymm (zClosure_minimal hd zClosed_zClosure) (zClosure_mono h.image_subset)
  rw [← zIrreducible_zClosure_iff, e, zIrreducible_zClosure_iff]
  exact hs.image hf
theorem zIrreducible_univ_matrix {m n : Type} :
    ZIrreducible (univ : Set (Matrix m n ℂ)) := by
  let f (x : m × n → ℂ) : Matrix m n ℂ := Matrix.of fun i j => x (i, j)
  have hs : Function.Surjective f := fun y => ⟨fun ij => y ij.1 ij.2, rfl⟩
  have hr : Regular f := regular_matrix (fun i j => regular_apply (i, j))
  rw [← hs.range_eq, ← image_univ]
  exact zIrreducible_univ_pi_complex.image hr
public structure ZIsComponent (t s : Set X) : Prop where
  irreducible : ZIrreducible t
  subset : t ⊆ s
  maximal : ∀ ⦃u⦄, ZIrreducible u → u ⊆ s → t ⊆ u → u ⊆ t
theorem ZIsComponent.eq (ht : ZIsComponent t s) (hu : ZIrreducible u)
    (hu' : u ⊆ s) (h : t ⊆ u) : t = u :=
  h.antisymm (ht.maximal hu hu' h)
public def zComponents (s : Set X) : Set (Set X) := {t | ZIsComponent t s}
theorem mem_zComponents : t ∈ zComponents s ↔ ZIsComponent t s := .rfl
theorem ZIsComponent.zClosed (h : ZIsComponent t s) (hs : ZClosed s) : ZClosed t := by
  rw [h.eq h.irreducible.zClosure (zClosure_minimal h.subset hs) subset_zClosure]
  exact zClosed_zClosure
theorem zComponents_univ :
    zComponents (univ : Set X) = irreducibleComponents X :=
  Set.ext fun _ => mem_zComponents.trans
    ⟨fun h => ⟨h.irreducible, fun _ hu => h.maximal hu (subset_univ _)⟩,
      fun h => ⟨h.1, subset_univ _, fun _ hu _ => h.2 hu⟩⟩
theorem zIsComponent_image_val {u : Set s}
    (hu : u ∈ irreducibleComponents s) :
    ZIsComponent (Subtype.val '' u) s := by
  refine ⟨ZIrreducible.image hu.1 regular_subtype_val,
    image_subset_iff.mpr (fun x _ => x.prop), ?_⟩
  intro t ht hts h
  have e : (Subtype.val : s → X) '' (Subtype.val ⁻¹' t) = t :=
    image_preimage_eq_of_subset (by simpa using hts)
  have hi := zInducing_subtype_val.zIrreducible_image.mp (e.symm ▸ ht)
  exact (subset_of_eq e.symm).trans (image_mono (hu.2 hi (image_subset_iff.mp h)))
theorem ZIsComponent.preimage_val (ht : ZIsComponent t s) :
    Subtype.val ⁻¹' t ∈ irreducibleComponents s := by
  have e : (Subtype.val : s → X) '' (Subtype.val ⁻¹' t) = t :=
    image_preimage_eq_of_subset (by simpa using ht.subset)
  refine ⟨zInducing_subtype_val.zIrreducible_image.mp (by rw [e]; exact ht.irreducible), ?_⟩
  intro u hu h
  exact image_subset_iff.mp (ht.maximal (ZIrreducible.image hu regular_subtype_val)
    (image_subset_iff.mpr fun x _ => x.prop)
    ((subset_of_eq e.symm).trans (image_mono h)))
theorem ZIrreducible.exists_component (ht : ZIrreducible t) (h : t ⊆ s) :
    ∃ u, ZIsComponent u s ∧ t ⊆ u := by
  have e : (Subtype.val : s → X) '' (Subtype.val ⁻¹' t) = t :=
    image_preimage_eq_of_subset (by simpa using h)
  obtain ⟨u, hu, hu'⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    ((Subtype.val : s → X) ⁻¹' t)
    (zInducing_subtype_val.zIrreducible_image.mp (by rw [e]; exact ht))
  exact ⟨_, zIsComponent_image_val hu, (subset_of_eq e.symm).trans (image_mono hu')⟩
theorem sUnion_zComponents : ⋃₀ zComponents s = s := by
  refine Subset.antisymm (sUnion_subset fun _ hu => (mem_zComponents.mp hu).subset) ?_
  intro x hx
  obtain ⟨u, hu, hu'⟩ := zIrreducible_singleton.exists_component (singleton_subset_iff.mpr hx)
  exact ⟨u, hu, hu' (mem_singleton _)⟩
theorem zComponents_eq_image :
    zComponents s = (fun u => Subtype.val '' u) '' irreducibleComponents s := by
  ext t
  rw [mem_zComponents]
  refine ⟨fun ht => ⟨_, ht.preimage_val,
    image_preimage_eq_of_subset (by simpa using ht.subset)⟩, ?_⟩
  rintro ⟨u, hu, rfl⟩
  exact zIsComponent_image_val hu
theorem finite_zComponents [ZFiniteType X] : (zComponents s).Finite := by
  rw [zComponents_eq_image]
  exact NoetherianSpace.finite_irreducibleComponents.image _
theorem ZIsComponent.exists_open [ZFiniteType X] (ht : ZIsComponent t s) :
    ∃ u, ZOpen u ∧ (s ∩ u).Nonempty ∧ s ∩ u ⊆ t := by
  obtain ⟨v, hv, hv', hv''⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ ht.preimage_val
  obtain ⟨u, hu, rfl⟩ := zInducing_subtype_val.zOpen_iff.mp hv
  obtain ⟨x, hx⟩ := hv'
  exact ⟨u, hu, ⟨x.val, x.prop, hx⟩, fun y hy => @hv'' ⟨y, hy.1⟩ hy.2⟩
theorem ZClosed.finite_decomposition [ZFiniteType X] (hs : ZClosed s) :
    ∃ S : Set (Set X), S.Finite ∧
      (∀ t ∈ S, ZClosed t) ∧ (∀ t ∈ S, ZIrreducible t) ∧ s = ⋃₀ S :=
  NoetherianSpace.exists_finite_set_isClosed_irreducible hs
theorem ZIsComponent.image_twist [HasSigma X] [RationalFrame X]
    (ht : ZIsComponent t s) (σ : GalC) :
    ZIsComponent (twist σ '' t) (twist σ '' s) := by
  refine ⟨ht.irreducible.image_twist σ, image_mono ht.subset, ?_⟩
  intro u hu hus h x hx
  have h' : twist σ.symm '' u ⊆ t := by
    apply ht.maximal (hu.image_twist _)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨_, hz, rfl⟩ := hus hy
      rwa [twist_symm_twist]
    · exact fun _ hy => ⟨_, h (mem_image_of_mem _ hy), twist_symm_twist σ _⟩
  exact ⟨_, h' (mem_image_of_mem _ hx), twist_twist_symm σ _⟩
theorem ZConstructible.isConstructible (hs : ZConstructible s) : IsConstructible s := hs
@[simp] theorem zConstructible_univ : ZConstructible (univ : Set X) := IsConstructible.univ
@[simp] theorem zConstructible_empty : ZConstructible (∅ : Set X) := IsConstructible.empty
theorem ZConstructible.compl (hs : ZConstructible s) : ZConstructible sᶜ :=
  isConstructible_compl.mpr hs
theorem ZConstructible.union (hs : ZConstructible s) (ht : ZConstructible t) :
    ZConstructible (s ∪ t) :=
  hs.isConstructible.union ht
theorem ZConstructible.inter (hs : ZConstructible s) (ht : ZConstructible t) :
    ZConstructible (s ∩ t) :=
  hs.isConstructible.inter ht
theorem ZConstructible.sdiff (hs : ZConstructible s) (ht : ZConstructible t) :
    ZConstructible (s \ t) :=
  hs.isConstructible.sdiff ht
theorem zConstructible_iUnion {ι : Sort*} [Finite ι] {f : ι → Set X}
    (hf : ∀ i, ZConstructible (f i)) : ZConstructible (⋃ i, f i) :=
  IsConstructible.iUnion hf
theorem zConstructible_iInter {ι : Sort*} [Finite ι] {f : ι → Set X}
    (hf : ∀ i, ZConstructible (f i)) : ZConstructible (⋂ i, f i) :=
  IsConstructible.iInter hf
theorem ZConstructible.induction {P : Set X → Prop} (hs : ZConstructible s)
    (op : ∀ s, ZOpen s → P s)
    (union : ∀ s t, P s → P t → P (s ∪ t))
    (compl : ∀ s, P s → P sᶜ) :
    P s :=
  IsConstructible.empty_union_induction (p := fun s _ => P s)
    (fun s h _ => op s h) (fun s _ t _ => union s t) (fun s _ => compl s) hs
theorem ZConstructible.dense_compl_frontier (hs : ZConstructible s) :
    Dense (frontier s)ᶜ := by
  refine hs.induction (P := fun s => Dense (frontier s)ᶜ) ?_ ?_ ?_
  · intro u hu
    rw [hu.isOpen.frontier_eq]
    intro x
    by_cases hx : x ∈ closure u
    · refine closure_mono ?_ hx
      exact fun _ hy h => h.2 hy
    · exact subset_closure (fun h => hx h.1)
  · intro u v hu hv
    refine (hu.inter_of_isOpen_left hv isClosed_frontier.isOpen_compl).mono ?_
    exact fun _ hx h => (frontier_union_subset u v h).elim (fun h => hx.1 h.1) (fun h => hx.2 h.2)
  · intro u hu
    rwa [frontier_compl]
theorem ZConstructible.exists_dense_open (hs : ZConstructible s) (hd : zClosure s = univ) :
    ∃ t, ZOpen t ∧ zClosure t = univ ∧ t ⊆ s := by
  refine ⟨_, isOpen_interior, ?_, interior_subset⟩
  rw [← closure_sdiff_frontier, show closure s = univ from hd, sdiff_eq, univ_inter]
  exact hs.dense_compl_frontier.closure_eq
variable [ZFiniteType X]
theorem ZOpen.zConstructible (hs : ZOpen s) : ZConstructible s :=
  IsRetrocompact.isConstructible hs (fun _ _ _ => isCompact_zariski _)
theorem ZClosed.zConstructible (hs : ZClosed s) : ZConstructible s :=
  isConstructible_compl.mp hs.compl.zConstructible
theorem ZConstructible.preimage {u : Set Y} (hu : ZConstructible u)
    {f : X → Y} (hf : Regular f) : ZConstructible (f ⁻¹' u) :=
  IsConstructible.preimage hf.continuous (fun _ _ _ _ _ _ => isCompact_zariski _) hu
theorem ZInducing.zConstructible_iff [ZFiniteType Y] {f : X → Y} (hf : ZInducing f) :
    ZConstructible s ↔ ∃ t, ZConstructible t ∧ f ⁻¹' t = s := by
  constructor
  · intro hs
    refine hs.induction (P := fun s => ∃ t, ZConstructible t ∧ f ⁻¹' t = s) ?_ ?_ ?_
    · intro u hu
      obtain ⟨_, h, rfl⟩ := hf.zOpen_iff.mp hu
      exact ⟨_, h.zConstructible, rfl⟩
    · rintro _ _ ⟨_, hu, rfl⟩ ⟨_, hv, rfl⟩
      exact ⟨_, hu.union hv, rfl⟩
    · rintro _ ⟨_, hu, rfl⟩
      exact ⟨_, hu.compl, rfl⟩
  · rintro ⟨_, ht, rfl⟩
    exact ht.preimage hf.regular
theorem ZInducing.zConstructible_image [ZFiniteType Y] {f : X → Y} (hf : ZInducing f)
    (hr : ZConstructible (range f)) (hs : ZConstructible s) : ZConstructible (f '' s) := by
  obtain ⟨_, ht, rfl⟩ := hf.zConstructible_iff.mp hs
  rw [image_preimage_eq_inter_range]
  exact ht.inter hr
theorem ZConstructible.image_val (hs : ZConstructible s)
    {t : Set s} (ht : ZConstructible t) :
    ZConstructible (Subtype.val '' t) :=
  zInducing_subtype_val.zConstructible_image (by simpa using hs) ht
theorem ZConstructible.exists_relative_dense_open (hs : ZConstructible s)
    (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    ∃ u, ZOpen u ∧ t ∩ u ⊆ s ∧ t ⊆ zClosure (t ∩ u) := by
  have hd' : zClosure ((Subtype.val : t → X) ⁻¹' s) = univ := by
    rw [zClosure_subtype_preimage h]
    exact eq_univ_of_forall fun x => hd x.prop
  obtain ⟨_, ho, hd, h⟩ := (hs.preimage regular_subtype_val).exists_dense_open hd'
  obtain ⟨u, hu, rfl⟩ := zInducing_subtype_val.zOpen_iff.mp ho
  refine ⟨u, hu, fun x hx => @h ⟨x, hx.1⟩ hx.2, ?_⟩
  simpa [image_preimage_eq_inter_range, inter_comm u] using zClosure_eq_univ_subtype_iff.mp hd
theorem ZConstructible.induction_piece {P : Set X → Prop} (hs : ZConstructible s)
    (piece : ∀ s, ZClosed s → ∀ f : coords X, P (s ∩ {x | f.val x ≠ 0}))
    (union : ∀ s t, P s → P t → P (s ∪ t)) : P s := by
  have : QuasiSeparatedSpace X := ⟨fun _ _ _ _ _ _ => isCompact_zariski _⟩
  let b (f : coords X) := {x | f.val x ≠ 0}
  refine IsConstructible.induction_of_isTopologicalBasis (P := fun s _ => P s)
    b isTopologicalBasis_zariski (fun _ => isCompact_zariski _) ?_
    (fun s _ t _ => union s t) s hs
  intro i t _
  rw [sdiff_eq, inter_comm]
  exact piece _ (zOpen_iUnion fun j => zOpen_iUnion fun _ => zOpen_coord_ne_zero j).compl i
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
variable {X Y : Type} [Preaffine X] [Preaffine Y]
public structure PrincipalChart (f : X → Y) (d : Y → ℂ) : Prop where
  regular_d : Regular d
  inducing : ZInducing (fun x => (f x, (d (f x))⁻¹))
  range : Set.range f = {y | d y ≠ 0}
  injective : Function.Injective f
namespace PrincipalChart
variable {f : X → Y} {d : Y → ℂ}
theorem regular (h : PrincipalChart f d) : Regular f := h.inducing.regular.fst
theorem regular_inv (h : PrincipalChart f d) :
    Regular (fun x => (d (f x))⁻¹) :=
  h.inducing.regular.snd
theorem ne_zero (h : PrincipalChart f d) (x : X) : d (f x) ≠ 0 :=
  show f x ∈ {y | d y ≠ 0} by rw [← h.range]; exact mem_range_self x
theorem coords_le (h : PrincipalChart f d) {A : Subalgebra ℂ (X → ℂ)}
    (h₁ : ∀ g ∈ coords Y, g ∘ f ∈ A)
    (h₂ : (fun x => (d (f x))⁻¹) ∈ A) :
    coords X ≤ A := by
  rw [h.inducing]
  refine Subalgebra.map_le.mpr (sup_le (Subalgebra.map_le.mpr fun _ hg => h₁ _ hg) ?_)
  refine Subalgebra.map_le.mpr (Algebra.adjoin_le ?_)
  rintro _ rfl
  exact h₂
theorem exists_mul_pow (h : PrincipalChart f d) {g : X → ℂ} (hg : Regular g) :
    ∃ (p : Y → ℂ) (n : ℕ), Regular p ∧ ∀ x, g x * d (f x) ^ n = p (f x) := by
  let A : Subalgebra ℂ (X → ℂ) :=
    { carrier := {g | ∃ (p : Y → ℂ) (n : ℕ), Regular p ∧ ∀ x, g x * d (f x) ^ n = p (f x)}
      algebraMap_mem' := fun c => ⟨_, 0, regular_const (y := c), by intro x; rw [pow_zero, mul_one]; rfl⟩
      add_mem' := by
        rintro a b ⟨p, n, hp, he⟩ ⟨q, m, hq, he'⟩
        refine ⟨_, n+m, (hp.mul (h.regular_d.pow m)).add (hq.mul (h.regular_d.pow n)), ?_⟩
        intro x
        rw [Pi.add_apply, ← he, ← he', pow_add]
        ring
      mul_mem' := by
        rintro a b ⟨p, n, hp, he⟩ ⟨q, m, hq, he'⟩
        refine ⟨_, n+m, hp.mul hq, ?_⟩
        intro x
        rw [Pi.mul_apply, ← he, ← he', pow_add]
        ring }
  refine h.coords_le (A := A) ?_ ?_ hg.mem_coords
  · exact fun a ha => ⟨a, 0, regular_iff.mpr ha, by simp⟩
  · exact ⟨_, 1, regular_const (y := 1), fun x => by rw [pow_one, inv_mul_cancel₀ (h.ne_zero x)]⟩
section
open Topology TopologicalSpace
noncomputable local instance (priority := high) _lhinst_03e7_zariski_1 : (X : Type) → [OAI.NumberTheory.Transcendence.Groups.Preaffine X] → TopologicalSpace.{0} X := @_root_.OAI.NumberTheory.Transcendence.Groups.zariski
theorem isOpenEmbedding (h : PrincipalChart f d) : IsOpenEmbedding f := by
  have hi : IsInducing f := by
    refine ⟨le_antisymm (continuous_iff_le_induced.mp h.regular.continuous)
      (le_generateFrom ?_)⟩
    rintro _ ⟨g, rfl⟩
    obtain ⟨p, n, hp, he⟩ := h.exists_mul_pow (regular_coord g)
    refine ⟨_, hp.zOpen_ne_zero, Set.ext fun x => ?_⟩
    change p (f x) ≠ 0 ↔ _
    rw [← he, mul_ne_zero_iff, and_iff_left (pow_ne_zero _ (h.ne_zero x))]
    rfl
  refine ⟨⟨hi, h.injective⟩, ?_⟩
  rw [h.range]
  exact h.regular_d.zOpen_ne_zero
theorem zIrreducible_univ [Nonempty X] (h : PrincipalChart f d)
    (hi : ZIrreducible (univ : Set Y)) : ZIrreducible (univ : Set X) :=
  hi.isIrreducible.preimage h.isOpenEmbedding (by rw [univ_inter]; exact range_nonempty f)
theorem zClosure_eq (h : PrincipalChart f d) (s : Set X) :
    zClosure s = f ⁻¹' zClosure (f '' s) :=
  h.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image _
end
end PrincipalChart
public def rabinowitsch (d : Y → ℂ) : Set (Y × ℂ) := {p | d p.1 * p.2 = 1}
theorem Regular.zClosed_rabinowitsch {d : Y → ℂ} (hd : Regular d) :
    ZClosed (rabinowitsch d) :=
  ((hd.comp regular_fst).mul regular_snd).zClosed_eq regular_const
theorem Regular.principalChart {d : Y → ℂ} (hd : Regular d) :
    PrincipalChart (fun x : rabinowitsch d => x.val.1) d := by
  have h (x : rabinowitsch d) : (d x.val.1)⁻¹ = x.val.2 :=
    inv_eq_of_mul_eq_one_right x.prop
  refine ⟨hd, ?_, Set.ext fun y => ?_, ?_⟩
  · simp_rw [h]
    exact zInducing_subtype_val
  · constructor
    · rintro ⟨x, rfl⟩
      exact left_ne_zero_of_mul (ne_zero_of_eq_one x.prop)
    · exact fun hy => ⟨⟨(y, (d y)⁻¹), mul_inv_cancel₀ hy⟩, rfl⟩
  · exact fun x y e => Subtype.ext (Prod.ext e (by rw [← h, ← h, e]))
theorem PrincipalChart.range_pair {d : Y → ℂ} {f : X → Y}
    (h : PrincipalChart f d) :
    Set.range (fun x => (f x, (d (f x))⁻¹)) = rabinowitsch d := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact mul_inv_cancel₀ (h.ne_zero x)
  · rcases p with ⟨y, z⟩
    intro hp
    obtain ⟨x, rfl⟩ : y ∈ Set.range f := by
      rw [h.range]
      exact left_ne_zero_of_mul (ne_zero_of_eq_one hp)
    exact ⟨x, Prod.ext rfl (inv_eq_of_mul_eq_one_right hp)⟩
theorem PrincipalChart.affine [Affine Y] {d : Y → ℂ} {f : X → Y}
    (h : PrincipalChart f d) : Affine X :=
  h.inducing.affine (fun _ _ e => h.injective (congrArg Prod.fst e))
    (by rw [h.range_pair]; exact h.regular_d.zClosed_rabinowitsch)
theorem principalChart_units : PrincipalChart (Units.val : ℂˣ → ℂ) id := by
  refine ⟨regular_id, ?_, Set.ext fun x => isUnit_iff_ne_zero, Units.val_injective⟩
  simpa only [id_eq, Units.val_inv_eq_inv_val] using (zInducing_units (Y := ℂ))
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
theorem regular_inv_det_gl : Regular (fun g : GL n ℂ => g.val.det⁻¹) := by
  simpa only [id_eq, GeneralLinearGroup.val_det_apply, Units.val_inv_eq_inv_val] using
    (regular_id (X := GL n ℂ)).gl_det.inv.units_val
theorem principalChart_GL : PrincipalChart (Units.val : GL n ℂ → _) Matrix.det := by
  refine ⟨regular_id.matrix_det, ?_, Set.ext fun x =>
    (Matrix.isUnit_iff_isUnit_det x).trans isUnit_iff_ne_zero, Units.val_injective⟩
  refine zInducing_units.of_factors (regular_units_val.prodMk regular_inv_det_gl)
    (regular_fst.prodMk (regular_snd.smul regular_fst.matrix_adjugate)) ?_
  intro g
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv]
theorem zIrreducible_univ_units : ZIrreducible (univ : Set ℂˣ) :=
  principalChart_units.zIrreducible_univ zIrreducible_univ_complex
theorem zIrreducible_univ_GL : ZIrreducible (univ : Set (GL n ℂ)) :=
  principalChart_GL.zIrreducible_univ zIrreducible_univ_matrix
theorem zClosure_eq_univ_of_infinite {s : Set ℂ} (hs : s.Infinite) :
    zClosure s = univ := by
  refine eq_univ_of_forall fun x => mem_zClosure_iff_regular.mpr fun f hf h => ?_
  obtain ⟨p, hp⟩ := regular_complex_iff.mp hf
  have hz := p.eq_zero_of_infinite_isRoot (hs.mono fun y hy => (hp y).trans (h y hy))
  rw [← hp, hz, Polynomial.eval_zero]
theorem zClosure_eq_univ_of_infinite_units {s : Set ℂˣ} (hs : s.Infinite) :
    zClosure s = univ := by
  rw [principalChart_units.zClosure_eq,
    zClosure_eq_univ_of_infinite (hs.image Units.val_injective.injOn), preimage_univ]
theorem Regular.exists_polynomial_units {f : ℂˣ → ℂ} (hf : Regular f) :
    ∃ (p : Polynomial ℂ) (n : ℕ), ∀ x : ℂˣ, f x * x.val ^ n = p.eval x.val := by
  obtain ⟨g, n, hg, h⟩ := principalChart_units.exists_mul_pow hf
  obtain ⟨p, hp⟩ := regular_complex_iff.mp hg
  exact ⟨p, n, fun x => (h x).trans (hp _).symm⟩
open LaurentPolynomial
public def laurentEval (x : ℂˣ) : LaurentPolynomial ℂ →ₐ[ℂ] ℂ where
  __ := eval₂ (.id _) x
  commutes' c := by
    rw [← C_eq_algebraMap]
    exact eval₂_C (.id _) _ _
@[simp] theorem laurentEval_C (x : ℂˣ) (c : ℂ) : laurentEval x (C c) = c :=
  eval₂_C _ _ _
@[simp] theorem laurentEval_T (x : ℂˣ) (k : ℤ) :
    laurentEval x (T k) = x.val ^ k :=
  (eval₂_T _ _ _).trans (Units.val_zpow_eq_zpow_val x k)
@[simp] theorem laurentEval_toLaurent (x : ℂˣ) (p : Polynomial ℂ) :
    laurentEval x (Polynomial.toLaurent p) = p.eval x.val :=
  eval₂_toLaurent _ _ _
theorem Regular.laurentEval {f : X → ℂˣ} (hf : Regular f)
    (p : LaurentPolynomial ℂ) :
    Regular (fun x => laurentEval (f x) p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | C_mul_T k c =>
    simp only [map_mul, laurentEval_C, laurentEval_T, ← Units.val_zpow_eq_zpow_val]
    exact regular_const.mul (hf.zpow k).units_val
theorem regular_units_complex_iff {f : ℂˣ → ℂ} :
    Regular f ↔ ∃ p : LaurentPolynomial ℂ, ∀ x, laurentEval x p = f x := by
  constructor
  · intro hf
    obtain ⟨p, n, hp⟩ := hf.exists_polynomial_units
    refine ⟨Polynomial.toLaurent p * T (-(n : ℤ)), fun x => ?_⟩
    rw [map_mul, laurentEval_toLaurent, laurentEval_T, ← hp, _root_.zpow_neg, zpow_natCast,
      mul_inv_cancel_right₀ (pow_ne_zero _ x.ne_zero)]
  · rintro ⟨p, h⟩
    exact (regular_id.laurentEval p).congr h
theorem infinite_complex_units : Infinite ℂˣ := by
  rw [← infinite_range_iff Units.val_injective, principalChart_units.range]
  exact (finite_singleton (0 : ℂ)).infinite_compl
theorem laurent_eq_zero_of_forall_eval {p : LaurentPolynomial ℂ}
    (hp : ∀ x, laurentEval x p = 0) : p = 0 := by
  obtain ⟨n, q, h⟩ := exists_T_pow p
  have hq : q = 0 := by
    apply q.eq_zero_of_infinite_isRoot
    have := infinite_complex_units
    refine (infinite_range_of_injective (f := Units.val) Units.val_injective).mono ?_
    rintro _ ⟨x, rfl⟩
    change q.eval x.val = 0
    rw [← laurentEval_toLaurent x, h, map_mul, hp, zero_mul]
  apply (isUnit_T (R := ℂ) n).mul_right_cancel
  rw [← h, hq, map_zero, zero_mul]
public def laurentEquivCoords : LaurentPolynomial ℂ ≃ₐ[ℂ] coords ℂˣ :=
  AlgEquiv.ofBijective
    ((AlgHom.pi laurentEval).codRestrict (coords ℂˣ) fun p =>
      (regular_id.laurentEval p).mem_coords)
    ⟨(injective_iff_map_eq_zero _).mpr fun _ h =>
      laurent_eq_zero_of_forall_eval (congrFun (congrArg Subtype.val h)),
      fun f => by
        obtain ⟨p, hp⟩ := regular_units_complex_iff.mp (regular_coord f)
        exact ⟨p, Subtype.ext (funext hp)⟩⟩
@[simp] theorem laurentEquivCoords_apply (p : LaurentPolynomial ℂ) (x : ℂˣ) :
    (laurentEquivCoords p).val x = laurentEval x p := rfl
@[simp] theorem laurentEval_equiv_symm (f : coords ℂˣ) (x : ℂˣ) :
    laurentEval x (laurentEquivCoords.symm f) = f.val x := by
  rw [← laurentEquivCoords_apply, AlgEquiv.apply_symm_apply]
theorem Regular.exists_const_mul_zpow {f : ℂˣ → ℂ} (hf : Regular f) (h : ∀ x, f x ≠ 0) :
    ∃ (c : ℂ) (k : ℤ), ∀ x : ℂˣ, f x = c * x.val ^ k := by
  obtain ⟨p, n, hp⟩ := hf.exists_polynomial_units
  have hz (x : ℂˣ) : p.eval x.val ≠ 0 :=
    (hp x) ▸ mul_ne_zero (h x) (pow_ne_zero n x.ne_zero)
  have hmap : p.roots.map (fun a => Polynomial.X - Polynomial.C a) =
      p.roots.map (fun _ => Polynomial.X) := by
    refine Multiset.map_congr rfl fun a ha => ?_
    have : a = 0 := of_not_not fun hn =>
      hz (Units.mk0 a hn) (Polynomial.isRoot_of_mem_roots ha)
    rw [this, map_zero, sub_zero]
  have e := (IsAlgClosed.splits p).eq_prod_roots
  rw [hmap, Multiset.map_const', Multiset.prod_replicate] at e
  refine ⟨p.leadingCoeff, (p.roots.card : ℤ) - n, fun x => ?_⟩
  rw [zpow_sub₀ x.ne_zero, zpow_natCast, zpow_natCast, ← mul_div_assoc,
    eq_div_iff (pow_ne_zero _ x.ne_zero), hp]
  exact (congrArg (Polynomial.eval x.val) e).trans (by simp)
theorem Regular.exists_zpow {f : ℂˣ → ℂ} (hf : Regular f) (h : ∀ x, f x ≠ 0)
    (h1 : f 1 = 1) :
    ∃ k : ℤ, ∀ x : ℂˣ, f x = x.val ^ k := by
  obtain ⟨c, k, e⟩ := hf.exists_const_mul_zpow h
  have : c = 1 := by simpa [h1] using (e 1).symm
  exact ⟨k, fun x => by rw [e, this, one_mul]⟩
theorem Regular.exists_zpow_units {f : ℂˣ → ℂˣ} (hf : Regular f) (h1 : f 1 = 1) :
    ∃ k : ℤ, ∀ x, f x = x ^ k := by
  obtain ⟨k, hk⟩ := hf.units_val.exists_zpow (fun x => (f x).ne_zero) (by simp [h1])
  exact ⟨k, fun x => Units.ext ((hk x).trans (Units.val_zpow_eq_zpow_val _ _).symm)⟩
public def Regular.pullAlgebra {f : X → Y} (hf : Regular f) :
    Algebra (coords Y) (coords X) :=
  hf.pull.toRingHom.toAlgebra
theorem Regular.pullAlgebra_tower {f : X → Y} (hf : Regular f) :
    letI := hf.pullAlgebra; IsScalarTower ℂ (coords Y) (coords X) := by
  let := hf.pullAlgebra
  exact IsScalarTower.of_algebraMap_eq fun c => (hf.pull.commutes c).symm
namespace PrincipalChart
variable {f : X → Y} {d : Y → ℂ}
theorem isUnit_pull (h : PrincipalChart f d) :
    IsUnit (h.regular.pull h.regular_d.coord) :=
  IsUnit.of_mul_eq_one h.regular_inv.coord
    (Subtype.ext (funext fun x => mul_inv_cancel₀ (h.ne_zero x)))
theorem isLocalization (h : PrincipalChart f d) :
    letI := h.regular.pullAlgebra; IsLocalization.Away h.regular_d.coord (coords X) := by
  let := h.regular.pullAlgebra
  refine IsLocalization.Away.mk _ h.isUnit_pull (fun g => ?_) ?_
  · obtain ⟨p, n, hp, he⟩ := h.exists_mul_pow (regular_coord g)
    exact ⟨n, hp.coord, Subtype.ext (funext he)⟩
  · intro a b he
    refine ⟨1, ?_⟩
    rw [pow_one]
    refine Subtype.ext (funext fun y => ?_)
    change d y * a.val y = d y * b.val y
    by_cases hy : d y = 0
    · simp only [hy, zero_mul]
    · obtain ⟨x, rfl⟩ : y ∈ Set.range f := by rwa [h.range]
      exact congrArg (_ * ·) (congrFun (congrArg Subtype.val he) x)
variable {A : Type*} [CommSemiring A] [Algebra ℂ A]
theorem algHom_ext (h : PrincipalChart f d) {φ ψ : coords X →ₐ[ℂ] A}
    (he : φ.comp h.regular.pull = ψ.comp h.regular.pull) : φ = ψ := by
  let := h.regular.pullAlgebra
  have := h.regular.pullAlgebra_tower
  have := h.isLocalization
  exact IsLocalization.algHom_ext (Submonoid.powers h.regular_d.coord) he
theorem exists_algHom (h : PrincipalChart f d) {φ : coords Y →ₐ[ℂ] A}
    (hu : IsUnit (φ h.regular_d.coord)) :
    ∃ ψ : coords X →ₐ[ℂ] A, ψ.comp h.regular.pull = φ := by
  let := h.regular.pullAlgebra
  have := h.regular.pullAlgebra_tower
  have := h.isLocalization
  have H : ∀ y : Submonoid.powers h.regular_d.coord, IsUnit (φ y.val) := by
    rintro ⟨_, n, rfl⟩
    change IsUnit (φ (_ ^ n))
    rw [map_pow]
    exact hu.pow _
  refine ⟨IsLocalization.liftAlgHom H, AlgHom.ext fun x => ?_⟩
  change IsLocalization.liftAlgHom H (algebraMap _ (coords X) x) = φ x
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl
end PrincipalChart
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
section
variable (k K : Type*) [Field k] [Field K] [IsAlgClosed K] [Algebra k K]
variable {A : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
theorem exists_algHom_ker {m : Ideal A} (hm : m.IsMaximal) :
    ∃ φ : A →ₐ[k] K, RingHom.ker φ = m := by
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let i : A ⧸ m →ₐ[k] K := IsAlgClosed.lift
  refine ⟨i.comp (Ideal.Quotient.mkₐ k m), Ideal.ext fun x => ?_⟩
  exact (map_eq_zero_iff _ i.injective).trans Ideal.Quotient.eq_zero_iff_mem
theorem mem_radical_iff_forall_algHom {I : Ideal A} {a : A} :
    a ∈ I.radical ↔ ∀ φ : A →ₐ[k] K, I ≤ RingHom.ker φ → φ a = 0 := by
  constructor
  · intro ha φ hφ
    change a ∈ RingHom.ker φ
    rw [← (RingHom.ker_isPrime φ).radical]
    exact Ideal.radical_mono hφ ha
  · intro h
    have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro m ⟨hle, hm⟩
    obtain ⟨φ, rfl⟩ := exists_algHom_ker k K hm
    exact h φ hle
theorem eq_zero_of_forall_algHom [IsReduced A] {a : A}
    (h : ∀ φ : A →ₐ[k] K, φ a = 0) : a = 0 := by
  have ha : a ∈ (⊥ : Ideal A).radical :=
    (mem_radical_iff_forall_algHom k K).mpr fun φ _ => h φ
  rw [Ideal.isRadical_bot.radical] at ha
  exact ha
end
variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable {s t : Set X}
variable {I J : Ideal (coords X)}
theorem isMaximal_ker_point (x : X) : (RingHom.ker (point x)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨_, (point x).commutes c⟩
theorem injective_ker_point [ZSeparated X] :
    Function.Injective (fun x : X => RingHom.ker (point x)) := by
  intro x y h
  change RingHom.ker (point x) = RingHom.ker (point y) at h
  rw [← vanishingIdeal_singleton, ← vanishingIdeal_singleton] at h
  have he := congrArg zeroLocus h
  rw [zeroLocus_vanishingIdeal, zeroLocus_vanishingIdeal, zClosed_singleton.zClosure_eq,
    zClosed_singleton.zClosure_eq, singleton_eq_singleton_iff] at he
  exact he
section
variable [Affine X]
theorem isMaximal_iff_ker_point :
    I.IsMaximal ↔ ∃ x : X, RingHom.ker (point x) = I := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := exists_algHom_ker ℂ ℂ h
    obtain ⟨x, rfl⟩ := point_surjective φ
    exact ⟨x, hφ⟩
  · rintro ⟨x, rfl⟩
    exact isMaximal_ker_point x
theorem vanishingIdeal_zeroLocus (I : Ideal (coords X)) :
    vanishingIdeal (zeroLocus I) = I.radical := by
  ext
  rw [mem_vanishingIdeal, mem_radical_iff_forall_algHom ℂ ℂ, point_surjective.forall]
  rfl
@[simp] theorem zeroLocus_eq_empty : zeroLocus I = ∅ ↔ I = ⊤ := by
  rw [← vanishingIdeal_eq_top_iff, vanishingIdeal_zeroLocus, Ideal.radical_eq_top]
theorem zIrreducible_zeroLocus_iff :
    ZIrreducible (zeroLocus I) ↔ I.radical.IsPrime := by
  rw [zIrreducible_iff_isPrime, vanishingIdeal_zeroLocus]
theorem zIrreducible_zeroLocus (hI : I.IsPrime) : ZIrreducible (zeroLocus I) := by
  rwa [zIrreducible_zeroLocus_iff, hI.radical]
theorem zeroLocus_subset_iff : zeroLocus I ⊆ zeroLocus J ↔ J ≤ I.radical := by
  rw [← le_vanishingIdeal_iff, vanishingIdeal_zeroLocus]
theorem ideal_eq_top_of_no_common_zero (h : ∀ x, ∃ f ∈ I, f.val x ≠ 0) :
    I = ⊤ := by
  apply zeroLocus_eq_empty.mp
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨f, hf, hf'⟩ := h x
  exact hf' (hx f hf)
theorem span_eq_top_iff {S : Set (coords X)} :
    Ideal.span S = ⊤ ↔ ∀ x, ∃ f ∈ S, f.val x ≠ 0 := by
  rw [← zeroLocus_eq_empty, zeroLocus_span, eq_empty_iff_forall_notMem]
  simp
theorem isUnit_coord_iff {f : coords X} : IsUnit f ↔ ∀ x, f.val x ≠ 0 := by
  rw [← Ideal.span_singleton_eq_top, span_eq_top_iff]
  simp
theorem Regular.inv_of_ne_zero {f : X → ℂ} (hf : Regular f) (h : ∀ x, f x ≠ 0) :
    Regular (fun x => (f x)⁻¹) := by
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp (isUnit_coord_iff (f := hf.coord) |>.mpr h)
  exact (regular_coord g).congr fun x =>
    (inv_eq_of_mul_eq_one_right (congrFun (congrArg Subtype.val hg) x)).symm
theorem PrincipalChart.regular_iff {Z : Type} [Preaffine Z] {f : Y → Z} {d : Z → ℂ}
    (hf : PrincipalChart f d) {g : X → Y} :
    Regular g ↔ Regular (f ∘ g) :=
  ⟨fun h => hf.regular.comp h,
    fun h => hf.inducing.regular_iff.mpr (h.prodMk
      ((hf.regular_d.comp h).inv_of_ne_zero fun x => hf.ne_zero (g x)))⟩
theorem regular_units_complex_iff_val {f : X → ℂˣ} :
    Regular f ↔ Regular (fun x => (f x : ℂ)) :=
  principalChart_units.regular_iff
open Matrix in
theorem regular_GL_iff_val {n : Type} [Fintype n] [DecidableEq n] {f : X → GL n ℂ} :
    Regular f ↔ Regular (fun x => (f x).val) :=
  principalChart_GL.regular_iff
theorem regular_of_denominators {f : X → ℂ}
    (h : ∀ x, ∃ d : X → ℂ, Regular d ∧ d x ≠ 0 ∧ Regular (fun y => f y * d y)) :
    Regular f := by
  let I : Ideal (coords X) :=
    { carrier := {d | Regular (fun y => f y * d.val y)}
      zero_mem' := by
        change Regular (fun y => f y * 0)
        simp only [mul_zero]
        exact regular_const
      add_mem' := fun {a b} (ha : Regular _) (hb : Regular _) =>
        (ha.add hb).congr fun _ => (mul_add ..).symm
      smul_mem' := fun a b (hb : Regular _) =>
        ((regular_coord a).mul hb).congr fun y => mul_left_comm (a.val y) _ _ }
  have hI : I = ⊤ := by
    apply ideal_eq_top_of_no_common_zero
    intro x
    obtain ⟨d, hd, hn, hr⟩ := h x
    exact ⟨hd.coord, hr, hn⟩
  have h1 : 1 ∈ I := by rw [hI]; trivial
  change Regular (fun y => f y * 1) at h1
  simpa only [mul_one] using h1
theorem regular_of_local_fraction {f : X → ℂ}
    (h : ∀ x, ∃ p q : X → ℂ, Regular p ∧ Regular q ∧ q x ≠ 0 ∧
      ∃ u, ZOpen u ∧ x ∈ u ∧ ∀ y ∈ u, f y * q y = p y) :
    Regular f := by
  apply regular_of_denominators
  intro x
  obtain ⟨p, q, hp, hq, hn, u, hu, hx, h⟩ := h x
  obtain ⟨d, hd, hd'⟩ := hu.exists_coord hx
  refine ⟨_, hq.mul (regular_coord d), mul_ne_zero hn hd,
    (hp.mul (regular_coord d)).congr fun y => ?_⟩
  by_cases hy : d.val y = 0
  · simp only [hy, mul_zero]
  · rw [← mul_assoc, h y (hd' hy)]
theorem regular_of_local {f : X → Y}
    (h : ∀ x, ∃ u : Set X, ZOpen u ∧ x ∈ u ∧ Regular (u.domRestrict f)) :
    Regular f := by
  intro g hg
  apply regular_iff.mp
  apply regular_of_local_fraction
  intro x
  obtain ⟨u, hu, hx, hr⟩ := h x
  obtain ⟨p, hp, he⟩ := regular_on_iff.mp ((regular_iff.mpr hg).comp hr)
  exact ⟨p, fun _ => 1, hp, regular_const, one_ne_zero, u, hu, hx,
    fun y hy => (mul_one _).trans (he ⟨y, hy⟩).symm⟩
theorem regular_of_principal {f : X → Y}
    (h : ∀ x, ∃ d : X → ℂ, Regular d ∧ d x ≠ 0 ∧
      Regular (fun p : rabinowitsch d => f p.val.1)) :
    Regular f := by
  intro g hg
  apply regular_iff.mp
  apply regular_of_local_fraction
  intro x
  obtain ⟨d, hd, hx, hr⟩ := h x
  obtain ⟨p, n, hp, he⟩ := hd.principalChart.exists_mul_pow
    ((regular_iff.mpr hg).comp hr)
  exact ⟨p, _, hp, hd.pow n, pow_ne_zero n hx, _, hd.zOpen_ne_zero, hx,
    fun y hy => he ⟨(y, _), mul_inv_cancel₀ hy⟩⟩
theorem Regular.piecewise [DecidablePred (· ∈ s)] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) (h : ZOpen s) (h' : ZClosed s) :
    Regular (s.piecewise f g) := by
  apply regular_of_local
  intro x
  by_cases hx : x ∈ s
  · exact ⟨s, h, hx, (hf.restrict s).congr fun y => (piecewise_eq_of_mem _ _ _ y.prop).symm⟩
  · exact ⟨_, h'.compl, hx,
      (hg.restrict sᶜ).congr fun y => (piecewise_eq_of_notMem _ _ _ y.prop).symm⟩
theorem ZClosed.exists_regular_separating (hs : ZClosed s) (ht : ZClosed t)
    (h : Disjoint s t) :
    ∃ f : X → ℂ, Regular f ∧ (∀ x ∈ s, f x = 0) ∧ ∀ x ∈ t, f x = 1 := by
  have hI : vanishingIdeal s ⊔ vanishingIdeal t = ⊤ := by
    rw [← zeroLocus_eq_empty, zeroLocus_sup, zeroLocus_vanishingIdeal,
      zeroLocus_vanishingIdeal, hs.zClosure_eq, ht.zClosure_eq]
    exact h.inter_eq
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hI)
  refine ⟨_, regular_coord a, mem_vanishingIdeal.mp ha, fun x hx => ?_⟩
  have ex : a.val x + b.val x = 1 := congrFun (congrArg Subtype.val e) x
  rwa [mem_vanishingIdeal.mp hb x hx, add_zero] at ex
end
open Topology TopologicalSpace
noncomputable local instance (priority := high) _lhinst_e14b_zariski_1 : (X : Type) → [OAI.NumberTheory.Transcendence.Groups.Preaffine X] → TopologicalSpace.{0} X := @_root_.OAI.NumberTheory.Transcendence.Groups.zariski
public def toSpec (x : X) : PrimeSpectrum (coords X) :=
  ⟨RingHom.ker (point x), (isMaximal_ker_point x).isPrime⟩
@[simp] theorem toSpec_asIdeal (x : X) : (toSpec x).asIdeal = RingHom.ker (point x) := rfl
theorem preimage_toSpec_zeroLocus (I : Ideal (coords X)) :
    toSpec ⁻¹' PrimeSpectrum.zeroLocus (I : Set (coords X)) = zeroLocus I :=
  Set.ext fun x => (PrimeSpectrum.mem_zeroLocus (toSpec x) _).trans mem_zeroLocus_iff.symm
theorem continuous_toSpec : Continuous (toSpec (X := X)) := by
  apply continuous_iff_isClosed.mpr
  intro s hs
  obtain ⟨t, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus s).mp hs
  rw [← PrimeSpectrum.zeroLocus_span, preimage_toSpec_zeroLocus]
  exact zClosed_zeroLocus
theorem Regular.comap_toSpec {f : X → Y} (hf : Regular f) (x : X) :
    PrimeSpectrum.comap hf.pull.toRingHom (toSpec x) = toSpec (f x) :=
  PrimeSpectrum.ext (by ext; rfl)
theorem Regular.image_zeroLocus [Affine X] [ZSeparated Y]
    {f : X → Y} (hf : Regular f) (I : Ideal (coords X)) :
    f '' zeroLocus I =
      toSpec ⁻¹' (PrimeSpectrum.comap hf.pull.toRingHom ''
        PrimeSpectrum.zeroLocus (I : Set (coords X))) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨toSpec x, (PrimeSpectrum.mem_zeroLocus _ _).mpr (mem_zeroLocus_iff.mp hx),
      hf.comap_toSpec x⟩
  · rintro y ⟨p, hp, e⟩
    obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
    obtain ⟨x, rfl⟩ := isMaximal_iff_ker_point.mp hm
    have hle : RingHom.ker (point y) ≤ RingHom.ker (point (f x)) := by
      rw [← toSpec_asIdeal y, ← e, ← toSpec_asIdeal (f x), ← hf.comap_toSpec]
      exact Ideal.comap_mono hpm
    have heq := (isMaximal_ker_point y).eq_of_le (isMaximal_ker_point (f x)).ne_top hle
    refine ⟨x, mem_zeroLocus_iff.mpr (le_trans ?_ hpm), injective_ker_point heq.symm⟩
    exact (PrimeSpectrum.mem_zeroLocus _ _).mp hp
theorem Regular.range_eq_preimage_toSpec [Affine X] [ZSeparated Y]
    {f : X → Y} (hf : Regular f) :
    range f = toSpec ⁻¹' range (PrimeSpectrum.comap hf.pull.toRingHom) := by
  simpa using hf.image_zeroLocus ⊥
theorem Regular.zClosed_image_of_integral [Affine X] [ZSeparated Y]
    {f : X → Y} (hf : Regular f) (hi : hf.pull.toRingHom.IsIntegral)
    (hs : ZClosed s) : ZClosed (f '' s) := by
  rw [← hs.zClosure_eq, ← zeroLocus_vanishingIdeal, hf.image_zeroLocus]
  exact (PrimeSpectrum.isClosedMap_comap_of_isIntegral _ hi _
    (PrimeSpectrum.isClosed_zeroLocus _)).preimage continuous_toSpec
theorem Regular.pull_finitePresentation [ZFiniteType X] [ZFiniteType Y]
    {f : X → Y} (hf : Regular f) :
    hf.pull.toRingHom.FinitePresentation := by
  let := hf.pullAlgebra
  have := hf.pullAlgebra_tower
  have h := Algebra.FiniteType.of_restrictScalars_finiteType ℂ (coords Y) (coords X)
  exact RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp h)
theorem Regular.zConstructible_range [Affine X] [ZFiniteType Y] [ZSeparated Y]
    {f : X → Y} (hf : Regular f) : ZConstructible (range f) := by
  rw [hf.range_eq_preimage_toSpec]
  exact (PrimeSpectrum.isConstructible_range_comap hf.pull_finitePresentation).preimage
    continuous_toSpec (fun _ _ _ _ _ _ => isCompact_zariski _)
theorem ZConstructible.image [Affine X] [ZFiniteType Y] [ZSeparated Y]
    (hs : ZConstructible s) {f : X → Y} (hf : Regular f) :
    ZConstructible (f '' s) := by
  refine hs.induction_piece (P := fun s => ZConstructible (f '' s)) ?_ ?_
  · intro t ht d
    have := ht.affine
    have c := ((regular_coord d).restrict t).principalChart
    have := c.affine
    have h := ((hf.restrict t).comp c.regular).zConstructible_range
    rw [range_comp, c.range] at h
    have e : t ∩ {x | d.val x ≠ 0} =
        Subtype.val '' {x : t | t.domRestrict d.val x ≠ 0} := by
      ext x
      simp [Set.domRestrict, and_comm]
    rw [e, image_image]
    exact h
  · intro u v hu hv
    rw [image_union]
    exact hu.union hv
theorem Regular.exists_open_range [Affine X] [ZFiniteType Y] [ZSeparated Y]
    {f : X → Y} (hf : Regular f) :
    ∃ u, ZOpen u ∧ zClosure (range f) ∩ u ⊆ range f ∧
      zClosure (range f) ⊆ zClosure (zClosure (range f) ∩ u) :=
  hf.zConstructible_range.exists_relative_dense_open subset_zClosure (Subset.refl _)
public structure SpecPoints (A : Type) [CommRing A] [Algebra ℂ A] where
  hom : A →ₐ[ℂ] ℂ
namespace SpecPoints
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
theorem ext {x y : SpecPoints A} (h : x.hom = y.hom) : x = y := by
  cases x; cases y; congr
public instance : Preaffine (SpecPoints A) where
  coords := (AlgHom.pi hom).range
public def eval (A : Type) [CommRing A] [Algebra ℂ A] :
    A →ₐ[ℂ] coords (SpecPoints A) :=
  (AlgHom.pi hom).rangeRestrict
@[simp] theorem eval_apply (a : A) (x : SpecPoints A) :
    (eval A a).val x = x.hom a := rfl
theorem surjective_eval : Function.Surjective (eval A) := by
  rintro ⟨_, ⟨a, rfl⟩⟩
  exact ⟨a, rfl⟩
theorem injective_eval [Algebra.FiniteType ℂ A] [IsReduced A] :
    Function.Injective (eval A) :=
  (injective_iff_map_eq_zero _).mpr fun _ h =>
    eq_zero_of_forall_algHom ℂ ℂ (fun φ => congrFun (congrArg Subtype.val h) ⟨φ⟩)
public def coordsEquiv (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [IsReduced A] : A ≃ₐ[ℂ] coords (SpecPoints A) :=
  AlgEquiv.ofBijective (eval A) ⟨injective_eval, surjective_eval⟩
@[simp] theorem coordsEquiv_apply [Algebra.FiniteType ℂ A] [IsReduced A]
    (a : A) (x : SpecPoints A) :
    (coordsEquiv A a).val x = x.hom a := rfl
theorem comp_eval (x : SpecPoints A) : (point x).comp (eval A) = x.hom := rfl
public instance : ZSeparated (SpecPoints A) :=
  ⟨fun _ _ h => ext (by rw [← comp_eval, ← comp_eval, h])⟩
public instance [Algebra.FiniteType ℂ A] : Affine (SpecPoints A) where
  fg := (Subalgebra.fg_iff_finiteType _).mpr
    (Algebra.FiniteType.of_surjective (eval A) surjective_eval)
  bijective_point := ⟨point_injective, fun φ =>
    ⟨⟨φ.comp (eval A)⟩, (AlgHom.cancel_right surjective_eval).mp rfl⟩⟩
theorem regular_iff {f : X → SpecPoints A} :
    Regular f ↔ ∀ a, Regular (fun x => (f x).hom a) := by
  constructor
  · exact fun hf a => (regular_coord (eval A a)).comp hf
  · rintro h _ ⟨a, rfl⟩
    exact (h a).mem_coords
public def comap (f : A →ₐ[ℂ] B) (x : SpecPoints B) : SpecPoints A := ⟨x.hom.comp f⟩
theorem regular_comap (f : A →ₐ[ℂ] B) : Regular (comap f) :=
  regular_iff.mpr fun a => regular_coord (eval B (f a))
@[simp] theorem pull_eval (f : A →ₐ[ℂ] B) (a : A) :
    (regular_comap f).pull (eval A a) = eval B (f a) := rfl
public def ofPoint (x : X) : SpecPoints (coords X) := ⟨point x⟩
theorem regular_ofPoint : Regular (ofPoint (X := X)) :=
  regular_iff.mpr regular_coord
theorem zInducing_ofPoint : ZInducing (ofPoint (X := X)) :=
  regular_ofPoint.zInducing_iff.mpr fun g => ⟨eval _ g, rfl⟩
theorem zClosure_range_ofPoint :
    zClosure (range (ofPoint (X := X))) = univ := by
  apply eq_univ_of_forall
  rintro ⟨φ⟩
  apply zInducing_ofPoint.mem_zClosure_range_iff.mpr
  exact ⟨φ, (AlgHom.cancel_right surjective_eval).mp rfl⟩
theorem bijective_ofPoint [Affine X] : Function.Bijective (ofPoint (X := X)) :=
  ⟨zInducing_ofPoint.injective, by
    rintro ⟨φ⟩; obtain ⟨x, rfl⟩ := point_surjective φ; exact ⟨x, rfl⟩⟩
theorem comap_ofPoint {f : X → Y} (hf : Regular f) (x : X) :
    comap hf.pull (ofPoint x) = ofPoint (f x) := rfl
end SpecPoints
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
variable {K : Type} [Field K] [Algebra K ℂ]
theorem isRationalPoint_iff {z : ℂ} :
    IsRationalPoint K z ↔ z ∈ Set.range (algebraMap K ℂ) := by
  constructor
  · intro h
    have : CharZero K := CharZero.of_module ℂ
    exact (Fields.fixed_iff K z).mp (fun σ => h _ (fixes_algEquiv σ))
  · rintro ⟨x,rfl⟩
    exact isRationalPoint_algebraMap x
theorem isRationalPoint_iff_mem {F : IntermediateField K ℂ} {z : ℂ} :
    IsRationalPoint F z ↔ z ∈ F := by
  rw [isRationalPoint_iff]
  exact ⟨by rintro ⟨x,rfl⟩; exact x.2, fun h => ⟨⟨_,h⟩, rfl⟩⟩
variable {m n : Type}
theorem isRationalPoint_matrix_iff_range {A : Matrix m n ℂ} :
    IsRationalPoint K A ↔ ∃ A' : Matrix m n K, A'.map (algebraMap K ℂ) = A := by
  rw [isRationalPoint_matrix_iff]
  simp_rw [isRationalPoint_iff, Set.mem_range]
  exact ⟨fun h => by
    choose f hf using h
    exact ⟨of f, Matrix.ext hf⟩, by
    rintro ⟨A',rfl⟩ i j
    exact ⟨_,rfl⟩⟩
theorem isRationalPoint_gl_iff_range [Fintype n] [DecidableEq n] {g : GL n ℂ} :
    IsRationalPoint K g ↔ ∃ g' : GL n K,
      GeneralLinearGroup.map (algebraMap K ℂ) g' = g := by
  rw [isRationalPoint_gl_iff, isRationalPoint_matrix_iff_range]
  constructor
  · rintro ⟨A, hA⟩
    have u : IsUnit A := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      apply ne_zero_of_map (f := algebraMap K ℂ)
      change (algebraMap K ℂ).mapMatrix A = g.val at hA
      rw [RingHom.map_det, hA]
      exact ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero
    exact ⟨u.unit, Units.ext hA⟩
  · rintro ⟨g',rfl⟩
    exact ⟨g'.val,rfl⟩
namespace IsRationalPoint
variable [Fintype n] [Fintype m] {A : Matrix m n ℂ}
theorem exists_leftInverse [DecidableEq n]
    (h : IsRationalPoint K A) (hA : Function.Injective A.mulVec) :
    ∃ B : Matrix n m ℂ, IsRationalPoint K B ∧ B * A = 1 := by
  classical
  obtain ⟨A,rfl⟩ := isRationalPoint_matrix_iff_range.mp h
  have hi : Function.Injective (toLin' A) := by
    intro v w hvw
    have e : algebraMap K ℂ ∘ v = algebraMap K ℂ ∘ w := by
      apply hA
      funext i
      change A *ᵥ v = A *ᵥ w at hvw
      rw [← RingHom.map_mulVec, ← RingHom.map_mulVec, hvw]
    exact funext fun i => (algebraMap K ℂ).injective (congrFun e i)
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨B,rfl⟩ := toLin'.surjective f
  have he : B * A = 1 := toLin'.injective (by rw [toLin'_mul, hf, toLin'_one])
  refine ⟨B.map (algebraMap K ℂ), isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩, ?_⟩
  rw [← Matrix.map_mul, he, Matrix.map_one] <;> simp
theorem exists_rightInverse [DecidableEq m]
    (h : IsRationalPoint K A) (hA : Function.Surjective A.mulVec) :
    ∃ B : Matrix n m ℂ, IsRationalPoint K B ∧ A * B = 1 := by
  have h' : IsRationalPoint K Aᵀ :=
    isRationalPoint_matrix_iff.mpr fun _ _ => isRationalPoint_matrix_iff.mp h _ _
  have ht : Function.Injective Aᵀ.mulVec := by
    obtain ⟨B,hB⟩ := mulVec_surjective_iff_exists_right_inverse.mp hA
    intro x y hxy
    have h := congr_arg Bᵀ.mulVec hxy
    rwa [mulVec_mulVec, mulVec_mulVec, ← transpose_mul, hB, transpose_one,
      one_mulVec, one_mulVec] at h
  obtain ⟨B,hB,e⟩ := h'.exists_leftInverse ht
  exact ⟨Bᵀ, isRationalPoint_matrix_iff.mpr fun _ _ =>
    isRationalPoint_matrix_iff.mp hB _ _, by simpa using congr_arg transpose e⟩
end IsRationalPoint
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
open scoped TensorProduct
variable {X : Type} [HasSigma X] {K : Type} [Field K] [Algebra K ℂ]
variable {s : Set X} {ι : Type}
theorem DefinedOver.mem_span_iff (hs : DefinedOver K s)
    {f : s → ℂ} (hf : RationalOn K f)
    {u : Set (s → ℂ)} (hu : ∀ g ∈ u, RationalOn K g) :
    f ∈ Submodule.span ℂ u ↔ f ∈ Submodule.span K u := by
  refine ⟨fun h => ?_, fun h => Submodule.span_subset_span K ℂ u h⟩
  obtain ⟨b, hb, e, li⟩ := exists_linearIndependent ℂ u
  rw [← e, ← Subtype.range_val (s := b)] at h
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  rw [Finsupp.sum] at hc
  rw [← hc]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hci : IsRationalPoint K (c i) := by
    intro σ hσ
    apply sub_eq_zero.mp
    refine linearIndependent_iff'.mp li _ (fun j => σ (c j) - c j) ?_ i hi
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    rw [hc, sub_eq_zero]
    funext x
    let y : s := ⟨_, hs σ.symm hσ.symm x.prop⟩
    have hy : twist σ y.val = x.val := twist_twist_symm ..
    rw [← hf.twist_eq hσ hy, ← hc]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, twist_complex, map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← (hu _ (hb j.prop)).twist_eq hσ hy]
    rfl
  obtain ⟨a, ha⟩ := isRationalPoint_iff.mp hci
  rw [← ha, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hb i.prop))
theorem DefinedOver.linearIndependent_iff (hs : DefinedOver K s)
    {f : ι → s → ℂ} (hf : ∀ i, RationalOn K (f i)) :
    LinearIndependent ℂ f ↔ LinearIndependent K f := by
  simp only [linearIndependent_iff_notMem_span]
  refine forall_congr' fun i => not_congr (hs.mem_span_iff (hf i) ?_)
  rintro _ ⟨j,-,rfl⟩
  exact hf j
theorem DefinedOver.mem_adjoin_iff (hs : DefinedOver K s)
    {f : s → ℂ} (hf : RationalOn K f)
    {u : Set (s → ℂ)} (hu : ∀ g ∈ u, RationalOn K g) :
    f ∈ Algebra.adjoin ℂ u ↔ f ∈ Algebra.adjoin K u := by
  rw [← Subalgebra.mem_toSubmodule, ← Subalgebra.mem_toSubmodule (Algebra.adjoin K u),
    Algebra.adjoin_eq_span, Algebra.adjoin_eq_span]
  apply hs.mem_span_iff hf
  intro g hg
  exact Submonoid.closure_induction hu (rationalOn_const isRationalPoint_one)
    (fun _ _ _ _ ha hb => ha.mul hb) hg
theorem eq_zero_of_conjugates {c : ι → ℂ} (li : LinearIndependent K c)
    {I : Finset ι} {a : ι → ℂ}
    (h : ∀ σ : GalC, Fixes σ K → ∑ i ∈ I, σ (c i) * a i = 0) :
    ∀ i ∈ I, a i = 0 := by
  let s := {x | ∃ σ : GalC, Fixes σ K ∧ twist σ c = x}
  have hs : DefinedOver K s := by
    rintro τ hτ _ ⟨σ,hσ,rfl⟩
    exact ⟨σ.trans τ, hσ.trans hτ, twist_trans ..⟩
  let x : s := ⟨c, .refl _, .refl _, twist_refl c⟩
  let f (i : ι) (y : s) := y.val i
  have lf : LinearIndependent ℂ f :=
    (hs.linearIndependent_iff (fun _ _ _ _ _ _ => rfl)).mpr
      (LinearIndependent.of_comp (LinearMap.proj x) li)
  refine linearIndependent_iff'.mp lf I a ?_
  funext y
  obtain ⟨_, σ, hσ, rfl⟩ := y
  simpa [Finset.sum_apply, f, mul_comm] using h σ hσ
theorem DefinedOver.eq_zero_of_sum (hs : DefinedOver K s)
    {I : Finset ι} {c : ι → ℂ} (li : LinearIndependent K c)
    {f : ι → s → ℂ} (hf : ∀ i, RationalOn K (f i))
    (h : ∀ x, ∑ i ∈ I, c i * f i x = 0) :
    ∀ i ∈ I, f i = 0 := by
  intro i hi
  funext x
  refine eq_zero_of_conjugates li (a := fun j => f j x) ?_ i hi
  intro σ hσ
  let y : s := ⟨_, hs σ.symm hσ.symm x.prop⟩
  have hy : twist σ y.val = x.val := twist_twist_symm ..
  simp_rw [← fun j => (hf j).twist_eq hσ hy, twist_complex,
    ← map_mul, ← map_sum, h, map_zero]
theorem twist_mv_aeval {σ : GalC} (h : Fixes σ K) (x : ι → ℂ) (p : MvPolynomial ι K) :
    twist σ (MvPolynomial.aeval x p) = MvPolynomial.aeval (twist σ x) p :=
  MvPolynomial.comp_aeval_apply x h.algEquiv.toAlgHom p
theorem EquivariantOver.mv_aeval {g : X → ι → ℂ}
    (hg : EquivariantOver K g) (p : MvPolynomial ι K) :
    EquivariantOver K (fun x => MvPolynomial.aeval (g x) p) := by
  intro σ h x
  rw [twist_mv_aeval h, hg σ h]
theorem RationalOn.mv_aeval {g : s → ι → ℂ}
    (hg : RationalOn K g) (p : MvPolynomial ι K) :
    RationalOn K (fun x => MvPolynomial.aeval (g x) p) :=
  (equivariantOver_id.mv_aeval p).comp_rationalOn hg
variable [Preaffine X]
theorem mem_rcoords_iff {f : s → ℂ} :
    f ∈ rcoords K s ↔ Regular f ∧ RationalOn K f := by rw [regular_iff]; rfl
theorem Regular.mem_rcoords {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) :
    f ∈ rcoords K s := mem_rcoords_iff.mpr ⟨hf, hr⟩
theorem regular_rcoord (f : rcoords K s) : Regular f.val :=
  (mem_rcoords_iff.mp f.prop).1
theorem rationalOn_rcoord (f : rcoords K s) : RationalOn K f.val := f.prop.2
public def Regular.rcoord {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) : rcoords K s :=
  ⟨f, hf.mem_rcoords hr⟩
@[simp] theorem Regular.rcoord_val {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) :
    (hf.rcoord hr).val = f := rfl
theorem rcoords_complex : rcoords ℂ s = coords s := by
  ext
  simp [mem_rcoords_iff, regular_iff]
public def rcoordsMap (K : Type) [Field K] [Algebra K ℂ] (s : Set X) :
    rcoords K s →ₐ[K] coords s :=
  (rcoords K s).val.codRestrict ((coords s).restrictScalars K) (fun f => f.prop.1)
@[simp] theorem rcoordsMap_val (f : rcoords K s) :
    (rcoordsMap K s f).val = f.val := rfl
theorem rcoordsMap_injective : Function.Injective (rcoordsMap K s) :=
  fun _ _ h => Subtype.ext (congrArg (fun f : coords s => f.val) h)
public def rpoint (K : Type) [Field K] [Algebra K ℂ] (x : s) :
    rcoords K s →ₐ[K] ℂ :=
  ((point x).restrictScalars K).comp (rcoordsMap K s)
@[simp] theorem rpoint_apply (x : s) (f : rcoords K s) : rpoint K x f = f.val x := rfl
theorem rcoord_mv_aeval_apply (f : ι → rcoords K s) (p : MvPolynomial ι K) (x : s) :
    (MvPolynomial.aeval f p).val x = MvPolynomial.aeval (fun i => (f i).val x) p :=
  MvPolynomial.comp_aeval_apply f (rpoint K x) p
theorem DefinedOver.adjoin_rcoords (hs : DefinedOver K s)
    {u : Set (s → ℂ)} (hu : ∀ f ∈ u, RationalOn K f) (h : Algebra.adjoin ℂ u = coords s) :
    Algebra.adjoin K u = rcoords K s := by
  apply le_antisymm
  · refine Algebra.adjoin_le (fun f hf => ⟨?_, hu _ hf⟩)
    rw [← h]
    exact Algebra.subset_adjoin hf
  · intro f hf
    apply (hs.mem_adjoin_iff hf.2 hu).mp
    rw [h]
    exact hf.1
theorem ZInducing.adjoin_rcoords {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s) :
    Algebra.adjoin K (range fun i x => g x i) = rcoords K s :=
  hs.adjoin_rcoords (forall_mem_range.mpr (rationalOn_pi_iff.mp hr))
    (zInducing_pi_complex_iff.mp hg)
theorem ZInducing.adjoin_eq_top_rcoords {f : ι → rcoords K s}
    (hf : ZInducing fun x i => (f i).val x) (hs : DefinedOver K s) :
    Algebra.adjoin K (range f) = ⊤ := by
  apply Subalgebra.map_injective (f := (rcoords K s).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, ← range_comp, Algebra.map_top, Subalgebra.range_val]
  exact hf.adjoin_rcoords (rationalOn_pi_iff.mpr fun _ => rationalOn_rcoord _) hs
theorem ZInducing.surjective_aeval_rcoords {f : ι → rcoords K s}
    (hf : ZInducing fun x i => (f i).val x) (hs : DefinedOver K s) :
    Function.Surjective (MvPolynomial.aeval (R := K) f) := by
  rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range]
  exact hf.adjoin_eq_top_rcoords hs
theorem ZInducing.mem_rcoords_iff {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s)
    {f : s → ℂ} :
    f ∈ rcoords K s ↔ ∃ p : MvPolynomial ι K, ∀ x, MvPolynomial.aeval (g x) p = f x := by
  constructor
  · intro hf
    let v i := (hg.regular.apply i).rcoord (rationalOn_pi_iff.mp hr i)
    obtain ⟨p,hp⟩ := hg.surjective_aeval_rcoords (f := v) hs ⟨f,hf⟩
    exact ⟨p, fun x => (rcoord_mv_aeval_apply v p x).symm.trans
      (congrFun (congrArg Subtype.val hp) x)⟩
  · rintro ⟨p,hp⟩
    rw [← funext hp]
    exact (hg.regular.mv_aeval p).mem_rcoords (hr.mv_aeval p)
theorem ZInducing.regular_rationalOn_iff {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s)
    {f : s → ℂ} :
    Regular f ∧ RationalOn K f ↔
      ∃ p : MvPolynomial ι K, ∀ x, MvPolynomial.aeval (g x) p = f x :=
  Groups.mem_rcoords_iff.symm.trans (hg.mem_rcoords_iff hr hs)
theorem ZInducing.regular_equivariantOver_iff {g : X → ι → ℂ}
    (hg : ZInducing g) (hr : EquivariantOver K g) {f : X → ℂ} :
    Regular f ∧ EquivariantOver K f ↔
      ∃ p : MvPolynomial ι K, ∀ x, MvPolynomial.aeval (g x) p = f x := by
  constructor
  · rintro ⟨hf,he⟩
    obtain ⟨p,hp⟩ := ((hg.restrict univ).regular_rationalOn_iff
      (hr.restrict _) definedOver_univ).mp ⟨hf.restrict univ, he.restrict _⟩
    exact ⟨p, fun x => hp ⟨x,trivial⟩⟩
  · rintro ⟨p,hp⟩
    rw [← funext hp]
    exact ⟨hg.regular.mv_aeval p, hr.mv_aeval p⟩
variable [RationalFrame X]
theorem Regular.exists_extend_equivariantOver (hs : DefinedOver K s)
    {f : s → ℂ} (hf : Regular f) (hr : RationalOn K f) :
    ∃ g : X → ℂ, Regular g ∧ EquivariantOver K g ∧ ∀ x : s, g x = f x := by
  obtain ⟨ι,p,hp,hpr⟩ := exists_zInducing_rat X
  obtain ⟨q,hq⟩ := ((hp.restrict s).regular_rationalOn_iff
    ((hpr.of_rat K).restrict s) hs).mp ⟨hf,hr⟩
  exact ⟨_, hp.regular.mv_aeval q, (hpr.of_rat K).mv_aeval q, hq⟩
theorem DefinedOver.fg_rcoords [ZFiniteType X] (hs : DefinedOver K s) :
    (rcoords K s).FG := by
  obtain ⟨n,p,hp,hpr⟩ := exists_zInducing_fin_rat (ZFiniteType.fg X)
  exact Subalgebra.fg_def.mpr
    ⟨_, finite_range _, (hp.restrict s).adjoin_rcoords ((hpr.of_rat K).restrict s) hs⟩
theorem DefinedOver.finiteType_rcoords [ZFiniteType X] (hs : DefinedOver K s) :
    Algebra.FiniteType K (rcoords K s) :=
  (Subalgebra.fg_iff_finiteType _).mp hs.fg_rcoords
theorem adjoin_rcoords_eq_coords :
    Algebra.adjoin ℂ (rcoords K s : Set (s → ℂ)) = coords s := by
  refine le_antisymm (Algebra.adjoin_le fun _ hf => hf.1) ?_
  obtain ⟨ι,p,hp,hpr⟩ := exists_zInducing_rat X
  rw [← zInducing_pi_complex_iff.mp (hp.restrict s)]
  exact Algebra.adjoin_mono (range_subset_iff.mpr fun i =>
    ((hp.regular.apply i).restrict s).mem_rcoords
      ((equivariantOver_pi_iff.mp hpr i).of_rat K |>.restrict s))
theorem zInducing_rcoords :
    ZInducing (fun x (f : rcoords K s) => f.val x) :=
  zInducing_of_adjoin (adjoin_rcoords_eq_coords (K := K))
theorem adjoin_range_rcoordsMap :
    Algebra.adjoin ℂ (range (rcoordsMap K s)) = ⊤ :=
  zInducing_coord_iff.mp zInducing_rcoords
theorem span_range_rcoordsMap :
    Submodule.span ℂ (range (rcoordsMap K s)) = ⊤ := by
  rw [← show (⊤ : Subalgebra ℂ (coords s)).toSubmodule = ⊤ from rfl,
    ← adjoin_range_rcoordsMap (K := K), Algebra.adjoin_eq_span]
  exact congrArg (fun u : Submonoid (coords s) => Submodule.span ℂ (u : Set (coords s)))
    (Submonoid.closure_eq (rcoordsMap K s).range.toSubmonoid).symm
theorem span_rcoords :
    Submodule.span ℂ (rcoords K s : Set (s → ℂ)) = (coords s).toSubmodule := by
  rw [← adjoin_rcoords_eq_coords (K := K), Algebra.adjoin_eq_span]
  exact congrArg (fun u : Submonoid (s → ℂ) => Submodule.span ℂ (u : Set (s → ℂ)))
    (Submonoid.closure_eq (rcoords K s).toSubmonoid).symm
theorem surjective_baseChange_rcoordsMap :
    Function.Surjective (AlgHom.liftEquiv K ℂ _ _ (rcoordsMap K s)) := by
  rw [← AlgHom.range_eq_top]
  apply top_unique
  conv_lhs => rw [← adjoin_range_rcoordsMap (K := K)]
  exact Algebra.adjoin_le (range_subset_iff.mpr fun f =>
    ⟨1 ⊗ₜ f, (AlgHom.liftEquiv_tmul ..).trans (one_smul ..)⟩)
omit [RationalFrame X] in
theorem DefinedOver.injective_baseChange_rcoordsMap (hs : DefinedOver K s) :
    Function.Injective (AlgHom.liftEquiv K ℂ _ _ (rcoordsMap K s)) := by
  apply (injective_iff_map_eq_zero _).mpr
  let b := Module.Free.chooseBasis K ℂ
  intro z hz
  obtain ⟨f,rfl⟩ := TensorProduct.eq_repr_basis_left b z
  rw [Finsupp.sum, map_sum] at hz
  simp_rw [AlgHom.liftEquiv_tmul] at hz
  have he (x : s) : ∑ i ∈ f.support, b i * (f i).val x = 0 := by
    simpa [smul_eq_mul] using congrArg (point x) hz
  apply Finset.sum_eq_zero
  intro i hi
  have hv := hs.eq_zero_of_sum b.linearIndependent (fun j => rationalOn_rcoord (f j)) he i hi
  rw [show f i = 0 from Subtype.ext hv]
  exact TensorProduct.tmul_zero _ _
public def DefinedOver.baseChange (hs : DefinedOver K s) :
    ℂ ⊗[K] rcoords K s ≃ₐ[ℂ] coords s :=
  AlgEquiv.ofBijective _
    ⟨hs.injective_baseChange_rcoordsMap, surjective_baseChange_rcoordsMap⟩
@[simp] theorem DefinedOver.baseChange_tmul (hs : DefinedOver K s)
    (z : ℂ) (f : rcoords K s) :
    hs.baseChange (z ⊗ₜ f) = z • rcoordsMap K s f :=
  AlgHom.liftEquiv_tmul (rcoordsMap K s) z f
@[simp] theorem DefinedOver.baseChange_symm_rcoordsMap (hs : DefinedOver K s)
    (f : rcoords K s) :
    hs.baseChange.symm (rcoordsMap K s f) = 1 ⊗ₜ f :=
  hs.baseChange.injective (by simp)
theorem exists_rcoords_sum (b : Module.Basis ι K ℂ) (f : coords s) :
    ∃ (I : Finset ι) (g : ι → rcoords K s),
      ∑ i ∈ I, b i • rcoordsMap K s (g i) = f := by
  obtain ⟨z,rfl⟩ := surjective_baseChange_rcoordsMap (K := K) f
  obtain ⟨g,rfl⟩ := TensorProduct.eq_repr_basis_left b z
  exact ⟨g.support, g, by simp [Finsupp.sum, AlgHom.liftEquiv_tmul]⟩
theorem Regular.exists_rationalOn_sum (b : Module.Basis ι K ℂ)
    {f : s → ℂ} (hf : Regular f) :
    ∃ (I : Finset ι) (g : ι → s → ℂ), (∀ i, Regular (g i)) ∧ (∀ i, RationalOn K (g i)) ∧
      ∀ x, ∑ i ∈ I, b i * g i x = f x := by
  obtain ⟨I,g,hg⟩ := exists_rcoords_sum b hf.coord
  refine ⟨I, fun i => (g i).val, fun _ => regular_rcoord _, fun _ => rationalOn_rcoord _,
    fun x => ?_⟩
  simpa [smul_eq_mul] using congrArg (point x) hg
theorem Regular.exists_equivariantOver_sum (b : Module.Basis ι K ℂ)
    {f : X → ℂ} (hf : Regular f) :
    ∃ (I : Finset ι) (g : ι → X → ℂ), (∀ i, Regular (g i)) ∧
      (∀ i, EquivariantOver K (g i)) ∧ ∀ x, ∑ i ∈ I, b i * g i x = f x := by
  obtain ⟨I,g,hg,hr,h⟩ := (hf.restrict univ).exists_rationalOn_sum b
  have he : Regular (fun x => (⟨x,trivial⟩ : (univ : Set X))) := regular_id.subtype_mk _
  exact ⟨I, _, fun i => (hg i).comp he, fun i σ hσ x => hr i σ hσ x _ _, fun x => h _⟩
variable {x : X}
omit [RationalFrame X] in
theorem Regular.eq_zero_of_mem_zClosureOver {f : X → ℂ} (hf : Regular f)
    (he : EquivariantOver K f) (h : ∀ y ∈ s, f y = 0) (hx : x ∈ zClosureOver K s) :
    f x = 0 :=
  zClosureOver_minimal h hf.zClosed_eq_zero
    ((definedOver_singleton_iff.mpr isRationalPoint_zero).preimage he) hx
theorem ZClosed.exists_equivariantOver (hs : ZClosed s) (hd : DefinedOver K s) (hx : x ∉ s) :
    ∃ f : X → ℂ, Regular f ∧ EquivariantOver K f ∧ (∀ y ∈ s, f y = 0) ∧ f x ≠ 0 := by
  obtain ⟨f,hf,hfx⟩ := hs.exists_coord hx
  let b := Module.Free.chooseBasis K ℂ
  obtain ⟨I,g,hg,hr,h⟩ := (regular_coord f).exists_equivariantOver_sum b
  have hz := hd.eq_zero_of_sum (I := I) b.linearIndependent (fun i => (hr i).restrict s)
    (fun y => (h _).trans (hf _ y.prop))
  obtain ⟨i,hi,hix⟩ : ∃ i ∈ I, g i x ≠ 0 := by
    by_contra! hc
    exact hfx ((h x).symm.trans (Finset.sum_eq_zero fun i hi => by rw [hc i hi, mul_zero]))
  exact ⟨_,hg i,hr i,fun y hy => congrFun (hz i hi) ⟨y,hy⟩,hix⟩
theorem mem_zClosureOver_iff :
    x ∈ zClosureOver K s ↔
      ∀ f : X → ℂ, Regular f → EquivariantOver K f → (∀ y ∈ s, f y = 0) → f x = 0 := by
  refine ⟨fun hx _ hf he h => hf.eq_zero_of_mem_zClosureOver he h hx, fun h => ?_⟩
  by_contra hc
  obtain ⟨f,hf,he,hz,hn⟩ :=
    zClosed_zClosureOver.exists_equivariantOver definedOver_zClosureOver hc
  exact hn (h f hf he fun _ hy => hz _ (subset_zClosureOver hy))
theorem ZInducing.mem_zClosureOver_iff_polynomial {g : X → ι → ℂ}
    (hg : ZInducing g) (hr : EquivariantOver K g) :
    x ∈ zClosureOver K s ↔
      ∀ p : MvPolynomial ι K, (∀ y ∈ s, MvPolynomial.aeval (g y) p = 0) →
        MvPolynomial.aeval (g x) p = 0 := by
  rw [mem_zClosureOver_iff]
  refine ⟨fun h p => h _ (hg.regular.mv_aeval p) (hr.mv_aeval p), fun h f hf he => ?_⟩
  obtain ⟨p,hp⟩ := (hg.regular_equivariantOver_iff hr).mp ⟨hf,he⟩
  rw [← funext hp]
  exact h p
theorem DefinedOver.mem_zClosureOver_iff_rcoords
    (hs : DefinedOver K s) {t : Set s} {y : s} :
    y.val ∈ zClosureOver K (Subtype.val '' t) ↔
      ∀ f : rcoords K s, (∀ z ∈ t, f.val z = 0) → f.val y = 0 := by
  rw [mem_zClosureOver_iff]
  constructor
  · intro h f hf
    obtain ⟨g,hg,he,e⟩ := (regular_rcoord f).exists_extend_equivariantOver hs (rationalOn_rcoord f)
    rw [← e y]
    apply h g hg he
    rintro _ ⟨z,hz,rfl⟩
    rw [e z, hf z hz]
  · intro h f hf he hf0
    exact h ((hf.restrict s).rcoord (he.restrict s)) (fun _ hz => hf0 _ (mem_image_of_mem _ hz))
theorem ZInducing.mem_zClosureOver_iff_polynomial_on {g : s → ι → ℂ}
    (hg : ZInducing g) (hr : RationalOn K g) (hs : DefinedOver K s)
    {t : Set s} {y : s} :
    y.val ∈ zClosureOver K (Subtype.val '' t) ↔
      ∀ p : MvPolynomial ι K, (∀ z ∈ t, MvPolynomial.aeval (g z) p = 0) →
        MvPolynomial.aeval (g y) p = 0 := by
  rw [hs.mem_zClosureOver_iff_rcoords]
  refine ⟨fun h p => h ((hg.regular.mv_aeval p).rcoord (hr.mv_aeval p)), fun h f => ?_⟩
  obtain ⟨p,hp⟩ := (hg.mem_rcoords_iff hr hs).mp f.prop
  rw [← funext hp]
  exact h p
section
variable {A : Type*} [Semiring A] [Algebra K A] [Algebra ℂ A] [IsScalarTower K ℂ A]
public def DefinedOver.lift (hs : DefinedOver K s) (f : rcoords K s →ₐ[K] A) :
    coords s →ₐ[ℂ] A :=
  (AlgHom.liftEquiv K ℂ _ _ f).comp hs.baseChange.symm.toAlgHom
@[simp] theorem DefinedOver.lift_rcoordsMap (hs : DefinedOver K s)
    (f : rcoords K s →ₐ[K] A) (g : rcoords K s) :
    hs.lift f (rcoordsMap K s g) = f g := by
  simp [lift, AlgHom.liftEquiv_tmul]
end
theorem rcoordsMap_algHom_ext {A : Type*} [Semiring A] [Algebra ℂ A]
    {f g : coords s →ₐ[ℂ] A} (h : ∀ i, f (rcoordsMap K s i) = g (rcoordsMap K s i)) :
    f = g := by
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_range_rcoordsMap (K := K))
  rintro _ ⟨i,rfl⟩
  exact h i
theorem rpoint_injective [ZSeparated s] :
    Function.Injective (rpoint K : s → _) :=
  fun _ _ h => (zInducing_rcoords (K := K)).injective (funext (DFunLike.congr_fun h))
theorem DefinedOver.bijective_rpoint [Affine s] (hs : DefinedOver K s) :
    Function.Bijective (rpoint K : s → _) := by
  refine ⟨rpoint_injective, fun f => ?_⟩
  obtain ⟨x,hx⟩ := (Affine.bijective_point _).2 (hs.lift f)
  exact ⟨x, AlgHom.ext fun g =>
    (DFunLike.congr_fun hx (rcoordsMap K s g)).trans (hs.lift_rcoordsMap f g)⟩
theorem exists_extension_complex (R : Type) [CommRing R] [Algebra K R] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (_ : Algebra ℂ A)
      (_ : IsScalarTower K ℂ A) (j : R →ₐ[K] A), Function.Injective j :=
  ⟨ℂ ⊗[K] R, inferInstance, inferInstance, inferInstance, inferInstance,
    Algebra.TensorProduct.includeRight,
    Algebra.TensorProduct.includeRight_injective (algebraMap K ℂ).injective⟩
theorem DefinedOver.comap_map_rcoordsMap (hs : DefinedOver K s) (I : Ideal (rcoords K s)) :
    Ideal.comap (rcoordsMap K s) (I.map (rcoordsMap K s)) = I := by
  obtain ⟨A,_,_,_,_,j,hj⟩ := exists_extension_complex (K := K) (rcoords K s ⧸ I)
  let f := hs.lift (j.comp (Ideal.Quotient.mkₐ K I))
  have hf (g : rcoords K s) : rcoordsMap K s g ∈ RingHom.ker f ↔ g ∈ I := by
    rw [RingHom.mem_ker, hs.lift_rcoordsMap, AlgHom.comp_apply,
      map_eq_zero_iff j hj]
    exact Ideal.Quotient.eq_zero_iff_mem
  have le : I.map (rcoordsMap K s) ≤ RingHom.ker f :=
    Ideal.map_le_iff_le_comap.mpr fun g hg => (hf g).mpr hg
  exact le_antisymm (fun g hg => (hf g).mp (le hg)) Ideal.le_comap_map
theorem DefinedOver.rcoordsMap_mem_map_iff (hs : DefinedOver K s)
    {I : Ideal (rcoords K s)} {f : rcoords K s} :
    rcoordsMap K s f ∈ I.map (rcoordsMap K s) ↔ f ∈ I := by
  rw [← Ideal.mem_comap, hs.comap_map_rcoordsMap]
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
variable {X : Type} [Preaffine X] {s t u : Set X}
theorem ZIrreducible.of_dense (hs : ZIrreducible s) (h : s ⊆ Groups.zClosure t)
    (h' : t ⊆ Groups.zClosure s) : ZIrreducible t := by
  rw [← zIrreducible_zClosure_iff, ← Set.Subset.antisymm
    (zClosure_minimal h zClosed_zClosure) (zClosure_minimal h' zClosed_zClosure)]
  exact hs.zClosure
theorem ZIrreducible.of_subset_zClosure (hs : ZIrreducible s)
    (h : s ⊆ t) (h' : t ⊆ Groups.zClosure s) : ZIrreducible t :=
  hs.of_dense (h.trans subset_zClosure) h'
theorem ZIrreducible.inter_zClosure (hs : ZIrreducible s) (h : s ⊆ t) :
    ZIrreducible (t ∩ Groups.zClosure s) :=
  hs.of_subset_zClosure (subset_inter h subset_zClosure) inter_subset_right
theorem ZIsComponent.inter_zClosure_eq (hs : ZIsComponent s t) :
    t ∩ zClosure s = s :=
  (hs.eq (hs.irreducible.inter_zClosure hs.subset) inter_subset_left
    (subset_inter hs.subset subset_zClosure)).symm
section
namespace ZIsComponent
variable [ZFiniteType X]
theorem zClosure_dense_inter (hu : ZIsComponent u t) (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    zClosure (s ∩ u) = zClosure u := by
  apply Set.Subset.antisymm (zClosure_mono inter_subset_right)
  obtain ⟨v,hv,hne,hsub⟩ := hu.exists_open
  rw [← hu.irreducible.zClosure_inter hv (hne.mono (subset_inter hsub inter_subset_right))]
  apply zClosure_minimal _ zClosed_zClosure
  calc u ∩ v
    _ ⊆ v ∩ zClosure s := subset_inter inter_subset_right
      (inter_subset_left.trans (hu.subset.trans hd))
    _ ⊆ zClosure (v ∩ s) := hv.inter_zClosure
    _ ⊆ zClosure (s ∩ u) :=
      zClosure_mono fun _ ⟨hx,hy⟩ => ⟨hy, hsub ⟨h hy,hx⟩⟩
theorem dense_inter (hu : ZIsComponent u t) (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    ZIsComponent (s ∩ u) s := by
  have e := hu.zClosure_dense_inter h hd
  refine ⟨?_, inter_subset_left, fun v hv hvs huv => subset_inter hvs ?_⟩
  · rw [← zIrreducible_zClosure_iff, e]
    exact hu.irreducible.zClosure
  · refine (subset_inter (hvs.trans h) subset_zClosure).trans <|
      hu.maximal (hv.inter_zClosure (hvs.trans h)) inter_subset_left
        (subset_inter hu.subset ?_)
    exact subset_zClosure.trans (e ▸ zClosure_mono huv)
theorem extend (hu : ZIsComponent u s) (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    ZIsComponent (t ∩ zClosure u) t := by
  obtain ⟨v,hv,huv⟩ := hu.irreducible.exists_component (hu.subset.trans h)
  rw [hu.eq (hv.dense_inter h hd).irreducible inter_subset_left (subset_inter hu.subset huv),
    hv.zClosure_dense_inter h hd, hv.inter_zClosure_eq]
  exact hv
theorem zClosure_component (hu : ZIsComponent u s) : ZIsComponent (zClosure u) (zClosure s) := by
  have := hu.extend subset_zClosure (Subset.rfl (s := Groups.zClosure s))
  rwa [inter_eq_self_of_subset_right (zClosure_mono hu.subset)] at this
end ZIsComponent
end
variable [HasSigma X] [RationalFrame X]
variable {K : Type} [Field K] [Algebra K ℂ]
omit [RationalFrame X] in
public instance : IsReduced (rcoords K s) :=
  isReduced_of_injective (rcoordsMap K s) rcoordsMap_injective
theorem DefinedOver.isRationalPoint_iff_rcoords [ZSeparated s]
    (hs : DefinedOver K s) {x : s} :
    IsRationalPoint K x.val ↔
      ∀ f : rcoords K s, f.val x ∈ Set.range (algebraMap K ℂ) := by
  simp only [← isRationalPoint_iff]
  refine ⟨fun h f => (rationalOn_rcoord f).isRationalPoint h, fun h σ hσ => ?_⟩
  let y : s := ⟨_, hs σ hσ x.prop⟩
  have e : y = x := (zInducing_rcoords (K := K)).injective <| funext fun f =>
    ((rationalOn_rcoord f).twist_eq hσ (x := x) (x' := y) rfl).symm.trans (h f σ hσ)
  exact congrArg Subtype.val e
theorem DefinedOver.exists_isRationalPoint_algHom [Affine s]
    (hs : DefinedOver K s) (φ : rcoords K s →ₐ[K] K) :
    ∃ x : s, IsRationalPoint K x.val ∧ ∀ f : rcoords K s, f.val x = algebraMap K ℂ (φ f) := by
  obtain ⟨x,hx⟩ := hs.bijective_rpoint.2 ((Algebra.ofId K ℂ).comp φ)
  exact ⟨x, hs.isRationalPoint_iff_rcoords.mpr fun f => ⟨φ f, (DFunLike.congr_fun hx f).symm⟩,
    DFunLike.congr_fun hx⟩
section
variable [Affine X] [IsAlgClosed K]
theorem ZClosed.zClosure_isRationalPoint (hs : ZClosed s) (hd : DefinedOver K s) :
    zClosure {x | x ∈ s ∧ IsRationalPoint K x} = s := by
  set t := {x | x ∈ s ∧ IsRationalPoint K x}
  have ht : DefinedOver K t := .of_isRationalPoint fun _ h => h.2
  apply Set.Subset.antisymm (zClosure_minimal (fun _ h => h.1) hs)
  rw [← ht.zClosureOver_eq]
  have := hs.affine
  have := hd.finiteType_rcoords
  refine fun x hx => mem_zClosureOver_iff.mpr fun f hf he hz => ?_
  let g := (hf.restrict s).rcoord (he.restrict s)
  have hg : g = 0 := by
    apply eq_zero_of_forall_algHom K K
    intro φ
    obtain ⟨y,hy,e⟩ := hd.exists_isRationalPoint_algHom φ
    apply (algebraMap K ℂ).injective
    rw [← e, map_zero]
    exact hz _ ⟨y.prop,hy⟩
  exact congrFun (congrArg Subtype.val hg) ⟨x,hx⟩
theorem zClosure_isRationalPoint :
    zClosure {x : X | IsRationalPoint K x} = univ := by
  simpa using (zClosed_univ (X := X)).zClosure_isRationalPoint (definedOver_univ (K := K))
theorem ZConstructible.zClosure_isRationalPoint_of_closure (hs : ZConstructible s)
    (hd : DefinedOver K (zClosure s)) :
    zClosure {x | x ∈ s ∧ IsRationalPoint K x} = zClosure s := by
  apply Set.Subset.antisymm (zClosure_mono fun _ h => h.1)
  obtain ⟨u,hu,hsub,hde⟩ := hs.exists_relative_dense_open subset_zClosure (Subset.refl _)
  refine hde.trans (zClosure_minimal ?_ zClosed_zClosure)
  rw [inter_comm, ← zClosed_zClosure.zClosure_isRationalPoint hd]
  exact hu.inter_zClosure.trans (zClosure_mono fun _ h => ⟨hsub ⟨h.2.1,h.1⟩,h.2.2⟩)
theorem ZConstructible.zClosure_isRationalPoint (hs : ZConstructible s)
    (hd : DefinedOver K s) :
    zClosure {x | x ∈ s ∧ IsRationalPoint K x} = zClosure s :=
  hs.zClosure_isRationalPoint_of_closure hd.zClosure
theorem ZConstructible.exists_isRationalPoint (hs : ZConstructible s)
    (hd : DefinedOver K s) (hn : s.Nonempty) :
    ∃ x ∈ s, IsRationalPoint K x := by
  change Set.Nonempty {x | x ∈ s ∧ IsRationalPoint K x}
  rwa [← zClosure_nonempty, hs.zClosure_isRationalPoint hd, zClosure_nonempty]
theorem ZClosed.exists_isRationalPoint (hs : ZClosed s)
    (hd : DefinedOver K s) (hn : s.Nonempty) :
    ∃ x ∈ s, IsRationalPoint K x :=
  hs.zConstructible.exists_isRationalPoint hd hn
theorem ZIsComponent.definedOver (ht : ZIsComponent t s)
    (hs : DefinedOver K s) :
    DefinedOver K t := by
  let q := {x | x ∈ zClosure s ∧ IsRationalPoint K x}
  have hq : zClosure q = zClosure s := zClosed_zClosure.zClosure_isRationalPoint hs.zClosure
  have ht' := ht.zClosure_component
  have e := ht'.zClosure_dense_inter (fun x (hx : x ∈ q) => hx.1) hq.ge
  rw [zClosure_zClosure] at e
  rw [← ht.inter_zClosure_eq, ← e]
  exact hs.inter (DefinedOver.of_isRationalPoint fun _ h => h.1.2).zClosure
theorem ZIrreducible.zClosureOver_irreducible (hs : ZIrreducible s) :
    ZIrreducible (zClosureOver K s) := by
  obtain ⟨t,ht,hst⟩ := hs.exists_component (subset_zClosureOver (K := K))
  have h := zClosureOver_minimal hst (ht.zClosed zClosed_zClosureOver)
    (ht.definedOver definedOver_zClosureOver)
  rw [h.antisymm ht.subset]
  exact ht.irreducible
theorem zIrreducible_zClosureOver_singleton (x : X) :
    ZIrreducible (zClosureOver K {x}) :=
  zIrreducible_singleton.zClosureOver_irreducible
end
section
variable [ZFiniteType X]
theorem ZInducing.finite_equations_zClosureOver {ι : Type} {g : X → ι → ℂ}
    (hg : ZInducing g) (hr : EquivariantOver K g) (s : Set X) :
    ∃ p : Finset (MvPolynomial ι K),
      zClosureOver K s = {x | ∀ f ∈ p, MvPolynomial.aeval (g x) f = 0} := by
  classical
  let u := {f : MvPolynomial ι K | ∀ y ∈ s, MvPolynomial.aeval (g y) f = 0}
  let S (f : MvPolynomial ι K) := {x | MvPolynomial.aeval (g x) f = 0}
  obtain ⟨t, ht⟩ := exists_finite_iInter_zClosed (f := fun f : u => S f.val)
    (fun _ => (hg.regular.mv_aeval _).zClosed_eq_zero)
  refine ⟨t.image Subtype.val, ?_⟩
  calc
    _ = ⋂ f : u, S f.val := by
      ext x
      rw [hg.mem_zClosureOver_iff_polynomial hr, mem_iInter, Subtype.forall]
      rfl
    _ = _ := by
      rw [← ht]
      ext
      simp [S]
theorem ZClosed.exists_finite_params (hs : ZClosed s) (hd : DefinedOver K s) :
    ∃ a : Finset K, ∀ σ : GalC, (∀ k ∈ a, σ (algebraMap K ℂ k) = algebraMap K ℂ k) →
      MapsTo (twist σ) s s := by
  classical
  obtain ⟨ι,g,hg,hr⟩ := exists_zInducing_rat X
  obtain ⟨p,hp⟩ := hg.finite_equations_zClosureOver (hr.of_rat K) s
  rw [hs.zClosureOver_eq hd] at hp
  have H (f : MvPolynomial ι K) :
      ∃ a : Finset K, ∀ σ : GalC, (∀ k ∈ a, σ (algebraMap K ℂ k) = algebraMap K ℂ k) →
        ∀ x : X,
          σ (MvPolynomial.aeval (g x) f) = MvPolynomial.aeval (g (twist σ x)) f := by
    induction f using MvPolynomial.induction_on with
    | C k =>
      exact ⟨{k}, fun _ h _ => by simpa using h k (by simp)⟩
    | add _ _ ha hb =>
      obtain ⟨a,ha⟩ := ha
      obtain ⟨b,hb⟩ := hb
      refine ⟨a ∪ b, fun σ h x => ?_⟩
      rw [map_add, map_add, map_add,
        ha σ (fun _ hk => h _ (Finset.mem_union_left _ hk)),
        hb σ (fun _ hk => h _ (Finset.mem_union_right _ hk))]
    | mul_X _ i ha =>
      obtain ⟨a,ha⟩ := ha
      refine ⟨a, fun σ h x => ?_⟩
      rw [map_mul, map_mul, map_mul, ha σ h, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, ← hr σ (.rat _)]
      rfl
  choose a ha using H
  rw [hp]
  refine ⟨p.biUnion a, fun σ h x hx f hf => ?_⟩
  rw [← ha f σ (fun _ hk => h _ (Finset.mem_biUnion.mpr ⟨f,hf,hk⟩)), hx f hf, map_zero]
end
variable {L : Type} [Field L] [Algebra L ℂ]
public def zConjugates (K : Type) [Field K] [Algebra K ℂ] (s : Set X) : Set (Set X) :=
  {t | ∃ σ : GalC, Fixes σ K ∧ twist σ '' s = t}
omit [RationalFrame X] in
theorem zClosureOver_eq_zClosure_sUnion (s : Set X) :
    zClosureOver K s = zClosure (⋃₀ zConjugates K s) := by
  unfold zClosureOver
  congr 1
  ext
  simp [zConjugates]
theorem ZClosed.zClosureOver_eq_sUnion (hs : ZClosed s) (hf : (zConjugates K s).Finite) :
    zClosureOver K s = ⋃₀ zConjugates K s := by
  have := hf.to_subtype
  rw [zClosureOver_eq_zClosure_sUnion, sUnion_eq_iUnion]
  apply ZClosed.zClosure_eq
  apply zClosed_iUnion
  rintro ⟨_,σ,-,rfl⟩
  exact hs.image_twist σ
section Finite
omit [Preaffine X] [RationalFrame X]
theorem DefinedOver.image_twist_eq_of_agree (hs : DefinedOver L s)
    {σ τ : GalC} (h : ∀ x : L, σ (algebraMap L ℂ x) = τ (algebraMap L ℂ x)) :
    twist σ '' s = twist τ '' s := by
  have hfix : Fixes (σ.trans τ.symm) L := fun x => by
    rw [RingEquiv.trans_apply, h, τ.symm_apply_apply]
  conv_rhs => rw [← hs.image_twist hfix, image_image]
  simp only [twist_trans, twist_twist_symm]
variable (K) [Algebra K L] [IsScalarTower K L ℂ]
theorem DefinedOver.finite_zConjugates [FiniteDimensional K L] (hs : DefinedOver L s) :
    (zConjugates K s).Finite := by
  choose σ hσ e using fun t : zConjugates K s => t.prop
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective
    (fun t => (hσ t).algEquiv.toAlgHom.comp (IsScalarTower.toAlgHom K L ℂ)) ?_
  intro t u h
  apply Subtype.ext
  rw [← e t, ← e u]
  exact hs.image_twist_eq_of_agree (DFunLike.congr_fun h)
end Finite
section
variable [ZFiniteType X]
variable (K) [Algebra K L] [Algebra.IsAlgebraic K L]
omit [Algebra K ℂ] in
theorem ZClosed.definedOver_finite (hs : ZClosed s) (hd : DefinedOver L s) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ DefinedOver E s := by
  obtain ⟨a,ha⟩ := hs.exists_finite_params hd
  let E := IntermediateField.adjoin K (a : Set L)
  exact ⟨E, IntermediateField.finiteDimensional_adjoin fun _ _ =>
      (Algebra.IsAlgebraic.isAlgebraic _).isIntegral,
    fun σ h => ha σ (fun k hk =>
      h ⟨k, IntermediateField.subset_adjoin K (a : Set L) hk⟩)⟩
variable (L)
omit [Algebra K ℂ] in
theorem exists_zClosureOver_finite (s : Set X) :
    ∃ E : IntermediateField K L,
      FiniteDimensional K E ∧ zClosureOver E s = zClosureOver L s := by
  obtain ⟨E,hE,hd⟩ := (zClosed_zClosureOver (K := L) (s := s)).definedOver_finite K
    definedOver_zClosureOver
  exact ⟨E,hE,(zClosureOver_minimal subset_zClosureOver zClosed_zClosureOver hd).antisymm
    zClosureOver_anti⟩
variable [IsScalarTower K L ℂ]
theorem ZClosed.finite_zConjugates (hs : ZClosed s) (hd : DefinedOver L s) :
    (zConjugates K s).Finite := by
  obtain ⟨E,hE,he⟩ := hs.definedOver_finite K hd
  exact he.finite_zConjugates K
theorem finite_zConjugates_zClosureOver (s : Set X) :
    (zConjugates K (zClosureOver L s)).Finite :=
  zClosed_zClosureOver.finite_zConjugates K L definedOver_zClosureOver
theorem zClosureOver_eq_sUnion (s : Set X) :
    zClosureOver K s = ⋃₀ zConjugates K (zClosureOver L s) := by
  rw [← zClosed_zClosureOver.zClosureOver_eq_sUnion (finite_zConjugates_zClosureOver K L s)]
  exact (zClosureOver_mono subset_zClosureOver).antisymm
    (zClosureOver_minimal zClosureOver_anti zClosed_zClosureOver definedOver_zClosureOver)
end
section
variable [Affine X]
variable (K L) [Algebra K L] [IsScalarTower K L ℂ] [Algebra.IsAlgebraic K L] [IsAlgClosed L]
theorem ZIrreducible.component_mem_zConjugates (hs : ZIrreducible s)
    (ht : ZIsComponent t (zClosureOver K s)) :
    t ∈ zConjugates K (zClosureOver L s) := by
  have sub := ht.subset
  rw [zClosureOver_eq_sUnion K L] at sub
  have hclosed : ∀ u ∈ zConjugates K (zClosureOver L s), ZClosed u := by
    rintro _ ⟨σ,-,rfl⟩
    exact zClosed_zClosureOver.image_twist _
  obtain ⟨_,⟨σ,hσ,rfl⟩,hu⟩ := ht.irreducible.subset_sUnion
    (finite_zConjugates_zClosureOver K L s) hclosed sub
  exact ⟨σ,hσ,(ht.eq (hs.zClosureOver_irreducible.image_twist _)
    (image_subset_iff.mpr fun _ hx => definedOver_zClosureOver σ hσ
      (zClosureOver_anti hx)) hu).symm⟩
theorem ZIrreducible.isComponent_zClosureOver (hs : ZIrreducible s) :
    ZIsComponent (zClosureOver L s) (zClosureOver K s) := by
  obtain ⟨t,ht,-⟩ := hs.exists_component (subset_zClosureOver (K := K))
  obtain ⟨σ,hσ,rfl⟩ := hs.component_mem_zConjugates K L ht
  have h := ht.image_twist σ.symm
  rwa [definedOver_zClosureOver.image_twist hσ.symm, image_image,
    show (fun x : X => twist σ.symm (twist σ x)) = id from
      funext (twist_symm_twist σ), image_id] at h
theorem ZIrreducible.zComponents_zClosureOver (hs : ZIrreducible s) :
    zComponents (zClosureOver K s) = zConjugates K (zClosureOver L s) := by
  refine Set.ext fun t => ⟨hs.component_mem_zConjugates K L, ?_⟩
  rintro ⟨σ,hσ,rfl⟩
  have h := (hs.isComponent_zClosureOver K L).image_twist σ
  rw [definedOver_zClosureOver.image_twist hσ] at h
  exact h
theorem ZIrreducible.component_eq_zClosureOver (hs : ZIrreducible s)
    (ht : ZIsComponent t (zClosureOver K s)) (h : s ⊆ t) :
    t = zClosureOver L s :=
  ((hs.isComponent_zClosureOver K L).eq ht.irreducible ht.subset
    (zClosureOver_minimal h (ht.zClosed zClosed_zClosureOver)
      (ht.definedOver (definedOver_zClosureOver.mono L)))).symm
end
open Matrix
omit [RationalFrame X] [HasSigma X] in
theorem PrincipalChart.zClosure_preimage {Y : Type} [Preaffine Y]
    {f : X → Y} {d : Y → ℂ} (h : PrincipalChart f d) (v : Set Y) :
    zClosure (f ⁻¹' v) = f ⁻¹' zClosure v :=
  letI := zariski X
  letI := zariski Y
  (h.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage h.regular.continuous v).symm
variable {ι m n : Type}
theorem zClosure_pi_grid {u : ι → Set ℂ} (hu : ∀ i, (u i).Infinite) :
    zClosure {x : ι → ℂ | ∀ i, x i ∈ u i} = univ := by
  refine eq_univ_of_forall fun x => zInducing_id.mem_zClosure_iff_polynomial.mpr fun p hp => ?_
  have h : p = 0 := by
    apply MvPolynomial.funext_set u hu
    intro y hy
    rw [map_zero]
    exact hp y (fun i => hy i (mem_univ i))
  rw [h, map_zero]
theorem zClosure_matrix_grid {u : m → n → Set ℂ} (hu : ∀ i j, (u i j).Infinite) :
    zClosure {x : Matrix m n ℂ | ∀ i j, x i j ∈ u i j} = univ := by
  let f (x : m × n → ℂ) := Matrix.of fun i j => x (i,j)
  have hf : Regular f := regular_matrix_iff.mpr fun i j => regular_apply (i,j)
  have hm : MapsTo f {x | ∀ ij, x ij ∈ u ij.1 ij.2} {x | ∀ i j, x i j ∈ u i j} :=
    fun _ hx i j => hx (i,j)
  have h := hf.mapsTo_zClosure hm
  rw [zClosure_pi_grid (fun ij : m × n => hu ij.1 ij.2)] at h
  exact eq_univ_of_forall fun x => h (mem_univ (fun ij : m × n => x ij.1 ij.2))
variable (K)
theorem infinite_isRationalPoint :
    Set.Infinite {x : ℂ | IsRationalPoint K x} := by
  have : CharZero K := CharZero.of_module ℂ
  simp only [isRationalPoint_iff, ofPred_mem_eq]
  exact infinite_range_of_injective (algebraMap K ℂ).injective
theorem zClosure_complex_isRationalPoint :
    zClosure {x : ℂ | IsRationalPoint K x} = univ :=
  zClosure_eq_univ_of_infinite (infinite_isRationalPoint K)
theorem zClosure_units_isRationalPoint :
    zClosure {x : ℂˣ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_units_iff]
  change zClosure (Units.val ⁻¹' {x : ℂ | IsRationalPoint K x}) = _
  rw [principalChart_units.zClosure_preimage, zClosure_complex_isRationalPoint, preimage_univ]
theorem zClosure_pi_isRationalPoint :
    zClosure {x : ι → ℂ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_pi_iff]
  exact zClosure_pi_grid (fun _ => infinite_isRationalPoint K)
theorem zClosure_matrix_isRationalPoint :
    zClosure {x : Matrix m n ℂ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_matrix_iff]
  exact zClosure_matrix_grid (fun _ _ => infinite_isRationalPoint K)
variable [Fintype n] [DecidableEq n]
theorem zClosure_GL_isRationalPoint :
    zClosure {x : GL n ℂ | IsRationalPoint K x} = univ := by
  simp only [isRationalPoint_gl_iff]
  change zClosure (Units.val ⁻¹' {x : Matrix n n ℂ | IsRationalPoint K x}) = _
  rw [principalChart_GL.zClosure_preimage, zClosure_matrix_isRationalPoint, preimage_univ]
theorem zClosure_range_GL_map :
    zClosure (range (GeneralLinearGroup.map (algebraMap K ℂ) : GL n K → GL n ℂ)) = univ := by
  simpa only [isRationalPoint_gl_iff_range, ← mem_range, ofPred_mem_eq] using
    zClosure_GL_isRationalPoint K (n := n)
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
noncomputable local instance (priority := high) _lhinst_2b95_zariski_1 : (X : Type) → [OAI.NumberTheory.Transcendence.Groups.Preaffine X] → TopologicalSpace.{0} X := @_root_.OAI.NumberTheory.Transcendence.Groups.zariski
variable {X Y : Type} [Preaffine X] [Group X] [Preaffine Y] [Group Y]
variable {G H : Subgroup X} {s : Set X}
@[simp] theorem zClosed_subgroup_top : ZClosed ((⊤ : Subgroup X) : Set X) :=
  zClosed_univ
@[simp] theorem zClosed_subgroup_bot [ZSeparated X] : ZClosed ((⊥ : Subgroup X) : Set X) :=
  zClosed_singleton
theorem ZClosed.comap {H : Subgroup Y} (hH : ZClosed (H : Set Y))
    {f : X →* Y} (hf : Regular f) :
    ZClosed (H.comap f : Set X) :=
  hH.preimage hf
theorem Regular.zClosed_ker [ZSeparated Y] {f : X →* Y} (hf : Regular f) :
    ZClosed (f.ker : Set X) :=
  hf.zClosed_eq regular_const
theorem ZClosed.inf (hG : ZClosed (G : Set X)) (hH : ZClosed (H : Set X)) :
    ZClosed ((G ⊓ H : Subgroup X) : Set X) :=
  hG.inter hH
theorem zClosed_iInf {ι : Sort*} {G : ι → Subgroup X} (h : ∀ i, ZClosed (G i : Set X)) :
    ZClosed ((⨅ i, G i : Subgroup X) : Set X) := by
  rw [Subgroup.coe_iInf]
  exact zClosed_iInter h
theorem ZClosed.subgroupOf (hG : ZClosed (G : Set X)) (H : Subgroup X) :
    ZClosed (G.subgroupOf H : Set H) :=
  hG.comap (regular_subgroup_subtype H)
theorem ZClosed.map_subtype (hG : ZClosed (G : Set X)) {H : Subgroup G}
    (hH : ZClosed (H : Set G)) :
    ZClosed (H.map G.subtype : Set X) :=
  hG.image_val hH
theorem ZClosed.of_subgroupOf (hH : ZClosed (H : Set X)) (h : G ≤ H)
    (hG : ZClosed (G.subgroupOf H : Set H)) :
    ZClosed (G : Set X) := by
  rw [← Subgroup.map_subgroupOf_eq_of_le h]
  exact hH.map_subtype hG
theorem ZClosed.prod_subgroup (hG : ZClosed (G : Set X)) {H : Subgroup Y}
    (hH : ZClosed (H : Set Y)) :
    ZClosed (G.prod H : Set (X × Y)) :=
  hG.prod hH
theorem ZClosed.affine_subgroup [Affine X] (hG : ZClosed (G : Set X)) : Affine G :=
  hG.affine
theorem affine_subgroup_iff [Affine X] :
    Affine G ↔ ZClosed (G : Set X) :=
  affine_iff_zClosed
private instance sepCont [RegularMul X] : SeparatelyContinuousMul X where
  continuous_const_mul := (regular_const.mul regular_id').continuous
  continuous_mul_const := (regular_id'.mul regular_const).continuous
section
variable [RegularMul X]
theorem ZOpen.zClosed_subgroup (hG : ZOpen (G : Set X)) : ZClosed (G : Set X) :=
  G.isClosed_of_isOpen hG
theorem ZOpen.zOpen_subgroup (hs : ZOpen s) (hn : s.Nonempty) (h : s ⊆ G) :
    ZOpen (G : Set X) := by
  obtain ⟨_, hx⟩ := hn
  exact G.isOpen_of_mem_nhds (Filter.mem_of_superset (hs.isOpen.mem_nhds hx) h)
theorem ZOpen.subgroup_mono (hG : ZOpen (G : Set X)) (h : G ≤ H) :
    ZOpen (H : Set X) :=
  hG.zOpen_subgroup ⟨_, G.one_mem⟩ h
theorem ZClosed.zOpen_of_finiteIndex (hG : ZClosed (G : Set X)) [G.FiniteIndex] :
    ZOpen (G : Set X) :=
  G.isOpen_of_isClosed_of_finiteIndex hG
theorem ZOpen.finiteIndex [ZFiniteType X] (hG : ZOpen (G : Set X)) : G.FiniteIndex :=
  Subgroup.finiteIndex_iff_finite_quotient.mpr (G.quotient_finite_of_isOpen hG)
theorem zOpen_subgroup_iff [ZFiniteType X] :
    ZOpen (G : Set X) ↔ ZClosed (G : Set X) ∧ G.FiniteIndex :=
  ⟨fun h => ⟨h.zClosed_subgroup, h.finiteIndex⟩,
    fun ⟨h, _⟩ => h.zOpen_of_finiteIndex⟩
end
theorem zSubgroupClosure_le_iff (hG : ZClosed (G : Set X)) :
    zSubgroupClosure s ≤ G ↔ s ⊆ G :=
  ⟨fun h => (subset_zSubgroupClosure s).trans h, fun h => zSubgroupClosure_minimal h hG⟩
theorem zClosure_subset_zSubgroupClosure (s : Set X) :
    zClosure s ⊆ zSubgroupClosure s :=
  zClosure_minimal (subset_zSubgroupClosure s) (zClosed_zSubgroupClosure s)
theorem closure_le_zSubgroupClosure (s : Set X) :
    Subgroup.closure s ≤ zSubgroupClosure s :=
  (Subgroup.closure_le _).mpr (subset_zSubgroupClosure s)
@[simp] theorem zSubgroupClosure_zClosure (s : Set X) :
    zSubgroupClosure (zClosure s) = zSubgroupClosure s :=
  le_antisymm (zSubgroupClosure_minimal (zClosure_subset_zSubgroupClosure s)
    (zClosed_zSubgroupClosure s)) (zSubgroupClosure_mono subset_zClosure)
@[simp] theorem zSubgroupClosure_closure (s : Set X) :
    zSubgroupClosure (Subgroup.closure s : Set X) = zSubgroupClosure s :=
  le_antisymm (zSubgroupClosure_minimal (closure_le_zSubgroupClosure s)
    (zClosed_zSubgroupClosure s)) (zSubgroupClosure_mono Subgroup.subset_closure)
@[simp] theorem zSubgroupClosure_zSubgroupClosure (s : Set X) :
    zSubgroupClosure (zSubgroupClosure s : Set X) = zSubgroupClosure s :=
  (zClosed_zSubgroupClosure s).zSubgroupClosure_eq
theorem Regular.mapsTo_zSubgroupClosure {t : Set Y} {f : X →* Y}
    (hf : Regular f) (h : MapsTo f s t) :
    MapsTo f (zSubgroupClosure s) (zSubgroupClosure t) :=
  (zSubgroupClosure_le_iff ((zClosed_zSubgroupClosure t).comap hf)).mpr
    (fun _ hx => subset_zSubgroupClosure t (h hx))
theorem Regular.map_zSubgroupClosure_le {f : X →* Y} (hf : Regular f) (s : Set X) :
    (zSubgroupClosure s).map f ≤ zSubgroupClosure (f '' s) :=
  (hf.mapsTo_zSubgroupClosure (mapsTo_image _ _)).image_subset
public instance [Affine X] (s : Set X) : Affine (zSubgroupClosure s) :=
  (zClosed_zSubgroupClosure s).affine_subgroup
theorem mul_mem_zClosure [RegularMul X] {x y : X} (hx : x ∈ zClosure (G : Set X))
    (hy : y ∈ zClosure (G : Set X)) :
    x * y ∈ zClosure (G : Set X) := by
  have hm : MapsTo (fun p => p.1 * p.2) ((G : Set X) ×ˢ G) G := fun _ h => G.mul_mem h.1 h.2
  exact regular_mul.mapsTo_zClosure hm (show (x, y) ∈ _ by rw [zClosure_prod]; exact ⟨hx, hy⟩)
theorem inv_mem_zClosure [RegularInv X] {x : X} (hx : x ∈ zClosure (G : Set X)) :
    x⁻¹ ∈ zClosure (G : Set X) :=
  regular_inv.mapsTo_zClosure (fun _ => G.inv_mem) hx
section
variable [RegularMul X] [RegularInv X]
theorem coe_zSubgroupClosure (G : Subgroup X) :
    (zSubgroupClosure (G : Set X) : Set X) = zClosure (G : Set X) := by
  let H : Subgroup X :=
    { carrier := zClosure (G : Set X)
      one_mem' := subset_zClosure G.one_mem
      mul_mem' := mul_mem_zClosure
      inv_mem' := inv_mem_zClosure }
  have hH : ZClosed (H : Set X) := zClosed_zClosure
  exact Subset.antisymm ((zSubgroupClosure_le_iff hH).mpr subset_zClosure)
    (zClosure_subset_zSubgroupClosure _)
theorem mem_zSubgroupClosure {x : X} :
    x ∈ zSubgroupClosure (G : Set X) ↔ x ∈ zClosure (G : Set X) :=
  Set.ext_iff.mp (coe_zSubgroupClosure G) x
theorem coe_zSubgroupClosure_eq (s : Set X) :
    (zSubgroupClosure s : Set X) = zClosure (Subgroup.closure s : Set X) := by
  rw [← coe_zSubgroupClosure, zSubgroupClosure_closure]
theorem zClosure_range_zSubgroupClosure (G : Subgroup X) :
    zClosure (range (Subgroup.inclusion
      (show G ≤ zSubgroupClosure (G : Set X) from subset_zSubgroupClosure _))) = univ :=
  zClosure_range_inclusion_eq_univ (subset_zSubgroupClosure _) (subset_of_eq (coe_zSubgroupClosure G))
open scoped Pointwise in
theorem ZConstructible.mul_self_eq_subgroup [ZFiniteType X] (hs : ZConstructible s)
    (h : s ⊆ G) (hd : (G : Set X) ⊆ zClosure s) : s * s = (G : Set X) := by
  apply Subset.antisymm (Set.mul_subset_iff.mpr (fun _ hx _ hy => G.mul_mem (h hx) (h hy)))
  obtain ⟨U, hU, hsU, hdU⟩ := hs.exists_relative_dense_open h hd
  obtain ⟨u, hu⟩ := zClosure_nonempty.mp ⟨_, hdU G.one_mem⟩
  intro x hx
  have ho : ZOpen {y | y⁻¹ * x ∈ U} := hU.preimage (regular_inv.mul regular_const)
  have he : (x * u⁻¹)⁻¹ * x = u := by simp
  obtain ⟨y, hy, hys⟩ := zClosure_nonempty.mp ⟨_, ho.inter_zClosure
    ⟨show (x * u⁻¹)⁻¹ * x ∈ U from he.symm ▸ hu.2, hd (G.mul_mem hx (G.inv_mem hu.1))⟩⟩
  exact ⟨y, hys, _, hsU ⟨G.mul_mem (G.inv_mem (h hys)) hx, hy⟩, mul_inv_cancel_left ..⟩
open scoped Pointwise in
theorem ZConstructible.zClosed_subgroup [ZFiniteType X] (hG : ZConstructible (G : Set X)) :
    ZClosed (G : Set X) := by
  have h := hG.mul_self_eq_subgroup (subset_zSubgroupClosure _)
    (subset_of_eq (coe_zSubgroupClosure G))
  have h' : (G : Set X) = _ := G.toSubmonoid.coe_mul_self_eq.symm.trans h
  rw [h']
  exact zClosed_zSubgroupClosure _
end
theorem zConnected_subgroup_iff :
    ZConnected (univ : Set G) ↔ ZConnected (G : Set X) := by
  rw [← zInducing_subtype_val.zConnected_image, image_univ]
  simp
theorem ZConnected.univ_subgroup (hG : ZConnected (G : Set X)) :
    ZConnected (univ : Set G) :=
  zConnected_subgroup_iff.mpr hG
theorem ZConnected.map (hG : ZConnected (G : Set X)) {f : X →* Y} (hf : Regular f) :
    ZConnected (G.map f : Set Y) :=
  hG.image hf
theorem Regular.zConnected_monoidHom_range {f : X →* Y} (hf : Regular f)
    (h : ZConnected (univ : Set X)) : ZConnected (f.range : Set Y) := by
  change ZConnected (range f)
  rw [← image_univ]
  exact h.image hf
theorem Regular.zConnected_range_subgroup {f : G →* Y} (hf : Regular f)
    (hG : ZConnected (G : Set X)) : ZConnected (f.range : Set Y) :=
  hf.zConnected_monoidHom_range hG.univ_subgroup
theorem ZConnected.subgroupOf (hG : ZConnected (G : Set X)) (h : G ≤ H) :
    ZConnected (G.subgroupOf H : Set H) :=
  zInducing_subtype_val.zConnected_image.mp (show ZConnected ((G.subgroupOf H).map H.subtype : Set X)
    from (Subgroup.map_subgroupOf_eq_of_le h).symm ▸ hG)
theorem ZOpen.zConnected_le [RegularMul X] (hH : ZOpen (H : Set X))
    (hG : ZConnected (G : Set X)) : G ≤ H :=
  hG.isConnected.isPreconnected.subset_isClopen
    ⟨hH.zClosed_subgroup, hH⟩ ⟨_, G.one_mem, H.one_mem⟩
section
variable [RegularMul X] [RegularInv X]
private theorem subgroup_of_maximal {P : Set X → Prop}
    (hs1 : 1 ∈ s) (hs : s ⊆ G)
    (hmax : ∀ t, P t → t ⊆ G → s ⊆ t → t ⊆ s)
    (hP : ∀ {f : X × X → X}, Regular f → P (f '' (s ×ˢ s))) :
    ∃ H : Subgroup X, (H : Set X) = s := by
  have h := hmax _ (hP (regular_fst.mul regular_snd.inv))
    (image_subset_iff.mpr (fun _ h => G.mul_mem (hs h.1) (G.inv_mem (hs h.2))))
    (fun x hx => ⟨(x, 1), ⟨hx, hs1⟩, by simp⟩)
  exact ⟨Subgroup.ofDiv s ⟨_, hs1⟩ (fun x hx y hy => h ⟨(x, y), ⟨hx, hy⟩, rfl⟩), rfl⟩
theorem coe_zIdentityComponent (G : Subgroup X) :
    (zIdentityComponent G : Set X) = connectedComponentIn (G : Set X) 1 := by
  have h1 : 1 ∈ connectedComponentIn (G : Set X) 1 := mem_connectedComponentIn G.one_mem
  have hc : ZConnected (connectedComponentIn (G : Set X) 1) :=
    ⟨⟨_, h1⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨H, hH⟩ := subgroup_of_maximal (P := ZConnected) h1 (connectedComponentIn_subset ..)
    (fun _ ht h h' => ht.isConnected.isPreconnected.subset_connectedComponentIn (h' h1) h)
    (fun hf => (hc.prod hc).image hf)
  rw [zIdentityComponent, ← hH, Subgroup.closure_eq]
theorem zConnected_zIdentityComponent (G : Subgroup X) :
    ZConnected (zIdentityComponent G : Set X) := by
  rw [coe_zIdentityComponent]
  exact ⟨⟨1, mem_connectedComponentIn G.one_mem⟩, isPreconnected_connectedComponentIn⟩
@[simp] theorem zIdentityComponent_zIdentityComponent (G : Subgroup X) :
    zIdentityComponent (zIdentityComponent G) = zIdentityComponent G :=
  (zConnected_zIdentityComponent G).zIdentityComponent_eq
theorem zConnected_iff_zIdentityComponent :
    ZConnected (G : Set X) ↔ zIdentityComponent G = G :=
  ⟨ZConnected.zIdentityComponent_eq, fun h => h ▸ zConnected_zIdentityComponent G⟩
theorem zConnected_iff_le_zIdentityComponent :
    ZConnected (G : Set X) ↔ G ≤ zIdentityComponent G :=
  zConnected_iff_zIdentityComponent.trans ⟨le_of_eq ∘ Eq.symm, le_antisymm (zIdentityComponent_le G)⟩
theorem ZClosed.zIdentityComponent (hG : ZClosed (G : Set X)) :
    ZClosed (zIdentityComponent G : Set X) := by
  let s : Set X := Groups.zIdentityComponent G
  have hs : zClosure s ⊆ G := zClosure_minimal (zIdentityComponent_le G) hG
  have h : zClosure s = s :=
    Subset.antisymm ((zConnected_zIdentityComponent G).zClosure.subset_zIdentityComponent hs
      (subset_zClosure (Groups.zIdentityComponent G).one_mem)) subset_zClosure
  exact (show ZClosed s from h ▸ zClosed_zClosure)
theorem ZConnected.subgroup_closure (hs : ZConnected s) (h1 : 1 ∈ s) :
    ZConnected (Subgroup.closure s : Set X) :=
  zConnected_iff_le_zIdentityComponent.mpr ((Subgroup.closure_le _).mpr
    (hs.subset_zIdentityComponent Subgroup.subset_closure h1))
theorem ZConnected.zSubgroupClosure (hs : ZConnected s) (h1 : 1 ∈ s) :
    ZConnected (zSubgroupClosure s : Set X) := by
  rw [coe_zSubgroupClosure_eq]
  exact (hs.subgroup_closure h1).zClosure
theorem zConnected_iSup {ι : Sort*} {G : ι → Subgroup X}
    (h : ∀ i, ZConnected (G i : Set X)) :
    ZConnected ((⨆ i, G i : Subgroup X) : Set X) :=
  zConnected_iff_le_zIdentityComponent.mpr (iSup_le fun i => (h i).le_zIdentityComponent (le_iSup _ i))
theorem ZConnected.sup (hG : ZConnected (G : Set X)) (hH : ZConnected (H : Set X)) :
    ZConnected ((G ⊔ H : Subgroup X) : Set X) :=
  zConnected_iff_le_zIdentityComponent.mpr
    (sup_le (hG.le_zIdentityComponent le_sup_left) (hH.le_zIdentityComponent le_sup_right))
theorem zIdentityComponent_eq_of_le (h : G ≤ H) (h' : zIdentityComponent H ≤ G) :
    zIdentityComponent G = zIdentityComponent H :=
  le_antisymm (zIdentityComponent_mono h) ((zConnected_zIdentityComponent H).le_zIdentityComponent h')
theorem Regular.map_zIdentityComponent_le {f : X →* Y} (hf : Regular f) (G : Subgroup X) :
    (zIdentityComponent G).map f ≤ zIdentityComponent (G.map f) :=
  ((zConnected_zIdentityComponent G).map hf).le_zIdentityComponent
    (Subgroup.map_mono (zIdentityComponent_le G))
theorem zIdentityComponent_subgroupOf (h : G ≤ H) :
    zIdentityComponent (G.subgroupOf H) = (zIdentityComponent G).subgroupOf H := by
  apply le_antisymm
  · apply Subgroup.map_le_iff_le_comap.mp
    simpa only [Subgroup.map_subgroupOf_eq_of_le h] using
      (regular_subgroup_subtype H).map_zIdentityComponent_le (G.subgroupOf H)
  · exact ((zConnected_zIdentityComponent G).subgroupOf
      ((zIdentityComponent_le G).trans h)).le_zIdentityComponent
      (Subgroup.comap_mono (zIdentityComponent_le G))
theorem zIdentityComponent_top (G : Subgroup X) :
    zIdentityComponent (⊤ : Subgroup G) = (zIdentityComponent G).subgroupOf G := by
  simpa using zIdentityComponent_subgroupOf (le_refl G)
theorem Regular.map_zIdentityComponent_le_range {f : G →* Y} (hf : Regular f) :
    ((zIdentityComponent G).subgroupOf G).map f ≤ zIdentityComponent f.range := by
  simpa [zIdentityComponent_top, MonoidHom.range_eq_map] using hf.map_zIdentityComponent_le ⊤
theorem ZOpen.zIdentityComponent_le (h : ZOpen (G.subgroupOf H : Set H)) :
    zIdentityComponent H ≤ G :=
  fun x hx => h.zConnected_le
    ((zConnected_zIdentityComponent H).subgroupOf (Groups.zIdentityComponent_le H))
    (show (⟨x, Groups.zIdentityComponent_le H hx⟩ : H) ∈ _ from hx)
theorem ZClosed.zIdentityComponent_le (hG : ZClosed (G : Set X))
    (hf : G.relIndex H ≠ 0) :
    Groups.zIdentityComponent H ≤ G := by
  have : (G.subgroupOf H).FiniteIndex := Subgroup.finiteIndex_iff.mpr hf
  exact (hG.subgroupOf H).zOpen_of_finiteIndex.zIdentityComponent_le
end
section
variable [RegularMul X] [RegularInv X] [ZFiniteType X]
theorem ZIsComponent.eq_zIdentityComponent (hs : ZIsComponent s (G : Set X)) (h1 : 1 ∈ s) :
    s = (zIdentityComponent G : Set X) := by
  obtain ⟨H, rfl⟩ := subgroup_of_maximal h1 hs.subset (fun _ ht => hs.maximal ht)
    (fun hf => (hs.irreducible.prod hs.irreducible).image hf)
  apply Subset.antisymm (hs.irreducible.zConnected.subset_zIdentityComponent hs.subset h1)
  obtain ⟨u, hu, ⟨x, hxG, hxu⟩, h⟩ := hs.exists_open
  have : ZOpen (H.subgroupOf G : Set G) :=
    (hu.preimage (regular_subgroup_subtype G)).zOpen_subgroup ⟨⟨x, hxG⟩, hxu⟩
      (fun y hy => h ⟨y.prop, hy⟩)
  exact this.zIdentityComponent_le
theorem zIsComponent_zIdentityComponent (G : Subgroup X) :
    ZIsComponent (zIdentityComponent G : Set X) (G : Set X) := by
  obtain ⟨s, hs, h⟩ := zIrreducible_singleton.exists_component
    (singleton_subset_iff.mpr (show 1 ∈ (G : Set X) from G.one_mem))
  rwa [← hs.eq_zIdentityComponent (singleton_subset_iff.mp h)]
theorem zIrreducible_zIdentityComponent (G : Subgroup X) :
    ZIrreducible (zIdentityComponent G : Set X) :=
  (zIsComponent_zIdentityComponent G).irreducible
theorem ZConnected.zIrreducible_subgroup (hG : ZConnected (G : Set X)) :
    ZIrreducible (G : Set X) := by
  rw [← hG.zIdentityComponent_eq]
  exact zIrreducible_zIdentityComponent G
theorem ZConnected.zIrreducible_univ (h : ZConnected (univ : Set X)) :
    ZIrreducible (univ : Set X) :=
  ZConnected.zIrreducible_subgroup (G := ⊤) h
theorem zIrreducible_subgroup_iff :
    ZIrreducible (G : Set X) ↔ ZConnected (G : Set X) :=
  ⟨ZIrreducible.zConnected, ZConnected.zIrreducible_subgroup⟩
theorem zOpen_zIdentityComponent_top :
    ZOpen (zIdentityComponent (⊤ : Subgroup X) : Set X) := by
  obtain ⟨u, hu, hn, h⟩ := (zIsComponent_zIdentityComponent (⊤ : Subgroup X)).exists_open
  rw [Subgroup.coe_top, univ_inter] at hn h
  exact hu.zOpen_subgroup hn h
theorem zOpen_zIdentityComponent (G : Subgroup X) :
    ZOpen ((zIdentityComponent G).subgroupOf G : Set G) := by
  rw [← zIdentityComponent_top]
  exact zOpen_zIdentityComponent_top
theorem zIdentityComponent_relIndex_ne_zero (G : Subgroup X) :
    (zIdentityComponent G).relIndex G ≠ 0 :=
  Subgroup.finiteIndex_iff.mp (zOpen_zIdentityComponent G).finiteIndex
theorem zOpen_subgroupOf_iff :
    ZOpen (G.subgroupOf H : Set H) ↔ zIdentityComponent H ≤ G :=
  ⟨ZOpen.zIdentityComponent_le,
    fun h => (zOpen_zIdentityComponent H).subgroup_mono (Subgroup.comap_mono h)⟩
theorem ZClosed.relIndex_ne_zero_iff (hG : ZClosed (G : Set X)) :
    G.relIndex H ≠ 0 ↔ Groups.zIdentityComponent H ≤ G :=
  ⟨hG.zIdentityComponent_le,
    fun h => Subgroup.finiteIndex_iff.mp (zOpen_subgroupOf_iff.mpr h).finiteIndex⟩
end
section
variable [RegularMul X] [RegularInv X]
open scoped Pointwise
omit [RegularInv X] in
theorem ZConnected.subset_smul_zIdentityComponent (hs : ZConnected s) (h : s ⊆ G)
    {x : X} (hx : x ∈ s) :
    s ⊆ x • (zIdentityComponent G : Set X) := by
  have h' := (hs.image ((regular_const (y := x⁻¹)).mul regular_id')).subset_zIdentityComponent
    (G := G) (image_subset_iff.mpr (fun _ hy => G.mul_mem (G.inv_mem (h hx)) (h hy)))
    ⟨x, hx, inv_mul_cancel x⟩
  exact fun y hy => ⟨_, h' (mem_image_of_mem _ hy), mul_inv_cancel_left x y⟩
theorem smul_zIdentityComponent_eq {x : X} (hx : x ∈ G) :
    x • (zIdentityComponent G : Set X) = connectedComponentIn (G : Set X) x := by
  have hc : ZConnected (connectedComponentIn (G : Set X) x) :=
    ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
  apply Subset.antisymm _
    (hc.subset_smul_zIdentityComponent (connectedComponentIn_subset ..) (mem_connectedComponentIn hx))
  exact ((zConnected_zIdentityComponent G).image ((regular_const (y := x)).mul regular_id')).2.subset_connectedComponentIn
    ⟨1, (zIdentityComponent G).one_mem, mul_one x⟩
    (image_subset_iff.mpr (fun _ hy => G.mul_mem hx (zIdentityComponent_le G hy)))
variable [ZFiniteType X]
theorem zIsComponent_smul_zIdentityComponent {x : X} (hx : x ∈ G) :
    ZIsComponent (x • (zIdentityComponent G : Set X)) (G : Set X) where
  irreducible := (zIrreducible_zIdentityComponent G).image ((regular_const (y := x)).mul regular_id')
  subset := by rw [smul_zIdentityComponent_eq hx]; exact connectedComponentIn_subset ..
  maximal _ hu hus h := hu.zConnected.subset_smul_zIdentityComponent hus
    (h ⟨1, (zIdentityComponent G).one_mem, mul_one x⟩)
theorem ZIsComponent.eq_smul_zIdentityComponent (hs : ZIsComponent s (G : Set X))
    {x : X} (hx : x ∈ s) :
    s = x • (zIdentityComponent G : Set X) :=
  let ht := zIsComponent_smul_zIdentityComponent (hs.subset hx)
  hs.eq ht.irreducible ht.subset
    (hs.irreducible.zConnected.subset_smul_zIdentityComponent hs.subset hx)
end
section
omit [Preaffine X]
public def subgroupCenter (G : Subgroup X) : Subgroup X :=
  G ⊓ Subgroup.centralizer (G : Set X)
theorem subgroupCenter_le (G : Subgroup X) : subgroupCenter G ≤ G :=
  inf_le_left
theorem subgroupCenter_le_centralizer (G : Subgroup X) :
    subgroupCenter G ≤ Subgroup.centralizer (G : Set X) :=
  inf_le_right
theorem mem_subgroupCenter {x : X} :
    x ∈ subgroupCenter G ↔ x ∈ G ∧ ∀ g ∈ G, g * x = x * g :=
  .rfl
@[simp] theorem subgroupCenter_subgroupOf (G : Subgroup X) :
    (subgroupCenter G).subgroupOf G = Subgroup.center G := by
  ext x
  rw [Subgroup.mem_center_iff, Subgroup.mem_subgroupOf, mem_subgroupCenter]
  exact ⟨fun h y => Subtype.ext (h.2 y y.prop),
    fun h => ⟨x.prop, fun y hy => congrArg Subtype.val (h ⟨y, hy⟩)⟩⟩
theorem map_subtype_center (G : Subgroup X) :
    (Subgroup.center G).map G.subtype = subgroupCenter G := by
  rw [← subgroupCenter_subgroupOf, Subgroup.map_subgroupOf_eq_of_le (subgroupCenter_le G)]
theorem le_normalizer_subgroupCenter (G : Subgroup X) :
    G ≤ Subgroup.normalizer (subgroupCenter G : Set X) := by
  rw [← Subgroup.normal_subgroupOf_iff_le_normalizer (subgroupCenter_le G),
    subgroupCenter_subgroupOf]
  infer_instance
end
section
variable [RegularMul X] [ZSeparated X]
theorem zClosed_centralizer (s : Set X) :
    ZClosed (Subgroup.centralizer s : Set X) :=
  zClosed_setOf_forall (p := fun x y => y ∈ s → y * x = x * y)
    fun _ => zClosed_setOf_forall fun _ =>
      (regular_const.mul regular_id').zClosed_eq (regular_id'.mul regular_const)
theorem ZClosed.subgroupCenter (hG : ZClosed (G : Set X)) :
    ZClosed (subgroupCenter G : Set X) :=
  hG.inf (zClosed_centralizer _)
@[simp] theorem centralizer_zClosure (s : Set X) :
    Subgroup.centralizer (zClosure s) = Subgroup.centralizer s := by
  apply le_antisymm (Subgroup.centralizer_le subset_zClosure)
  intro x hx
  rw [Subgroup.mem_centralizer_iff] at hx ⊢
  exact fun _ hy =>
    (regular_id'.mul regular_const).eqOn_zClosure (regular_const.mul regular_id')
      (fun _ hz => hx _ hz) hy
@[simp] theorem centralizer_zSubgroupClosure (s : Set X) :
    Subgroup.centralizer (zSubgroupClosure s : Set X) = Subgroup.centralizer s := by
  apply le_antisymm (Subgroup.centralizer_le (subset_zSubgroupClosure s))
  rw [Subgroup.le_centralizer_iff, zSubgroupClosure_le_iff (zClosed_centralizer _)]
  exact fun _ hx _ hy => (hy _ hx).symm
end
theorem regular_mulAut_conj [RegularMul X] (x : X) :
    Regular (MulAut.conj x) :=
  (regular_const.mul regular_id').mul regular_const
section
variable [RegularMul X] [RegularInv X]
theorem ZClosed.normalizer (hs : ZClosed s) :
    ZClosed (Subgroup.normalizer s : Set X) := by
  let t := {x : X | ∀ y ∈ s, x * y * x⁻¹ ∈ s}
  have ht : ZClosed t := zClosed_setOf_forall fun _ => zClosed_setOf_forall fun _ =>
    hs.preimage ((regular_id'.mul regular_const).mul regular_inv)
  have e : (Subgroup.normalizer s : Set X) = t ∩ (fun x => x⁻¹) ⁻¹' t := by
    ext x
    constructor
    · intro hx
      exact ⟨fun y hy => (hx y).mp hy, fun y hy => ((Subgroup.normalizer s).inv_mem hx y).mp hy⟩
    · exact fun hx y => ⟨hx.1 y, fun hy => by simpa [mul_assoc] using hx.2 _ hy⟩
  rw [e]
  exact ht.inter (ht.preimage regular_inv)
theorem normalizer_le_normalizer_zIdentityComponent (G : Subgroup X) :
    Subgroup.normalizer (G : Set X) ≤ Subgroup.normalizer (zIdentityComponent G : Set X) := by
  rw [Subgroup.le_normalizer_iff]
  intro x hx y hy
  have h := (regular_mulAut_conj x).mulEquiv_toMonoidHom.map_zIdentityComponent_le G
  rw [Subgroup.mem_normalizer_iff_map_conj_eq.mp hx] at h
  exact h ⟨y, hy, rfl⟩
theorem le_normalizer_zIdentityComponent (G : Subgroup X) :
    G ≤ Subgroup.normalizer (zIdentityComponent G : Set X) :=
  Subgroup.le_normalizer.trans (normalizer_le_normalizer_zIdentityComponent G)
public instance normal_zIdentityComponent_subgroupOf (G : Subgroup X) :
    ((zIdentityComponent G).subgroupOf G).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer (zIdentityComponent_le G)).mpr
    (le_normalizer_zIdentityComponent G)
omit [RegularInv X] in
theorem normalizer_le_normalizer_zSubgroupClosure (s : Set X) :
    Subgroup.normalizer s ≤ Subgroup.normalizer (zSubgroupClosure s : Set X) :=
  Subgroup.le_normalizer_iff.mpr fun x hx _ hy =>
    (regular_mulAut_conj x).mulEquiv_toMonoidHom.mapsTo_zSubgroupClosure
      (fun _ hz => (hx _).mp hz) hy
theorem zSubgroupClosure_le_normalizer {t : Set X} (h : s ⊆ Subgroup.normalizer t) :
    zSubgroupClosure s ≤ Subgroup.normalizer (zSubgroupClosure t : Set X) :=
  zSubgroupClosure_minimal (h.trans (normalizer_le_normalizer_zSubgroupClosure t))
    (zClosed_zSubgroupClosure t).normalizer
end
section
variable [RegularMul X] [RegularInv X] [ZFiniteType X]
theorem zIdentityComponent_of_dense (h : G ≤ H) (hd : (H : Set X) ⊆ zClosure (G : Set X)) :
    zIdentityComponent G = zIdentityComponent H ⊓ G ∧
      (zIdentityComponent H : Set X) ⊆ zClosure (zIdentityComponent G : Set X) := by
  obtain ⟨u, hu, he⟩ := zInducing_subtype_val.zOpen_iff.mp (zOpen_zIdentityComponent H)
  have e (x : X) (hx : x ∈ H) : x ∈ u ↔ x ∈ zIdentityComponent H :=
    Set.ext_iff.mp he ⟨x, hx⟩
  have hd' : (zIdentityComponent H : Set X) ⊆ zClosure ((zIdentityComponent H ⊓ G : Subgroup X) : Set X) := by
    intro x hx
    have hx' := zIdentityComponent_le H hx
    exact zClosure_mono (t := ((zIdentityComponent H ⊓ G : Subgroup X) : Set X))
      (fun y (hy : y ∈ u ∩ (G : Set X)) => ⟨(e y (h hy.2)).mp hy.1, hy.2⟩)
      (hu.inter_zClosure ⟨(e x hx').mpr hx, hd hx'⟩)
  have he' : zIdentityComponent G = zIdentityComponent H ⊓ G := by
    refine le_antisymm (le_inf (zIdentityComponent_mono h) (zIdentityComponent_le G))
      (ZConnected.le_zIdentityComponent (ZIrreducible.zConnected ?_) inf_le_right)
    rw [← zIrreducible_zClosure_iff,
      Subset.antisymm (zClosure_mono (fun _ hx => hx.1)) (zClosure_minimal hd' zClosed_zClosure)]
    exact (zIrreducible_zIdentityComponent H).zClosure
  exact ⟨he', he'.symm ▸ hd'⟩
theorem zIdentityComponent_zSubgroupClosure (G : Subgroup X) :
    zIdentityComponent (zSubgroupClosure (G : Set X)) = zSubgroupClosure (zIdentityComponent G : Set X) :=
  le_antisymm
    ((zIdentityComponent_of_dense (subset_zSubgroupClosure _) (subset_of_eq (coe_zSubgroupClosure G))).2.trans
      (zClosure_subset_zSubgroupClosure _))
    (zSubgroupClosure_minimal (zIdentityComponent_mono (subset_zSubgroupClosure _))
      (zClosed_zSubgroupClosure _).zIdentityComponent)
theorem zIdentityComponent_zSubgroupClosure_mono (hf : G.relIndex H ≠ 0) :
    zIdentityComponent (zSubgroupClosure (H : Set X)) ≤
      zIdentityComponent (zSubgroupClosure (G : Set X)) := by
  apply (zConnected_zIdentityComponent _).le_zIdentityComponent
  rw [zIdentityComponent_zSubgroupClosure]
  apply (zSubgroupClosure_le_iff (zClosed_zSubgroupClosure _)).mpr
  exact (zClosed_zSubgroupClosure _).zIdentityComponent_le
    (ne_zero_of_dvd_ne_zero hf (Subgroup.relIndex_dvd_of_le_left H (subset_zSubgroupClosure _)))
theorem zIdentityComponent_zSubgroupClosure_eq (h : G ≤ H) (hf : G.relIndex H ≠ 0) :
    zIdentityComponent (zSubgroupClosure (G : Set X)) =
      zIdentityComponent (zSubgroupClosure (H : Set X)) :=
  le_antisymm (zIdentityComponent_mono (zSubgroupClosure_mono h))
    (zIdentityComponent_zSubgroupClosure_mono hf)
end
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix MvPolynomial
variable {n : Type} [DecidableEq n] [Fintype n]
theorem regular_glEntries : Regular (glEntries (R := ℂ) (n := n)) := by
  apply regular_pi
  rintro ⟨(_|_), i, j⟩
  · change Regular (fun x : GL n ℂ => x.val i j)
    exact (regular_apply j).comp ((regular_apply i).comp (regular_units_val (Y := Matrix n n ℂ)))
  · change Regular (fun x : GL n ℂ => (x⁻¹).val i j)
    exact (regular_apply j).comp ((regular_apply i).comp (regular_units_inv (Y := Matrix n n ℂ)))
theorem zInducing_glEntries : ZInducing (glEntries (R := ℂ) (n := n)) := by
  let read (x : Bool × n × n → ℂ) (b : Bool) := Matrix.of fun i j => x (b,i,j)
  have hr (b : Bool) : Regular (fun x => read x b) := by
    unfold read
    exact regular_pi fun i => regular_pi fun j => regular_apply (b, i, j)
  exact zInducing_units.of_factors regular_glEntries ((hr false).prodMk (hr true)) (fun _ => rfl)
theorem twist_glEntries (σ : GalC) (x : GL n ℂ) :
    twist σ (glEntries x) = glEntries (twist σ x) := by
  rw [twist_gl_eq_map, glEntries_map]
  rfl
theorem equivariantOver_glEntries {K : Type} [Field K] [Algebra K ℂ] :
    EquivariantOver K (glEntries (R := ℂ) (n := n)) :=
  fun σ _ x => twist_glEntries σ x
theorem regular_GL_iff {f : GL n ℂ → ℂ} :
    Regular f ↔ ∃ p : MvPolynomial (Bool × n × n) ℂ,
      ∀ x, aeval (glEntries x) p = f x :=
  zInducing_glEntries.regular_iff_polynomial
theorem regular_GL_on_iff {s : Set (GL n ℂ)} {f : s → ℂ} :
    Regular f ↔ ∃ p : MvPolynomial (Bool × n × n) ℂ,
      ∀ x : s, aeval (glEntries x.val) p = f x :=
  (zInducing_glEntries.restrict s).regular_iff_polynomial
theorem Regular.exists_coeff {f : GL n ℂ → ℂ} (hf : Regular f) :
    ∃ (e : TensorExpr) (u v : e.idx n → ℂ),
      ∀ g, f g = v ⬝ᵥ ((e.eval g).val *ᵥ u) := by
  obtain ⟨p, hp⟩ := regular_GL_iff.mp hf
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly.{0,0} p
  exact ⟨e, u, v, fun g => (hp g).symm.trans (h ℂ g)⟩
theorem Regular.exists_coeff_on {s : Set (GL n ℂ)} {f : s → ℂ} (hf : Regular f) :
    ∃ (e : TensorExpr) (u v : e.idx n → ℂ),
      ∀ g : s, f g = v ⬝ᵥ ((e.eval g.val).val *ᵥ u) := by
  obtain ⟨p, hp⟩ := regular_GL_on_iff.mp hf
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly.{0,0} p
  exact ⟨e, u, v, fun g => (hp g).symm.trans (h ℂ g.val)⟩
variable {ι : Type*} [Finite ι]
lemma exists_coeff_poly_family {K : Type} [CommRing K] [Algebra K ℂ]
    (p : ι → MvPolynomial (Bool × n × n) K) :
    ∃ (e : TensorExpr) (u : e.idx n → K) (v : ι → e.idx n → K),
      ∀ i (g : GL n ℂ), aeval (glEntries g) (p i) =
        (algebraMap K ℂ ∘ v i) ⬝ᵥ ((e.eval g).val *ᵥ (algebraMap K ℂ ∘ u)) := by
  obtain ⟨d, hd⟩ := (Set.finite_range fun i => (p i).totalDegree).bddAbove
  obtain ⟨e, u, h⟩ := exists_coeff_polys.{0,0} n d
  choose v hv using fun i => h K (p i) (hd ⟨i, rfl⟩)
  refine ⟨e, fun j => (u j : K), v, fun i g => ?_⟩
  rw [hv i ℂ g, show algebraMap K ℂ ∘ (fun i => (u i : K)) = (fun i => (u i : ℂ)) from
    funext fun _ => _root_.map_intCast _ _]
lemma exists_coeff_on_family {s : Set (GL n ℂ)} {f : ι → s → ℂ} (hf : ∀ i, Regular (f i)) :
    ∃ (e : TensorExpr) (u : e.idx n → ℂ) (v : ι → e.idx n → ℂ),
      ∀ i (g : s), f i g = v i ⬝ᵥ ((e.eval g.val).val *ᵥ u) := by
  choose p hp using fun i => regular_GL_on_iff.mp (hf i)
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly_family p
  exact ⟨e, u, v, fun i g => (hp i g).symm.trans (h i g.val)⟩
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
variable {K L : Type} [Field K] [Algebra K ℂ] [Field L] [Algebra L ℂ]
variable {X Y : Type} [Group X] [Group Y] [HasSigma X] [HasSigma Y]
variable {G H : Subgroup X} {s t : Set X}
@[simp] theorem definedOver_subgroup_top :
    DefinedOver K ((⊤ : Subgroup X) : Set X) :=
  definedOver_univ
theorem DefinedOver.map (hG : DefinedOver K (G : Set X))
    {f : X →* Y} (hf : EquivariantOver K f) :
    DefinedOver K (G.map f : Set Y) :=
  hG.image hf
theorem DefinedOver.comap (hG : DefinedOver K (G : Set X))
    {f : Y →* X} (hf : EquivariantOver K f) :
    DefinedOver K (G.comap f : Set Y) :=
  hG.preimage hf
theorem RationalOn.definedOver_range {f : G →* Y} (hf : RationalOn K f)
    (hG : DefinedOver K (G : Set X)) :
    DefinedOver K (f.range : Set Y) :=
  hG.range hf
theorem DefinedOver.map_on (hG : DefinedOver K (G : Set X))
    (h : G ≤ H) {f : H →* Y} (hf : RationalOn K f) :
    DefinedOver K ((G.subgroupOf H).map f : Set Y) := by
  intro σ hσ
  rintro _ ⟨⟨x, hx⟩, hxG, rfl⟩
  have hx' := hG σ hσ (show x ∈ G from hxG)
  exact ⟨⟨_, h hx'⟩, hx', (hf σ hσ x hx (h hx')).symm⟩
theorem DefinedOver.comap_on {H : Subgroup Y} (hH : DefinedOver K (H : Set Y))
    (hG : DefinedOver K (G : Set X)) {f : G →* Y} (hf : RationalOn K f) :
    DefinedOver K ((H.comap f).map G.subtype : Set X) :=
  hH.preimage_on hG hf
theorem DefinedOver.inf (hG : DefinedOver K (G : Set X)) (hH : DefinedOver K (H : Set X)) :
    DefinedOver K ((G ⊓ H : Subgroup X) : Set X) :=
  hG.inter hH
theorem definedOver_iInf {ι : Sort*} {G : ι → Subgroup X}
    (h : ∀ i, DefinedOver K (G i : Set X)) :
    DefinedOver K ((⨅ i, G i : Subgroup X) : Set X) := by
  rw [Subgroup.coe_iInf]
  exact definedOver_iInter h
theorem DefinedOver.prod_subgroup (hG : DefinedOver K (G : Set X)) {H : Subgroup Y}
    (hH : DefinedOver K (H : Set Y)) :
    DefinedOver K (G.prod H : Set (X × Y)) :=
  hG.prod hH
section
variable [TwistMul X]
public instance : HasSigma (Subgroup X) where
  twist σ G := G.map (twistMulEquiv σ : X ≃* X)
  twist_refl G := SetLike.coe_injective (by
    change twist (.refl _) '' (G : Set X) = _
    rw [show twist (.refl _) = (id : X → X) from funext twist_refl, image_id])
  twist_trans σ τ G := SetLike.coe_injective (by
    change twist (σ.trans τ) '' (G : Set X) = twist τ '' twist σ '' (G : Set X)
    rw [image_image, show (twist (σ.trans τ) : X → X) = _ from funext (twist_trans σ τ)])
theorem twist_subgroup (σ : GalC) (G : Subgroup X) :
    twist σ G = G.map (twistMulEquiv σ : X ≃* X) :=
  rfl
theorem coe_twist_subgroup (σ : GalC) (G : Subgroup X) :
    ((twist σ G : Subgroup X) : Set X) = twist σ '' (G : Set X) :=
  rfl
@[simp] theorem twist_mem_twist (σ : GalC) {x : X} :
    twist σ x ∈ twist σ G ↔ x ∈ G :=
  (twist_injective σ).mem_set_image
theorem mem_twist_subgroup {σ : GalC} {x : X} :
    x ∈ twist σ G ↔ twist σ.symm x ∈ G := by
  rw [← twist_mem_twist σ (G := G), twist_twist_symm]
theorem twist_subgroup_mono (σ : GalC) (h : G ≤ H) : twist σ G ≤ twist σ H :=
  image_mono h
theorem twist_subgroup_le {σ : GalC} :
    twist σ G ≤ H ↔ G ≤ twist σ.symm H :=
  ⟨fun h => by simpa using twist_subgroup_mono σ.symm h,
   fun h => by simpa using twist_subgroup_mono σ h⟩
public def twistSubgroupOrderIso (σ : GalC) : Subgroup X ≃o Subgroup X where
  toEquiv := twistEquiv σ
  map_rel_iff' := twist_subgroup_le.trans (by simp)
theorem twist_subgroup_inf (σ : GalC) (G H : Subgroup X) :
    twist σ (G ⊓ H) = twist σ G ⊓ twist σ H :=
  (twistSubgroupOrderIso σ).map_inf G H
theorem twist_subgroup_sup (σ : GalC) (G H : Subgroup X) :
    twist σ (G ⊔ H) = twist σ G ⊔ twist σ H :=
  (twistSubgroupOrderIso σ).map_sup G H
theorem twist_subgroup_closure (σ : GalC) (s : Set X) :
    twist σ (Subgroup.closure s) = Subgroup.closure (twist σ '' s) := by
  rw [twist_subgroup, MonoidHom.map_closure]
  rfl
theorem DefinedOver.twist_subgroup (hG : DefinedOver K (G : Set X))
    {σ : GalC} (h : Fixes σ K) :
    twist σ G = G :=
  SetLike.coe_injective (hG.image_twist h)
theorem definedOver_subgroup_iff :
    DefinedOver K (G : Set X) ↔ IsRationalPoint K G :=
  ⟨fun hG _ h => hG.twist_subgroup h,
    fun hG σ h _ hx => hG σ h ▸ (twist_mem_twist σ).mpr hx⟩
theorem twist_normalizer (σ : GalC) (s : Set X) :
    twist σ (Subgroup.normalizer s) = Subgroup.normalizer (twist σ '' s) := by
  ext x
  obtain ⟨x, rfl⟩ := twist_surjective σ x
  rw [twist_mem_twist]
  change (∀ y, y ∈ s ↔ x * y * x⁻¹ ∈ s) ↔
    (∀ y, y ∈ twist σ '' s ↔ twist σ x * y * (twist σ x)⁻¹ ∈ twist σ '' s)
  conv_rhs => rw [(twist_surjective σ).forall]
  simp only [← twist_inv, ← twist_mul, (twist_injective σ).mem_set_image]
theorem twist_centralizer (σ : GalC) (s : Set X) :
    twist σ (Subgroup.centralizer s) = Subgroup.centralizer (twist σ '' s) := by
  ext x
  obtain ⟨x, rfl⟩ := twist_surjective σ x
  rw [twist_mem_twist, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  simp only [forall_mem_image, ← twist_mul, twist_inj]
theorem twist_subgroupCenter (σ : GalC) (G : Subgroup X) :
    twist σ (subgroupCenter G) = subgroupCenter (twist σ G) := by
  rw [subgroupCenter, subgroupCenter, twist_subgroup_inf, twist_centralizer, coe_twist_subgroup]
theorem twist_commutator (σ : GalC) (G H : Subgroup X) :
    twist σ ⁅G, H⁆ = ⁅twist σ G, twist σ H⁆ :=
  Subgroup.map_commutator _ _ _
@[simp] theorem definedOver_subgroup_bot :
    DefinedOver K ((⊥ : Subgroup X) : Set X) :=
  definedOver_singleton_iff.mpr isRationalPoint_one
theorem DefinedOver.subgroup_closure (hs : DefinedOver K s) :
    DefinedOver K (Subgroup.closure s : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_subgroup_closure, hs.image_twist h]
theorem DefinedOver.sup (hG : DefinedOver K (G : Set X)) (hH : DefinedOver K (H : Set X)) :
    DefinedOver K ((G ⊔ H : Subgroup X) : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_subgroup_sup, hG.twist_subgroup h, hH.twist_subgroup h]
theorem DefinedOver.commutator (hG : DefinedOver K (G : Set X)) (hH : DefinedOver K (H : Set X)) :
    DefinedOver K ((⁅G, H⁆ : Subgroup X) : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_commutator, hG.twist_subgroup h, hH.twist_subgroup h]
theorem definedOver_iSup {ι : Sort*} {G : ι → Subgroup X}
    (h : ∀ i, DefinedOver K (G i : Set X)) :
    DefinedOver K ((⨆ i, G i : Subgroup X) : Set X) :=
  definedOver_subgroup_iff.mpr fun σ hσ => ((twistSubgroupOrderIso σ).map_iSup G).trans
    (iSup_congr fun i => (h i).twist_subgroup hσ)
theorem DefinedOver.normalizer (hs : DefinedOver K s) :
    DefinedOver K (Subgroup.normalizer s : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_normalizer, hs.image_twist h]
theorem DefinedOver.centralizer (hs : DefinedOver K s) :
    DefinedOver K (Subgroup.centralizer s : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_centralizer, hs.image_twist h]
theorem DefinedOver.subgroupCenter (hG : DefinedOver K (G : Set X)) :
    DefinedOver K (subgroupCenter G : Set X) :=
  hG.inf hG.centralizer
end
variable [Preaffine X] [Preaffine Y]
omit [Group X] in
theorem ZConnected.image_twist [RationalFrame X] (hs : ZConnected s) (σ : GalC) :
    ZConnected (twist σ '' s) := by
  let := zariski X
  exact hs.isConnected.image _ (zariski_continuous_twist σ).continuousOn
section
variable [TwistMul X] [RationalFrame X]
theorem ZClosed.twist_subgroup (hG : ZClosed (G : Set X)) (σ : GalC) :
    ZClosed ((twist σ G : Subgroup X) : Set X) :=
  hG.image_twist σ
theorem ZConnected.twist_subgroup (hG : ZConnected (G : Set X)) (σ : GalC) :
    ZConnected ((twist σ G : Subgroup X) : Set X) :=
  hG.image_twist σ
theorem twist_zSubgroupClosure (σ : GalC) (s : Set X) :
    twist σ (zSubgroupClosure s) = zSubgroupClosure (twist σ '' s) := by
  apply le_antisymm _ (zSubgroupClosure_minimal (image_mono (subset_zSubgroupClosure s))
    ((zClosed_zSubgroupClosure s).twist_subgroup σ))
  rw [twist_subgroup_le, zSubgroupClosure_le_iff ((zClosed_zSubgroupClosure _).twist_subgroup _)]
  intro x hx
  rw [SetLike.mem_coe, mem_twist_subgroup]
  exact subset_zSubgroupClosure _ (mem_image_of_mem _ hx)
theorem DefinedOver.zSubgroupClosure (hs : DefinedOver K s) :
    DefinedOver K (zSubgroupClosure s : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_zSubgroupClosure, hs.image_twist h]
variable [RegularMul X] [RegularInv X]
theorem twist_zIdentityComponent (σ : GalC) (G : Subgroup X) :
    twist σ (zIdentityComponent G) = zIdentityComponent (twist σ G) := by
  have h (τ : GalC) (H : Subgroup X) :
      twist τ (zIdentityComponent H) ≤ zIdentityComponent (twist τ H) :=
    ((zConnected_zIdentityComponent H).twist_subgroup τ).le_zIdentityComponent
      (twist_subgroup_mono _ (zIdentityComponent_le H))
  apply le_antisymm (h σ G)
  simpa using twist_subgroup_mono σ (h σ.symm (twist σ G))
theorem DefinedOver.zIdentityComponent (hG : DefinedOver K (G : Set X)) :
    DefinedOver K (zIdentityComponent G : Set X) :=
  definedOver_subgroup_iff.mpr fun _ h => by rw [twist_zIdentityComponent, hG.twist_subgroup h]
end
theorem zSubgroupClosureOver_le_iff (hc : ZClosed (G : Set X)) (hr : DefinedOver K (G : Set X)) :
    zSubgroupClosureOver K s ≤ G ↔ s ⊆ G :=
  ⟨fun h => (subset_zSubgroupClosureOver K s).trans h, fun h => zSubgroupClosureOver_minimal h hc hr⟩
theorem zSubgroupClosureOver_le_of_subset (h : s ⊆ zSubgroupClosureOver K t) :
    zSubgroupClosureOver K s ≤ zSubgroupClosureOver K t :=
  zSubgroupClosureOver_minimal h (zClosed_zSubgroupClosureOver K t) (definedOver_zSubgroupClosureOver K t)
theorem zSubgroupClosureOver_eq_of_subset (h : s ⊆ t) (h' : t ⊆ zSubgroupClosureOver K s) :
    zSubgroupClosureOver K s = zSubgroupClosureOver K t :=
  le_antisymm (zSubgroupClosureOver_mono K h) (zSubgroupClosureOver_le_of_subset h')
theorem zClosureOver_subset_zSubgroupClosureOver :
    zClosureOver K s ⊆ zSubgroupClosureOver K s :=
  zClosureOver_minimal (subset_zSubgroupClosureOver K s)
    (zClosed_zSubgroupClosureOver K s) (definedOver_zSubgroupClosureOver K s)
@[simp] theorem zSubgroupClosureOver_complex :
    zSubgroupClosureOver ℂ s = zSubgroupClosure s :=
  le_antisymm (zSubgroupClosureOver_minimal (subset_zSubgroupClosure s)
    (zClosed_zSubgroupClosure s) (definedOver_complex _)) (zSubgroupClosure_le_zSubgroupClosureOver ℂ s)
@[simp] theorem zSubgroupClosureOver_zSubgroupClosureOver :
    zSubgroupClosureOver K (zSubgroupClosureOver K s : Set X) = zSubgroupClosureOver K s :=
  (zSubgroupClosureOver_eq_of_subset (subset_zSubgroupClosureOver K s) (Subset.refl _)).symm
@[simp] theorem zSubgroupClosureOver_zClosureOver :
    zSubgroupClosureOver K (zClosureOver K s) = zSubgroupClosureOver K s :=
  (zSubgroupClosureOver_eq_of_subset subset_zClosureOver zClosureOver_subset_zSubgroupClosureOver).symm
@[simp] theorem zSubgroupClosureOver_zSubgroupClosure :
    zSubgroupClosureOver K (zSubgroupClosure s : Set X) = zSubgroupClosureOver K s :=
  (zSubgroupClosureOver_eq_of_subset (subset_zSubgroupClosure s)
    (zSubgroupClosure_le_zSubgroupClosureOver K s)).symm
@[simp] theorem zSubgroupClosureOver_closure :
    zSubgroupClosureOver K (Subgroup.closure s : Set X) = zSubgroupClosureOver K s := by
  rw [← zSubgroupClosureOver_zSubgroupClosure, zSubgroupClosure_closure, zSubgroupClosureOver_zSubgroupClosure]
@[simp] theorem zSubgroupClosureOver_zClosure :
    zSubgroupClosureOver K (zClosure s) = zSubgroupClosureOver K s := by
  rw [← zSubgroupClosureOver_zSubgroupClosure, zSubgroupClosure_zClosure, zSubgroupClosureOver_zSubgroupClosure]
public instance [Affine X] (K : Type) [Field K] [Algebra K ℂ] (s : Set X) :
    Affine (zSubgroupClosureOver K s) :=
  (zClosed_zSubgroupClosureOver K s).affine_subgroup
theorem zSubgroupClosureOver_anti_of_fixes (h : ∀ σ : GalC, Fixes σ L → Fixes σ K) :
    zSubgroupClosureOver L s ≤ zSubgroupClosureOver K s :=
  zSubgroupClosureOver_minimal (subset_zSubgroupClosureOver K s) (zClosed_zSubgroupClosureOver K s)
    (fun σ hσ => definedOver_zSubgroupClosureOver K s σ (h σ hσ))
theorem zSubgroupClosureOver_anti_range (h : range (algebraMap K ℂ) ⊆ range (algebraMap L ℂ)) :
    zSubgroupClosureOver L s ≤ zSubgroupClosureOver K s :=
  zSubgroupClosureOver_anti_of_fixes fun _ hσ => hσ.of_range_subset h
theorem zSubgroupClosureOver_anti [Algebra K L] [IsScalarTower K L ℂ] :
    zSubgroupClosureOver L s ≤ zSubgroupClosureOver K s :=
  zSubgroupClosureOver_anti_of_fixes fun _ hσ => hσ.of_tower K
section
variable [TwistMul X] [RationalFrame X]
theorem DefinedOver.zSubgroupClosureOver_eq (hs : DefinedOver K s) :
    zSubgroupClosureOver K s = Groups.zSubgroupClosure s :=
  le_antisymm (zSubgroupClosureOver_minimal (subset_zSubgroupClosure s)
    (zClosed_zSubgroupClosure s) hs.zSubgroupClosure) (zSubgroupClosure_le_zSubgroupClosureOver K s)
theorem zSubgroupClosureOver_eq :
    zSubgroupClosureOver K s = zSubgroupClosure (zClosureOver K s) := by
  rw [← definedOver_zClosureOver.zSubgroupClosureOver_eq, zSubgroupClosureOver_zClosureOver]
theorem zSubgroupClosureOver_eq_iUnion :
    zSubgroupClosureOver K s = zSubgroupClosure (⋃ σ : GalC, ⋃ (_ : Fixes σ K), twist σ '' s) := by
  rw [zSubgroupClosureOver_eq, zClosureOver, zSubgroupClosure_zClosure]
variable [RegularMul X] [RegularInv X]
theorem ZConnected.zSubgroupClosureOver (hs : ZConnected s) (h1 : 1 ∈ s) :
    ZConnected (zSubgroupClosureOver K s : Set X) :=
  zConnected_iff_le_zIdentityComponent.mpr (zSubgroupClosureOver_minimal
    (hs.subset_zIdentityComponent (subset_zSubgroupClosureOver K s) h1)
    (zClosed_zSubgroupClosureOver K s).zIdentityComponent
    (definedOver_zSubgroupClosureOver K s).zIdentityComponent)
end
theorem Regular.mapsTo_zSubgroupClosureOver {f : X →* Y} {u : Set Y}
    (hf : Regular f) (he : EquivariantOver K f) (h : MapsTo f s u) :
    MapsTo f (zSubgroupClosureOver K s) (zSubgroupClosureOver K u) :=
  (zSubgroupClosureOver_le_iff ((zClosed_zSubgroupClosureOver K u).comap hf)
    ((definedOver_zSubgroupClosureOver K u).comap he)).mpr
    (fun _ hx => subset_zSubgroupClosureOver K u (h hx))
theorem Regular.map_zSubgroupClosureOver_le {f : X →* Y}
    (hf : Regular f) (he : EquivariantOver K f) (s : Set X) :
    (zSubgroupClosureOver K s).map f ≤ zSubgroupClosureOver K (f '' s) :=
  (hf.mapsTo_zSubgroupClosureOver he (mapsTo_image _ _)).image_subset
theorem Regular.mapsTo_zSubgroupClosureOver_on {t : Set G} {u : Set Y} {f : G →* Y}
    (hf : Regular f) (he : RationalOn K f)
    (hc : ZClosed (G : Set X)) (hr : DefinedOver K (G : Set X))
    (h : MapsTo f t u) :
    MapsTo f (Subtype.val ⁻¹' (zSubgroupClosureOver K (Subtype.val '' t) : Set X))
      (zSubgroupClosureOver K u) := by
  have ht : zSubgroupClosureOver K (Subtype.val '' t) ≤
      ((zSubgroupClosureOver K u).comap f).map G.subtype :=
    zSubgroupClosureOver_minimal
      (image_subset_iff.mpr fun x hx => ⟨x, subset_zSubgroupClosureOver K u (h hx), rfl⟩)
      (hc.map_subtype ((zClosed_zSubgroupClosureOver K u).comap hf))
      ((definedOver_zSubgroupClosureOver K u).comap_on hr he)
  intro x hx
  obtain ⟨y, hy, hyx⟩ := ht hx
  have : y = x := Subtype.ext hyx
  subst y
  exact hy
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
variable {X Y : Type} [Preaffine X] [Group X] [Preaffine Y] [Group Y]
variable [Affine X] [ZFiniteType Y] [ZSeparated Y] [RegularMul Y] [RegularInv Y]
variable {G H : Subgroup X} {f : X →* Y}
theorem ZClosed.map (hG : ZClosed (G : Set X)) (hf : Regular f) :
    ZClosed (G.map f : Set Y) :=
  ZConstructible.zClosed_subgroup (hG.zConstructible.image hf)
theorem Regular.zClosed_monoidHom_range (hf : Regular f) :
    ZClosed (f.range : Set Y) :=
  ZConstructible.zClosed_subgroup hf.zConstructible_range
theorem Regular.zClosed_range_subgroup {f : G →* Y} (hf : Regular f)
    (hG : ZClosed (G : Set X)) :
    ZClosed (f.range : Set Y) :=
  have := hG.affine_subgroup
  hf.zClosed_monoidHom_range
theorem Regular.zClosure_range (hf : Regular f) :
    zClosure (range f) = range f :=
  hf.zClosed_monoidHom_range.zClosure_eq
theorem Regular.surjective_monoidHom (hf : Regular f)
    (hd : zClosure (range f) = univ) : Function.Surjective f :=
  range_eq_univ.mp (hf.zClosure_range.symm.trans hd)
open scoped Pointwise in
theorem ZClosed.sup_of_le_normalizer [RegularMul X] [RegularInv X]
    (hG : ZClosed (G : Set X)) (hH : ZClosed (H : Set X))
    (h : G ≤ Subgroup.normalizer (H : Set X)) :
    ZClosed ((G ⊔ H : Subgroup X) : Set X) := by
  apply ZConstructible.zClosed_subgroup
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ h]
  change ZConstructible (Set.image2 (· * ·) (G : Set X) (H : Set X))
  rw [← Set.image_prod]
  exact (hG.prod hH).zConstructible.image regular_mul
theorem Regular.map_zSubgroupClosure (hf : Regular f) (s : Set X) :
    (zSubgroupClosure s).map f = zSubgroupClosure (f '' s) :=
  le_antisymm (hf.map_zSubgroupClosure_le s) ((zSubgroupClosure_le_iff
    ((zClosed_zSubgroupClosure s).map hf)).mpr (image_mono (subset_zSubgroupClosure s)))
theorem Regular.image_zClosure_subgroup [RegularMul X] [RegularInv X]
    (hf : Regular f) (G : Subgroup X) :
    f '' zClosure (G : Set X) = zClosure (f '' (G : Set X)) := by
  rw [← coe_zSubgroupClosure, ← Subgroup.coe_map, hf.map_zSubgroupClosure,
    ← Subgroup.coe_map, coe_zSubgroupClosure]
theorem Regular.map_zSubgroupClosure_subgroup (hf : Regular f) (G : Subgroup X) :
    (zSubgroupClosure (G : Set X)).map f = zSubgroupClosure (G.map f : Set Y) :=
  hf.map_zSubgroupClosure _
section
variable [HasSigma X] [HasSigma Y] {K : Type} [Field K] [Algebra K ℂ]
theorem Regular.map_zSubgroupClosureOver (hf : Regular f)
    (he : EquivariantOver K f) (s : Set X) :
    (zSubgroupClosureOver K s).map f = zSubgroupClosureOver K (f '' s) :=
  le_antisymm (hf.map_zSubgroupClosureOver_le he s)
    ((zSubgroupClosureOver_le_iff ((zClosed_zSubgroupClosureOver K s).map hf)
      ((definedOver_zSubgroupClosureOver K s).map he)).mpr
        (image_mono (subset_zSubgroupClosureOver K s)))
theorem Regular.map_zSubgroupClosureOver_on {f : G →* Y}
    (hf : Regular f) (he : RationalOn K f) (hc : ZClosed (G : Set X))
    (hr : DefinedOver K (G : Set X)) (t : Set G) :
    ((zSubgroupClosureOver K (Subtype.val '' t)).subgroupOf G).map f =
      zSubgroupClosureOver K (f '' t) := by
  have := hc.affine_subgroup
  apply le_antisymm
  · exact (hf.mapsTo_zSubgroupClosureOver_on he hc hr (mapsTo_image _ _)).image_subset
  apply zSubgroupClosureOver_minimal
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, subset_zSubgroupClosureOver _ _ (mem_image_of_mem _ hx), rfl⟩
  · exact ((zClosed_zSubgroupClosureOver _ _).subgroupOf G).map hf
  · exact (definedOver_zSubgroupClosureOver _ _).map_on
      (zSubgroupClosureOver_minimal (image_subset_iff.mpr fun x _ => x.prop) hc hr) he
end
theorem Regular.map_zSubgroupClosure_on [RegularMul X] [RegularInv X] {f : G →* Y}
    (hf : Regular f) (hc : ZClosed (G : Set X)) (t : Set G) :
    ((zSubgroupClosure (Subtype.val '' t)).subgroupOf G).map f = zSubgroupClosure (f '' t) := by
  have := hc.affine_subgroup
  rw [← hf.map_zSubgroupClosure]
  congr 1
  change (zSubgroupClosure (G.subtype '' t)).subgroupOf G = zSubgroupClosure t
  rw [← (regular_subgroup_subtype G).map_zSubgroupClosure]
  exact Subgroup.comap_map_eq_self_of_injective G.subtype_injective _
variable [RegularMul X] [RegularInv X]
theorem Regular.map_zIdentityComponent (hf : Regular f) (hG : ZClosed (G : Set X)) :
    (zIdentityComponent G).map f = zIdentityComponent (G.map f) := by
  apply le_antisymm (hf.map_zIdentityComponent_le G)
  apply (hG.zIdentityComponent.map hf).zIdentityComponent_le
  rw [← Subgroup.relIndex_comap]
  exact ne_zero_of_dvd_ne_zero (zIdentityComponent_relIndex_ne_zero G)
    (Subgroup.relIndex_dvd_of_le_left _ (Subgroup.le_comap_map _ _))
theorem Regular.map_zIdentityComponent_top (hf : Regular f) :
    (zIdentityComponent ⊤).map f = zIdentityComponent f.range := by
  rw [hf.map_zIdentityComponent zClosed_subgroup_top, MonoidHom.range_eq_map]
theorem Regular.map_zIdentityComponent_range {f : G →* Y}
    (hf : Regular f) (hG : ZClosed (G : Set X)) :
    ((zIdentityComponent G).subgroupOf G).map f = zIdentityComponent f.range := by
  have := hG.affine_subgroup
  rw [← zIdentityComponent_top, hf.map_zIdentityComponent_top]
theorem Regular.zConnected_of_ker_range (hf : Regular f)
    (hk : ZConnected (f.ker : Set X)) (hr : ZConnected (f.range : Set Y)) :
    ZConnected (univ : Set X) := by
  change ZConnected ((⊤ : Subgroup X) : Set X)
  rw [zConnected_iff_zIdentityComponent,
    ← Subgroup.comap_map_eq_self (hk.le_zIdentityComponent le_top),
    hf.map_zIdentityComponent_top, hr.zIdentityComponent_eq]
  exact top_unique (fun x _ => ⟨x, rfl⟩)
theorem Regular.zConnected_subgroup_of_ker_range {f : G →* Y}
    (hf : Regular f) (hG : ZClosed (G : Set X))
    (hk : ZConnected (f.ker : Set G)) (hr : ZConnected (f.range : Set Y)) :
    ZConnected (G : Set X) :=
  have := hG.affine_subgroup
  zConnected_subgroup_iff.mp (hf.zConnected_of_ker_range hk hr)
theorem Regular.zConnected_map_iff (hf : Regular f) (hG : ZClosed (G : Set X))
    (hk : ZConnected ((f.ker ⊓ G : Subgroup X) : Set X)) :
    ZConnected (G.map f : Set Y) ↔ ZConnected (G : Set X) := by
  refine ⟨fun hr => (hf.monoidHom_restrict G).zConnected_subgroup_of_ker_range hG ?_ ?_,
    fun h => h.map hf⟩
  · simpa using hk.subgroupOf (inf_le_right (b := G))
  · simpa using hr
end OAI.NumberTheory.Transcendence.Groups
end
end
section
section
namespace OAI.NumberTheory.Transcendence
open Function
variable {R S : Type*} [CommRing R] [CommRing S]
section Generic
theorem formallySmooth_charZero (K L : Type*) [Field K] [Field L] [Algebra K L] [CharZero L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
theorem formallySmooth_of_isField [Algebra R S] (hR : IsField R) (hS : IsField S) [CharZero S] :
    Algebra.FormallySmooth R S := by
  let := hR.toField
  let := hS.toField
  exact formallySmooth_charZero _ _
theorem isField_localization_of_mem_minimalPrimes [IsReduced R]
    {p : Ideal R} [p.IsPrime] (hp : p ∈ minimalPrimes R) :
    IsField (Localization.AtPrime p) := by
  have := Ring.KrullDimLE.of_isLocalization p hp (Localization.AtPrime p)
  exact Ring.KrullDimLE.isField_of_isReduced
theorem isSmoothAt_of_mem_minimalPrimes [Algebra R S] [IsReduced R] [IsReduced S]
    [Algebra ℚ S] {q : Ideal S} [q.IsPrime] (hq : q ∈ minimalPrimes S)
    (hp : q.under R ∈ minimalPrimes R) : Algebra.IsSmoothAt R q := by
  let p := q.under R
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : CharZero (Localization.AtPrime q) := algebraRat.charZero _
  have := formallySmooth_of_isField (isField_localization_of_mem_minimalPrimes hp)
    (isField_localization_of_mem_minimalPrimes hq)
  have : Algebra.FormallySmooth R (Localization.AtPrime p) :=
    .of_isLocalization p.primeCompl
  exact Algebra.FormallySmooth.comp R (Localization.AtPrime p) _
theorem nonempty_smoothLocus [Algebra R S] [IsReduced R] [IsReduced S]
    [Algebra ℚ S] [Nontrivial R] (h : Injective (algebraMap R S)) :
    (Algebra.smoothLocus R S).Nonempty := by
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes (R := R) bot_ne_top
  obtain ⟨q, hq, rfl⟩ := Ideal.exists_minimalPrimes_comap_eq (I := ⊥) (algebraMap R S) p
    (by rwa [Ideal.comap_bot_of_injective _ h])
  have := hq.1.1
  exact ⟨⟨q, this⟩, isSmoothAt_of_mem_minimalPrimes hq hp⟩
end Generic
theorem isSmoothAt_of_equiv {R' S' : Type*} [CommRing R'] [CommRing S']
    [Algebra R S] [Algebra R' S']
    {p : Ideal S} [p.IsPrime] {p' : Ideal S'} [p'.IsPrime]
    (e : R ≃+* R') (f : S ≃+* S')
    (hf : ∀ x, f (algebraMap R S x) = algebraMap R' S' (e x))
    (h : p = p'.comap f) (hp : Algebra.IsSmoothAt R p) :
    Algebra.IsSmoothAt R' p' := by
  let g := Localization.localRingEquiv p p' f h
  have he : algebraMap R' (Localization.AtPrime p') =
      (g : _ →+* _).comp ((algebraMap R (Localization.AtPrime p)).comp e.symm) := by
    ext x
    change _ = g (algebraMap R (Localization.AtPrime p) (e.symm x))
    rw [IsScalarTower.algebraMap_apply R' S', IsScalarTower.algebraMap_apply R S]
    change _ = Localization.localRingHom p p' f h _
    erw [Localization.localRingHom_to_map]
    change _ = algebraMap S' (Localization.AtPrime p') (f _)
    rw [hf, e.apply_symm_apply]
  apply RingHom.formallySmooth_algebraMap.mp
  rw [he]
  exact .comp (.comp (.of_bijective e.symm.bijective) (RingHom.formallySmooth_algebraMap.mpr hp))
    (.of_bijective g.bijective)
theorem smooth_of_homogeneous [Algebra R S] [IsReduced R] [IsReduced S]
    [Algebra ℚ S] [IsJacobsonRing S] [Algebra.FinitePresentation R S]
    (hi : Injective (algebraMap R S))
    (h : ∀ p q : Ideal S, p.IsMaximal → q.IsMaximal →
      ∃ (e : R ≃+* R) (f : S ≃+* S), (∀ x, f (algebraMap R S x) = algebraMap R S (e x)) ∧
        p = q.comap f) :
    Algebra.Smooth R S := by
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp ?_, inferInstance⟩
  by_contra hn
  have ho : IsOpen (Algebra.smoothLocus R S) := Algebra.isOpen_smoothLocus
  obtain ⟨q, hq, hqm⟩ := nonempty_inter_closedPoints (Set.nonempty_compl.mpr hn)
    ho.isClosed_compl.isLocallyClosed
  have : Nontrivial S := (Ideal.Quotient.mk q.asIdeal).domain_nontrivial
  have : Nontrivial R := (algebraMap R S).domain_nontrivial
  obtain ⟨p, hp, hpm⟩ := nonempty_inter_closedPoints (nonempty_smoothLocus hi) ho.isLocallyClosed
  obtain ⟨e, f, hf, hpq⟩ := h _ _ (p.isClosed_singleton_iff_isMaximal.mp hpm)
    (q.isClosed_singleton_iff_isMaximal.mp hqm)
  exact hq (isSmoothAt_of_equiv e f hf hpq hp)
section Reduced
open Polynomial TensorProduct
theorem natDegree_eq_zero_of_isIntegral [IsReduced R] {p : R[X]} (h : IsIntegral R p) :
    p.natDegree = 0 := by
  obtain ⟨q, hq, he⟩ := h
  have he' : q.comp p = 0 := he
  by_contra hp
  have h := coeff_comp_degree_mul_degree (p := q) hp
  rw [he', coeff_zero, hq.leadingCoeff, one_mul] at h
  have := IsNilpotent.eq_zero (x := p.leadingCoeff) ⟨_, h.symm⟩
  simp at this
  exact hp (by simp [this])
variable (R S) [Algebra R S]
theorem isReduced_of_smooth [Algebra.Smooth R S] [IsReduced R] : IsReduced S where
  eq_zero x := by
    rintro ⟨n, hx⟩
    have h : IsIntegral S (x ⊗ₜ[R] (X : R[X])) :=
      ⟨X ^ n, monic_X_pow _, by simp [Algebra.TensorProduct.tmul_pow, hx]⟩
    obtain ⟨y, hy⟩ := (toIntegralClosure_bijective_of_smooth (R := R)).2 ⟨_, h⟩
    let f := (TensorProduct.rid R S).toLinearMap.comp ((lcoeff R 1).lTensor S)
    have hall (z : S ⊗[R] integralClosure R R[X]) :
        f (toIntegralClosure R S R[X] z) = 0 := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add _ _ h₁ h₂ => simp [h₁, h₂]
      | tmul a p =>
        have hp : (p : R[X]).coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by
          rw [natDegree_eq_zero_of_isIntegral p.prop]
          exact Nat.zero_lt_one)
        simp [toIntegralClosure, f, hp]
    specialize hall y
    rw [hy] at hall
    simpa [f] using hall
end Reduced
end OAI.NumberTheory.Transcendence
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set Function
variable {X Y : Type} [Preaffine X] [Preaffine Y]
noncomputable local instance _linst_8d60_ker_isPrime_1.{_su0, _su1, _su2} : ∀ {R : Type _su0} {S : Type _su1} {F : Type _su2} [inst : Semiring.{_su0} R] [inst_1 : Semiring.{_su1} S] [IsDomain.{_su1} S] [inst_3 : FunLike.{_su2 + 1, _su0 + 1, _su1 + 1} F R S] [inst_4 : RingHomClass.{_su2, _su0, _su1} F R S] (f : F), Ideal.IsPrime.{_su0} (RingHom.ker.{_su0, _su1, _su2} f) := @_root_.RingHom.ker_isPrime.{_su0, _su1, _su2}
section
variable [Affine X] [ZFiniteType Y]
private theorem coord_jacobson : IsJacobsonRing (coords X) :=
  isJacobsonRing_of_finiteType (A := ℂ)
theorem Regular.exists_zOpen_isSmoothAt [Nonempty Y] {f : X → Y} (hf : Regular f)
    (hd : zClosure (range f) = univ) :
    letI := hf.pullAlgebra
    ∃ s : Set X, ZOpen s ∧ s.Nonempty ∧ ∀ x ∈ s, Algebra.IsSmoothAt (coords Y) (RingHom.ker (point x)) := by
  let := hf.pullAlgebra
  have := coord_jacobson (X := X)
  have : Algebra.FinitePresentation (coords Y) (coords X) :=
    RingHom.finitePresentation_algebraMap.mp hf.pull_finitePresentation
  have h := nonempty_smoothLocus (R := coords Y) (S := coords X) (hf.injective_pull_iff.mpr hd)
  have ho : IsOpen (Algebra.smoothLocus (coords Y) (coords X)) := Algebra.isOpen_smoothLocus
  let := zariski X
  refine ⟨_, ho.preimage continuous_toSpec, ?_, fun x hx => hx⟩
  obtain ⟨p, hp, hm⟩ := nonempty_inter_closedPoints h ho.isLocallyClosed
  obtain ⟨x, hx⟩ := isMaximal_iff_ker_point.mp (p.isClosed_singleton_iff_isMaximal.mp hm)
  replace hx : toSpec x = p := PrimeSpectrum.ext hx
  exact ⟨x, show toSpec x ∈ _ from hx.symm ▸ hp⟩
end
section
variable [Group X] [Group Y] [RegularMul X] [RegularMul Y]
public def leftTranslation (a : X) : coords X ≃ₐ[ℂ] coords X :=
  AlgEquiv.ofAlgHom
    ((regular_const (y := a)).mul regular_id').pull
    ((regular_const (y := a⁻¹)).mul regular_id').pull
    (by
      apply AlgHom.ext; intro g
      exact Subtype.ext (funext fun x => congrArg g.val (inv_mul_cancel_left _ _)))
    (by
      apply AlgHom.ext; intro g
      exact Subtype.ext (funext fun x => congrArg g.val (mul_inv_cancel_left _ _)))
@[simp] theorem leftTranslation_apply (a : X) (g : coords X) (x : X) :
    (leftTranslation a g).val x = g.val (a * x) := rfl
theorem exists_leftTranslation_ideal [Affine X] {p q : Ideal (coords X)}
    (hp : p.IsMaximal) (hq : q.IsMaximal) :
    ∃ a, p = q.comap (leftTranslation a).toRingEquiv := by
  obtain ⟨x, rfl⟩ := isMaximal_iff_ker_point.mp hp
  obtain ⟨y, rfl⟩ := isMaximal_iff_ker_point.mp hq
  refine ⟨x * y⁻¹, Ideal.ext fun g => ?_⟩
  change g.val x = 0 ↔ g.val (x * y⁻¹ * y) = 0
  simp
variable [Affine X]
variable (X) in
theorem smooth_group : Algebra.Smooth ℂ (coords X) := by
  have := coord_jacobson (X := X)
  have : Algebra.FinitePresentation ℂ (coords X) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  apply smooth_of_homogeneous (algebraMap ℂ (coords X)).injective
  intro p q hp hq
  obtain ⟨a, ha⟩ := exists_leftTranslation_ideal hp hq
  exact ⟨RingEquiv.refl _, (leftTranslation a).toRingEquiv, (leftTranslation a).commutes, ha⟩
theorem Regular.smooth_of_dense [ZFiniteType Y] {f : X →* Y} (hf : Regular f)
    (hd : zClosure (range f) = univ) : hf.pull.toRingHom.Smooth := by
  let := hf.pullAlgebra
  have := coord_jacobson (X := X)
  have : Algebra.FinitePresentation (coords Y) (coords X) :=
    RingHom.finitePresentation_algebraMap.mp hf.pull_finitePresentation
  apply smooth_of_homogeneous (R := coords Y) (S := coords X) (hf.injective_pull_iff.mpr hd)
  intro p q hp hq
  obtain ⟨a, ha⟩ := exists_leftTranslation_ideal hp hq
  refine ⟨(leftTranslation (f a)).toRingEquiv, (leftTranslation a).toRingEquiv, fun g => ?_, ha⟩
  exact Subtype.ext (funext fun x => congrArg g.val (map_mul f a x))
theorem Regular.smooth_of_surjective [ZFiniteType Y] {f : X →* Y} (hf : Regular f)
    (hs : Surjective f) : hf.pull.toRingHom.Smooth :=
  hf.smooth_of_dense (by simp [range_eq_univ.mpr hs])
end
section
variable [Affine Y]
theorem Regular.faithfullyFlat_of_flat {f : X → Y} (hf : Regular f)
    (hs : Surjective f) (h : hf.pull.toRingHom.Flat) :
    hf.pull.toRingHom.FaithfullyFlat := by
  let := hf.pullAlgebra
  have : Module.Flat (coords Y) (coords X) := h
  change Module.FaithfullyFlat (coords Y) (coords X)
  constructor
  intro p hp
  obtain ⟨y, rfl⟩ := isMaximal_iff_ker_point.mp hp
  obtain ⟨x, rfl⟩ := hs y
  rw [Ideal.smul_top_eq_map, Ne, Submodule.restrictScalars_eq_top_iff]
  exact ne_top_of_le_ne_top (isMaximal_ker_point x).ne_top
    (Ideal.map_le_iff_le_comap.mpr (fun _ hz => hz))
variable [Affine X]
theorem Regular.faithfullyFlat_iff {f : X → Y} (hf : Regular f) :
    hf.pull.toRingHom.FaithfullyFlat ↔ Surjective f ∧ hf.pull.toRingHom.Flat := by
  refine ⟨fun h => ⟨?_, h.flat⟩, fun ⟨hs, h⟩ => hf.faithfullyFlat_of_flat hs h⟩
  rw [← range_eq_univ, hf.range_eq_preimage_toSpec,
    range_eq_univ.mpr (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp h).2, preimage_univ]
open scoped TensorProduct in
private theorem descent_aux (R S : Type) [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S]
    [Algebra.FiniteType ℂ S] [IsReduced S] [Algebra.Smooth R S] [Module.FaithfullyFlat R S]
    (b : S)
    (h : ∀ u v : S →ₐ[ℂ] ℂ, (∀ a : R, u (algebraMap R S a) = v (algebraMap R S a)) → u b = v b) :
    b ∈ range (algebraMap R S) := by
  have : Algebra.FiniteType ℂ (S ⊗[R] S) := .trans (S := S) inferInstance inferInstance
  have := isReduced_of_smooth S (S ⊗[R] S)
  let i : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeLeft
  let j : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeRight
  apply (Algebra.IsEffective.of_faithfullyFlat R S b).mp
  apply eq_zero_of_forall_algHom ℂ ℂ
  intro φ
  change φ (i b - j b) = _
  rw [map_sub, sub_eq_zero]
  exact h (φ.comp (i.restrictScalars ℂ)) (φ.comp (j.restrictScalars ℂ)) fun a =>
    congrArg φ ((i.commutes a).trans (j.commutes a).symm)
theorem Regular.range_pull_of_smooth {f : X → Y} (hf : Regular f) (hs : Surjective f)
    (h : hf.pull.toRingHom.Smooth) (b : coords X) :
    b ∈ range hf.pull ↔ ∀ x x', f x = f x' → b.val x = b.val x' := by
  constructor
  · rintro ⟨a, rfl⟩ x x' hx
    exact congrArg a.val hx
  intro hb
  let := hf.pullAlgebra
  have := hf.pullAlgebra_tower
  have : Algebra.Smooth (coords Y) (coords X) := h
  have : Module.FaithfullyFlat (coords Y) (coords X) := hf.faithfullyFlat_of_flat hs h.flat
  apply descent_aux (coords Y) (coords X) b
  intro u v he
  obtain ⟨x, rfl⟩ := point_surjective u
  obtain ⟨x', rfl⟩ := point_surjective v
  exact hb x x' (point_injective (AlgHom.ext he))
theorem Regular.of_comp_smooth {Z : Type} [Preaffine Z] {f : X → Y} {g : Y → Z}
    (hf : Regular f) (hs : Surjective f) (h : hf.pull.toRingHom.Smooth)
    (hg : Regular (g ∘ f)) : Regular g := by
  intro b hb
  obtain ⟨a, ha⟩ := (hf.range_pull_of_smooth hs h ⟨_, hg hb⟩).mpr
    (fun _ _ hx => congrArg (b ∘ g) hx)
  have he : a.val = b ∘ g := hs.injective_comp_right (congrArg Subtype.val ha)
  rw [← he]
  exact a.prop
end
section
variable [Group X] [Group Y] [RegularMul X] [RegularMul Y] [Affine X] [Affine Y]
theorem Regular.faithfullyFlat_of_surjective {f : X →* Y} (hf : Regular f)
    (hs : Surjective f) : hf.pull.toRingHom.FaithfullyFlat :=
  hf.faithfullyFlat_of_flat hs (hf.smooth_of_surjective hs).flat
theorem Regular.of_comp_surjective {Z : Type} [Preaffine Z] {f : Y → Z}
    (q : X →* Y) (hq : Regular q) (hs : Surjective q) (hf : Regular (f ∘ q)) :
    Regular f :=
  hq.of_comp_smooth hs (hq.smooth_of_surjective hs) hf
theorem Regular.symm_mulEquiv {f : X ≃* Y} (hf : Regular f) : Regular f.symm :=
  Regular.of_comp_surjective f.toMonoidHom hf f.surjective
    (regular_id.congr fun x => (f.symm_apply_apply x).symm)
theorem Regular.range_pull_iff_of_surjective {f : X →* Y} (hf : Regular f) (hs : Surjective f)
    (b : coords X) :
    b ∈ range hf.pull ↔ ∀ x : X, ∀ k ∈ f.ker, b.val (x * k) = b.val x := by
  rw [hf.range_pull_of_smooth hs (hf.smooth_of_surjective hs)]
  refine ⟨fun h x k (hk : f k = 1) => h _ _ (by rw [map_mul, hk, mul_one]), ?_⟩
  intro h x x' he
  simpa using h x' (x'⁻¹ * x) (show f _ = 1 by simp [he])
variable {Z : Type} [Preaffine Z] [Group Z]
theorem Regular.liftOfSurjective {f : X →* Y} (hf : Regular f) (hs : Surjective f)
    {g : X →* Z} (hg : Regular g) (h : f.ker ≤ g.ker) :
    Regular (f.liftOfSurjective hs ⟨g, h⟩) :=
  Regular.of_comp_surjective f hf hs (hg.congr fun x =>
    (f.liftOfRightInverse_comp_apply _ (rightInverse_surjInv hs) ⟨g, h⟩ x).symm)
theorem Regular.exists_factor {f : X →* Y} (hf : Regular f) (hs : Surjective f)
    {g : X →* Z} (hg : Regular g) (h : f.ker ≤ g.ker) :
    ∃ k : Y →* Z, Regular k ∧ k.comp f = g :=
  ⟨_, hf.liftOfSurjective hs hg h, f.liftOfRightInverse_comp _ (rightInverse_surjInv hs) ⟨g, h⟩⟩
variable [RegularInv Y]
theorem Regular.range_pull_iff {f : X →* Y} (hf : Regular f) (b : coords X) :
    b ∈ range hf.pull ↔ ∀ x : X, ∀ k ∈ f.ker, b.val (x * k) = b.val x := by
  constructor
  · rintro ⟨a, rfl⟩ x k (hk : f k = 1)
    exact congrArg a.val (show f (x * k) = f x by rw [map_mul, hk, mul_one])
  intro h
  have := hf.zClosed_monoidHom_range.affine_subgroup
  obtain ⟨a, rfl⟩ := (hf.monoidHom_rangeRestrict.range_pull_iff_of_surjective
    f.rangeRestrict_surjective b).mpr fun x k hk => h x k (congrArg Subtype.val hk)
  obtain ⟨a, rfl⟩ := zInducing_subtype_val.surjective_pull a
  exact ⟨a, rfl⟩
theorem Regular.zInducing_of_injective {f : X →* Y} (hf : Regular f) (hi : Injective f) :
    ZInducing f := by
  refine hf.zInducing_iff.mpr fun b => (hf.range_pull_iff b).mpr ?_
  intro x k hk
  rw [show k = 1 from hi ((show f k = 1 from hk).trans (map_one f).symm), mul_one]
end
end OAI.NumberTheory.Transcendence.Groups
end
end
section
section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix MvPolynomial
variable {n : Type*} [DecidableEq n] [Fintype n]
variable {R S : Type*} [CommRing R] [CommRing S]
theorem exists_GL_map (f : R →+* S) (hf : Function.Injective f)
    (g : GL n S) (hg : ∀ i, glEntries g i ∈ Set.range f) :
    ∃ h, GeneralLinearGroup.map f h = g := by
  choose a ha using hg
  let M (b : Bool) : Matrix n n R := of fun i j => a (b,i,j)
  have h₀ : f.mapMatrix (M false) = g.val := Matrix.ext fun i j => ha (false,i,j)
  have h₁ : f.mapMatrix (M true) = g.inv := Matrix.ext fun i j => ha (true,i,j)
  have hi : Function.Injective (f.mapMatrix (m := n)) :=
    fun _ _ h => Matrix.ext fun _ _ => hf (congrFun (congrFun h _) _)
  refine ⟨⟨M false, M true, hi ?_, hi ?_⟩, Units.ext h₀⟩
  · rw [_root_.map_mul, _root_.map_one, h₀, h₁, g.val_inv]
  · rw [_root_.map_mul, _root_.map_one, h₀, h₁, g.inv_val]
noncomputable local instance _linst_algMvPoly.{_su0, _su1, _su2} {R : Type _su0} {S : Type _su1} {σ : Type _su2} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
variable {σ : Type*}
theorem clear_poly_denoms (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    (p : MvPolynomial σ S) :
    ∃ r ∈ M, ∃ q, MvPolynomial.map (algebraMap R S) q = C (algebraMap R S r) * p := by
  obtain ⟨⟨q, y, r, hr, rfl⟩, h⟩ := IsLocalization.surj (M.map <| C (σ := σ)) p
  refine ⟨r, hr, q, ?_⟩
  rw [mul_comm]
  simpa only [MvPolynomial.algebraMap_def, map_C] using h.symm
theorem clear_poly_denoms_int (p : MvPolynomial σ ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ q, MvPolynomial.map (algebraMap ℤ ℚ) q = (d : MvPolynomial σ ℚ) * p := by
  obtain ⟨d, hd, q, h⟩ := clear_poly_denoms (nonZeroDivisors ℤ) p
  exact ⟨d, nonZeroDivisors.ne_zero hd, q, by simpa using h⟩
theorem map_GLRelations_localization (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    [Algebra R ℂ] [Algebra S ℂ] [IsScalarTower R S ℂ]
    (s : Set (GL n ℂ)) :
    (GLRelations R s).map (MvPolynomial.map (algebraMap R S)) = GLRelations S s := by
  rw [← comap_GLRelations R S, ← MvPolynomial.algebraMap_def]
  exact IsLocalization.map_under (M.map (C (σ := Bool × n × n))) _ _
theorem map_GLRelations_int (s : Set (GL n ℂ)) :
    (GLRelations ℤ s).map (MvPolynomial.map (algebraMap ℤ ℚ)) = GLRelations ℚ s :=
  map_GLRelations_localization (nonZeroDivisors ℤ) s
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix MvPolynomial Set
variable {n : Type} [DecidableEq n] [Fintype n]
variable {s t : Set (GL n ℂ)} {x : GL n ℂ}
variable {K : Type} [Field K] [Algebra K ℂ]
variable {R : Type*} [CommRing R] [Algebra R ℂ]
theorem regular_equivariantOver_GL_iff {f : GL n ℂ → ℂ} :
    Regular f ∧ EquivariantOver K f ↔
      ∃ p : MvPolynomial (Bool × n × n) K, ∀ x, aeval (glEntries x) p = f x :=
  zInducing_glEntries.regular_equivariantOver_iff equivariantOver_glEntries
theorem regular_rationalOn_GL_iff (hs : DefinedOver K s) {f : s → ℂ} :
    Regular f ∧ RationalOn K f ↔
      ∃ p : MvPolynomial (Bool × n × n) K, ∀ x : s, aeval (glEntries x.val) p = f x :=
  (zInducing_glEntries.restrict s).regular_rationalOn_iff (equivariantOver_glEntries.restrict s) hs
theorem DefinedOver.exists_coeff_family {ι : Type*} [Finite ι]
    (hs : DefinedOver K s) {f : ι → s → ℂ}
    (hf : ∀ i, Regular (f i)) (hr : ∀ i, RationalOn K (f i)) :
    ∃ (e : TensorExpr) (u : e.idx n → K) (v : ι → e.idx n → K),
      ∀ i (g : s), f i g =
        (algebraMap K ℂ ∘ v i) ⬝ᵥ ((e.eval g.val).val *ᵥ (algebraMap K ℂ ∘ u)) := by
  choose p hp using fun i => (regular_rationalOn_GL_iff hs).mp ⟨hf i, hr i⟩
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly_family p
  exact ⟨e, u, v, fun i g => (hp i g).symm.trans (h i g.val)⟩
theorem mem_zClosureOver_iff_GLRelations :
    x ∈ zClosureOver K s ↔ ∀ p ∈ GLRelations K s, aeval (glEntries x) p = 0 :=
  zInducing_glEntries.mem_zClosureOver_iff_polynomial equivariantOver_glEntries
theorem ZClosed.mem_iff_GLRelations (hs : ZClosed s) (hr : DefinedOver K s) :
    x ∈ s ↔ ∀ p ∈ GLRelations K s, aeval (glEntries x) p = 0 := by
  rw [← mem_zClosureOver_iff_GLRelations, hs.zClosureOver_eq hr]
theorem mem_zClosure_iff_GLRelations :
    x ∈ zClosure s ↔ ∀ p ∈ GLRelations ℂ s, aeval (glEntries x) p = 0 :=
  zInducing_glEntries.mem_zClosure_iff_polynomial
theorem GLRelations_anti (h : s ⊆ t) : GLRelations R t ≤ GLRelations R s :=
  fun _ hp _ hx => hp _ (h hx)
theorem GLRelations_le_iff :
    GLRelations K s ≤ GLRelations K t ↔ t ⊆ zClosureOver K s :=
  ⟨fun h _ hx => mem_zClosureOver_iff_GLRelations.mpr (fun _ hp => h hp _ hx),
    fun h _ hp _ hx => mem_zClosureOver_iff_GLRelations.mp (h hx) _ hp⟩
theorem GLRelations_le_iff_zClosureOver :
    GLRelations K s ≤ GLRelations K t ↔ zClosureOver K t ⊆ zClosureOver K s :=
  GLRelations_le_iff.trans
    ⟨fun h => zClosureOver_minimal h zClosed_zClosureOver definedOver_zClosureOver,
      subset_zClosureOver.trans⟩
theorem GLRelations_eq_iff :
    GLRelations K s = GLRelations K t ↔ zClosureOver K s = zClosureOver K t :=
  le_antisymm_iff.trans ((and_comm.trans (and_congr
    GLRelations_le_iff_zClosureOver GLRelations_le_iff_zClosureOver)).trans le_antisymm_iff.symm)
@[simp] theorem GLRelations_zClosureOver :
    GLRelations K (zClosureOver K s) = GLRelations K s :=
  GLRelations_eq_iff.mpr zClosureOver_zClosureOver
@[simp] theorem GLRelations_zClosure :
    GLRelations R (zClosure s) = GLRelations R s :=
  le_antisymm (GLRelations_anti subset_zClosure) (fun p hp =>
    zClosure_minimal hp (regular_glEntries.mv_aeval p).zClosed_eq_zero)
section
variable {ι σ : Type*} {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
theorem exists_poly_sum_map (b : Module.Basis ι A B) (p : MvPolynomial σ B) :
    ∃ (I : Finset ι) (q : ι → MvPolynomial σ A),
      p = ∑ i ∈ I, b i • MvPolynomial.map (algebraMap A B) (q i) := by
  obtain ⟨z, rfl⟩ := (MvPolynomial.algebraTensorAlgEquiv A B).surjective p
  obtain ⟨q, rfl⟩ := TensorProduct.eq_repr_basis_left b z
  exact ⟨q.support, q, by simp [Finsupp.sum]⟩
theorem support_subset_of_eq_sum_map {c : ι → B} (hli : LinearIndependent A c)
    {p : MvPolynomial σ B} {I : Finset ι} {q : ι → MvPolynomial σ A}
    (hp : p = ∑ i ∈ I, c i • MvPolynomial.map (algebraMap A B) (q i))
    {i} (hi : i ∈ I) :
    (q i).support ⊆ p.support := by
  intro d hd
  rw [mem_support_iff] at hd ⊢
  intro h
  apply hd
  refine linearIndependent_iff'.mp hli I (fun j => coeff d (q j)) ?_ i hi
  simpa [hp, coeff_sum, coeff_map, Algebra.smul_def, mul_comm] using h
end
section
variable {L : Type} [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
theorem DefinedOver.eq_zero_of_poly_sum
    {X : Type} [HasSigma X] {u : Set X} (hu : DefinedOver K u)
    {σ ι : Type} {g : u → σ → ℂ} (hg : RationalOn K g)
    {c : ι → L} (hli : LinearIndependent K c) {q : ι → MvPolynomial σ K} {I : Finset ι}
    (h : ∀ x, aeval (g x) (∑ i ∈ I, c i • MvPolynomial.map (algebraMap K L) (q i)) = 0) :
    ∀ i ∈ I, ∀ x, aeval (g x) (q i) = 0 := by
  have hl' : LinearIndependent K (algebraMap L ℂ ∘ c) :=
    hli.map' (IsScalarTower.toAlgHom K L ℂ).toLinearMap
      (LinearMap.ker_eq_bot.mpr (algebraMap L ℂ).injective)
  intro i hi x
  refine congrFun (hu.eq_zero_of_sum hl' (fun i => hg.mv_aeval (q i)) ?_ i hi) x
  intro y
  simpa only [_root_.map_sum, _root_.map_mul, AlgHom.commutes, aeval_map_algebraMap,
    Algebra.smul_def, Function.comp_apply] using h y
theorem DefinedOver.mem_GLRelations_of_sum (hs : DefinedOver K s)
    {ι : Type} {c : ι → L} (hli : LinearIndependent K c)
    {q : ι → MvPolynomial (Bool × n × n) K} {I : Finset ι}
    (h : ∑ i ∈ I, c i • MvPolynomial.map (algebraMap K L) (q i) ∈ GLRelations L s) :
    ∀ i ∈ I, q i ∈ GLRelations K s :=
  fun i hi x hx => hs.eq_zero_of_poly_sum (equivariantOver_glEntries.restrict s)
    hli (fun y => h _ y.prop) i hi ⟨x, hx⟩
variable (L)
theorem DefinedOver.map_GLRelations (hs : DefinedOver K s) :
    (GLRelations K s).map (MvPolynomial.map (algebraMap K L)) = GLRelations L s := by
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr (comap_GLRelations K L s).symm.le)
  intro p hp
  let b := Module.Free.chooseBasis K L
  obtain ⟨I, q, rfl⟩ := exists_poly_sum_map b p
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _
    (Ideal.mem_map_of_mem _ (hs.mem_GLRelations_of_sum b.linearIndependent hp i hi))
theorem map_GLRelations :
    (GLRelations K s).map (MvPolynomial.map (algebraMap K L)) =
      GLRelations L (zClosureOver K s) := by
  rw [← definedOver_zClosureOver.map_GLRelations L, GLRelations_zClosureOver]
end
theorem ZClosed.definedOver_iff_GLRelations (hs : ZClosed s) :
    DefinedOver K s ↔
      (GLRelations K s).map (MvPolynomial.map (algebraMap K ℂ)) = GLRelations ℂ s := by
  refine ⟨fun h => h.map_GLRelations ℂ, ?_⟩
  rw [map_GLRelations, GLRelations_eq_iff, zClosureOver_complex, zClosureOver_complex,
    zClosed_zClosureOver.zClosure_eq, hs.zClosure_eq]
  intro h
  rw [← h]
  exact definedOver_zClosureOver
section
variable (K)
theorem map_GLRelations_from_int :
    (GLRelations ℤ s).map (MvPolynomial.map (algebraMap ℤ K)) =
      GLRelations K (zClosureOver ℚ s) := by
  have : CharZero K := CharZero.of_module ℂ
  rw [← map_GLRelations, ← map_GLRelations_int, Ideal.map_map]
  congr 1
  ext <;> simp
theorem DefinedOver.map_GLRelations_from_int (hs : DefinedOver ℚ s) :
    (GLRelations ℤ s).map (MvPolynomial.map (algebraMap ℤ K)) = GLRelations K s := by
  rw [Groups.map_GLRelations_from_int, hs.zClosureOver_eq, GLRelations_zClosure]
end
theorem isModelPoint_iff {A : Type*} [CommRing A] [Algebra ℚ A]
    {x : GL n A} :
    IsModelPoint s x ↔ ∀ p ∈ GLRelations ℚ s, aeval (glEntries x) p = 0 := by
  change _ ↔ GLRelations ℚ s ≤ RingHom.ker (aeval (glEntries x))
  rw [← map_GLRelations_int, Ideal.map_le_iff_le_comap]
  simp only [SetLike.le_def, Ideal.mem_comap, RingHom.mem_ker, aeval_map_algebraMap]
  rfl
theorem mem_zClosureOver_rat_iff :
    x ∈ zClosureOver ℚ s ↔ IsModelPoint s x :=
  mem_zClosureOver_iff_GLRelations.trans isModelPoint_iff.symm
theorem ZClosed.mem_iff_isModelPoint (hs : ZClosed s) (hr : DefinedOver ℚ s) :
    x ∈ s ↔ IsModelPoint s x := by
  rw [← mem_zClosureOver_rat_iff, hs.zClosureOver_eq hr]
theorem GLRelations_int_le_iff :
    GLRelations ℤ s ≤ GLRelations ℤ t ↔ t ⊆ zClosureOver ℚ s :=
  ⟨fun h _ hx => mem_zClosureOver_rat_iff.mpr (fun _ hp => h hp _ hx),
    fun h _ hp _ hx => mem_zClosureOver_rat_iff.mp (h hx) _ hp⟩
theorem GLRelations_int_zClosureOver :
    GLRelations ℤ (zClosureOver ℚ s) = GLRelations ℤ s :=
  le_antisymm (GLRelations_anti subset_zClosureOver) (GLRelations_int_le_iff.mpr Subset.rfl)
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Arith.Local Matrix MvPolynomial Filter
variable {n : Type} [DecidableEq n] [Fintype n]
public def Motion (G : Subgroup (GL n ℂ)) (S : Set Nat.Primes)
    {A : Type} (ρ : ↥S × A → GL n ℂ) : Prop :=
  ∀ f : MvPolynomial (n × n) ℤ, (∃ g ∈ G, aeval (fun ij => g.val ij.1 ij.2) f ≠ 0) →
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧
      ∀ᶠ p : S in cofinite, (K →+* ℚ_[p.val.val]) →
        ∃ σ : A, ∃ g : GL n ℤ_[p.val.val],
          GeneralLinearGroup.map (stdEmbInt _) g = ρ (p, σ) ∧
          IsUnit (aeval (fun ij => g.val ij.1 ij.2) f)
public def ResidualBoundedIndex (G : Subgroup (GL n ℂ)) (S : Set Nat.Primes)
    {A : Type} (ρ : ↥S × A → GL n ℂ) : Prop :=
  ∃ d : ℕ, ∀ᶠ p : S in cofinite,
    ∃ ambient image : Subgroup (GL n (ZMod p.val.val)),
      (∀ x, IsModelPoint (G : Set (GL n ℂ)) x → x ∈ ambient) ∧
      image ≤ ambient ∧
      image.relIndex ambient ≤ d ∧
      (∀ y ∈ image, ∃ σ : A, ∃ g : GL n ℤ_[p.val.val],
        GeneralLinearGroup.map (stdEmbInt _) g = ρ (p, σ) ∧
        GeneralLinearGroup.map PadicInt.toZMod g = y)
namespace Motion
variable {G : Subgroup (GL n ℂ)} {S : Set Nat.Primes}
    {A : Type} {ρ : ↥S × A → GL n ℂ}
theorem mono_left (h : Motion G S ρ) {H : Subgroup (GL n ℂ)} (hH : H ≤ G) :
    Motion H S ρ := by
  rintro f ⟨g, hg, hfg⟩
  exact h f ⟨g, hH hg, hfg⟩
theorem mono_right (h : Motion G S ρ) {B : Type} {ρ' : ↥S × B → GL n ℂ}
    (hρ : ∀ᶠ p : S in cofinite, ∀ σ, ∃ τ, ρ' (p, τ) = ρ (p, σ)) :
    Motion G S ρ' := by
  intro f hf
  obtain ⟨K, hK, hk⟩ := h f hf
  refine ⟨K, hK, ?_⟩
  filter_upwards [hk, hρ] with p hp h'p ι
  obtain ⟨σ, g, hg, hu⟩ := hp ι
  obtain ⟨τ, hτ⟩ := h'p σ
  exact ⟨τ, g, hg.trans hτ.symm, hu⟩
theorem restrict (h : Motion G S ρ) {S' : Set Nat.Primes} (h' : S' ⊆ S) :
    Motion G S' (fun t => ρ (Set.inclusion h' t.1, t.2)) := by
  intro f hf
  obtain ⟨K, hK, hk⟩ := h f hf
  exact ⟨K, hK, (Set.inclusion_injective h').tendsto_cofinite.eventually hk⟩
end Motion
end OAI.NumberTheory.Transcendence.Groups
end
end
section
section
namespace OAI.NumberTheory.Transcendence
open Filter
universe u v
theorem primes_tendsto : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact Subtype.val_injective.tendsto_cofinite
theorem primes_eventually_coprime {n : ℕ} (h : n ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, Nat.Coprime p.val n := by
  filter_upwards [primes_tendsto.eventually (eventually_gt_atTop n)] with p hp
  exact p.prop.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h) hp)
theorem primes_eventually_isCoprime {z : ℤ} (h : z ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, IsCoprime z (p.val : ℤ) := by
  filter_upwards [primes_eventually_coprime (Int.natAbs_ne_zero.mpr h)] with p hp
  simpa [Int.isCoprime_iff_nat_coprime] using hp.symm
theorem norm_le_one_of_integral {F : Type*} [NormedField F] [IsUltrametricDist F]
    [a : Algebra ℤ F] {x : F} (hx : IsIntegral ℤ x) :
    ‖x‖ ≤ 1 := by
  cases Subsingleton.elim a (Ring.toIntAlgebra F)
  exact (Valuation.integer.integers NormedField.valuation).isIntegral_iff_v_le_one.mp hx.tower_top
section
variable {K : Type v} [Field K] [Algebra ℚ K] {x : K}
theorem primes_eventually_norm_le_one (hx : IsAlgebraic ℚ x) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (F : Type u) [NormedField F] [NormedAlgebra ℚ_[p.val] F] [IsUltrametricDist F],
      ∀ σ : K →+* F, ‖σ x‖ ≤ 1 := by
  obtain ⟨z, hz, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr hx).exists_integral_multiple
  filter_upwards [primes_eventually_isCoprime hz] with p hp F _ _ _ σ
  have h : ‖σ (z • x)‖ ≤ 1 := norm_le_one_of_integral (hi.map σ.toIntAlgHom)
  rwa [map_zsmul, zsmul_eq_mul, norm_mul, ← map_intCast (algebraMap ℚ_[p.val] F),
    norm_algebraMap, Padic.norm_intCast_eq_one_iff.mpr hp, norm_one, mul_one, one_mul] at h
theorem primes_eventually_norm_eq_one (hx : IsAlgebraic ℚ x) (hne : x ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (F : Type u) [NormedField F] [NormedAlgebra ℚ_[p.val] F] [IsUltrametricDist F],
      ∀ σ : K →+* F, ‖σ x‖ = 1 := by
  filter_upwards [primes_eventually_norm_le_one.{u} hx,
    primes_eventually_norm_le_one.{u} hx.inv] with p hp hp' F _ _ _ σ
  specialize hp' F σ
  rw [map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.mpr ((map_ne_zero σ).mpr hne))] at hp'
  exact le_antisymm (hp F σ) hp'
theorem primes_eventually_padic_le_one (hx : IsAlgebraic ℚ x) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ σ : K →+* ℚ_[p.val], ‖σ x‖ ≤ 1 :=
  (primes_eventually_norm_le_one hx).mono fun _ hp => hp _
end
section
variable (R : Type*) [CommRing R] [a : Algebra ℤ R] [Algebra.FiniteType ℤ R]
theorem exists_numberField_specialization [CharZero R] :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ Nonempty (R →+* K) := by
  cases Subsingleton.elim a (Ring.toIntAlgebra R)
  let A := TensorProduct ℤ ℚ R
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have hi : Function.Injective (Algebra.TensorProduct.includeLeft : ℚ →ₐ[ℤ] A) :=
    Algebra.TensorProduct.includeLeft_injective Int.cast_injective
  have : Nontrivial A := hi.nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have : Module.Finite ℚ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ m)
  have : NumberField (A ⧸ m) := NumberField.of_module_finite ℚ (A ⧸ m)
  let f : A ⧸ m →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine ⟨f.fieldRange, NumberField.of_ringEquiv _ _ f.equivFieldRange.toRingEquiv, ⟨?_⟩⟩
  exact f.equivFieldRange.toAlgHom.toRingHom.comp
    ((Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom)
variable {R} {K : Type*} [Field K] [NumberField K]
theorem primes_eventually_maps_integral (f : R →+* K) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ σ : K →+* ℚ_[p.val], ∀ x, ‖σ (f x)‖ ≤ 1 := by
  cases Subsingleton.elim a (Ring.toIntAlgebra R)
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℤ) (A := R)
  have : ∀ᶠ p : Nat.Primes in cofinite, ∀ x ∈ s, ∀ σ : K →+* ℚ_[p.val], ‖σ (f x)‖ ≤ 1 :=
    (eventually_all_finset s).mpr fun x _ =>
      primes_eventually_padic_le_one (Algebra.IsAlgebraic.isAlgebraic (f x))
  filter_upwards [this] with p hp σ x
  let S : Subring R := (PadicInt.subring p.val).comap (σ.comp f)
  let S' : Subalgebra ℤ R := { S with algebraMap_mem' := intCast_mem S }
  have : Algebra.adjoin ℤ (s : Set R) ≤ S' := Algebra.adjoin_le (fun x hx => hp x hx σ)
  rw [hs] at this
  exact this (Algebra.mem_top (x := x))
variable (R) in
theorem exists_padic_specialization [CharZero R] :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧
      ∀ᶠ p : Nat.Primes in cofinite, (K →+* ℚ_[p.val]) → Nonempty (R →+* ℤ_[p.val]) := by
  obtain ⟨K, hK, ⟨f⟩⟩ := exists_numberField_specialization R
  refine ⟨K, hK, ?_⟩
  filter_upwards [primes_eventually_maps_integral f] with p hp σ
  exact ⟨(σ.comp f).codRestrict (PadicInt.subring p.val) (hp σ)⟩
end
end OAI.NumberTheory.Transcendence
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix MvPolynomial Filter Arith.Local
variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable {S : Set Nat.Primes} {A : Type}
    {G : Subgroup (GL m ℂ)} {H : Subgroup (GL n ℂ)}
    {ρ : ↥S × A → GL m ℂ}
public abbrev glValues {R : Type*} [CommRing R] (g : GL n R) : n × n → R :=
  fun ij => g.val ij.1 ij.2
lemma aeval_glValues_map_int {R T : Type*} [CommRing R] [CommRing T]
    [a : Algebra ℤ R] [b : Algebra ℤ T]
    (u : R →+* T) (x : GL n R) (f : MvPolynomial (n × n) ℤ) :
    aeval (glValues (GeneralLinearGroup.map u x)) f = u (aeval (glValues x) f) := by
  cases Subsingleton.elim a (Ring.toIntAlgebra R)
  cases Subsingleton.elim b (Ring.toIntAlgebra T)
  exact (comp_aeval_apply (glValues x) u.toIntAlgHom f).symm
lemma exists_pull_glValues (F : GL m ℂ → GL n ℂ)
    (hpoly : ∃ Q : n × n → MvPolynomial (m × m) ℚ,
      ∀ x i, aeval (glValues x) (Q i) = glValues (F x) i)
    (f : MvPolynomial (n × n) ℤ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ r : MvPolynomial (m × m) ℤ,
      ∀ x, aeval (glValues x) r = d * aeval (glValues (F x)) f := by
  obtain ⟨Q, hQ⟩ := hpoly
  obtain ⟨d, hd, r, hr⟩ := clear_poly_denoms_int
    (aeval Q (MvPolynomial.map (algebraMap ℤ ℚ) f))
  refine ⟨d, hd, r, fun x => ?_⟩
  rw [← aeval_map_algebraMap ℚ, hr, _root_.map_mul, _root_.map_intCast,
    comp_aeval_apply, aeval_map_algebraMap]
  rw [funext (hQ x)]
lemma Motion.map (h : Motion G S ρ) (F : GL m ℂ → GL n ℂ)
    (hpoly : ∃ Q : n × n → MvPolynomial (m × m) ℚ,
      ∀ x i, aeval (glValues x) (Q i) = glValues (F x) i)
    (hdom : ∀ f : MvPolynomial (n × n) ℤ,
      (∃ g ∈ H, aeval (glValues g) f ≠ 0) → ∃ x ∈ G, aeval (glValues (F x)) f ≠ 0)
    (hlift : ∀ᶠ p : S in cofinite,
      ∀ x : GL m ℤ_[p.val.val], ∃ y : GL n ℤ_[p.val.val],
        GeneralLinearGroup.map (stdEmbInt _) y = F (GeneralLinearGroup.map (stdEmbInt _) x)) :
    Motion H S (F ∘ ρ) := by
  intro f hf
  obtain ⟨d, hd, r, hr⟩ := exists_pull_glValues F hpoly f
  obtain ⟨x, hx, hFx⟩ := hdom f hf
  have : aeval (glValues x) r ≠ 0 := by
    rw [hr]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hd) hFx
  obtain ⟨K, hK, hρ⟩ := h r ⟨x, hx, this⟩
  refine ⟨K, hK, ?_⟩
  filter_upwards [hlift, hρ] with p hlift hp σ
  obtain ⟨a, g, hg, hu⟩ := hp σ
  obtain ⟨y, hy⟩ := hlift g
  refine ⟨a, y, hy.trans (congrArg F hg), ?_⟩
  have heq : aeval (glValues g) r = d * aeval (glValues y) f := by
    apply stdEmbInt_injective
    rw [_root_.map_mul, _root_.map_intCast,
      ← aeval_glValues_map_int, ← aeval_glValues_map_int, hr, hy]
  exact isUnit_of_mul_isUnit_right (heq ▸ hu : IsUnit ((d : ℤ_[p.val.val]) * aeval (glValues y) f))
lemma primes_eventually_rat_mem_stdEmbInt (x : ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, algebraMap ℚ ℂ x ∈ Set.range (stdEmbInt p.val) := by
  filter_upwards [primes_eventually_padic_le_one (isAlgebraic_algebraMap x (A := ℚ))]
    with p hp
  specialize hp (algebraMap ℚ _)
  refine ⟨⟨_, hp⟩, ?_⟩
  change stdEmb p.val (algebraMap ℚ ℚ_[p.val] ((algebraMap ℚ ℚ) x)) = algebraMap ℚ ℂ x
  simp [eq_ratCast]
lemma primes_eventually_lift_GL (a : GL m ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, ∃ y, GeneralLinearGroup.map (stdEmbInt p.val) y =
      GeneralLinearGroup.map (algebraMap ℚ ℂ) a := by
  filter_upwards [eventually_all.mpr
    fun i => primes_eventually_rat_mem_stdEmbInt (glEntries a i)] with p hp
  refine exists_GL_map _ (stdEmbInt_injective _) _ fun i => ?_
  rw [glEntries_map]
  exact hp i
lemma Motion.conj (h : Motion G S ρ) (a : GL m ℚ) :
    let F := MulAut.conj (GeneralLinearGroup.map (algebraMap ℚ ℂ) a)
    Motion (G.map F.toMonoidHom) S (F ∘ ρ) := by
  intro F
  apply h.map
  · let Q := C.mapMatrix a.val * mvPolynomialX m m ℚ * C.mapMatrix (a⁻¹).val
    refine ⟨fun i => Q i.1 i.2, fun x i => ?_⟩
    have hC (b : GL m ℚ) : (aeval (glValues x)).mapMatrix (C.mapMatrix b.val) =
        (GeneralLinearGroup.map (algebraMap ℚ ℂ) b).val :=
      Matrix.ext fun i j => aeval_C (glValues x) (b.val i j)
    have hQ : (aeval (glValues x)).mapMatrix Q = (F x).val := by
      unfold Q
      rw [_root_.map_mul, _root_.map_mul, hC, hC,
        show (aeval (glValues x)).mapMatrix (mvPolynomialX m m ℚ) = x.val
          from mvPolynomialX_mapMatrix_aeval ℚ x.val, map_inv]
      rfl
    exact congrArg (fun z => z i.1 i.2) hQ
  · rintro f ⟨-, ⟨x, hx, rfl⟩, hf⟩
    exact ⟨x, hx, hf⟩
  · filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually
      (primes_eventually_lift_GL a)] with p hp x
    obtain ⟨b, hb⟩ := hp
    exact ⟨b * x * b⁻¹, by rw [_root_.map_mul, _root_.map_mul, map_inv, hb]; rfl⟩
lemma Motion.pow_of_dominant (h : Motion G S ρ) (d : ℕ)
    (hdom : ∀ f : MvPolynomial (m × m) ℤ,
      (∃ x ∈ G, aeval (glValues x) f ≠ 0) → ∃ x ∈ G, aeval (glValues (x ^ d)) f ≠ 0) :
    Motion G S (fun t => ρ t ^ d) := by
  apply h.map (· ^ d) _ hdom
  · exact .of_forall fun _ x => ⟨x ^ d, _root_.map_pow _ _ _⟩
  · let Q := mvPolynomialX m m ℚ ^ d
    refine ⟨fun i => Q i.1 i.2, fun x i => ?_⟩
    have hQ : (aeval (glValues x)).mapMatrix Q = (x ^ d).val := by
      unfold Q glValues
      rw [_root_.map_pow, mvPolynomialX_mapMatrix_aeval, Units.val_pow_eq_pow_val]
    exact congrArg (fun z => z i.1 i.2) hQ
theorem exists_modelPoint_pow_specialization
    (s : Set (GL m ℂ)) (f : MvPolynomial (m × m) ℤ) (d : ℕ)
    (hf : ∃ x ∈ s, aeval (glValues (x ^ d)) f ≠ 0) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧
      ∀ᶠ p : Nat.Primes in cofinite, (K →+* ℚ_[p.val]) →
        ∃ y : GL m (ZMod p.val), IsModelPoint s y ∧ aeval (glValues (y ^ d)) f ≠ 0 := by
  obtain ⟨x, hx, hfx⟩ := hf
  let z := aeval (glValues (x ^ d)) f
  let R := Algebra.adjoin ℤ (insert z⁻¹ (Set.range (glEntries x)))
  let ι := R.val.toRingHom
  have hi : Function.Injective ι := Subtype.val_injective
  obtain ⟨a, ha⟩ := exists_GL_map ι hi x (fun i =>
    ⟨⟨_, Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩, rfl⟩)
  have hs : IsModelPoint s a := IsModelPoint.of_map ι hi
    (ha.symm ▸ isModelPoint_of_mem hx)
  have hu : IsUnit (aeval (glValues (a ^ d)) f) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨z⁻¹, Algebra.subset_adjoin (Set.mem_insert ..)⟩, hi ?_⟩
    rw [_root_.map_mul, _root_.map_one, ← aeval_glValues_map_int,
      _root_.map_pow, ha]
    exact mul_inv_cancel₀ hfx
  have hfg : R.FG := Subalgebra.fg_def.mpr
    ⟨_, (Set.finite_range (glEntries x)).insert z⁻¹, rfl⟩
  have := R.fg_iff_finiteType.mp hfg
  obtain ⟨K, hK, h⟩ := exists_padic_specialization R
  refine ⟨K, hK, ?_⟩
  filter_upwards [h] with p hp σ
  obtain ⟨ψ⟩ := hp σ
  let φ := PadicInt.toZMod.comp ψ
  refine ⟨_, hs.map φ, ?_⟩
  rw [← _root_.map_pow, aeval_glValues_map_int]
  exact (hu.map φ).ne_zero
lemma ResidualBoundedIndex.motion_of_dominant (h : ResidualBoundedIndex G S ρ)
    (hdom : ∀ d : ℕ, d ≠ 0 → ∀ f : MvPolynomial (m × m) ℤ,
      (∃ x ∈ G, aeval (glValues x) f ≠ 0) → ∃ x ∈ G, aeval (glValues (x ^ d)) f ≠ 0) :
    Motion G S ρ := by
  obtain ⟨d, hd⟩ := h
  intro f hf
  obtain ⟨K, hK, h⟩ := exists_modelPoint_pow_specialization G f d.factorial
    (hdom d.factorial (Nat.factorial_ne_zero _) f hf)
  refine ⟨K, hK, ?_⟩
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually h, hd]
    with p hp hdp σ
  obtain ⟨y, hy, hy'⟩ := hp σ
  obtain ⟨ambient, image, ha, -, hi, hl⟩ := hdp
  have hym : y ^ d.factorial ∈ image := (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd
    Subgroup.index_ne_zero_of_finite (ha _ hy)
    (fun m hm hmi => Nat.dvd_factorial hm (hmi.trans hi))).1
  obtain ⟨a, g, hg, hg'⟩ := hl _ hym
  refine ⟨a, g, hg, ?_⟩
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod]
  rwa [← hg', aeval_glValues_map_int] at hy'
end OAI.NumberTheory.Transcendence.Groups
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
section
variable {A : Type*} [CommRing A]
private theorem injective_of_scalar [IsDomain A] [IsNoetherianRing A] (I : Ideal A)
    (φ : A →+* A) (hI : I ≠ ⊤) (hφ : ∀ x, φ x - x ∈ I)
    (r : A) (hr : IsUnit r) (h : ∀ x ∈ I, φ x - r * x ∈ I ^ 2) :
    Function.Injective φ := by
  have graded (d : ℕ) : ∀ x ∈ I ^ d, φ x - r ^ d * x ∈ I ^ (d + 1) := by
    induction d with
    | zero => simpa using hφ
    | succ d ih =>
      intro x hx
      rw [pow_succ] at hx
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem x hx y hy =>
        have hy' : φ y ∈ I := by simpa using I.add_mem (hφ y) hy
        rw [map_mul, pow_succ r,
          show φ x * φ y - r ^ d * r * (x * y) =
            (φ x - r ^ d * x) * φ y + (r ^ d * x) * (φ y - r * y) by ring]
        apply add_mem
        · rw [pow_succ]
          exact Ideal.mul_mem_mul (ih x hx) hy'
        · rw [show d + 1 + 1 = d + 2 from rfl, pow_add]
          exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ hx) (h y hy)
      | add x _ y _ hx hy =>
        rw [map_add, mul_add, add_sub_add_comm]
        exact add_mem hx hy
  refine (injective_iff_map_eq_zero φ).mpr fun x hx => ?_
  rw [← Ideal.mem_bot, ← I.iInf_pow_eq_bot_of_isDomain hI, Ideal.mem_iInf]
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    apply (Submodule.smul_mem_iff_of_isUnit _ (hr.pow d)).mp
    simpa [hx] using graded d x ih
end
variable {X Y : Type} [Preaffine X] [Preaffine Y]
theorem coords_prod_induction {P : coords (X × Y) → Prop}
    (mul : ∀ a : coords X, ∀ b : coords Y, P (regular_fst.pull a * regular_snd.pull b))
    (add : ∀ f g, P f → P g → P (f + g)) (f : coords (X × Y)) : P f := by
  have h : f ∈ regular_fst.pull.range.toSubmodule * regular_snd.pull.range.toSubmodule := by
    rw [Subalgebra.mul_toSubmodule, sup_range_pull_prod]
    trivial
  apply Submodule.mul_induction_on (C := P) h _ add
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact mul a b
private theorem cross_mem_sq {Z : Type} [Preaffine Z] {a a' : Z → X} {b b' : Z → Y}
    (ha : Regular a) (ha' : Regular a') (hb : Regular b) (hb' : Regular b')
    {z : Z} (he : a z = a' z) (hd : b z = b' z)
    (f : coords (X × Y)) :
    (ha.prodMk hb).pull f - (ha.prodMk hb').pull f -
    ((ha'.prodMk hb).pull f - (ha'.prodMk hb').pull f) ∈ RingHom.ker (point z) ^ 2 := by
  induction f using coords_prod_induction with
  | mul u v =>
    have hu : ha.pull u - ha'.pull u ∈ RingHom.ker (point z) :=
      sub_eq_zero.mpr (congrArg u.val he)
    have hv : hb.pull v - hb'.pull v ∈ RingHom.ker (point z) :=
      sub_eq_zero.mpr (congrArg v.val hd)
    have h := Ideal.mul_mem_mul hu hv
    rw [sub_mul, mul_sub, mul_sub] at h
    rw [sq]
    exact h
  | add f g hf hg =>
    simp only [map_add, add_sub_add_comm]
    exact add_mem hf hg
section
variable [Group X] [RegularMul X]
private theorem pow_sub_mem_sq (n : ℕ) (f : coords X) (hf : f.val 1 = 0) :
    (regular_id'.pow n).pull f - n * f ∈ RingHom.ker (point (1 : X)) ^ 2 := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_zero,
      show (regular_id'.pow 0).pull f = 0 from Subtype.ext (funext fun x =>
        show f.val (x ^ 0) = 0 by simp [hf])]
    exact zero_mem _
  | succ n ih =>
    have hr : Regular (fun _ : X => (1 : X)) := regular_const
    have h : (regular_id'.pow (n + 1)).pull f - (regular_id'.pow n).pull f - f ∈
        RingHom.ker (point (1 : X)) ^ 2 := by
      convert! cross_mem_sq (regular_id'.pow n) hr regular_id' hr (one_pow n) rfl
        (regular_mul.pull f) using 1
      apply Subtype.ext
      funext x
      change f.val (x ^ (n + 1)) - f.val (x ^ n) - f.val x =
        f.val (x ^ n * x) - f.val (x ^ n * 1) - (f.val (1 * x) - f.val (1 * 1))
      simp [hf, pow_succ]
    rw [Nat.cast_succ, add_mul, one_mul]
    convert! add_mem h ih using 1
    ring
variable [RegularInv X] [ZFiniteType X]
theorem ZConnected.zClosure_range_pow (h : ZConnected (univ : Set X))
    {n : ℕ} (hn : n ≠ 0) : Groups.zClosure (range fun x : X => x ^ n) = univ := by
  have := zIrreducible_univ_iff_isDomain.mp h.zIrreducible_univ
  refine (regular_id'.pow n).injective_pull_iff.mp (injective_of_scalar
    (RingHom.ker (point (1 : X))) (regular_id'.pow n).pull.toRingHom
    (RingHom.ker_ne_top _) ?_ n ?_ (pow_sub_mem_sq n))
  · intro f
    exact sub_eq_zero.mpr (congrArg f.val (one_pow n))
  · rw [← map_natCast (algebraMap ℂ (coords X))]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)).map _
theorem ZConnected.subset_zClosure_image_pow {G : Subgroup X}
    (h : ZConnected (G : Set X)) {n : ℕ} (hn : n ≠ 0) :
    (G : Set X) ⊆ Groups.zClosure ((· ^ n) '' (G : Set X)) := by
  intro x hx
  refine regular_subtype_val.mapsTo_zClosure
    (show MapsTo Subtype.val (range fun x : G => x ^ n) _ from ?_) (x := ⟨x, hx⟩)
    (by rw [h.univ_subgroup.zClosure_range_pow hn]; trivial)
  rintro _ ⟨y, rfl⟩
  exact ⟨y, y.prop, rfl⟩
theorem ZConnected.zClosure_image_pow {G : Subgroup X}
    (h : ZConnected (G : Set X)) {n : ℕ} (hn : n ≠ 0) :
    Groups.zClosure ((· ^ n) '' (G : Set X)) = Groups.zClosure (G : Set X) :=
  Subset.antisymm
    (zClosure_mono (image_subset_iff.mpr fun _ hx => G.pow_mem hx n))
    (zClosure_minimal (h.subset_zClosure_image_pow hn) zClosed_zClosure)
theorem ZConnected.exists_pow_mem {G : Subgroup X}
    (h : ZConnected (G : Set X)) {n : ℕ} (hn : n ≠ 0)
    {U : Set X} (ho : ZOpen U) (hu : ∃ x ∈ G, x ∈ U) :
    ∃ x ∈ G, x ^ n ∈ U := by
  obtain ⟨x, hx, hx'⟩ := hu
  obtain ⟨_, hy, y, hy', rfl⟩ := zClosure_nonempty.mp
    ⟨x, ho.inter_zClosure ⟨hx', h.subset_zClosure_image_pow hn hx⟩⟩
  exact ⟨y, hy', hy⟩
end
section
variable [Group X] [RegularMul X] [RegularInv X] [Affine X] {G H : Subgroup X}
open scoped Pointwise in
theorem ZConnected.exists_pow_mul_pow (h : ZConnected (G : Set X)) (hc : ZClosed (G : Set X))
    {n : ℕ} (hn : n ≠ 0) {x : X} (hx : x ∈ G) :
    ∃ a ∈ G, ∃ b ∈ G, a ^ n * b ^ n = x := by
  have he := (hc.zConstructible.image (regular_id'.pow n)).mul_self_eq_subgroup
    (image_subset_iff.mpr (fun _ hy => G.pow_mem hy n)) (h.subset_zClosure_image_pow hn)
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ := he.symm.subset hx
  exact ⟨a, ha, b, hb, hab⟩
theorem ZClosed.zIdentityComponent_le_of_relIndex
    (hc : ZClosed (G : Set X)) (hf : H.relIndex G ≠ 0) :
    Groups.zIdentityComponent G ≤ H := by
  intro x hx
  let n := (H.relIndex G).factorial
  obtain ⟨a, ha, b, hb, rfl⟩ := (zConnected_zIdentityComponent G).exists_pow_mul_pow
    hc.zIdentityComponent (show n ≠ 0 from Nat.factorial_ne_zero _) hx
  have hp : ∀ c ∈ Groups.zIdentityComponent G, c ^ n ∈ H := fun c hc =>
    (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd hf (Groups.zIdentityComponent_le G hc)
      (fun _ => Nat.dvd_factorial)).1
  exact H.mul_mem (hp a ha) (hp b hb)
theorem ZClosed.relIndex_iff_component
    (hc : ZClosed (G : Set X)) :
    H.relIndex G ≠ 0 ↔ Groups.zIdentityComponent G ≤ H :=
  ⟨hc.zIdentityComponent_le_of_relIndex, fun h =>
    Subgroup.finiteIndex_iff.mp (zOpen_subgroupOf_iff.mpr h).finiteIndex⟩
theorem zOpen_iff_finiteIndex :
    ZOpen (G : Set X) ↔ G.FiniteIndex := by
  refine ⟨ZOpen.finiteIndex, fun h => ?_⟩
  exact zOpen_zIdentityComponent_top.subgroup_mono (zClosed_subgroup_top.zIdentityComponent_le_of_relIndex
    (by simpa using (Subgroup.finiteIndex_iff.mp h)))
end
open Matrix MvPolynomial Filter
variable {n : Type} [DecidableEq n] [Fintype n]
    {G : Subgroup (GL n ℂ)} {S : Set Nat.Primes}
    {A : Type} {ρ : ↥S × A → GL n ℂ}
theorem regular_glValues : Regular (glValues (n := n) (R := ℂ)) := by
  unfold glValues
  exact regular_pi fun ij => (regular_apply ij.2).comp ((regular_apply ij.1).comp (regular_units_val (Y := Matrix n n ℂ)))
theorem ZConnected.exists_aeval_pow_ne_zero (hc : ZConnected (G : Set (GL n ℂ)))
    {d : ℕ} (hd : d ≠ 0) (f : MvPolynomial (n × n) ℤ)
    (h : ∃ x ∈ G, aeval (glValues x) f ≠ 0) :
    ∃ x ∈ G, aeval (glValues (x ^ d)) f ≠ 0 := by
  have hr : Regular (fun x : GL n ℂ => aeval (glValues x) f) := regular_glValues.mv_aeval f
  exact hc.exists_pow_mem hd hr.zOpen_ne_zero h
theorem ResidualBoundedIndex.motion (h : ResidualBoundedIndex G S ρ)
    (hc : ZConnected (G : Set (GL n ℂ))) : Motion G S ρ :=
  h.motion_of_dominant (fun _ => hc.exists_aeval_pow_ne_zero)
theorem Motion.pow (h : Motion G S ρ) (hc : ZConnected (G : Set (GL n ℂ)))
    {d : ℕ} (hd : d ≠ 0) :
    Motion G S (fun t => ρ t ^ d) :=
  h.pow_of_dominant d (hc.exists_aeval_pow_ne_zero hd)
theorem Motion.restrict_finiteIndex [Group A] (h : Motion G S ρ)
    (hc : ZConnected (G : Set (GL n ℂ)))
    (hm : ∀ p a b, ρ (p, a * b) = ρ (p, a) * ρ (p, b))
    {B : Type} [Group B] (f : B →* A) [f.range.FiniteIndex] :
    Motion G S (fun t : ↥S × B => ρ (t.1, f t.2)) := by
  apply (h.pow hc (Nat.factorial_ne_zero f.range.index)).mono_right
  apply Eventually.of_forall
  intro p a
  obtain ⟨b, hb⟩ := Subgroup.pow_mem_of_index_ne_zero_of_dvd
    (Subgroup.finiteIndex_iff.mp (by infer_instance : f.range.FiniteIndex)) a
    (fun _ => Nat.dvd_factorial)
  let ρp := MonoidHom.mk' (fun x => ρ (p, x)) (hm p)
  exact ⟨b, (congrArg ρp hb).trans (_root_.map_pow ρp _ _)⟩
end OAI.NumberTheory.Transcendence.Groups
end
end
section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Groups
private theorem inputs (ι : Type) [Fintype ι] [DecidableEq ι] : CharacterGroupInputs ι where
  equations _ _ _ := mem_zClosureOver_iff_GLRelations.mpr
  powers G hg hc hd n hn := by
    have reg : Regular (fun x : Matrix.GeneralLinearGroup ι ℂ => x ^ n) := regular_id.pow n
    apply (hc.subset_zClosure_image_pow hn.ne').trans
    rw [← reg.zClosure_image_zClosure (s := {x | x ∈ G ∧ IsRationalPoint qbar x})]
    exact zClosure_mono (Set.image_mono (hg.zClosure_isRationalPoint hd).ge)
  closure_subgroup H := ⟨_,coe_zSubgroupClosure H⟩
  fst_closed _ h := h.map regular_monoidHom_fst
  descend H G f g hh hG hf hg hs hk := by
    have := hh.affine_subgroup
    have := hG.affine_subgroup
    obtain ⟨k,hreg,rfl⟩ := hf.exists_factor hs hg hk
    exact ⟨k,hreg,fun _ => rfl⟩
theorem CharacterInputs.assemblyStep : CharacterInputs where
  groups := inputs
  uncountable σ := show ¬ Countable σ.S from not_countable
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Groups Arith Matrix Set
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Character
private abbrev Pair (ι : Type) [Fintype ι] [DecidableEq ι] := GL ι ℂ × ℂˣ
variable {K S : IntermediateField qbar ℂ} {G : Subgroup (GL ι ℂ)}
    {p : GL ι ℂ} {y : ℂˣ}
private structure Test (K : IntermediateField qbar ℂ) (f : Pair ι → ℂ) : Prop where
  regular : Regular f
  support : ∃ s ⊆ (K : Set ℂ), s.Finite ∧ ∀ σ : GalC, (∀ a ∈ s, σ a = a) →
    ∀ x, σ (f x) = f (twist σ x)
private theorem Test.fixed {f : Pair ι → ℂ} (hf : Test K f) {σ : GalC} (hσ : Fixes σ K) :
    ∀ x, σ (f x) = f (twist σ x) := by
  obtain ⟨s, hs, -, h⟩ := hf.support
  exact h σ fun a ha => hσ ⟨a, hs ha⟩
private theorem Test.mul {f g : Pair ι → ℂ} (hf : Test K f) (hg : Test K g) :
    Test K (f * g) := by
  obtain ⟨s, hs, fs, h⟩ := hf.support
  obtain ⟨t, ht, ft, h'⟩ := hg.support
  refine ⟨hf.regular.mul hg.regular, s ∪ t, union_subset hs ht, fs.union ft, fun σ hσ x => ?_⟩
  simp only [Pi.mul_apply, map_mul,
    h σ (fun a ha => hσ a (.inl ha)), h' σ (fun a ha => hσ a (.inr ha))]
private theorem Test.add {f g : Pair ι → ℂ} (hf : Test K f) (hg : Test K g) :
    Test K (f + g) := by
  obtain ⟨s, hs, fs, h⟩ := hf.support
  obtain ⟨t, ht, ft, h'⟩ := hg.support
  refine ⟨hf.regular.add hg.regular, s ∪ t, union_subset hs ht, fs.union ft, fun σ hσ x => ?_⟩
  simp only [Pi.add_apply, map_add,
    h σ (fun a ha => hσ a (.inl ha)), h' σ (fun a ha => hσ a (.inr ha))]
private theorem Test.const {a : ℂ} (ha : a ∈ K) :
    Test K (fun _ : Pair ι => a) :=
  ⟨regular_const, {a}, singleton_subset_iff.mpr ha, finite_singleton _,
    fun _ h _ => h a (mem_singleton _)⟩
private def tests (K : IntermediateField qbar ℂ) : Subsemiring (Pair ι → ℂ) where
  carrier := {f | Test K f}
  add_mem' := Test.add
  mul_mem' := Test.mul
  one_mem' := Test.const (one_mem K)
  zero_mem' := Test.const (zero_mem K)
private theorem test_entry (b : Bool × ι × ι) :
    Test K (fun x : Pair ι => glEntries x.1 b) := by
  constructor
  · rcases b with ⟨(_|_), i, j⟩
    · exact regular_fst.units_val.matrix_apply i j
    · exact regular_fst.inv.units_val.matrix_apply i j
  · refine ⟨∅, empty_subset _, finite_empty, fun σ _ x => ?_⟩
    rw [twist_fst, twist_gl_eq_map, glEntries_map]
    rfl
private theorem test_entries (f : MvPolynomial (Bool × ι × ι) K) :
    Test K (fun x : Pair ι => MvPolynomial.aeval (glEntries x.1) f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact Test.const a.prop
  | add _ _ hf hg =>
    simp only [map_add]
    exact hf.add hg
  | mul_X _ i hf =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hf.mul (test_entry _)
private theorem test_value : Test K (fun x : Pair ι => (x.2 : ℂ)) :=
  ⟨regular_snd.units_val, ∅, empty_subset _, finite_empty, fun _ _ _ => rfl⟩
open IntermediateField in
set_option synthInstance.maxHeartbeats 80000 in
private theorem finite_test_of_algebraic
    (hy : IsAlgebraic ↥(K ⊔ matrixField qbar p) (y : ℂ)) :
    ∃ f, Test K f ∧ f (p, y) = 0 ∧ {z : ℂˣ | f (p, z) = 0}.Finite := by
  obtain ⟨q, ne, hy⟩ := hy
  have le : K ⊔ matrixField qbar p ≤ K.adjoinSet (Set.range (glEntries p)) :=
    sup_le (le_adjoinSet ..) (matrixField_le_iff.mpr
      fun i j => subset_adjoinSet _ _ ⟨(false, i, j), rfl⟩)
  let n := q.natDegree + 1
  obtain ⟨d, hd, a, ha⟩ := clear_of_adjoin (K := K) (x := glEntries p)
    (z := fun i : Fin n => (q.coeff i.val : ℂ)) (fun i => le (q.coeff i.val).prop)
  let f : Pair ι → ℂ :=
    ∑ i : Fin n, (fun x => MvPolynomial.aeval (glEntries x.1) (a i))
      * (fun x => (x.2 : ℂ)) ^ i.val
  have eq (z : ℂˣ) :
      f (p, z) = MvPolynomial.aeval (glEntries p) d * Polynomial.aeval (z : ℂ) q := by
    rw [Polynomial.aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    simp only [f, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, ← ha, mul_assoc]
    rfl
  refine ⟨f, ?_, by rw [eq, hy, mul_zero], ?_⟩
  · change f ∈ tests K
    unfold f
    apply sum_mem
    intro i _
    apply mul_mem
    · exact test_entries _
    apply pow_mem
    exact test_value
  · apply Finite.of_injOn (f := fun z : ℂˣ => (z : ℂ)) _ _ (q.rootSet_finite ℂ)
    · intro z hz
      simp only [mem_ofPred_eq, eq, mul_eq_zero] at hz
      exact Polynomial.mem_rootSet.mpr ⟨ne, hz.resolve_left hd⟩
    · exact fun _ _ _ _ => Units.ext
private def Lifts (G : Subgroup (GL ι ℂ)) (K : IntermediateField qbar ℂ)
    (a : Pair ι) : Prop :=
  ∀ f, Test K f → f a = 0 →
    ∃ H : Subgroup (Pair ι), ZClosed (H : Set (Pair ι)) ∧
      DefinedOver qbar (H : Set (Pair ι)) ∧
      Prod.fst '' (H : Set (Pair ι)) = G ∧
      ∀ x ∈ H, f (a * x) = 0
private def rawGroup (G : Subgroup (GL ι ℂ)) (s : Set ℂ) (a : Pair ι) :
    Subgroup (Pair ι) where
  carrier := {x | x.1 ∈ G ∧ IsRationalPoint qbar x ∧
    ∃ σ : GalC, Fixes σ qbar ∧ (∀ z ∈ s, σ z = z) ∧ twist σ a = a * x}
  one_mem' :=
    ⟨G.one_mem, isRationalPoint_one, .refl _, Fixes.refl _, fun _ _ => rfl,
      by rw [twist_refl, mul_one]⟩
  mul_mem' := by
    rintro x y ⟨hx, rx, σ, hσ, sσ, ax⟩ ⟨hy, ry, τ, hτ, sτ, ay⟩
    refine ⟨G.mul_mem hx hy, rx.mul ry, τ.trans σ, hτ.trans hσ,
      fun z hz => by rw [RingEquiv.trans_apply, sτ _ hz, sσ _ hz], ?_⟩
    rw [twist_trans, ay, twist_mul, ry σ hσ, ax, mul_assoc]
  inv_mem' := by
    rintro x ⟨hx, rx, σ, hσ, sσ, ax⟩
    exact ⟨G.inv_mem hx, rx.inv, σ.symm, hσ.symm,
      fun z hz => σ.injective (by rw [RingEquiv.apply_symm_apply, sσ _ hz]),
      by rw [← rx σ.symm hσ.symm, eq_mul_inv_iff_mul_eq,
        ← twist_mul, ← ax, twist_symm_twist]⟩
private structure Setting (G : Subgroup (GL ι ℂ)) : Prop where
  facts : CharacterGroupInputs ι
  closed : ZClosed (G : Set (GL ι ℂ))
  connected : ZConnected (G : Set (GL ι ℂ))
  defined : DefinedOver qbar (G : Set (GL ι ℂ))
private theorem lifts_of_powers (hG : Setting G) {a : Pair ι}
    (lift : ∀ s ⊆ (K : Set ℂ), s.Finite →
      ∃ n : ℕ, 0 < n ∧ ∀ g ∈ G, IsRationalPoint qbar g →
        ∃ c, (g ^ n, c) ∈ rawGroup G s a) :
    Lifts G K a := by
  intro f hf hfa
  obtain ⟨s, hs, fs, supp⟩ := hf.support
  let R := rawGroup G s a
  obtain ⟨H, he⟩ := hG.facts.closure_subgroup R
  have le : (R : Set (Pair ι)) ⊆ H := he.symm ▸ subset_zClosure
  have hc : ZClosed (H : Set (Pair ι)) := he.symm ▸ zClosed_zClosure
  refine ⟨H, hc, ?_, Subset.antisymm ?_ ?_, ?_⟩
  · rw [he]
    exact (DefinedOver.of_isRationalPoint fun _ hx => hx.2.1).zClosure
  · rw [he, image_subset_iff]
    exact zClosure_minimal (fun _ hx => hx.1) (hG.closed.preimage regular_fst)
  · obtain ⟨n, hn, lift'⟩ := lift s hs fs
    refine (hG.facts.powers G hG.closed hG.connected hG.defined n hn).trans
      (zClosure_minimal ?_ (hG.facts.fst_closed H hc))
    rintro _ ⟨g, ⟨hg, rat⟩, rfl⟩
    obtain ⟨c, h⟩ := lift' g hg rat
    exact ⟨_, le h, rfl⟩
  · have reg : Regular (fun x => f (a * x)) :=
      hf.regular.comp (regular_const.mul regular_id)
    change (H : Set (Pair ι)) ⊆ {x | f (a * x) = 0}
    rw [he]
    refine zClosure_minimal ?_ reg.zClosed_eq_zero
    rintro x ⟨-, -, σ, -, sσ, ax⟩
    rw [mem_ofPred_eq, ← ax, ← supp σ sσ, hfa, map_zero]
private theorem rational_iff_mem (z : ℂ) :
    IsRationalPoint qbar z ↔ z ∈ qbar :=
  ⟨fun h => (Fields.fixed_iff_mem qbar _).mp fun σ => h _ (fixes_algEquiv σ),
    fun h _ hσ => hσ ⟨z, h⟩⟩
private theorem entries_mem (hp : IsRationalPoint qbar p) :
    ∀ i j, p i j ∈ qbar := by
  simpa only [isRationalPoint_gl_iff, isRationalPoint_matrix_iff, rational_iff_mem] using hp
private theorem lifts_of_no_witness (hG : Setting G) (hk : K ≤ S)
    (hS : ¬ (S : Set ℂ).Countable)
    (hy : IsAlgebraic ↥(K ⊔ matrixField qbar p) (y : ℂ))
    (h : ∀ M : GL ι ℂ, (∀ i j, M i j ∈ S) →
      ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ i, z i ∈ S) →
      ∀ c ∈ S, ∀ m : ℕ,
        Witness G (glueCoords (M * p).val z) (c * (y : ℂ) ^ m) → False) :
    Lifts G K (p, y) := by
  apply lifts_of_powers hG
  intro s hs fin
  obtain ⟨n, hn, lift⟩ := lift_matrix_of_no_witness (G := G) (p := p)
    hS (hy.mono_base (sup_le_sup hk le_rfl)) h fin (fun _ ha => hk (hs ha))
  refine ⟨n, hn, fun g hg rat => ?_⟩
  obtain ⟨σ, pσ, ⟨c, hc, ne, yσ⟩, sσ⟩ := lift g hg (entries_mem rat)
  have rat' : IsRationalPoint qbar (g ^ n) :=
    fun τ hτ => by rw [twist_pow, rat τ hτ]
  exact ⟨Units.mk0 c ne, G.pow_mem hg _,
    isRationalPoint_prod_iff.mpr ⟨rat', isRationalPoint_units_iff.mpr
      ((rational_iff_mem _).mpr hc)⟩,
    σ.toRingEquiv, fixes_algEquiv σ, sσ, Prod.ext pσ
      (Units.ext (yσ.trans (mul_comm ..)))⟩
private theorem generic (hG : Setting G)
    (lift : Lifts G K (p, y)) (hp : p ∈ G) :
    zClosureOver K {p} = (G : Set (GL ι ℂ)) := by
  refine Subset.antisymm (zClosureOver_minimal (singleton_subset_iff.mpr hp)
    hG.closed (hG.defined.mono K)) (fun q hq => ?_)
  apply hG.facts.equations
  intro f hf
  obtain ⟨H, -, -, surj, rel⟩ := lift _ (test_entries f) (hf p (mem_singleton _))
  obtain ⟨x, hx, hx'⟩ := surj.symm.subset (G.mul_mem (G.inv_mem hp) hq)
  simpa only [Prod.fst_mul, hx', mul_inv_cancel_left] using rel x hx
variable {H : Subgroup (Pair ι)}
private theorem character_of_finite_kernel (hG : Setting G)
    (hc : ZClosed (H : Set (Pair ι))) (hd : DefinedOver qbar (H : Set (Pair ι)))
    (im : Prod.fst '' (H : Set (Pair ι)) = G)
    (fin : {c | (1, c) ∈ H}.Finite) :
    ∃ n : ℕ, 0 < n ∧ ∃ χ : G →* ℂˣ, Regular χ ∧ RationalOn qbar χ ∧
      ∀ (g : G) (c), (g.val, c) ∈ H → χ g = c ^ n := by
  let ker := H.comap (MonoidHom.inr (GL ι ℂ) ℂˣ)
  have : Finite ker := fin.to_subtype
  let n := Nat.card ker
  let φ : H →* G := ((MonoidHom.fst _ _).domRestrict H).codRestrict G
    (fun x => im.subset (mem_image_of_mem _ x.prop))
  let ψ : H →* ℂˣ := (powMonoidHom n).comp ((MonoidHom.snd _ _).domRestrict H)
  have surj : Function.Surjective φ := fun g => by
    obtain ⟨x, hx, e⟩ := im.symm.subset g.prop
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  have le : φ.ker ≤ ψ.ker := by
    rintro ⟨⟨g, c⟩, hx⟩ eq
    have : g = 1 := congrArg Subtype.val (show φ _ = _ from eq)
    subst g
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨c, hx⟩ : ker)))
  obtain ⟨χ, reg, eq⟩ := hG.facts.descend H G φ ψ hc hG.closed
    (regular_subtype_iff.mpr ((regular_subgroup_subtype H).fst))
    ((regular_subgroup_subtype H).snd.pow n) surj le
  have spec (g : G) (c) (h : (g.val, c) ∈ H) : χ g = c ^ n := eq ⟨_, h⟩
  refine ⟨n, Nat.card_pos, χ, reg, ?_, spec⟩
  intro σ hσ g hg hg'
  obtain ⟨⟨g, c⟩, hc', rfl⟩ := im.symm.subset hg
  rw [spec _ _ hc', spec _ (twist σ c) (hd σ hσ hc'), twist_pow]
private theorem character [Uncountable ℂ] (hG : Setting G) (p : G)
    (hy : IsAlgebraic ↥(K ⊔ matrixField qbar p.val) (y : ℂ))
    (lift : Lifts G K (p.val, y)) :
    ∃ n : ℕ, 0 < n ∧ ∃ χ : G →* ℂˣ, Regular χ ∧ RationalOn qbar χ ∧
      IsAlgebraic K ((y ^ n / χ p : ℂˣ) : ℂ) := by
  obtain ⟨f, test, van, fin⟩ := finite_test_of_algebraic hy
  obtain ⟨H, hc, hd, im, rel⟩ := lift f test van
  have ker : {c | (1, c) ∈ H}.Finite := by
    refine fin.of_injOn (f := (y * ·)) ?_ (fun _ _ _ _ => mul_left_cancel)
    intro c h
    have e := rel (1, c) h
    rwa [Prod.mk_mul_mk, mul_one] at e
  obtain ⟨n, hn, χ, reg, rat, spec⟩ := character_of_finite_kernel hG hc hd im ker
  refine ⟨n, hn, χ, reg, rat, Fields.isAlgebraic_of_countable_orbit _ ?_⟩
  refine (fin.image (fun z => ((z ^ n / χ p : ℂˣ) : ℂ))).countable.mono ?_
  rintro _ ⟨τ, rfl⟩
  let σ := τ.toRingEquiv
  have hσ : Fixes σ K := fixes_algEquiv τ
  have hσ' : Fixes σ qbar := hσ.of_tower _
  let g : G := p⁻¹ * ⟨_, hG.defined _ hσ'.symm p.prop⟩
  have pg : twist σ (p.val * g.val) = p.val := by
    change twist σ (p.val * (p.val⁻¹ * twist σ.symm p.val)) = _
    rw [mul_inv_cancel_left, twist_twist_symm]
  obtain ⟨⟨g', c⟩, hm, hg⟩ := im.symm.subset g.prop
  change g' = g.val at hg
  subst g'
  refine ⟨twist σ (y * c), ?_, ?_⟩
  · have eq := congrArg σ (rel (g.val, c) hm)
    rw [test.fixed hσ, Prod.mk_mul_mk, map_zero] at eq
    change f (twist σ (p.val * g.val), twist σ (y * c)) = 0 at eq
    rw [pg] at eq
    exact eq
  · have eq : twist σ (χ (p * g)) = χ p := rat.twist_eq hσ' pg
    suffices e : twist σ (y * c) ^ n / χ p = twist σ (y ^ n / χ p) from
      congrArg (fun z : ℂˣ => (z : ℂ)) e
    calc
      _ = twist σ ((y * c) ^ n / χ (p * g)) := by rw [twist_div, twist_pow, eq]
      _ = _ := by rw [mul_pow, map_mul, spec g c hm, mul_div_mul_right_eq_div]
private theorem cancel_shift (b : GL ι ℂ) (rat : IsRationalPoint qbar b)
    (h : Cancels G (b * p)) :
    Cancels G p := by
  intro σ M hm ν _ z hz β a ha x y hx hy
  let φ := GeneralLinearGroup.map (n := ι) σ.ι.toRingHom
  have ob : φ b = b :=
    Units.ext (Matrix.ext fun i j => σ.ι.commutes ⟨_, entries_mem rat i j⟩)
  apply h σ (M * b⁻¹) _ z hz β a ha x y _ hy
  · intro i j
    exact sum_mem fun k _ => mul_mem (hm i k)
      (σ.S.algebraMap_mem ⟨_, entries_mem rat.inv k j⟩)
  · change x = glueCoords ((M * b⁻¹) * φ (b * p)).val z
    rw [map_mul, ob, mul_assoc, inv_mul_cancel_left]
    exact hx
private theorem auto_map (σ : Scale) (p : GL ι ℂ) (z : ℂ) :
    ∃ τ : GalC, Fixes τ qbar ∧
      twist τ p = GeneralLinearGroup.map σ.ι.toRingHom p ∧ τ z = σ.ι z := by
  obtain ⟨τ, eq⟩ := Fields.exists_auto_eqOn σ.ι ((finite_range (glEntries p)).insert z)
  exact ⟨τ.toRingEquiv, fixes_algEquiv τ,
    Units.ext (Matrix.ext fun i j => eq (x := p i j) (.inr ⟨(false, i, j), rfl⟩)),
    eq (.inl rfl)⟩
private theorem scale_result (hG : Setting G) (p : G)
    (σ : Scale) (hS : ¬ (σ.S : Set ℂ).Countable)
    (hk : K ≤ σ.S) (h : Cancels G p.val) :
    CharObstructionAt G p σ.ι K := by
  have : Uncountable ℂ := not_countable_iff.mp (fun _ => hS (to_countable _))
  have hp : GeneralLinearGroup.map σ.ι.toRingHom p.val ∈ G := by
    obtain ⟨τ, hτ, ht, -⟩ := auto_map σ p.val 0
    rw [← ht]
    exact hG.defined τ hτ p.prop
  let q : G := ⟨_, hp⟩
  have lift (y : ℂˣ) (β : qbar) (eq : (y : ℂ) = σ.ι (Complex.exp β))
      (hy : IsAlgebraic ↥(K ⊔ matrixField qbar q.val) (y : ℂ)) :
      Lifts G K (q.val, y) := by
    apply lifts_of_no_witness hG hk hS hy
    intro M hm ν _ z hz c hc m
    apply h σ M hm z hz ((m : qbar) * β) c hc _ _ rfl
    simp [eq, Complex.exp_nat_mul]
  constructor
  · exact generic hG (lift 1 0 (by simp) isAlgebraic_one) hp
  · intro β hy
    rw [← matrixField_map] at hy
    let y := Units.mk0 (σ.ι (Complex.exp β)) ((map_ne_zero _).mpr (Complex.exp_ne_zero _))
    obtain ⟨n, hn, χ, reg, rat, alg⟩ :=
      character hG q (y := y) hy (lift y β rfl hy)
    obtain ⟨τ, hτ, ht, he⟩ := auto_map σ p.val (χ p : ℂ)
    have hc : σ.ι (χ p : ℂ) = (χ q : ℂ) :=
      he.symm.trans (congrArg (fun z : ℂˣ => (z : ℂ))
        (rat.twist_eq (x := p) (x' := q) hτ ht))
    refine ⟨n, hn, χ, reg, rat, ?_⟩
    rw [map_div₀, map_pow, hc]
    simpa [y] using alg
end Character
theorem CancelToChar.assemblyStep : CharacterInputs → CancelToChar := by
  intro input ι _ _ G P closed connected defined h p rp σ K hk
  apply Character.scale_result
    ⟨input.groups ι, closed, connected, defined⟩ p σ (input.uncountable σ) hk
  apply Character.cancel_shift _ rp
  rwa [mul_assoc, inv_mul_cancel, mul_one]
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end

section
namespace OMAFold
theorem fold_H1 : OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs := OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assemblyStep
theorem fold_H2 : OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs →
  OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar := OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assemblyStep
theorem step_fold : (OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs) → (OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs →
  OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar) → OMA.R_mo_429877_R2_H1_R1_H3_R1.H1 := fun h1 h2 => h2 h1
end OMAFold
end

theorem OMA.solution : OMA.R_mo_429877_R2_H1_R1_H3_R1.H1 :=
  (OMAFold.step_fold OMAFold.fold_H1 OMAFold.fold_H2)
