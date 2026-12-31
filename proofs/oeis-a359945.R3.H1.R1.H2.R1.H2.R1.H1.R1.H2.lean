import OMAReductions.R_oeis_a359945_R3_H1_R1_H2_R1_H2_R1_H1_R1
/- Adapted from openai/math, d8a83e95, Apache-2.0, modified for Lean 4.33.1. -/
noncomputable section
section
section
section
namespace OAI.NumberTheory.Beal
structure Band where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  lt : lo < hi
namespace Band
lemma ext {x y : Band} (a : x.lo=y.lo) (b : x.hi=y.hi) : x=y := by cases x; cases y; simp_all
instance : Inhabited Band := ⟨⟨1, 2, zero_lt_one, one_lt_two⟩⟩
instance : SetLike Band ℝ where
  coe I := Set.Ico I.lo I.hi
  coe_injective := by
    intro I J h
    obtain ⟨h1, h2⟩ := (Set.Ico_eq_Ico_iff (.inl I.lt)).mp h
    exact Band.ext h1 h2
instance : PartialOrder Band := PartialOrder.lift _ SetLike.coe_injective
instance : IsConcreteLE Band ℝ := ⟨Iff.rfl⟩
variable {I J : Band} {r : ℝ}
theorem mem_iff : r ∈ I ↔ I.lo ≤ r ∧ r < I.hi := Iff.rfl
theorem le_iff : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Set.Ico_subset_Ico_iff I.lt
variable (I)
theorem coe_eq : (I : Set ℝ) = Set.Ico I.lo I.hi := rfl
@[simp] theorem lo_mem : I.lo ∈ I := ⟨le_rfl, I.lt⟩
theorem hi_pos : 0 < I.hi := I.pos.trans I.lt
theorem mem_pos (h : r ∈ I) : 0 < r := I.pos.trans_le h.1
def len : ℝ := Real.log (I.hi / I.lo)
theorem len_pos : 0 < I.len := Real.log_pos ((one_lt_div I.pos).mpr I.lt)
theorem len_eq : I.len = Real.log I.hi - Real.log I.lo :=
  Real.log_div I.hi_pos.ne' I.pos.ne'
@[simp] theorem exp_len : Real.exp I.len = I.hi / I.lo :=
  Real.exp_log (div_pos I.hi_pos I.pos)
def width : ℝ := 1 / I.lo - 1 / I.hi
theorem width_pos : 0 < I.width := sub_pos.mpr (one_div_lt_one_div_of_lt I.pos I.lt)
variable (c : ℝ) (hc : 0 < c)
def scale (c : ℝ) (hc : 0 < c) : Band :=
  ⟨c * I.lo, c * I.hi, mul_pos hc I.pos, mul_lt_mul_of_pos_left I.lt hc⟩
@[simp] theorem lo_scale : (I.scale c hc).lo = c * I.lo := rfl
@[simp] theorem hi_scale : (I.scale c hc).hi = c * I.hi := rfl
theorem mem_scale : r ∈ I.scale c hc ↔ r/c ∈ I := by
  simp only [mem_iff, lo_scale, hi_scale, le_div_iff₀' hc, div_lt_iff₀' hc]
@[simp] theorem mul_mem_scale : c*r ∈ I.scale c hc ↔ r ∈ I := by
  rw [mem_scale, mul_div_cancel_left₀ _ hc.ne']
@[simp] theorem len_scale : (I.scale c hc).len = I.len := by
  rw [len, hi_scale, lo_scale, mul_div_mul_left _ _ hc.ne']
  rfl
@[simp] theorem width_scale : (I.scale c hc).width = I.width / c := by
  simp [width, div_eq_mul_inv, sub_mul]
@[simp] theorem scale_one : I.scale 1 zero_lt_one = I := by
  cases I; simp [scale]
theorem scale_scale (d : ℝ) (hd : 0 < d) :
    (I.scale c hc).scale d hd = I.scale (d*c) (mul_pos hd hc) := by
  simp [scale, mul_assoc]
end Band
end OAI.NumberTheory.Beal
end
end
end
section
section
section
namespace OAI.NumberTheory.Beal
variable (p : ℕ) [Fact p.Prime]
structure Jet where
  D : PadicAlgCl p → ℂ_[p]
  add (x y : PadicAlgCl p) : ‖D (x + y) - D x - D y‖ ≤ max ‖x‖ ‖y‖
  mul (x y : PadicAlgCl p) : ‖D (x * y) - x * D y - y * D x‖ ≤ ‖x‖ * ‖y‖
def VBound {E : Type*} [Norm E] (x : E) (c : ℝ) : Prop := ‖x‖ ≤ (p : ℝ) ^ (-c)
def VExact {E : Type*} [Norm E] (x : E) (c : ℝ) : Prop := ‖x‖ = (p : ℝ) ^ (-c)
variable {p}
structure JBound (x : PadicAlgCl p) (c d : ℝ) : Prop where
  val : VBound p x c
  der (j : Jet p) : VBound p (j.D x) d
structure JExact (x : PadicAlgCl p) (c d : ℝ) : Prop where
  val : VExact p x c
  der (j : Jet p) : VBound p (j.D x) d
end OAI.NumberTheory.Beal
end
end
end
section
section
section
open NumberField IsDedekindDomain
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable (K : Type*) [Field K] [NumberField K]
abbrev FinPlace := HeightOneSpectrum (𝓞 K)
inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)
variable {K}
variable {L : Type*} [Field L] [NumberField L]
namespace FinPlace
variable (v : FinPlace K)
def resPrime : Nat.Primes :=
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
abbrev place : Place K := .fin v
def e : ℕ := v.asIdeal.ramificationIdx ℤ
def f : ℕ := v.asIdeal.inertiaDeg ℤ
def deg : ℕ := v.e * v.f
lemma e_pos : 0 < v.e := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..
lemma f_pos : 0 < v.f := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..
lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos
def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v
lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm
lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
def abv : AbsoluteValue K ℝ where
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
def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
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
abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}
variable {p : ℕ}
namespace PPlace
def place (v : PPlace K p) : Place K := .fin v.val
def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by simpa using w.property⟩
end PPlace
namespace Place
variable (v : Place K)
def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv
def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg
def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime
def IsInf : Prop := v.base = none
def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)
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
def comap (f : K →+* L) (w : Place L) : Place K := match w with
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
structure Completion where
  toRaw : AbsoluteValue.Completion v.abv
def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl
instance : NormedField v.Completion :=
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
def completionEquiv : v.Completion ≃+* v.abv.Completion :=
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }
instance : Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul := fun x y => (⟨algebraMap K v.abv.Completion x⟩ : v.Completion) * y }
instance : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
lemma completionEquiv_isometry : Isometry v.completionEquiv :=
  Isometry.of_dist_eq fun _ _ => rfl
instance : CompleteSpace v.Completion :=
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
instance : NontriviallyNormedField v.Completion :=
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
instance (z : FinPlace K) : IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)
instance (z : PPlace K p) : IsUltrametricDist z.place.Completion :=
  inferInstanceAs (IsUltrametricDist (fin z.val).Completion)
section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)
include hf
omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)
def extend : v.Completion →+* F :=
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
section
section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}
namespace FinPlace
variable (v : FinPlace K)
def step : ℝ := (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹
lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))
lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step
lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'
lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]
lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step
def valToReal : ℤᵐ⁰ → ℝ :=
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
instance : Subsingleton (PPlace ℚ p) :=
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
instance : Fintype (PPlace K p) :=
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
instance (b : Option Nat.Primes) : Finite {v : Place K // v.base = b} :=
  (Place.finite_base K b).to_subtype
lemma Place.finite_comap (f : K →+* L) (v : Place K) :
    {w : Place L | w.comap f = v}.Finite := by
  apply (finite_base L v.base).subset
  rintro w rfl
  exact (w.base_comap f).symm
instance : Countable (Place K) :=
  Countable.of_equiv _ (Equiv.sigmaFiberEquiv Place.base)
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
section
section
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
def ofHom (σ : K →+* F) : PPlace K p :=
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
abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ
instance : Nonempty (PPlace K p) := ⟨ofEmb (Classical.arbitrary _)⟩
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
instance : NormedAlgebra ℚ_[p] v.place.Completion where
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
instance : FiniteDimensional ℚ_[p] v.place.Completion := by
  obtain ⟨E, fd, h⟩ := exists_intermediate p (algebraMap K v.place.Completion)
  let ι := E.val.toLinearMap
  apply FiniteDimensional.of_surjective ι
  intro x
  refine v.place.denseRange_algebraMap.induction_on (p := fun x => x ∈ ι.range) x ?_ ?_
  · exact ι.range.closed_of_finiteDimensional
  · intro y
    exact ⟨⟨_, h y⟩, rfl⟩
instance proper : ProperSpace v.place.Completion :=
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
def extension (σ : K →+* F) (h : ofHom p σ = v) :
    v.place.Completion →ₐ[ℚ_[p]] F :=
  (v.exists_extension σ h).choose
@[simp] lemma extension_apply (σ : K →+* F) (h : ofHom p σ = v) (x) :
    v.extension σ h (algebraMap K _ x) = σ x :=
  (v.exists_extension σ h).choose_spec x
variable (F) in
def extensionEquiv :
    {σ : K →+* F // ofHom p σ = v} ≃ (v.place.Completion →ₐ[ℚ_[p]] F) where
  toFun σ := v.extension σ.val σ.property
  invFun τ := ⟨_, v.ofHom_restrict τ⟩
  left_inv _ := Subtype.ext (RingHom.ext (v.extension_apply _ _))
  right_inv _ := v.algHom_ext (v.extension_apply _ _)
def embedding : K →+* PadicAlgCl p :=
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
section
namespace OAI.NumberTheory.Transcendence.Arith
scoped instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
namespace FinPlace
variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
def embedding : K →+* PadicAlgCl v.resPrime.val :=
  PPlace.embedding ⟨v, rfl⟩
@[simp] lemma norm_embedding (x : K) : ‖v.embedding x‖ = v.abv x :=
  PPlace.norm_embedding (p := v.resPrime.val) ⟨v, rfl⟩ x
end FinPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
section
section
namespace OAI.NumberTheory.Beal.Spectral
open Real NumberField OAI.NumberTheory.Transcendence.Arith MeasureTheory
open scoped Matrix Classical BigOperators
structure Flag where
  mat : Matrix (Fin 2) (Fin 2) ℤ
  det : mat.det = 1
  w : ℝ
  c : ℝ
  d : ℝ
  w_nonneg : 0 ≤ w
  c_nonneg : 0 ≤ c
  d_le : d ≤ c
variable {K : Type} [Field K] [NumberField K]
namespace Flag
variable (F : Flag)
abbrev α := F.mat 0
abbrev β := F.mat 1
def cross {R : Type*} [Ring R] (z : Fin 2 → R) : R :=
  F.α 0 * z 1 - F.α 1 * z 0
def pivot {R : Type*} [Ring R] (z : Fin 2 → R) : R :=
  z 0 * F.β 1 - z 1 * F.β 0
def slope {R : Type*} [Field R] (z : Fin 2 → R) : R :=
  F.cross z / F.pivot z
def FitsLocal {p : ℕ} [Fact p.Prime] (z : Fin 2 → PadicAlgCl p) : Prop :=
  F.pivot z ≠ 0 ∧ JBound (F.slope z) (F.c / log p) (F.d / log p)
def Fits (v : FinPlace K) (z : Fin 2 → K) : Prop :=
  F.pivot z ≠ 0 ∧ JBound (v.embedding (F.slope z))
    (F.c / log v.resPrime.val) (F.d / log v.resPrime.val)
def psi (band : Band) : ℝ :=
  ∫ u in band, min F.w (min (2 * F.c / u - F.w) (F.d / u))
    ∂(volume.map exp)
def fee (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  let a : Fin 2 → ℂ := fun i ↦ F.α i
  log ‖M.det‖ / 4 + log ‖(a ᵥ* M⁻¹) ⬝ᵥ a‖ / 2
def Null : Prop := F.w = 0 ∧ F.c = 0 ∧ F.d = 0
end Flag
def Stable (band : Band) (flag : FinPlace K → Flag) : Prop :=
  ∃ ρ > band.width, ∀ z : Fin 2 → K, z ≠ 0 →
    ρ ≤ ∑ᶠ v, v.place.weight *
        (if (flag v).cross z = 0 then -(flag v).w/2 else (flag v).w/2)
def delta (v : FinPlace K) (z : Fin 2 → K) : ℝ :=
  -log (max (v.abv (z 0)) (v.abv (z 1)))
def theta (band : Band) : ℝ :=
  let q := band.hi / band.lo
  (1 - eulerMascheroniConstant + q / (q - 1) * log q - log (q - 1)) / 2 -
    log (2 * π * exp 1) / 2
structure Input (K : Type) [Field K] [NumberField K] where
  band : Band
  x : Fin 2 → 𝓞 K
  x_ne_zero : x ≠ 0
  flag : FinPlace K → Flag
  fits : ∀ v, (flag v).Fits v (fun i ↦ x i)
  stable : Stable band flag
  finite : {v | ¬ (flag v).Null}.Finite
  m : ℕ
  L : Matrix (Fin m ⊕ Fin 2) (Fin 2) (𝓞 K)
  slot : Gal(K/ℚ) → Fin m ⊕ Fin 2
  slot_eq : ∀ τ i, L (slot τ) i = τ (x i : K)
  Ldummy : ∀ i j, L (.inr i) j = 0
namespace Input
variable (s : Input K)
abbrev Rows := Fin s.m ⊕ Fin 2
def Xi (σ : K →+* ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let T := s.L.map fun x ↦ σ x
  1 + Tᴴ * T
def j : ℝ :=
  𝔼 σ : K →+* ℂ, log ‖(s.Xi σ).det‖ / 2
def S (v : FinPlace K) : ℝ :=
  𝔼 σ : K →+* ℂ, (s.flag v).fee (s.Xi σ)
def δ (v : FinPlace K) : ℝ :=
  delta v (fun i ↦ s.x i)
def Bound : Prop :=
  ∑ᶠ v, v.place.weight *
    ((s.flag v).psi s.band + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v) ≤
  s.band.width * (s.j + 2 * s.band.len + 4 * theta s.band)
end Input
def SpectralInequality : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (s : Input K), s.Bound
end OAI.NumberTheory.Beal.Spectral
end
end
end
section
section
section
open NumberField
namespace OAI.NumberTheory.Beal.Jets
variable (p : Nat.Primes) (E : Type) [Field E] [NumberField E]
scoped instance : Fact (Nat.Prime p) := ⟨p.prop⟩
abbrev Slot := ℕ × (E →+* ℂ_[p])
structure Prism where
  R : Type
  [ring : CommRing R]
  of : 𝓞 E →+* R
  ev : Slot p E → R →+* ℂ_[p]
  ev_of (i) (x : 𝓞 E) : ev i (of x) = i.2 x
  norm_ev_le_one (i) (x : R) : ‖ev i x‖ ≤ 1
  isTeich : R → Prop
  teich_zero : isTeich 0
  teich_one : isTeich 1
  teich_mul {x y} : isTeich x → isTeich y → isTeich (x * y)
  teich_ne {x} : isTeich x → x ≠ 0 → ∀ i, ev i x ≠ 0
  teich_consistent {x} (hx : isTeich x) (s n : ℕ) (σ τ) :
    ev (s+n, τ) x = (ev (s, σ) x) ^ (p.val ^ n)
  teich : ℕ → ℂ_[p] → R
  isTeich_teich (s x) : isTeich (teich s x)
  ev_teich (s σ x) : ‖x‖ ≤ 1 → ev (s, σ) (teich s x) = x
  xi : ℕ → R
  xi_def (s) : xi s = p.val - teich s p.val
  eta : Slot p E → R
  xi_eq_prod (s) : xi s = ∏ σ, eta (s, σ)
  xi_regular (s) : xi s ∈ nonZeroDivisors _
  ker (i x) : ev i x = 0 ↔ eta i ∣ x
  ev_eta_ne {i j} : i ≠ j → ev i (eta j) ≠ 0
  D : ℂ_[p] → ℂ_[p]
  D_zero : D 0 = 0
  D_add (x y) : ‖D (x+y) - D x - D y‖ ≤ max ‖x‖ ‖y‖
  D_mul (x y) : ‖D (x*y) - x * D y - y * D x‖ ≤ ‖x‖ * ‖y‖
  clear (i : Slot p E) (a b : 𝓞 E) (x z : ℂ_[p]) (hx : ‖x‖ ≤ 1)
      (hz : ‖z‖ ≤ 1) (h : ‖z * D x‖ ≤ 1)
      (he : i.2 b = i.2 a * x) :
    eta i ^ 2 ∣ teich i.1 z * of b -
      of a * (teich i.1 z * teich i.1 x + xi i.1 * teich i.1 (z * D x))
  contact_discr [LinearOrder (E →+* ℂ_[p])] (s) :
    Real.log ‖(discr E : ℂ_[p])‖ ≥
      2 * ∑ σ, ∑ τ ∈ Finset.univ.filter (· < σ), Real.log ‖ev (s, σ) (eta (s, τ))‖
  contact_unram (hu : ‖(discr E : ℂ_[p])‖ = 1)
      (s) {σ τ} (hne : σ ≠ τ) :
    ‖ev (s, σ) (eta (s, τ))‖ = 1
  contact_frob (hu : ‖(discr E : ℂ_[p])‖ = 1)
      (s) (σ τ : E →+* ℂ_[p])
      (hf : ∀ x : 𝓞 E, ‖τ x - σ x ^ p.val‖ < 1) :
    ‖ev (s + 1, τ) (eta (s, σ))‖ = ‖(p.val : ℂ_[p])‖
instance autoInstPrismring : type_of% @Prism.ring := @Prism.ring
namespace Prism
variable {p E} (P : Prism p E)
def w (i : Slot p E) (x : P.R) : ℝ := -Real.log ‖P.ev i x‖ / p.val ^ i.1
lemma w_nonneg (i : Slot p E) (x : P.R) : 0 ≤ P.w i x :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (P.norm_ev_le_one ..)))
    (by positivity)
@[simp] lemma w_one (i : Slot p E) : P.w i 1 = 0 := by
  simp [w]
lemma w_mul {i : Slot p E} {x y : P.R} (hx : P.ev i x ≠ 0) (hy : P.ev i y ≠ 0) :
    P.w i (x * y) = P.w i x + P.w i y := by
  unfold w
  rw [map_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy),
    neg_add, add_div]
@[simp] lemma w_pow (i : Slot p E) (x : P.R) (n : ℕ) :
    P.w i (x ^ n) = n * P.w i x := by
  unfold w
  rw [map_pow, norm_pow, Real.log_pow, ← mul_div_assoc, mul_neg]
lemma teich_w {x} (hx : P.isTeich x) (i j : Slot p E) :
    P.w i x = P.w j x := by
  obtain ⟨s,σ⟩ := i
  obtain ⟨n,τ⟩ := j
  unfold w
  dsimp
  rw [← zero_add s, ← zero_add n,
    P.teich_consistent hx _ _ σ, P.teich_consistent hx _ _ σ]
  simp
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  field_simp
lemma eta_dvd_xi (i : Slot p E) : P.eta i ∣ P.xi i.1 := by
  rw [P.xi_eq_prod]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i.2)
lemma eta_regular (i : Slot p E) : P.eta i ∈ nonZeroDivisors _ := by
  obtain ⟨y, hy⟩ := P.eta_dvd_xi i
  have := P.xi_regular i.1
  rw [hy, mul_mem_nonZeroDivisors] at this
  exact this.1
@[simp] lemma ev_eta_self (i : Slot p E) : P.ev i (P.eta i) = 0 := (P.ker ..).mpr dvd_rfl
lemma eta_prime (i : Slot p E) : Prime (P.eta i) := by
  have : Nontrivial P.R := (P.ev i).domain_nontrivial
  refine ⟨nonZeroDivisors.ne_zero (P.eta_regular _), ?_, fun a b => ?_⟩
  · exact fun h => (h.map (P.ev i)).ne_zero (P.ev_eta_self _)
  · simp only [← P.ker, map_mul, mul_eq_zero]
    exact id
lemma teich_pow {x} (hx : P.isTeich x) (n : ℕ) : P.isTeich (x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using P.teich_one
  | succ n ih => rw [pow_succ]; exact P.teich_mul ih hx
lemma teich_prod {ι : Type*} (s : Finset ι) (x : ι → P.R) (h : ∀ i ∈ s, P.isTeich (x i)) :
    P.isTeich (∏ i ∈ s, x i) :=
  Finset.prod_induction x P.isTeich (fun _ _ => P.teich_mul) P.teich_one h
lemma w_prod {ι : Type*} (s : Finset ι) (x : ι → P.R) (i)
    (h : ∀ j ∈ s, P.ev i (x j) ≠ 0) :
    P.w i (∏ j ∈ s, x j) = ∑ j ∈ s, P.w i (x j) := by
  unfold w
  rw [map_prod, norm_prod, Real.log_prod (fun j hj => norm_ne_zero_iff.mpr (h j hj)),
    ← Finset.sum_neg_distrib, Finset.sum_div]
lemma common_teich {ι : Type*} (s : Finset ι) (f : ι → Slot p E) (n : ℕ) (c : P.R)
    (h : ∀ i ∈ s, P.ev (f i) c ≠ 0) :
    ∃ z b : P.R, P.isTeich z ∧ z ≠ 0 ∧
      (∀ j, P.w j z = n * ∑ i ∈ s, P.w (f i) c) ∧
      (∏ i ∈ s, P.eta (f i)) ^ n ∣ z - c * b := by
  let t (i : ι) := P.teich (f i).1 (P.ev (f i) c)
  have tt i : P.isTeich (t i) := P.isTeich_teich ..
  have et i : P.ev (f i) (t i) = P.ev (f i) c :=
    P.ev_teich _ (f i).2 _ (P.norm_ev_le_one ..)
  have nt j i (hi : i ∈ s) : P.ev j (t i) ≠ 0 := by
    apply P.teich_ne (tt i)
    intro h0
    exact h i hi ((et i).symm.trans (by rw [h0, map_zero]))
  obtain ⟨b, hb⟩ : c ∣ (∏ i ∈ s, t i) ^ n - (∏ i ∈ s, (t i - c)) ^ n := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd]
    simp [map_prod]
  refine ⟨(∏ i ∈ s, t i) ^ n, b, P.teich_pow (P.teich_prod s t (fun i _ => tt i)) _, ?_, ?_, ?_⟩
  · intro h0
    let i : Slot p E := (0, Classical.ofNonempty)
    have := congrArg (P.ev i) h0
    rw [map_pow, map_prod, map_zero] at this
    exact (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (nt i))) this
  · intro j
    rw [w_pow, P.w_prod s t j (nt j)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [P.teich_w (tt i) j (f i)]
    simp [w, et]
  · rw [← hb, sub_sub_cancel]
    refine pow_dvd_pow_of_dvd (Finset.prod_dvd_prod_of_dvd _ _ (fun i hi => ?_)) _
    rw [← P.ker, map_sub, et, sub_self]
open scoped Classical
def coeta (i : Slot p E) : P.R := ∏ τ ∈ Finset.univ.erase i.2, P.eta (i.1, τ)
lemma coeta_mul (i) : P.coeta i * P.eta i = P.xi i.1 := by
  rw [mul_comm, P.xi_eq_prod]
  exact Finset.mul_prod_erase _ (fun τ => P.eta (i.1, τ)) (Finset.mem_univ i.2)
lemma ev_coeta_self (i) : P.ev i (P.coeta i) ≠ 0 := by
  rw [coeta, map_prod, Finset.prod_ne_zero_iff]
  intro τ hτ
  refine P.ev_eta_ne fun h => (Finset.mem_erase.mp hτ).1 ?_
  exact (congrArg Prod.snd h).symm
lemma ev_coeta_other {σ τ : E →+* ℂ_[p]} (h : σ ≠ τ) (s) :
    P.ev (s, σ) (P.coeta (s, τ)) = 0 := by
  rw [P.ker]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
lemma bezout (s : ℕ) (c : P.R) (hc : ∀ σ, P.ev (s, σ) c ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    ∃ z b : P.R, P.isTeich z ∧ z ≠ 0 ∧
      P.xi s ^ n ∣ z - ∑ σ, P.coeta (s, σ) ^ n * c * b := by
  let x := ∑ σ, P.coeta (s, σ) ^ n * c
  have hx σ : P.ev (s, σ) x ≠ 0 := by
    unfold x
    rw [map_sum, Finset.sum_eq_single_of_mem σ (Finset.mem_univ _)]
    · rw [map_mul, map_pow]
      exact mul_ne_zero (pow_ne_zero _ (P.ev_coeta_self _)) (hc _)
    · rintro τ _ h
      rw [map_mul, map_pow, P.ev_coeta_other (Ne.symm h), zero_pow hn, zero_mul]
  obtain ⟨z, b, hz, hnz, _, hd⟩ := P.common_teich Finset.univ (fun σ => (s, σ)) n x (fun σ _ => hx σ)
  refine ⟨z, b, hz, hnz, ?_⟩
  rw [P.xi_eq_prod, ← Finset.sum_mul]
  exact hd
end Prism
end OAI.NumberTheory.Beal.Jets
end
end
end
section
section
section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IsLocalRing
def integers (K : Type*) [NormedField K] [IsUltrametricDist K] : ValuationSubring K :=
  NormedField.valuation.valuationSubring
abbrev res (K : Type*) [NormedField K] [IsUltrametricDist K] :=
  ResidueField (integers K)
variable (p : ℕ) [Fact p.Prime]
abbrev Qpbar := PadicAlgCl p
section IntermediateField
variable {K L M : Type*} [Field K] [NormedField L]
  [Algebra K L] [NormedField M] [NormedAlgebra L M]
  (F : IntermediateField K L)
scoped instance : NormedAlgebra F M where
  norm_smul_le x y := norm_smul_le (x : L) y
end IntermediateField
scoped instance {k K L : Type*} [NormedField k] [Field K] [NormedField L] [Algebra K L]
    [SMul k K] [NormedAlgebra k L] [IsScalarTower k K L]
    (F : IntermediateField K L) : NormedAlgebra k F where
  norm_smul_le x y := norm_smul_le x (y : L)
section IntermediateField
variable {K L : Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
  (F : IntermediateField K L)
scoped instance : NontriviallyNormedField F where
  non_trivial := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    exact ⟨algebraMap K F x, by rwa [norm_algebraMap']⟩
scoped instance [ProperSpace K] [FiniteDimensional K F] : ProperSpace F :=
  FiniteDimensional.proper K F
end IntermediateField
section Padic
variable (K L M : Type*) [NormedField K] [NormedField L] [NormedField M]
  [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] L] [NormedAlgebra ℚ_[p] M]
scoped instance (priority := 100) [ProperSpace K] : FiniteDimensional ℚ_[p] K :=
  FiniteDimensional.of_locallyCompactSpace ℚ_[p]
include p in
theorem charZero : CharZero K :=
  (RingHom.charZero_iff (algebraMap ℚ_[p] K).injective).mp inferInstance
theorem norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]
theorem norm_p_lt_one : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_p_lt_one
scoped instance (priority := 100) [NormedAlgebra K L] : IsScalarTower ℚ_[p] K L :=
  IsScalarTower.of_algebraMap_eq <| by
    let := charZero p K
    let := charZero p L
    exact fun x => congrFun ((Padic.denseRange_ratCast p).equalizer
      (continuous_algebraMap ℚ_[p] L)
      ((continuous_algebraMap K L).comp (continuous_algebraMap ℚ_[p] K))
      (funext fun y => by simp)) x
section Zp
variable [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]
theorem norm_algebraMap_zp (x : ℤ_[p]) : ‖algebraMap ℤ_[p] K x‖ = ‖x‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] K, norm_algebraMap']
  rfl
scoped instance (priority := 100) : IsBoundedSMul ℤ_[p] K :=
  IsBoundedSMul.of_norm_smul_le fun x y => by rw [Algebra.smul_def, norm_mul, norm_algebraMap_zp]
scoped instance (priority := 100) [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]
    [NormedAlgebra K L] : IsScalarTower ℤ_[p] K L :=
  IsScalarTower.to₁₃₄ ℤ_[p] ℚ_[p] K L
end Zp
scoped instance : UniformContinuousConstSMul ℤ_[p] (Qpbar p) :=
  uniformContinuousConstSMul_of_continuousConstSMul _ _
scoped instance : IsScalarTower ℤ_[p] ℚ_[p] ℂ_[p] :=
  IsScalarTower.of_algebraMap_eq fun x =>
    congrArg (algebraMap (Qpbar p) ℂ_[p])
      (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qpbar p) x)
end Padic
section Inclusion
variable {k L : Type*} [Field k] [NormedField L] [Algebra k L]
  {E F : IntermediateField k L}
abbrev inclusionAlgebra (h : E ≤ F) : NormedAlgebra E F :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  { norm_smul_le := fun x y => (norm_mul (x : L) (y : L)).le }
theorem coe_inclusionAlgebra (h : E ≤ F) (x : E) :
    letI := inclusionAlgebra h
    (algebraMap E F x : L) = x := rfl
theorem inclusionAlgebra_tower (h : E ≤ F) :
    letI := inclusionAlgebra h
    IsScalarTower E F L :=
  letI := inclusionAlgebra h
  IsScalarTower.of_algebraMap_eq fun _ => rfl
end Inclusion
variable {K L M : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
  [IsUltrametricDist L] [NormedField M] [IsUltrametricDist M]
@[simp] theorem mem_integers {x : K} : x ∈ integers K ↔ ‖x‖ ≤ 1 := Iff.rfl
theorem norm_le_one (x : integers K) : ‖x‖ ≤ 1 := x.prop
theorem norm_coe_le_one (x : integers K) : ‖(x : K)‖ ≤ 1 := x.prop
theorem valuation_integers : Valuation.Integers (R := K) NormedField.valuation (integers K) :=
  Valuation.integer.integers _
theorem dvd_iff_norm_le {x y : integers K} : x ∣ y ↔ ‖y‖ ≤ ‖x‖ :=
  valuation_integers.dvd_iff_le
theorem mem_span_iff_norm_le {x y : integers K} : x ∈ Ideal.span {y} ↔ ‖x‖ ≤ ‖y‖ := by
  rw [Ideal.mem_span_singleton, dvd_iff_norm_le]
theorem isUnit_iff_norm {x : integers K} : IsUnit x ↔ ‖x‖ = 1 :=
  valuation_integers.isUnit_iff_valuation_eq_one.trans NNReal.coe_inj.symm
theorem norm_coe_unit (x : (integers K)ˣ) : ‖((x : integers K) : K)‖ = 1 :=
  isUnit_iff_norm.mp x.isUnit
theorem mem_maximalIdeal_iff_norm {x : integers K} :
    x ∈ maximalIdeal (integers K) ↔ ‖x‖ < 1 :=
  (not_congr isUnit_iff_norm).trans ⟨lt_of_le_of_ne (norm_le_one x), ne_of_lt⟩
theorem residue_eq_zero_iff_norm {x : integers K} :
    residue (integers K) x = 0 ↔ ‖x‖ < 1 :=
  (IsLocalRing.residue_eq_zero_iff _).trans mem_maximalIdeal_iff_norm
theorem residue_eq_iff_norm {x y : integers K} :
    residue (integers K) x = residue (integers K) y ↔ ‖x - y‖ < 1 := by
  rw [← residue_eq_zero_iff_norm, map_sub, sub_eq_zero]
variable (K) in
theorem coe_integers : (integers K : Set K) = Metric.closedBall 0 1 := by
  ext; simp
variable (K) in
theorem isOpen_integers : IsOpen (integers K : Set K) := by
  rw [coe_integers]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
variable (K) in
theorem isClosed_integers : IsClosed (integers K : Set K) := by
  rw [coe_integers]
  exact Metric.isClosed_closedBall
instance [CompleteSpace K] : CompleteSpace (integers K) :=
  letI := isClosed_integers K
  IsClosed.completeSpace_coe
instance [ProperSpace K] : CompactSpace (integers K) :=
  isCompact_iff_compactSpace.mp (show IsCompact (integers K : Set K) from by
    rw [coe_integers]
    exact isCompact_closedBall ..)
section Proper
open scoped NormedField
variable (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
private theorem proper_arithmetic :
    IsDiscreteValuationRing (integers F) ∧ Finite (res F) := by
  let : Valuation.RankOne (Valued.v (R := F)) :=
    inferInstanceAs (Valuation.RankOne (NormedField.valuation (K := F)))
  exact ((Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
      (K := F)).mp (inferInstanceAs (CompactSpace (integers F)))).2
instance : IsDiscreteValuationRing (integers F) := (proper_arithmetic F).1
instance : Finite (res F) := (proper_arithmetic F).2
end Proper
section Algebras
variable [NormedAlgebra K L]
theorem algebraMap_mem_integers {x : K} :
    algebraMap K L x ∈ integers L ↔ x ∈ integers K := by
  rw [mem_integers, mem_integers, norm_algebraMap']
instance algebraIntegers : Algebra (integers K) (integers L) where
  smul x y := ⟨x.val • y.val, by
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem_integers.mpr x.prop) y.prop⟩
  algebraMap :=
    { toFun := fun x => ⟨algebraMap K L x, algebraMap_mem_integers.mpr x.prop⟩
      map_zero' := Subtype.ext <| map_zero (algebraMap K L)
      map_one' := Subtype.ext <| map_one (algebraMap K L)
      map_add' x y := Subtype.ext <| map_add (algebraMap K L) x.val y.val
      map_mul' x y := Subtype.ext <| map_mul (algebraMap K L) x.val y.val }
  commutes' _ _ := mul_comm ..
  smul_def' x y := Subtype.ext <| Algebra.smul_def (x : K) (y : L)
@[simp]
theorem coe_algebraMap_integers (x : integers K) :
    (algebraMap (integers K) (integers L) x : L) = algebraMap K L x := rfl
@[simp]
theorem coe_smul_integers (x : integers K) (y : integers L) :
    (↑(x • y) : L) = (x : K) • (y : L) := rfl
theorem norm_algebraMap_integers (x : integers K) :
    ‖algebraMap (integers K) (integers L) x‖ = ‖x‖ := norm_algebraMap' L (x : K)
instance : IsLocalHom (algebraMap (integers K) (integers L)) :=
  ⟨fun _ h => isUnit_iff_norm.mpr
    ((norm_algebraMap_integers _).symm.trans (isUnit_iff_norm.mp h))⟩
instance : IsBoundedSMul (integers K) (integers L) :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : K) (y : L)
instance : IsBoundedSMul (integers K) L :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : K) y
instance : Module.IsTorsionFree (integers K) (integers L) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
    Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h))
theorem algebraMap_integers_apply {A : Type*} [Semiring A] [Algebra K A]
    (x : integers K) : algebraMap (integers K) A x = algebraMap K A x := rfl
theorem smul_integers_apply {A : Type*} [SMul K A] (x : integers K) (y : A) :
    x • y = (x : K) • y := rfl
variable [NormedAlgebra K M] [NormedAlgebra L M] [IsScalarTower K L M]
instance : IsScalarTower (integers K) (integers L) M :=
  IsScalarTower.of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply K L M (x : K)
instance : IsScalarTower (integers K) (integers L) (integers M) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply K L M (x : K))
end Algebras
section Padic
variable [NormedAlgebra ℚ_[p] K]
def equivZp : ℤ_[p] ≃+* integers ℚ_[p] :=
  RingEquiv.refl ℤ_[p]
@[simp] theorem coe_equivZp (x : ℤ_[p]) :
    (equivZp p x : ℚ_[p]) = x := rfl
@[simp] theorem coe_equivZp_symm (x : integers ℚ_[p]) :
    ((equivZp p).symm x : ℚ_[p]) = x := rfl
instance : Algebra ℤ_[p] (integers K) :=
  Algebra.compHom (integers K) (equivZp p).toRingHom
theorem algebraMap_zp_integers (x : ℤ_[p]) :
    algebraMap ℤ_[p] (integers K) x =
      algebraMap (integers ℚ_[p]) (integers K) (equivZp p x) := rfl
@[simp] theorem coe_algebraMap_zp_integers (x : ℤ_[p]) :
    (algebraMap ℤ_[p] (integers K) x : K) = algebraMap ℚ_[p] K x := rfl
@[simp] theorem coe_smul_zp_integers (x : ℤ_[p]) (y : integers K) :
    (↑(x • y) : K) = (x : ℚ_[p]) • (y : K) := rfl
theorem norm_algebraMap_zp_integers (x : ℤ_[p]) :
    ‖algebraMap ℤ_[p] (integers K) x‖ = ‖x‖ := norm_algebraMap' K (x : ℚ_[p])
instance : IsLocalHom (algebraMap ℤ_[p] (integers K)) :=
  ⟨fun _ h => PadicInt.isUnit_iff.mpr
    ((norm_algebraMap_zp_integers _ _).symm.trans (isUnit_iff_norm.mp h))⟩
instance : IsBoundedSMul ℤ_[p] (integers K) :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : ℚ_[p]) (y : K)
instance : Module.IsTorsionFree ℤ_[p] (integers K) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
    Subtype.ext ((algebraMap ℚ_[p] K).injective (congrArg Subtype.val h))
variable [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]
instance : IsScalarTower ℤ_[p] (integers K) (integers L) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply ℚ_[p] K L (x : ℚ_[p]))
instance [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L] :
    IsScalarTower ℤ_[p] (integers K) L :=
  IsScalarTower.of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] L x).trans
      (IsScalarTower.algebraMap_apply ℚ_[p] K L (x : ℚ_[p]))
def resQpEquiv : res ℚ_[p] ≃+* ZMod p :=
  (ResidueField.mapEquiv (equivZp p).symm).trans PadicInt.residueField
@[simp]
theorem card_res_qp : Nat.card (res ℚ_[p]) = p := by
  rw [Nat.card_congr (resQpEquiv p).toEquiv, Nat.card_eq_fintype_card, ZMod.card]
scoped instance : CharP (ResidueField ℤ_[p]) p :=
  CharP.of_ringHom_of_ne_zero PadicInt.residueField.symm.toRingHom p
    (Fact.out : p.Prime).ne_zero
variable (K) in
theorem norm_p_integers : ‖(p : integers K)‖ = (p : ℝ)⁻¹ := norm_p p K
variable (K) in
theorem norm_p_integers_lt_one : ‖(p : integers K)‖ < 1 := norm_p_lt_one p K
variable (K) in
theorem p_mem_maximalIdeal : (p : integers K) ∈ maximalIdeal (integers K) :=
  mem_maximalIdeal_iff_norm.mpr (norm_p_integers_lt_one p K)
variable (K) in
theorem charP_res : CharP (res K) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),
    ← map_natCast (residue (integers K)), residue_eq_zero_iff]
  exact p_mem_maximalIdeal p K
instance : CharP (res ℚ_[p]) p := charP_res p _
instance : CharP (res (Qpbar p)) p := charP_res p _
instance : CharP (res ℂ_[p]) p := charP_res p _
instance (F : IntermediateField ℚ_[p] K) : CharP (res F) p := charP_res p _
end Padic
theorem cp_norm_eq_valuation (x : ℂ_[p]) : ‖x‖ = ((Valued.v x : NNReal) : ℝ) := by
  rw [PadicComplex.norm_eq_norm, Valuation.norm_def, PadicComplex.RankOne.hom_eq_embedding,
    Valuation.embedding_restrict]
theorem integers_cp : integers ℂ_[p] = 𝓞_ℂ_[p] := by
  ext x
  rw [mem_integers, cp_norm_eq_valuation]
  rfl
def mapInt (f : K →+* L) (hf : Isometry f) : integers K →+* integers L :=
  (f.comp (algebraMap (integers K) K)).codRestrict _ fun x =>
    (hf.norm_map_of_map_zero (map_zero f) (x : K)).le.trans (norm_coe_le_one x)
@[simp]
theorem coe_mapInt (f : K →+* L) (hf : Isometry f) (x : integers K) :
    (mapInt f hf x : L) = f x := rfl
instance (f : K →+* L) (hf : Isometry f) : IsLocalHom (mapInt f hf) := by
  refine ⟨fun x hx => isUnit_iff_norm.mpr ?_⟩
  exact (hf.norm_map_of_map_zero (map_zero f) (x : K)).symm.trans (isUnit_iff_norm.mp hx)
theorem mapInt_isometry (f : K →+* L) (hf : Isometry f) :
    Isometry (mapInt f hf) :=
  fun _ _ => hf _ _
def mapRes (f : K →+* L) (hf : Isometry f) : res K →+* res L :=
  ResidueField.map (mapInt f hf)
@[simp]
theorem mapRes_residue (f : K →+* L) (hf : Isometry f) (x : integers K) :
    mapRes f hf (residue _ x) = residue _ (mapInt f hf x) := rfl
@[simp]
theorem mapRes_id :
    mapRes (RingHom.id K) isometry_id = RingHom.id (res K) :=
  ResidueField.map_id
theorem mapRes_comp (f : K →+* L) (hf : Isometry f) (g : L →+* M) (hg : Isometry g) :
    mapRes (g.comp f) (hg.comp hf) = (mapRes g hg).comp (mapRes f hf) :=
  ResidueField.map_comp (mapInt f hf) (mapInt g hg)
section
variable (K L) [NormedAlgebra K L]
theorem mapInt_algebraMap :
    mapInt (algebraMap K L) (algebraMap_isometry K L) =
      algebraMap (integers K) (integers L) := rfl
theorem mapRes_algebraMap :
    mapRes (algebraMap K L) (algebraMap_isometry K L) =
      algebraMap (res K) (res L) := by
  refine RingHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := residue_surjective x
  rw [mapRes_residue, ResidueField.algebraMap_residue, mapInt_algebraMap]
end
scoped instance (priority := 2000) : SMul ℚ ℂ_[p] :=
  DivisionRing.toRatAlgebra.toSMul
open scoped NNRat in
scoped instance (priority := 2000) : SMul ℚ≥0 ℂ_[p] :=
  DivisionSemiring.toNNRatAlgebra.toSMul
end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end
section
section
section
namespace OAI.NumberTheory.Beal.Jets
open NumberField
abbrev OC (p : Nat.Primes) := OAI.NumberTheory.Transcendence.Arith.Local.integers ℂ_[p]
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
structure Prism.Lifts (P : Prism p K) : Prop where
  lift (m : ℕ) {A B : Type} [CommRing A] [CommRing B]
    (hp : (p.val : B) = 0) (c : OC p →+* B)
    (o : 𝓞 K →+* A) (f : WittVector p B →+* A) :
    ∃ φ : P.R →+* A, (∀ x, φ (P.of x) = o x) ∧
      ∀ x, P.isTeich x → ∃ z : OC p,
        φ x = f (WittVector.teichmuller p (c z)) ∧
        ∀ σ, P.ev (0, σ) x = (z : ℂ_[p]) ^ (p.val ^ m)
  hom_ext {A : Type} [CommRing A] (hp : IsNilpotent (p.val : A)) (f g : P.R →+* A)
    (ho : ∀ x, f (P.of x) = g (P.of x))
    (ht : ∀ x, P.isTeich x → f x = g x) :
    f = g
def Prisms (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ p : Nat.Primes, ∃ P : Prism p K, P.Lifts
end OAI.NumberTheory.Beal.Jets
end
end
end
section
section
section
namespace OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local
structure Fontaine (p : Nat.Primes) where
  A : Type
  [ring : CommRing A]
  [domain : IsDomain A]
  θ : A →+* ℂ_[p]
  norm_le (x) : ‖θ x‖ ≤ 1
  unit {x} : ‖θ x‖ = 1 → IsUnit x
  T : Submonoid A
  T_zero : 0 ∈ T
  T_dvd {x y} : x ∈ T → y ∈ T → ‖θ y‖ ≤ ‖θ x‖ → x ∣ y
  bracket : ℂ_[p] → A
  bracket_mem (x) : bracket x ∈ T
  bracket_spec {x} : ‖x‖ ≤ 1 → θ (bracket x) = x
  ker (x) : θ x = 0 → p.val - bracket p.val ∣ x
  frob (s : ℕ) : A ≃+* A
  frob_mem (s) {x} : x ∈ T → (frob s).symm x ∈ T
  frob_teich (s) {x} : x ∈ T → frob s x = x ^ (p.val ^ s)
  lift (m : ℕ) {B : Type} [CommRing B] (hp : (p.val : B) = 0) (c : OC p →+* B) :
    ∃ f : A →+* WittVector p B, ∀ x ∈ T, ∃ z : OC p,
      f x = WittVector.teichmuller p (c z) ∧ θ x = (z : ℂ_[p]) ^ (p.val ^ m)
  hom_ext {B : Type} [CommRing B] (hp : IsNilpotent (p.val : B)) (f g : A →+* B) :
    (∀ x ∈ T, f x = g x) → f = g
namespace Fontaine
instance autoInstring : type_of% @ring := @ring
instance autoInstdomain : type_of% @domain := @domain
variable {p : Nat.Primes} (F : Fontaine p)
lemma T_zero_of {x} (h : x ∈ F.T) (hx : F.θ x = 0) : x = 0 :=
  zero_dvd_iff.mp <| F.T_dvd F.T_zero h (by simp [hx])
@[simp] lemma bracket_zero : F.bracket 0 = 0 :=
  F.T_zero_of (F.bracket_mem _) (F.bracket_spec (by simp))
def atShift (s) := F.θ.comp (F.frob s).toRingHom
lemma atShift_apply (s x) : F.atShift s x = F.θ (F.frob s x) := rfl
lemma norm_atShift_le (s x) : ‖F.atShift s x‖ ≤ 1 := F.norm_le _
lemma unit_atShift {s x} (h : ‖F.atShift s x‖ = 1) : IsUnit x := by
  rw [atShift_apply] at h
  simpa using (F.unit h).map (F.frob s).symm
lemma atShift_T (s) {x} (hx : x ∈ F.T) : F.atShift s x = F.θ x ^ (p.val ^ s) := by
  rw [atShift_apply, F.frob_teich s hx, map_pow]
lemma atShift_T_ne (s) {x} (hx : x ∈ F.T) (hne : x ≠ 0) : F.atShift s x ≠ 0 := by
  rw [F.atShift_T s hx]
  exact pow_ne_zero _ (mt (F.T_zero_of hx) hne)
lemma atShift_add_T (s n) {x} (hx : x ∈ F.T) :
    F.atShift (s+n) x = F.atShift s x ^ (p.val ^ n) := by
  rw [F.atShift_T _ hx, F.atShift_T _ hx, pow_add, pow_mul]
def br (s) (x) := (F.frob s).symm (F.bracket x)
lemma br_mem (s x) : F.br s x ∈ F.T := F.frob_mem s (F.bracket_mem _)
@[simp] lemma frob_br (s x) : F.frob s (F.br s x) = F.bracket x :=
  (F.frob s).apply_symm_apply _
lemma br_spec (s) {x} (hx : ‖x‖ ≤ 1) : F.atShift s (F.br s x) = x := by
  rw [atShift_apply, frob_br, F.bracket_spec hx]
lemma br_succ (s) {x} (hx : ‖x‖ ≤ 1) : F.atShift (s+1) (F.br s x) = x ^ p.val := by
  rw [F.atShift_add_T _ _ (F.br_mem ..), F.br_spec _ hx, pow_one]
def param := p.val - F.bracket p.val
@[simp] lemma θ_param : F.θ F.param = 0 := by
  rw [param, map_sub, map_natCast, F.bracket_spec (norm_p_lt_one _ _).le, sub_self]
def ξ (s) := p.val - F.br s p.val
@[simp] lemma frob_ξ (s) : F.frob s (F.ξ s) = F.param := by simp [ξ, param]
@[simp] lemma atShift_ξ (s) : F.atShift s (F.ξ s) = 0 := by simp [atShift_apply]
lemma dvd_of_atShift {s x} (hx : F.atShift s x = 0) : F.ξ s ∣ x := by
  have h : F.param ∣ F.frob s x := F.ker _ hx
  rw [← F.frob_ξ s] at h
  simpa only [RingEquiv.symm_apply_apply] using map_dvd (F.frob s).symm h
lemma norm_sub_of_lt {x y : ℂ_[p]} (h : ‖y‖ < ‖x‖) : ‖x-y‖ = ‖x‖ := by
  have : ‖-y‖ < ‖x‖ := by simpa
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne',
    max_eq_left this.le]
lemma normP_pos (p : Nat.Primes) : 0 < ‖(p.val : ℂ_[p])‖ := by
  exact norm_pos_iff.mpr (by exact_mod_cast p.prop.ne_zero)
lemma normP_pow_lt {k} (hk : 1 < k) :
    ‖(p.val : ℂ_[p]) ^ k‖ < ‖(p.val : ℂ_[p])‖ := by
  simpa only [norm_pow, pow_one] using
    pow_lt_pow_right_of_lt_one₀ (normP_pos p) (norm_p_lt_one _ _) hk
lemma norm_succ_ξ (s) : ‖F.atShift (s+1) (F.ξ s)‖ = ‖(p.val : ℂ_[p])‖ := by
  rw [ξ, map_sub, map_natCast, F.br_succ _ (norm_p_lt_one _ _).le]
  exact norm_sub_of_lt (normP_pow_lt p.prop.one_lt)
lemma atShift_ξ_ne {s t} (hne : t ≠ s) : F.atShift t (F.ξ s) ≠ 0 := by
  rw [ξ, map_sub, map_natCast, sub_ne_zero, ne_comm]
  intro ht
  have hs := F.br_spec s (norm_p_lt_one p _).le
  have H {x} (hx : x ∈ F.T) {i j} (h : i < j)
      (hi : F.atShift i x = p.val) (hj : F.atShift j x = p.val) : False := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h.le
    rw [F.atShift_add_T _ _ hx, hi] at hj
    exact (normP_pow_lt (one_lt_pow₀ p.prop.one_lt (by omega))).ne (congrArg norm hj)
  rcases hne.lt_or_gt with h|h
  · exact H (F.br_mem ..) h ht hs
  · exact H (F.br_mem ..) h hs ht
lemma ξ_ne (s) : F.ξ s ≠ 0 := fun h =>
  F.atShift_ξ_ne (Nat.succ_ne_self s) (by rw [h, map_zero])
lemma param_ne : F.param ≠ 0 := by
  rw [← F.frob_ξ 0]
  exact (map_ne_zero_iff _ (F.frob _).injective).mpr (F.ξ_ne _)
end Fontaine
end OAI.NumberTheory.Beal.Jets
end
end
end
section
namespace OAI.NumberTheory.Transcendence
noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ
instance : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ
instance : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ
end OAI.NumberTheory.Transcendence
end
section
section
section
open IntermediateField Filter
open scoped Topology
namespace OAI.NumberTheory.Transcendence
section Krull
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
theorem eventually_krull_apply_eq {x : E} (hx : IsAlgebraic F x)
    (g : Gal(E/F)) : ∀ᶠ h : Gal(E/F) in 𝓝 g, h x = g x := by
  let L := adjoin F {x}
  have : FiniteDimensional F L := adjoin.finiteDimensional hx.isIntegral
  have ht : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa only [inv_mul_cancel] using
      (continuous_id'.const_mul g⁻¹).tendsto g
  filter_upwards [ht.eventually (L.fixingSubgroup_isOpen.mem_nhds (L.fixingSubgroup.one_mem))]
    with h hh
  have hfix : g.symm (h x) = x :=
    (L.mem_fixingSubgroup_iff _).mp hh x (mem_adjoin_simple_self F x)
  exact g.symm.injective (by rw [hfix, g.symm_apply_apply])
theorem tendsto_krull_iff {X : Type*} {l : Filter X}
    {f : X → Gal(E/F)} {g : Gal(E/F)} :
    Tendsto f l (𝓝 g) ↔
    ∀ x : E, IsAlgebraic F x → ∀ᶠ i in l, f i x = g x := by
  refine ⟨fun h _ hx => h.eventually (eventually_krull_apply_eq hx g), fun h => ?_⟩
  suffices ht : Tendsto (fun i => g⁻¹ * f i) l (𝓝 1) by
    simpa using ht.const_mul g
  intro s hs
  obtain ⟨L, hL, hs⟩ := (krullTopology_mem_nhds_one_iff F E s).mp hs
  let b := Module.finBasis F L
  have hb : ∀ᶠ i in l, ∀ j, f i (b j) = g (b j) := by
    refine eventually_all.mpr fun j => h _ ?_
    exact (Algebra.IsAlgebraic.isAlgebraic (b j)).algHom L.val
  change ∀ᶠ i in l, g⁻¹ * f i ∈ s
  filter_upwards [hb] with i hi
  apply hs
  refine (L.mem_fixingSubgroup_iff _).mpr fun x hx => ?_
  have hfg : ((f i).toAlgHom.comp L.val).toLinearMap = (g.toAlgHom.comp L.val).toLinearMap :=
    b.ext hi
  have hx' : f i x = g x := DFunLike.congr_fun hfg ⟨x, hx⟩
  change g.symm (f i x) = x
  rw [hx', g.symm_apply_apply]
theorem continuous_krull_iff {X : Type*} [TopologicalSpace X]
    {f : X → Gal(E/F)} :
    Continuous f ↔
    ∀ x : E, IsAlgebraic F x → ∀ i, ∀ᶠ j in 𝓝 i, f j x = f i x := by
  rw [continuous_iff_continuousAt]
  simp only [ContinuousAt, tendsto_krull_iff]
  exact ⟨fun h x hx i => h i x hx, fun h i x hx => h x hx i⟩
end Krull
local instance (priority := high) : Algebra ℚ qbar := qbar.algebra'
abbrev GQ := Gal(qbar/ℚ)
def galRes : Gal(ℂ/ℚ) →* GQ :=
  AlgEquiv.restrictNormalHom qbar
@[simp]
theorem coe_galRes (g : Gal(ℂ/ℚ)) (x : qbar) : (galRes g x : ℂ) = g x :=
  AlgEquiv.restrictNormalHom_apply _ _ _
theorem continuous_galRes : Continuous galRes := by
  refine continuous_krull_iff.mpr fun x hx g => ?_
  filter_upwards [eventually_krull_apply_eq (show IsAlgebraic ℚ (x : ℂ) from hx.algHom qbar.val) g]
    with h hh
  apply Subtype.ext
  rwa [coe_galRes, coe_galRes]
variable (K : IntermediateField ℚ ℂ)
def qPart : IntermediateField ℚ qbar := K.comap qbar.val
@[simp]
theorem mem_qPart {x : qbar} : x ∈ qPart K ↔ (x : ℂ) ∈ K := Iff.rfl
def GK : Subgroup GQ := (qPart K).fixingSubgroup
theorem mem_GK {g : GQ} : g ∈ GK K ↔ ∀ x : qbar, (x : ℂ) ∈ K → g x = x :=
  (qPart K).mem_fixingSubgroup_iff _
theorem GK_antitone : Antitone GK := by
  intro S T h g hg
  exact (mem_GK S).mpr fun x hx => (mem_GK T).mp hg x (h hx)
theorem isClosed_GK : IsClosed (GK K : Set GQ) :=
  InfiniteGalois.fixingSubgroup_isClosed (qPart K)
instance compactSpace_GK : CompactSpace (GK K) :=
  isCompact_iff_compactSpace.mp (isClosed_GK K).isCompact
@[simp]
theorem fixedField_GK : fixedField (GK K) = qPart K :=
  InfiniteGalois.fixedField_fixingSubgroup _
theorem forall_GK_apply_eq_iff {x : qbar} :
    (∀ g ∈ GK K, g x = x) ↔ (x : ℂ) ∈ K := by
  rw [← mem_qPart, ← fixedField_GK]
  exact (mem_fixedField_iff ..).symm
@[simp]
theorem qPart_map (L : IntermediateField ℚ qbar) : qPart (L.map qbar.val) = L :=
  IntermediateField.comap_map ..
@[simp]
theorem GK_map (L : IntermediateField ℚ qbar) : GK (L.map qbar.val) = L.fixingSubgroup := by
  rw [GK, qPart_map]
@[simp]
theorem qPart_bot : qPart ⊥ = ⊥ := by
  simpa only [IntermediateField.map_bot] using qPart_map ⊥
@[simp]
theorem GK_bot : GK ⊥ = ⊤ := by simp [GK]
@[simp]
theorem qPart_qbar : qPart qbar = ⊤ := by
  exact top_unique (fun x _ => x.prop)
@[simp]
theorem GK_qbar : GK qbar = ⊥ := by simp [GK]
section Instances
variable {L M : Type*} [Field L] [CharZero L] [Field M] [CharZero M]
  (S T : IntermediateField ℚ L) [NumberField S] [NumberField T]
instance numberField_bot : NumberField (⊥ : IntermediateField ℚ L) :=
  NumberField.of_module_finite ℚ _
instance numberField_sup : NumberField ↥(S ⊔ T) :=
  NumberField.of_module_finite ℚ _
instance numberField_map (i : L →ₐ[ℚ] M) : NumberField (S.map i) :=
  NumberField.of_ringEquiv _ _ (S.equivMap i).toRingEquiv
end Instances
section Finite
variable [NumberField K]
theorem nf_le_qbar : K ≤ qbar := le_algebraicClosure ℚ ℂ K
def inclQbar : K →ₐ[ℚ] qbar := inclusion (nf_le_qbar K)
@[simp]
theorem coe_inclQbar (x : K) : (inclQbar K x : ℂ) = x := rfl
theorem inclQbar_injective : Function.Injective (inclQbar K) := (inclQbar K).injective
def equivQPart : K ≃ₐ[ℚ] qPart K where
  __ := (inclQbar K).codRestrict (qPart K).toSubalgebra (fun x => x.prop)
  invFun x := ⟨x.1.1, x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp]
theorem coe_equivQPart (x : K) : (equivQPart K x : qbar) = inclQbar K x := rfl
instance numberField_qPart : NumberField (qPart K) :=
  NumberField.of_ringEquiv _ _ (equivQPart K).toRingEquiv
theorem isOpen_GK : IsOpen (GK K : Set GQ) := fixingSubgroup_isOpen _
theorem index_GK : (GK K).index = Module.finrank ℚ K :=
  ((equivQPart K).toLinearEquiv.finrank_eq.trans
    (IntermediateField.finrank_eq_fixingSubgroup_index qbar (qPart K))).symm
instance finiteIndex_GK : (GK K).FiniteIndex where
  index_ne_zero := by rw [index_GK]; exact Module.finrank_pos.ne'
theorem normal_GK_iff : (GK K).Normal ↔ IsGalois ℚ K :=
  (InfiniteGalois.normal_iff_isGalois (qPart K)).trans (equivQPart K).transfer_galois.symm
instance normal_GK [IsGalois ℚ K] : (GK K).Normal := (normal_GK_iff K).mpr inferInstance
theorem mem_GK_iff_incl {g : GQ} :
    g ∈ GK K ↔ ∀ x, g (inclQbar K x) = inclQbar K x := by
  rw [mem_GK]
  exact ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x, hx⟩⟩
@[simp]
theorem apply_inclQbar (g : GK K) (x : K) : (g : GQ) (inclQbar K x) = inclQbar K x :=
  (mem_GK_iff_incl K).mp g.prop x
theorem galRes_mem_GK {g : Gal(ℂ/ℚ)} :
    galRes g ∈ GK K ↔ ∀ x ∈ K, g x = x := by
  simp_rw [mem_GK_iff_incl, Subtype.ext_iff, coe_galRes, coe_inclQbar]
  exact Subtype.forall
theorem comap_galRes_GK : (GK K).comap galRes = K.fixingSubgroup := by
  ext g
  rw [Subgroup.mem_comap, galRes_mem_GK, K.mem_fixingSubgroup_iff]
variable (L : IntermediateField ℚ ℂ) [NumberField L]
omit [NumberField K] in
theorem GK_le_iff : GK K ≤ GK L ↔ L ≤ K := by
  refine ⟨fun h x hx => ?_, fun h => GK_antitone h⟩
  exact (forall_GK_apply_eq_iff K (x := inclQbar L ⟨x, hx⟩)).mp fun _ hg =>
    (mem_GK_iff_incl L).mp (h hg) _
@[simp]
theorem map_qPart : (qPart K).map qbar.val = K := by
  ext x
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
    fun hx => ⟨inclQbar K ⟨x, hx⟩, hx, rfl⟩⟩
theorem qPart_sup : qPart (K ⊔ L) = qPart K ⊔ qPart L := by
  conv_lhs => rw [← map_qPart K, ← map_qPart L]
  rw [← IntermediateField.map_sup, qPart_map]
theorem GK_sup : GK (K ⊔ L) = GK K ⊓ GK L := by
  unfold GK
  rw [qPart_sup, fixingSubgroup_sup]
end Finite
theorem exists_galois_GK_subset [NumberField K] {s : Set GQ} (hs : s ∈ 𝓝 (1 : GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧ K ≤ L ∧
      (GK L : Set GQ) ⊆ s := by
  obtain ⟨L, hL, hLn, hLs⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ qbar _).mp
    (inter_mem hs ((isOpen_GK K).mem_nhds (GK K).one_mem))
  have hnf : NumberField L := NumberField.of_module_finite ℚ _
  letI : Normal ℚ L := hLn
  have his : IsGalois ℚ L := ⟨⟩
  have hex : (GK (L.map qbar.val) : Set GQ) ⊆ s ∩ (GK K : Set GQ) := by
    rw [GK_map]
    exact hLs
  exact ⟨L.map qbar.val, NumberField.of_ringEquiv _ _ (L.equivMap qbar.val).toRingEquiv, @IsGalois.of_algEquiv _ _ _ _ _ _ _ _ his (L.equivMap qbar.val),
    (GK_le_iff _ _).mp (hex.trans Set.inter_subset_right), hex.trans Set.inter_subset_left⟩
theorem exists_GK_eq (U : Subgroup GQ) (h : IsOpen (U : Set GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ GK L = U := by
  let L := fixedField U
  have he : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen h⟩
  have hf : FiniteDimensional ℚ L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [he]; exact h)
  have : NumberField L := NumberField.of_module_finite ℚ _
  exact ⟨L.map qbar.val, NumberField.of_ringEquiv _ _ (L.equivMap qbar.val).toRingEquiv, (GK_map L).trans he⟩
theorem exists_galois_GK_subset' [NumberField K] {s : Set (GK K)} (hs : s ∈ 𝓝 1) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧
      ∃ h : K ≤ L, ∀ g : GK L, Subgroup.inclusion (GK_antitone h) g ∈ s := by
  rw [nhds_subtype] at hs
  obtain ⟨t, ht, hts⟩ := hs
  obtain ⟨L, hL, hG, hK, hLt⟩ := exists_galois_GK_subset K ht
  exact ⟨L, hL, hG, hK, fun g => hts (hLt g.prop)⟩
section Restrict
variable [NumberField K] [Normal ℚ K]
def restrictK : GQ →* Gal(K/ℚ) :=
  letI := (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormalHom K
@[simp]
theorem inclQbar_restrictK (g : GQ) (x : K) :
    inclQbar K (restrictK K g x) = g (inclQbar K x) :=
  letI := (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormal_commutes g K x
@[simp]
theorem coe_restrictK (g : GQ) (x : K) :
    (restrictK K g x : ℂ) = g (inclQbar K x) :=
  congrArg Subtype.val (inclQbar_restrictK K g x)
theorem restrictK_surjective : Function.Surjective (restrictK K) :=
  letI := (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormalHom_surjective _
@[simp]
theorem ker_restrictK : (restrictK K).ker = GK K := by
  ext g
  rw [MonoidHom.mem_ker, mem_GK_iff_incl, AlgEquiv.ext_iff]
  simp_rw [← inclQbar_restrictK, (inclQbar_injective K).eq_iff]
  rfl
theorem continuous_restrictK : Continuous (restrictK K) := by
  refine continuous_krull_iff.mpr fun x hx g => ?_
  filter_upwards [eventually_krull_apply_eq (hx.algHom (inclQbar K)) g] with h hh
  apply inclQbar_injective K
  rwa [inclQbar_restrictK, inclQbar_restrictK]
end Restrict
end OAI.NumberTheory.Transcendence
end
end
end
section
section
section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open Filter IsLocalRing
open scoped Topology
variable (p : ℕ) [Fact p.Prime]
abbrev GQp := Gal(Qpbar p/ℚ_[p])
section Spectral
variable {K L M : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [NormedAlgebra K L] [NormedField M] [NormedAlgebra K M]
theorem norm_eq_spectralNorm {x : L} (hx : IsAlgebraic K x) :
    ‖x‖ = spectralNorm K L x := by
  let E := IntermediateField.adjoin K {x}
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  exact (NormedAlgebra.norm_eq_spectralNorm K y).trans (spectralNorm.eq_of_tower y)
theorem norm_algHom_of_isAlgebraic (f : L →ₐ[K] M) {x : L} (hx : IsAlgebraic K x) :
    ‖f x‖ = ‖x‖ := by
  rw [norm_eq_spectralNorm hx, norm_eq_spectralNorm (hx.algHom f)]
  rw [spectralNorm, spectralNorm, minpoly.algHom_eq f f.injective]
theorem isometry_algHom [Algebra.IsAlgebraic K L] (f : L →ₐ[K] M) : Isometry f :=
  AddMonoidHomClass.isometry_of_norm f fun x =>
    norm_algHom_of_isAlgebraic f (Algebra.IsAlgebraic.isAlgebraic x)
scoped instance [Algebra.IsAlgebraic K L] : IsIsometricSMul Gal(L/K) L :=
  ⟨fun g => isometry_algHom g.toAlgHom⟩
end Spectral
section Completion
open UniformSpace Completion
theorem continuousSMul_of_denseRange {G X I : Type*} [TopologicalSpace G]
    [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X]
    {f : I → X} (hd : DenseRange f)
    (hc : ∀ i, Continuous (fun g : G => g • f i)) :
    ContinuousSMul G X := by
  refine ⟨continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨i, hi⟩ := hd.exists_dist_lt x.2 (show 0 < ε / 3 by positivity)
  filter_upwards [
    Metric.tendsto_nhds.mp (((hc i).comp continuous_fst).tendsto x) (ε / 3) (by positivity),
    (continuous_snd.tendsto x).eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hi))]
    with y hy hy'
  apply (dist_triangle4 _ (y.1 • f i) (x.1 • f i) _).trans_lt
  rw [(isometry_smul X y.1).dist_eq, (isometry_smul X x.1).dist_eq, dist_comm (f i)]
  exact (add_lt_add (add_lt_add hy' hy) hi).trans_le (by linarith)
variable (G X : Type*)
scoped instance [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X] :
    IsIsometricSMul G (Completion X) :=
  ⟨fun g => (isometry_smul X g).completion_map⟩
scoped instance [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X]
    [TopologicalSpace G] [ContinuousSMul G X] : ContinuousSMul G (Completion X) := by
  refine continuousSMul_of_denseRange denseRange_coe fun x => ?_
  let : UniformContinuousConstSMul G X :=
    ⟨fun g => (isometry_smul X g).uniformContinuous⟩
  simp_rw [← coe_smul]
  exact (continuous_coe X).comp (continuous_id'.smul continuous_const)
scoped instance [Monoid G] [NormedRing X] [MulSemiringAction G X]
    [UniformContinuousConstSMul G X] :
    MulSemiringAction G (Completion X) where
  smul_one g := by rw [← coe_one, ← coe_smul, smul_one]
  smul_mul g x y := by
    refine induction_on₂ x y ?_ (fun x y => ?_)
    · exact isClosed_eq ((continuous_fst.mul continuous_snd).const_smul g)
        ((continuous_fst.const_smul g).mul (continuous_snd.const_smul g))
    rw [← coe_mul, ← coe_smul, smul_mul', coe_mul, coe_smul, coe_smul]
end Completion
section
variable (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L]
scoped instance : UniformContinuousConstSMul Gal(L/K) L :=
  ⟨fun g => (isometry_smul L g).uniformContinuous⟩
scoped instance : ContinuousSMul Gal(L/K) L :=
  continuousSMul_of_denseRange (f := id) (denseRange_id) fun x =>
    continuous_iff_continuousAt.mpr fun g =>
      tendsto_const_nhds.congr'
        (EventuallyEq.symm (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) g))
theorem norm_gal_apply (g : Gal(L/K)) (x : L) : ‖g x‖ = ‖x‖ :=
  (isometry_smul L g).norm_map_of_map_zero (smul_zero g) x
end
variable {p}
@[simp]
theorem norm_gqp_apply (g : GQp p) (x : Qpbar p) : ‖g x‖ = ‖x‖ :=
  norm_gal_apply _ _ g x
theorem norm_smul_cp (g : GQp p) (x : ℂ_[p]) : ‖g • x‖ = ‖x‖ :=
  (isometry_smul ℂ_[p] g).norm_map_of_map_zero (smul_zero g) x
@[simp]
theorem coe_gqp_apply (g : GQp p) (x : Qpbar p) :
    (g x : ℂ_[p]) = g • (x : ℂ_[p]) :=
  UniformSpace.Completion.coe_smul g x
@[simp]
theorem algebraMap_gqp_apply (g : GQp p) (x : Qpbar p) :
    algebraMap (Qpbar p) ℂ_[p] (g x) = g • algebraMap (Qpbar p) ℂ_[p] x :=
  coe_gqp_apply ..
scoped instance {G X : Type*} [Group G] [PseudoEMetricSpace X] [SMul G X] [IsIsometricSMul G X]
    (H : Subgroup G) : IsIsometricSMul H X :=
  ⟨fun g => isometry_smul X (g : G)⟩
section Integers
variable {G K : Type*} [Group G] [NormedField K] [IsUltrametricDist K]
  [MulSemiringAction G K] [IsIsometricSMul G K]
scoped instance : MulSemiringAction G (integers K) where
  smul g x := ⟨g • x.1,
    ((isometry_smul K g).norm_map_of_map_zero (smul_zero g) x.val).le.trans (norm_coe_le_one x)⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g x y := Subtype.ext (smul_mul' g x.val y.val)
theorem coe_action (g : G) (x : integers K) :
    (↑(g • x) : K) = g • (x : K) := rfl
scoped instance : IsIsometricSMul G (integers K) :=
  ⟨fun g x y => isometry_smul K g x.val y.val⟩
scoped instance [TopologicalSpace G] [ContinuousSMul G K] : ContinuousSMul G (integers K) :=
  Topology.IsInducing.subtypeVal.continuousSMul (Y := integers K) continuous_id (fun {_ _} => rfl)
scoped instance {R : Type*} [NormedField R] [IsUltrametricDist R] [NormedAlgebra R K]
    [SMulCommClass G R K] : SMulCommClass G (integers R) (integers K) :=
  ⟨fun g r x => Subtype.ext (smul_comm g r.val x.val)⟩
scoped instance [NormedAlgebra ℚ_[p] K] [SMulCommClass G ℚ_[p] K] :
    SMulCommClass G ℤ_[p] (integers K) :=
  ⟨fun g r x => Subtype.ext (smul_comm g (r : ℚ_[p]) x.val)⟩
theorem eventually_smul_res [TopologicalSpace G] [ContinuousSMul G K] (g : G) (x : res K) :
    ∀ᶠ h in 𝓝 g, h • x = g • x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  filter_upwards [
    Metric.tendsto_nhds.mp ((continuous_id.smul (continuous_const (y := x))).tendsto g) 1
      zero_lt_one]
    with h hh
  rw [← ResidueField.residue_smul, ← ResidueField.residue_smul, residue_eq_iff_norm,
    ← dist_eq_norm]
  exact hh
end Integers
variable (p) in
def inertia : Subgroup (GQp p) :=
  (MulAction.toPermHom (GQp p) (res (Qpbar p))).ker
theorem mem_inertia {g : GQp p} :
    g ∈ inertia p ↔ ∀ x : res (Qpbar p), g • x = x := by
  rw [inertia, MonoidHom.mem_ker, Equiv.ext_iff]
  rfl
instance : (inertia p).Normal := by unfold inertia; infer_instance
def IsGeoFrob (g : GQp p) (q : ℕ) : Prop :=
  ∀ x : Qpbar p, ‖x‖ ≤ 1 → ‖g x ^ q - x‖ < 1
variable {g h : GQp p} {q r : ℕ}
theorem isGeoFrob_iff_res :
    IsGeoFrob g q ↔ ∀ x : res (Qpbar p), (g • x) ^ q = x := by
  rw [residue_surjective.forall]
  simp_rw [← ResidueField.residue_smul, ← map_pow, residue_eq_iff_norm]
  exact ⟨fun h x => h x x.prop, fun h x hx => h ⟨x, hx⟩⟩
@[simp]
theorem isGeoFrob_one : IsGeoFrob g 1 ↔ g ∈ inertia p := by
  simp [isGeoFrob_iff_res, mem_inertia]
theorem mem_inertia_iff_norm :
    g ∈ inertia p ↔ ∀ x : Qpbar p, ‖x‖ ≤ 1 → ‖g x - x‖ < 1 := by
  rw [← isGeoFrob_one, IsGeoFrob]
  simp
theorem isClosed_setOf_isGeoFrob (p : ℕ) [Fact p.Prime] (q : ℕ) :
    IsClosed {g : GQp p | IsGeoFrob g q} := by
  refine isClosed_iff_frequently.mpr fun g hg => isGeoFrob_iff_res.mpr fun x => ?_
  obtain ⟨h, hh, he⟩ := (hg.and_eventually (eventually_smul_res g x)).exists
  rw [← he]
  exact isGeoFrob_iff_res.mp hh x
variable (p) in
theorem isClosed_inertia : IsClosed (inertia p : Set (GQp p)) := by
  simpa using isClosed_setOf_isGeoFrob p 1
namespace IsGeoFrob
theorem res_eq (hg : IsGeoFrob g q) (x : res (Qpbar p)) :
    (g • x) ^ q = x := isGeoFrob_iff_res.mp hg x
theorem inv_res (hg : IsGeoFrob g q) (x : res (Qpbar p)) :
    g⁻¹ • x = x ^ q := by simpa using (hg.res_eq (g⁻¹ • x)).symm
theorem mul (hg : IsGeoFrob g q) (hh : IsGeoFrob h r) :
    IsGeoFrob (g * h) (q * r) :=
  isGeoFrob_iff_res.mpr fun x => by rw [mul_smul, pow_mul, hg.res_eq, hh.res_eq]
theorem pow (hg : IsGeoFrob g q) (n : ℕ) :
    IsGeoFrob (g ^ n) (q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hg
theorem conj (hg : IsGeoFrob g q) (h : GQp p) :
    IsGeoFrob (h * g * h⁻¹) q :=
  isGeoFrob_iff_res.mpr fun x => by
    rw [mul_smul, mul_smul, ← smul_pow', hg.res_eq, smul_inv_smul]
theorem inv_mul_mem_inertia (hg : IsGeoFrob g q) (hh : IsGeoFrob h q) :
    g⁻¹ * h ∈ inertia p :=
  mem_inertia.mpr fun x => by rw [mul_smul, hg.inv_res, hh.res_eq]
theorem mul_inertia (hg : IsGeoFrob g q) (hh : h ∈ inertia p) :
    IsGeoFrob (g * h) q := by simpa using hg.mul (isGeoFrob_one.mpr hh)
end IsGeoFrob
section Completed
variable (F : IntermediateField ℚ_[p] (Qpbar p))
def completed : IntermediateField ℚ_[p] ℂ_[p] :=
  let S := (IsScalarTower.toAlgHom ℚ_[p] F ℂ_[p]).fieldRange
  let T := S.toSubfield.topologicalClosure
  { T with
    algebraMap_mem' := fun x => S.toSubfield.le_topologicalClosure (S.algebraMap_mem x)
    inv_mem' := fun _ hx => T.inv_mem hx }
theorem coe_completed :
    (completed F : Set ℂ_[p]) = closure (Set.range (algebraMap F ℂ_[p])) := rfl
theorem algebraMap_mem_completed (x : F) : algebraMap F ℂ_[p] x ∈ completed F :=
  subset_closure (Set.mem_range_self x)
theorem isClosed_completed : IsClosed (completed F : Set ℂ_[p]) := by
  rw [coe_completed]
  exact isClosed_closure
instance : CompleteSpace (completed F) :=
  letI := isClosed_completed F
  IsClosed.completeSpace_coe
scoped instance : NormedAlgebra F (completed F) where
  algebraMap := (algebraMap F ℂ_[p]).codRestrict (completed F) (algebraMap_mem_completed F)
  smul x y := ⟨x • y.1, by
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem_completed F x) y.prop⟩
  smul_def' x y := Subtype.ext (Algebra.smul_def x y.1)
  commutes' _ _ := mul_comm ..
  norm_smul_le x y := norm_smul_le x y.1
scoped instance : IsScalarTower F (completed F) ℂ_[p] :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
@[simp]
theorem coe_algebraMap_completed (x : F) :
    (algebraMap F (completed F) x : ℂ_[p]) = algebraMap F ℂ_[p] x := rfl
theorem denseRange_completed : DenseRange (algebraMap F (completed F)) := by
  intro x
  rw [closure_subtype, ← Set.range_comp]
  exact x.prop
end Completed
section Action
variable {L : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L]
  [MulSemiringAction (GQp p) L] (F : IntermediateField ℚ_[p] L)
  [IsInvariantSubfield (GQp p) F.toSubfield]
scoped instance : MulSemiringAction (GQp p) F :=
  IsInvariantSubfield.toMulSemiringAction (GQp p) F.toSubfield
theorem coe_smul_gqp (g : GQp p) (x : F) : (↑(g • x) : L) = g • (x : L) := rfl
scoped instance [IsIsometricSMul (GQp p) L] : IsIsometricSMul (GQp p) F :=
  ⟨fun g x y => isometry_smul L g x.1 y.1⟩
scoped instance [ContinuousSMul (GQp p) L] : ContinuousSMul (GQp p) F :=
  Topology.IsInducing.subtypeVal.continuousSMul (Y := F) continuous_id (fun {_ _} => rfl)
scoped instance [SMulCommClass (GQp p) ℚ_[p] L] : SMulCommClass (GQp p) ℚ_[p] F :=
  ⟨fun g r x => Subtype.ext (smul_comm g r x.1)⟩
scoped instance [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]
    [SMulCommClass (GQp p) ℤ_[p] L] : SMulCommClass (GQp p) ℤ_[p] F :=
  ⟨fun g r x => Subtype.ext (smul_comm g r x.1)⟩
end Action
section
variable (F : IntermediateField ℚ_[p] (Qpbar p))
scoped instance [Normal ℚ_[p] F] : IsInvariantSubfield (GQp p) F.toSubfield where
  smul_mem g x hx := by
    change g (algebraMap F (Qpbar p) ⟨x, hx⟩) ∈ F
    rw [← AlgEquiv.restrictNormal_commutes]
    exact Subtype.property _
variable [IsInvariantSubfield (GQp p) F.toSubfield]
theorem algebraMap_cp_smul (x : F) (g : GQp p) :
    algebraMap F ℂ_[p] (g • x) = g • algebraMap F ℂ_[p] x :=
  algebraMap_gqp_apply g x
scoped instance : IsInvariantSubfield (GQp p) (completed F).toSubfield where
  smul_mem g := by
    have h : Set.MapsTo (g • ·) (Set.range (algebraMap F ℂ_[p])) (Set.range (algebraMap F ℂ_[p])) :=
      by rintro _ ⟨x, rfl⟩; exact ⟨g • x, algebraMap_cp_smul F x g⟩
    exact h.closure (continuous_const_smul g)
theorem algebraMap_completed_smul (x : F) (g : GQp p) :
    algebraMap F (completed F) (g • x) = g • algebraMap F (completed F) x :=
  Subtype.ext (algebraMap_cp_smul F x g)
end
open IntermediateField
variable (p)
def unram : IntermediateField ℚ_[p] (Qpbar p) :=
  fixedField (inertia p)
theorem mem_unram {x : Qpbar p} :
    x ∈ unram p ↔ ∀ g ∈ inertia p, g x = x :=
  mem_fixedField_iff ..
@[simp]
theorem fixingSubgroup_unram : (unram p).fixingSubgroup = inertia p :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨_, isClosed_inertia p⟩
instance : IsGalois ℚ_[p] (unram p) :=
  (InfiniteGalois.normal_iff_isGalois _).mp (by rw [fixingSubgroup_unram]; infer_instance)
abbrev completedUnram := completed (unram p)
theorem cyclotomicCharacter_eq {K L : Type*} [Field K] [Field L]
    [∀ i, HasEnoughRootsOfUnity K (p ^ i)]
    [∀ i, HasEnoughRootsOfUnity L (p ^ i)]
    (ι : K →+* L) (g : K ≃+* K) (h : L ≃+* L) (H : ∀ x, ι (g x) = h (ι x)) :
    cyclotomicCharacter K p g = cyclotomicCharacter L p h := by
  refine Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ZMod.val_injective _ ?_)
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (p ^ n)
  have hy := hx.map_of_injective ι.injective
  apply hy.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← cyclotomicCharacter.spec _ _ _ hy.pow_eq_one, ← map_pow,
    ← cyclotomicCharacter.spec _ _ _ hx.pow_eq_one, H]
def cyc : GQp p →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (Qpbar p) p).comp (MulSemiringAction.toRingAut _ _)
theorem continuous_cyc : Continuous (cyc p) :=
  cyclotomicCharacter.continuous ..
variable {p} in
theorem cyc_spec (g : GQp p) {n : ℕ} {x : Qpbar p} (hx : x ^ p ^ n = 1) :
    g x = x ^ (PadicInt.toZModPow n (cyc p g).val).val :=
  cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ _ g) _ hx
variable {p} in
theorem cyc_cp (g : GQp p) :
    cyc p g = cyclotomicCharacter ℂ_[p] p (MulSemiringAction.toRingAut _ _ g) :=
  cyclotomicCharacter_eq p (algebraMap (Qpbar p) ℂ_[p]) (MulSemiringAction.toRingAut _ _ g)
    _ (algebraMap_gqp_apply g)
variable {p} in
theorem cyc_spec_cp (g : GQp p) {n : ℕ} {x : ℂ_[p]} (hx : x ^ p ^ n = 1) :
    g • x = x ^ (PadicInt.toZModPow n (cyc p g).val).val := by
  rw [cyc_cp]
  exact cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ _ g) _ hx
end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end
section
section
section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open Filter IsLocalRing
open scoped Topology
section Adic
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {I : Ideal (integers K)} {x : integers K}
theorem coe_span_eq_closedBall (x : integers K) :
    (Ideal.span {x} : Set (integers K)) = Metric.closedBall 0 ‖x‖ := by
  ext y
  rw [SetLike.mem_coe, mem_span_iff_norm_le, Metric.mem_closedBall, dist_zero_right]
theorem isOpen_ideal (hI : I ≠ ⊥) : IsOpen (I : Set (integers K)) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine I.toAddSubgroup.isOpen_of_mem_nhds
    (mem_of_superset (Metric.closedBall_mem_nhds 0 (norm_pos_iff.mpr hx0)) ?_)
  rw [← coe_span_eq_closedBall]
  exact (Ideal.span_singleton_le_iff_mem ..).mpr hx
theorem isClosed_ideal (I : Ideal (integers K)) : IsClosed (I : Set (integers K)) := by
  obtain rfl | h := eq_or_ne I ⊥
  · exact isClosed_singleton
  · exact I.toAddSubgroup.isClosed_of_isOpen (isOpen_ideal h)
theorem isAdic_of_le_span (hI : I ≠ ⊥) (hx : ‖x‖ < 1) (h : I ≤ Ideal.span {x}) :
    IsAdic I := by
  refine isAdic_iff.mpr ⟨fun n => isOpen_ideal (pow_ne_zero n hI), fun s hs => ?_⟩
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hx
  refine ⟨n, Set.Subset.trans (Ideal.pow_right_mono h n) ?_⟩
  rw [Ideal.span_singleton_pow, coe_span_eq_closedBall, norm_pow]
  exact (Metric.closedBall_subset_closedBall hn.le).trans hs
theorem isAdic_span (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    IsAdic (Ideal.span {x}) :=
  isAdic_of_le_span (by simpa using hx0) hx le_rfl
theorem isAdic_maximalIdeal [IsDiscreteValuationRing (integers K)] :
    IsAdic (maximalIdeal (integers K)) := by
  obtain ⟨x, hx⟩ := (inferInstance : (maximalIdeal (integers K)).IsPrincipal).principal
  exact isAdic_of_le_span (IsDiscreteValuationRing.not_a_field _)
    (mem_maximalIdeal_iff_norm.mp ((Ideal.span_singleton_le_iff_mem ..).mp hx.ge)) hx.le
variable [CompleteSpace K]
theorem isAdicComplete_of_le_span (hx : ‖x‖ < 1) (h : I ≤ Ideal.span {x}) :
    IsAdicComplete I (integers K) := by
  obtain rfl | hI := eq_or_ne I ⊥
  · infer_instance
  · exact (isAdic_of_le_span hI hx h).isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩
theorem isAdicComplete_span (hx : ‖x‖ < 1) :
    IsAdicComplete (Ideal.span {x}) (integers K) :=
  isAdicComplete_of_le_span hx le_rfl
instance [IsDiscreteValuationRing (integers K)] :
    IsAdicComplete (maximalIdeal (integers K)) (integers K) :=
  isAdic_maximalIdeal.isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩
theorem henselianRing (hI : I ≠ ⊤) : HenselianRing (integers K) I := by
  have him := le_maximalIdeal hI
  have hj : I ≤ Ideal.jacobson ⊥ := him.trans (jacobson_eq_maximalIdeal _ bot_ne_top).ge
  refine ⟨hj, fun f hf a ha hu => ?_⟩
  have : IsAdicComplete (Ideal.span {f.eval a}) (integers K) :=
    isAdicComplete_span (mem_maximalIdeal_iff_norm.mp (him ha))
  have hl := isLocalHom_of_le_jacobson_bot I hj
  obtain ⟨x, hx, hx'⟩ := HenselianRing.is_henselian f hf a
    (Ideal.mem_span_singleton_self _) ((IsUnit.of_map (Ideal.Quotient.mk I) _ hu).map _)
  exact ⟨x, hx, ((Ideal.span_singleton_le_iff_mem ..).mpr ha) hx'⟩
instance : HenselianLocalRing (integers K) where
  is_henselian f hf a ha hu :=
    have := henselianRing (I := maximalIdeal (integers K)) (maximalIdeal.isMaximal _).ne_top
    HenselianRing.is_henselian f hf a ha (hu.map _)
end Adic
variable (p : ℕ) [Fact p.Prime]
section Padic
variable (K : Type*) [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
theorem isAdic_p :
    IsAdic (Ideal.span {(p : integers K)}) :=
  have hp := (Fact.out : p.Prime).pos
  isAdic_span (norm_ne_zero_iff.mp (by rw [norm_p_integers]; positivity))
    (norm_p_integers_lt_one p K)
instance : IsHausdorff (Ideal.span {(p : integers K)}) (integers K) :=
  (isAdic_p p K).isHausdorff_iff.mpr inferInstance
instance : IsHausdorff (maximalIdeal ℤ_[p]) (integers K) := by
  rw [← IsHausdorff.map_algebraMap_iff (S := integers K),
    PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  infer_instance
variable [CompleteSpace K]
instance : IsAdicComplete (Ideal.span {(p : integers K)}) (integers K) :=
  isAdicComplete_span (norm_p_integers_lt_one p K)
instance : IsAdicComplete (maximalIdeal ℤ_[p]) (integers K) := by
  rw [← IsAdicComplete.map_algebraMap_iff (S := integers K),
    PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  infer_instance
instance : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) (integers K) := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  infer_instance
end Padic
section Integral
variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
open Polynomial
theorem isIntegral_iff_norm_le {x : L} (hx : IsAlgebraic K x) :
    IsIntegral (integers K) x ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun h => valuation_integers.mem_of_integral (h.tower_top), fun h => ?_⟩
  have hm := minpoly.monic hx.isIntegral
  rw [norm_eq_spectralNorm hx, spectralNorm, spectralValue_le_one_iff hm] at h
  have hl : minpoly K x ∈ lifts (algebraMap (integers K) K) := by
    rw [lifts_iff_coeff_lifts]
    exact fun i => ⟨⟨_, h i⟩, rfl⟩
  obtain ⟨f, hf, -, hfm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  exact ⟨f, hfm, by rw [← aeval_def, ← aeval_map_algebraMap K, hf, minpoly.aeval]⟩
instance [Algebra.IsAlgebraic K L] :
    IsIntegralClosure (integers L) (integers K) L where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := by
    rw [isIntegral_iff_norm_le (Algebra.IsAlgebraic.isAlgebraic x)]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.prop⟩
scoped instance [Algebra.IsAlgebraic K L] :
    Algebra.IsIntegral (integers K) (integers L) :=
  IsIntegralClosure.isIntegral_algebra _ L
scoped instance [IsNoetherianRing (integers K)] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] :
    Module.Finite (integers K) (integers L) :=
  IsIntegralClosure.finite _ K L _
end Integral
section Padic
variable (K : Type*) [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
scoped instance [Algebra.IsAlgebraic ℚ_[p] K] :
    Algebra.IsIntegral ℤ_[p] (integers K) :=
  (inferInstance : Algebra.IsIntegral (integers ℚ_[p]) (integers K))
scoped instance [FiniteDimensional ℚ_[p] K] :
    Module.Finite ℤ_[p] (integers K) :=
  (inferInstance : Module.Finite (integers ℚ_[p]) (integers K))
variable [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]
theorem isIntegral_zp_iff {x : K} (hx : IsAlgebraic ℚ_[p] x) :
    IsIntegral ℤ_[p] x ↔ ‖x‖ ≤ 1 := by
  rw [← isIntegral_iff_norm_le hx]
  unfold IsIntegral
  rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] K]
  rfl
instance [Algebra.IsAlgebraic ℚ_[p] K] :
    IsIntegralClosure (integers K) ℤ_[p] K where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := by
    rw [isIntegral_zp_iff _ _ (Algebra.IsAlgebraic.isAlgebraic x)]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.prop⟩
end Padic
section Orthogonal
variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
  {ι : Type*} {x : ι → integers L}
  (hx : LinearIndependent (res K) (fun i => residue _ (x i)))
include hx
theorem le_norm_sum_of_res (s : Finset ι) (a : ι → K) (i : ι) (hi : i ∈ s) :
    ‖a i‖ ≤ ‖∑ j ∈ s, a j • (x j : L)‖ := by
  classical
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun j => ‖a j‖) ⟨i, hi⟩
  apply (hmax i hi).trans
  by_contra! h
  have hpos := (norm_nonneg _).trans_lt h
  let b (j : ι) : integers K :=
    if h : j ∈ s then ⟨(a k)⁻¹ * a j, by
      rw [mem_integers, norm_mul, norm_inv, inv_mul_le_iff₀ hpos, mul_one]
      exact hmax _ h⟩ else 0
  have hb j (hj : j ∈ s) : (b j : K) = (a k)⁻¹ * a j := by simp [b, hj]
  have hz : residue _ (∑ j ∈ s, b j • x j) = 0 := by
    have eq : algebraMap (integers L) L (∑ j ∈ s, b j • x j) =
        (a k)⁻¹ • (∑ j ∈ s, a j • (x j : L)) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← mul_smul, ← hb j hj]; rfl
    apply residue_eq_zero_iff_norm.mpr
    change ‖algebraMap (integers L) L _‖ < 1
    rwa [eq, norm_smul, norm_inv, inv_mul_lt_iff₀ hpos, mul_one]
  have hz' : (∑ j ∈ s, residue _ (b j) • residue _ (x j)) = 0 := by
    simp only [Algebra.smul_def, ResidueField.algebraMap_residue, ← map_mul, ← map_sum]
    simpa only [Algebra.smul_def] using hz
  have hb1 : b k = 1 := Subtype.ext <| (hb k hk).trans <| inv_mul_cancel₀ (norm_pos_iff.mp hpos)
  have := linearIndependent_iff'.mp hx s (fun j => residue _ (b j)) hz' k hk
  rw [hb1, map_one] at this
  exact one_ne_zero this
theorem linearIndependent_of_res :
    LinearIndependent K (fun i => (x i : L)) := by
  refine linearIndependent_iff'.mpr fun s a h i hi => ?_
  have := le_norm_sum_of_res hx s a i hi
  simpa [h] using this
variable [FiniteDimensional K L]
theorem exists_sum_int_of_res [Fintype ι] (he : Fintype.card ι = Module.finrank K L)
    (y : integers L) :
    ∃ c : ι → integers K, ∑ i, c i • x i = y ∧ ∀ i, ‖c i‖ ≤ ‖y‖ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (he.symm ▸ Module.finrank_pos)
  obtain ⟨a, ha⟩ : ∃ a : ι → K, ∑ i, a i • (x i : L) = (y : L) := by
    rw [← Submodule.mem_span_range_iff_exists_fun,
      (linearIndependent_of_res hx).span_eq_top_of_card_eq_finrank he]
    trivial
  have hn i : ‖a i‖ ≤ ‖y‖ :=
    (le_norm_sum_of_res hx _ a i (Finset.mem_univ i)).trans (by rw [ha]; exact le_rfl)
  refine ⟨fun i => ⟨a i, (hn i).trans (norm_le_one y)⟩, ?_, hn⟩
  apply Subtype.ext
  change algebraMap (integers L) L _ = _
  rw [map_sum]
  exact ha
omit hx
variable (K L)
omit [FiniteDimensional K L] in
private theorem exists_lifted_basis :
    ∃ x : Module.Free.ChooseBasisIndex (res K) (res L) → integers L,
      LinearIndependent (res K) (fun i => residue _ (x i)) := by
  choose x hx using fun i => residue_surjective (Module.Free.chooseBasis (res K) (res L) i)
  exact ⟨x, by simpa only [hx] using (Module.Free.chooseBasis (res K) (res L)).linearIndependent⟩
scoped instance : FiniteDimensional (res K) (res L) := by
  obtain ⟨x, hx⟩ := exists_lifted_basis K L
  have := (linearIndependent_of_res hx).finite
  exact Module.Finite.of_basis (Module.Free.chooseBasis (res K) (res L))
theorem finrank_res_le : Module.finrank (res K) (res L) ≤ Module.finrank K L := by
  obtain ⟨x, hx⟩ := exists_lifted_basis K L
  rw [Module.finrank_eq_card_basis (Module.Free.chooseBasis (res K) (res L))]
  exact (linearIndependent_of_res hx).fintype_card_le_finrank
theorem map_maximalIdeal_of_finrank_res_eq
    (he : Module.finrank (res K) (res L) = Module.finrank K L) :
    (maximalIdeal (integers K)).map (algebraMap (integers K) (integers L)) =
      maximalIdeal (integers L) := by
  apply le_antisymm
  · exact map_maximalIdeal_le _
  · obtain ⟨x, hx⟩ := exists_lifted_basis K L
    rw [Module.finrank_eq_card_basis (Module.Free.chooseBasis (res K) (res L))] at he
    intro y hy
    obtain ⟨c, hc, hn⟩ := exists_sum_int_of_res hx he y
    rw [← hc]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (mem_maximalIdeal_iff_norm.mpr
      ((hn i).trans_lt (mem_maximalIdeal_iff_norm.mp hy))))
end Orthogonal
section Residue
variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L]
open IntermediateField
scoped instance (priority := 100) [NormedAlgebra K L] [Algebra.IsAlgebraic K L] :
    Algebra.IsAlgebraic (res K) (res L) := by
  constructor
  intro x
  obtain ⟨x, rfl⟩ := residue_surjective x
  let E := adjoin K {(x : L)}
  have : FiniteDimensional K E :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (x : L)).isIntegral
  let y : integers E := ⟨⟨x, mem_adjoin_simple_self K (x : L)⟩, x.prop⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := res K) (residue _ y)).algHom
    (IsScalarTower.toAlgHom _ _ (res L))
open Polynomial
theorem splits_of_monic [IsAlgClosed K] {f : Polynomial (integers K)} (hf : f.Monic) :
    f.Splits := by
  let σ := algebraMap (integers K) K
  refine Splits.of_splits_map_of_injective (i := σ) Subtype.val_injective
    (IsAlgClosed.splits _) (fun x hx => ?_)
  have hx' : IsIntegral (integers K) x :=
    ⟨f, hf, (eval_map _ _).symm.trans ((mem_roots (hf.map σ).ne_zero).mp hx)⟩
  exact ⟨⟨x, valuation_integers.mem_of_integral hx'⟩, rfl⟩
instance [IsAlgClosed K] : IsAlgClosed (res K) := by
  refine IsAlgClosed.of_exists_root _ fun f hf hi => ?_
  have hs : f.Splits := by
    obtain ⟨g, rfl, -, hg⟩ := lifts_and_natDegree_eq_and_monic
      (map_surjective _ residue_surjective f) hf
    exact (splits_of_monic hg).map _
  exact hs.exists_eval_eq_zero hi.degree_pos.ne'
theorem exists_lift_of_monic [IsAlgClosed K] {f : Polynomial (integers K)}
    (hf : f.Monic) (x : integers K) (hx : f.eval x ∈ maximalIdeal _) :
    ∃ y, f.eval y = 0 ∧ y - x ∈ maximalIdeal _ := by
  have hr : residue _ x ∈ (f.map (residue _)).roots := by
    rwa [mem_roots (hf.map _).ne_zero, Polynomial.IsRoot, eval_map_apply,
      IsLocalRing.residue_eq_zero_iff]
  rw [(splits_of_monic hf).roots_map_of_ne_zero (hf.map _).ne_zero,
    Multiset.mem_map] at hr
  obtain ⟨y, hy, e⟩ := hr
  exact ⟨y, (mem_roots hf.ne_zero).mp hy,
    (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, e, sub_self])⟩
instance (priority := 100) [IsAlgClosed K] : HenselianLocalRing (integers K) where
  is_henselian _ hf x hx _ := exists_lift_of_monic hf x hx
lemma approximation {f : K →+* L} (hf : Isometry f) (hd : DenseRange f)
    (x : integers L) {ε : ℝ} (hε : 0 < ε) : ∃ y, ‖x - mapInt f hf y‖ < ε := by
  obtain ⟨y, hy⟩ := hd.exists_dist_lt (x : L) (lt_min hε zero_lt_one)
  have hy' : y ∈ integers K := by
    rw [mem_integers, ← hf.norm_map_of_map_zero (map_zero f)]
    rw [← dist_zero_left]
    apply (IsUltrametricDist.dist_triangle_max _ (x : L) _).trans
    rw [dist_zero_left]
    exact max_le x.prop (lt_min_iff.mp hy).2.le
  exact ⟨⟨y, hy'⟩, (by rw [← dist_eq_norm]; exact (lt_min_iff.mp hy).1)⟩
lemma denseRange_mapInt {f : K →+* L} (hf : Isometry f) (hd : DenseRange f) :
    DenseRange (mapInt f hf) := by
  simpa only [Metric.denseRange_iff, dist_eq_norm] using approximation hf hd
lemma surjective_mapRes {f : K →+* L} (hf : Isometry f) (hd : DenseRange f) :
    Function.Surjective (mapRes f hf) := by
  intro x
  obtain ⟨x, rfl⟩ := residue_surjective x
  obtain ⟨y, hy⟩ := approximation hf hd x zero_lt_one
  exact ⟨residue _ y, (residue_eq_iff_norm.mpr hy).symm⟩
variable [NormedAlgebra K L]
lemma surjective_algebraMap_res (hd : DenseRange (algebraMap K L)) :
    Function.Surjective (algebraMap (res K) (res L)) := by
  rw [← mapRes_algebraMap]
  exact surjective_mapRes _ hd
lemma denseRange_algebraMap_int (hd : DenseRange (algebraMap K L)) :
    DenseRange (algebraMap (integers K) (integers L)) :=
  denseRange_mapInt (algebraMap_isometry K L) hd
omit [IsUltrametricDist K] in
lemma exists_norm_eq (hd : DenseRange (algebraMap K L)) (x : L) :
    ∃ y : K, ‖y‖ = ‖x‖ := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  obtain ⟨y, hy⟩ := hd.exists_dist_lt x (norm_pos_iff.mpr hx)
  exact ⟨y, by
    rw [← dist_zero_left x] at hy ⊢
    rw [← norm_algebraMap' L, ← dist_zero_left,
      IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ hy.ne', max_eq_left hy.le]⟩
end Residue
section Discrete
open IsDiscreteValuationRing
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
theorem dvr_of_maximalIdeal {π : integers K}
    (hπ : π ≠ 0) (hm : maximalIdeal (integers K) = Ideal.span {π}) :
    IsDiscreteValuationRing (integers K) := by
  refine ofHasUnitMulPowIrreducibleFactorization
    ⟨π, irreducible_of_span_eq_maximalIdeal _ hπ hm, fun {x} hx => ?_⟩
  have hlt : ‖π‖ < 1 := mem_maximalIdeal_iff_norm.mp (hm.symm ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx) hlt
  have hf : FiniteMultiplicity π x := by
    refine ⟨n, fun h => ?_⟩
    have hd := dvd_trans (pow_dvd_pow π (Nat.le_succ n)) h
    rw [dvd_iff_norm_le, norm_pow] at hd
    exact hn.not_ge hd
  obtain ⟨c, hc, hnd⟩ := hf.exists_eq_pow_mul_and_not_dvd
  have hu : IsUnit c := by
    rwa [← notMem_maximalIdeal, hm, Ideal.mem_span_singleton]
  exact ⟨_, hu.unit, hc.symm⟩
theorem exists_norm_zpow [IsDiscreteValuationRing (integers K)] {π : integers K}
    (hπ : Irreducible π) {x : K} (hx : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n := by
  obtain ⟨n, u, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible hπ hx
  refine ⟨n, ?_⟩
  change ‖(↑(u : integers K) : K) * (π : K) ^ n‖ = _
  rw [norm_mul, norm_coe_unit, one_mul, norm_zpow]
  rfl
end Discrete
def UnramNorm (p : ℕ) (K : Type*) [NormedField K] : Prop :=
  ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = (p : ℝ) ^ n
section UnramNorm
variable {p} {K L : Type*} [NormedField K] [NormedField L]
omit [Fact p.Prime] in
theorem UnramNorm.of_extension [NormedAlgebra K L] (h : UnramNorm p L) :
    UnramNorm p K := by
  intro x hx
  rw [← norm_algebraMap' L]
  exact h _ ((map_ne_zero _).mpr hx)
omit [Fact p.Prime] in
theorem UnramNorm.of_dense [NormedAlgebra K L] [IsUltrametricDist L]
    (h : UnramNorm p K) (hd : DenseRange (algebraMap K L)) :
    UnramNorm p L := by
  intro x hx
  obtain ⟨y, hy⟩ := exists_norm_eq hd x
  rw [← hy]
  exact h y (norm_ne_zero_iff.mp (hy.trans_ne (norm_ne_zero_iff.mpr hx)))
variable [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
variable (p K) in
theorem p_int_ne_zero : (p : integers K) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_p_integers]
  have := (Fact.out : p.Prime).pos
  positivity
theorem unramNorm_iff_maximalIdeal :
    UnramNorm p K ↔ maximalIdeal (integers K) = Ideal.span {(p : integers K)} := by
  constructor
  · intro h
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem ..).mpr (p_mem_maximalIdeal p K))
    intro x hx
    rw [mem_span_iff_norm_le, norm_p_integers]
    by_cases hx' : (x : K) = 0
    · change ‖(x : K)‖ ≤ _
      rw [hx', norm_zero]
      positivity
    obtain ⟨n, hn : ‖x‖ = _⟩ := h x hx'
    have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [mem_maximalIdeal_iff_norm, hn, ← zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ hp] at hx
    rw [hn, ← zpow_neg_one, zpow_le_zpow_iff_right₀ hp]
    omega
  · intro hm x hx
    have := dvr_of_maximalIdeal (p_int_ne_zero p K) hm
    obtain ⟨n, hn⟩ := exists_norm_zpow
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer ..).mpr hm) hx
    exact ⟨-n, by rw [hn, norm_p_integers, zpow_neg, inv_zpow]⟩
theorem UnramNorm.maximalIdeal_eq (h : UnramNorm p K) :
    maximalIdeal (integers K) = Ideal.span {(p : integers K)} :=
  unramNorm_iff_maximalIdeal.mp h
theorem UnramNorm.dvr (h : UnramNorm p K) :
    IsDiscreteValuationRing (integers K) :=
  dvr_of_maximalIdeal (p_int_ne_zero p K) h.maximalIdeal_eq
variable (p) in
theorem unramNorm_qp : UnramNorm p ℚ_[p] :=
  unramNorm_iff_maximalIdeal.mpr (PadicInt.maximalIdeal_eq_span_p ..)
theorem unramNorm_of_finrank_res [FiniteDimensional ℚ_[p] K]
    (he : Module.finrank (res ℚ_[p]) (res K) = Module.finrank ℚ_[p] K) :
    UnramNorm p K := by
  rw [unramNorm_iff_maximalIdeal, ← map_maximalIdeal_of_finrank_res_eq _ _ he,
    (unramNorm_qp p).maximalIdeal_eq, Ideal.map_span, Set.image_singleton, map_natCast]
end UnramNorm
section Hensel
variable {R : Type*} [CommRing R] [IsLocalRing R]
open Polynomial
lemma eq_of_simple {f : R[X]} {x y : R} (hx : f.eval x = 0) (hy : f.eval y = 0)
    (he : residue _ x = residue _ y) (hu : IsUnit (f.derivative.eval x)) : x = y :=
  eq_of_eval_eq_zero_of_not_isUnit_sub hx hy
    ((IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, he, sub_self])) hu
lemma root_of_unity_ext {n : ℕ} (hn : IsUnit (n : R)) {x y : R}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (he : residue _ x = residue _ y) : x = y := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hu : IsUnit x := IsUnit.of_pow_eq_one hx hn0
  exact eq_of_simple (f := X ^ n - 1) (by simp [hx]) (by simp [hy]) he (by
    simpa [derivative_X_pow] using hn.mul (hu.pow (n - 1)))
end Hensel
section Lift
variable {R : Type*} [CommRing R] [HenselianLocalRing R]
open Polynomial
lemma exists_simple_lift {f : R[X]} (hf : f.Monic) (x : ResidueField R)
    (hx : aeval x f = 0) (hu : aeval x f.derivative ≠ 0) :
    ∃ y : R, f.eval y = 0 ∧ residue _ y = x :=
  ((HenselianLocalRing.TFAE R).out 0 1 rfl rfl).mp
    (inferInstance : HenselianLocalRing R) f hf x hx hu
lemma exists_root_of_unity_lift {n : ℕ} (hn : IsUnit (n : R)) (x : ResidueField R)
    (hx : x ^ n = 1) :
    ∃ y : R, y ^ n = 1 ∧ residue _ y = x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hu : IsUnit x := IsUnit.of_pow_eq_one hx hn0
  have h := exists_simple_lift (R := R) (monic_X_pow_sub_C 1 hn0) x (by simp [hx])
    (by simpa [derivative_X_pow] using
      ((hn.map (residue R)).mul (hu.pow (n - 1))).ne_zero)
  simpa [sub_eq_zero] using h
end Lift
section Padic
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
variable (K) in
lemma isUnit_natCast (n : ℕ) : IsUnit (n : integers K) ↔ ¬ p ∣ n := by
  have := charP_res p K
  rw [← notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero_iff _ p]
variable {p}
omit [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] in
lemma norm_one_of_pow_one {x : K} {n : ℕ} (hx : x ^ n = 1) (hn : n ≠ 0) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn).mp (by rw [← norm_pow, hx, norm_one])
lemma eq_of_pow_eq_one {n : ℕ} (hn : ¬ p ∣ n) {x y : K}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (h : ‖x - y‖ < 1) : x = y := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  let a : integers K := ⟨x, (norm_one_of_pow_one hx n0).le⟩
  let b : integers K := ⟨y, (norm_one_of_pow_one hy n0).le⟩
  have : a = b := root_of_unity_ext ((isUnit_natCast p K n).mpr hn)
    (Subtype.ext hx) (Subtype.ext hy) (residue_eq_iff_norm.mpr h)
  exact congrArg Subtype.val this
variable (p)
lemma exists_pow_eq_one_res [Algebra.IsAlgebraic (res ℚ_[p]) (res K)] {x : res K}
    (hx : x ≠ 0) :
    ∃ n : ℕ, ¬ p ∣ n ∧ x ^ n = 1 := by
  let E := IntermediateField.adjoin (res ℚ_[p]) {x}
  have : FiniteDimensional (res ℚ_[p]) E :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : Finite E := Module.finite_of_finite (res ℚ_[p])
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  have hp : p ∣ Nat.card E := by
    rw [Module.natCard_eq_pow_finrank (K := res ℚ_[p]), card_res_qp]
    exact dvd_pow_self _ Module.finrank_pos.ne'
  refine ⟨Nat.card E - 1, fun hd => ?_, ?_⟩
  · have := Nat.dvd_sub hp hd
    rw [Nat.sub_sub_self Nat.card_pos] at this
    exact (Fact.out : p.Prime).not_dvd_one this
  · let := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card]
    exact congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one y hy)
lemma exists_teich_res [Algebra.IsAlgebraic (res ℚ_[p]) (res K)] [HenselianLocalRing (integers K)]
    {x : res K} (hx : x ≠ 0) :
    ∃ (n : ℕ) (y : integers K), ¬ p ∣ n ∧ y ^ n = 1 ∧ residue _ y = x := by
  obtain ⟨n, hn, he⟩ := exists_pow_eq_one_res p hx
  obtain ⟨y, hy⟩ := exists_root_of_unity_lift ((isUnit_natCast p K n).mpr hn) x he
  exact ⟨n, y, hn, hy⟩
instance : Algebra.IsAlgebraic (res ℚ_[p]) (res ℂ_[p]) := by
  constructor
  intro x
  obtain ⟨y, rfl⟩ := surjective_algebraMap_res (K := Qpbar p) (L := ℂ_[p])
    UniformSpace.Completion.denseRange_coe x
  exact (Algebra.IsAlgebraic.isAlgebraic y).algHom
    (IsScalarTower.toAlgHom (res ℚ_[p]) (res (Qpbar p)) (res ℂ_[p]))
end Padic
end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end
section
section
namespace OAI.NumberTheory.Beal.Jets
namespace WittBuild
open OAI.NumberTheory.Transcendence.Arith.Local
variable (p : Nat.Primes)
local instance : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨p_mem_maximalIdeal _ _⟩
abbrev B := PreTilt (OC p) p
abbrev W := WittVector p (B p)
local instance : IsDomain (B p) :=
  PreTilt.isDomain _ _ _ valuation_integers _
open Perfection
def seq : B p ≃* Perfection (OC p) p :=
  (quotientMulEquiv p (Ideal.span {(p.val : OC p)})).symm
variable {p}
lemma seq_zero (x : B p) :
    coeffMonoidHom _ _ 0 (seq p x) = x.untilt :=
  coeff_zero_symm_quotientMulEquiv _
lemma seq_dvd {x y : Perfection (OC p) p}
    (h : ‖coeffMonoidHom _ _ 0 y‖ ≤ ‖coeffMonoidHom _ _ 0 x‖) : x ∣ y := by
  let a i : ℂ_[p] := coeffMonoidHom (OC p) p i x
  let b i : ℂ_[p] := coeffMonoidHom (OC p) p i y
  have hi i : ‖b i‖ ≤ ‖a i‖ := by
    change ‖coeffMonoidHom _ _ i y‖ ≤ ‖coeffMonoidHom _ _ i x‖
    apply le_of_pow_le_pow_left₀ (pow_ne_zero i p.prop.ne_zero) (norm_nonneg _)
    rwa [← norm_pow, ← norm_pow, coeffMonoidHom_pow_p_pow_self, coeffMonoidHom_pow_p_pow_self]
  let z i : OC p := ⟨b i / a i, by
    change ‖_‖ ≤ 1
    rw [norm_div]
    exact div_le_one_of_le₀ (hi i) (norm_nonneg _)⟩
  have hz i : z (i+1) ^ p.val = z i := by
    apply Subtype.ext
    change (b (i+1) / a (i+1)) ^ p.val = b i / a i
    rw [div_pow]
    exact congrArg₂ (· / ·)
      (congrArg Subtype.val (coeffMonoidHom_pow_p' y i))
      (congrArg Subtype.val (coeffMonoidHom_pow_p' x i))
  refine ⟨⟨z,hz⟩, extMonoid fun i => Subtype.ext ?_⟩
  change b i = a i * (b i / a i)
  by_cases ha : a i = 0
  · have : b i = 0 := by simpa [ha] using hi i
    rw [this, ha, zero_mul]
  · rw [mul_div_cancel₀ _ ha]
lemma dvd_of_untilt {x y : B p} (h : ‖y.untilt‖ ≤ ‖x.untilt‖) : x ∣ y := by
  have h' : seq p x ∣ seq p y := seq_dvd (by rwa [seq_zero, seq_zero])
  simpa using map_dvd (seq p).symm h'
lemma surj_untilt (z : OC p) : ∃ x : B p, x.untilt = z := by
  have H (x : OC p) : ∃ y, y ^ p.val = x := by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ_[p]) p.prop.pos
    exact ⟨⟨a, show ‖a‖ ≤ 1 from le_of_pow_le_pow_left₀ p.prop.ne_zero zero_le_one
      (by rw [one_pow, ← norm_pow, ha]; exact x.property)⟩, Subtype.ext ha⟩
  choose f hf using H
  let y : Perfection (OC p) p := ⟨fun i => f^[i] z, fun i => by
    dsimp only
    rw [Function.iterate_succ_apply', hf]⟩
  obtain ⟨x, hx⟩ := (seq p).surjective y
  exact ⟨x, by rw [← seq_zero, hx]; rfl⟩
lemma adic_dvd {R} [CommRing R] (c : R) [IsAdicComplete (Ideal.span {c}) R]
    (N : Ideal R) {x} (hx : x ∈ N)
    (h : ∀ y ∈ N, ∃ a, ∃ z ∈ N, y - a * x = c * z)
    (y) (hy : y ∈ N) : x ∣ y := by
  let f : R →ₗ[R] N := LinearMap.toSpanSingleton R N ⟨x, hx⟩
  have : IsHausdorff (Ideal.span {c}) N := by
    refine AdicCompletion.of_injective_iff.mp (fun a b hab => N.injective_subtype ?_)
    apply AdicCompletion.of_injective (Ideal.span {c})
    rw [← AdicCompletion.map_of, ← AdicCompletion.map_of, hab]
  have hs : Function.Surjective f := by
    apply surjective_of_mkQ_comp_surjective (I := Ideal.span {c})
    intro q
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨a, z, hz, he⟩ := h t t.property
    refine ⟨a, Eq.symm ((Submodule.Quotient.eq _ (y := f a)).mpr ?_)⟩
    rw [show t - f a = c • (⟨z, hz⟩ : N) from Subtype.ext he]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
  obtain ⟨a, ha⟩ := hs ⟨y, hy⟩
  exact ⟨a, (show y = a * x from congrArg Subtype.val ha.symm).trans (mul_comm ..)⟩
open WittVector
def θ (p : Nat.Primes) : W p →+* ℂ_[p] :=
  (algebraMap (OC p) _).comp (fontaineTheta (OC p) p)
lemma norm_le (x : W p) : ‖θ p x‖ ≤ 1 :=
  (fontaineTheta (OC p) p x).property
lemma θ_t (x : B p) : θ p (WittVector.teichmuller p x) = x.untilt :=
  congrArg Subtype.val (fontaineTheta_teichmuller x)
lemma diff (x : W p) :
    ‖θ p x - ((constantCoeff x).untilt : ℂ_[p])‖ ≤ ‖(p.val : ℂ_[p])‖ := by
  have h : (p.val : OC p) ∣ fontaineTheta (OC p) p x - (constantCoeff x).untilt := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd, map_sub, mk_fontaineTheta,
      PreTilt.mk_untilt_eq_coeff_zero, constantCoeff_apply, sub_self]
  exact dvd_iff_norm_le.mp h
lemma unit {x : W p} (hx : ‖θ p x‖ = 1) : IsUnit x := by
  have h : ‖(constantCoeff x).untilt‖ = 1 := by
    have hd := (diff x).trans_lt ((norm_p_lt_one _ _).trans_eq hx.symm)
    have := Fontaine.norm_sub_of_lt hd
    rw [sub_sub_cancel, hx] at this
    exact this
  have h₀ : IsUnit (constantCoeff x) := isUnit_iff_dvd_one.mpr
    (dvd_of_untilt (by rw [h, map_one]; exact (1 : OC p).property))
  exact (mkUnit (A := x) (a := h₀.unit) rfl).isUnit
lemma ker {u : B p} (hu : (u.untilt : ℂ_[p]) = p.val)
    (x : W p) (hx : θ p x = 0) :
    p.val - WittVector.teichmuller p u ∣ x := by
  let ξ : W p := p.val - WittVector.teichmuller p u
  have hξ : θ p ξ = 0 := by simp [ξ, θ_t, hu]
  refine adic_dvd (p.val : W p) (RingHom.ker (θ p)) hξ ?_ x hx
  intro y hy
  change θ p y = 0 at hy
  obtain ⟨a,ha⟩ : u ∣ constantCoeff y := by
    apply dvd_of_untilt
    have := diff y
    rw [hy, zero_sub, norm_neg, ← hu] at this
    exact this
  obtain ⟨z,hz⟩ : (p.val : W p) ∣ y - -(WittVector.teichmuller p a) * ξ := by
    rw [← Ideal.mem_span_singleton, ← ker_constantCoeff, RingHom.mem_ker]
    unfold ξ
    rw [map_sub, map_mul, map_sub, map_neg, map_natCast, CharP.cast_eq_zero, ha]
    simp [mul_comm]
  refine ⟨_, z, ?_, hz⟩
  have := congrArg (θ p) hz.symm
  rw [map_mul, map_natCast, map_sub, hy, map_mul, hξ, mul_zero, sub_zero] at this
  exact (mul_eq_zero.mp this).resolve_left (norm_ne_zero_iff.mp (Fontaine.normP_pos p).ne')
variable (p)
abbrev φ (s) := iterateFrobeniusEquiv (B p) p s
def Φ (s : ℕ) : W p ≃+* W p :=
  RingEquiv.ofBijective (WittVector.map (φ p s).toRingHom)
    ⟨map_injective _ (φ p s).injective, map_surjective _ (φ p s).surjective⟩
abbrev t : B p →* W p := WittVector.teichmuller p
lemma Φ_t (s) (x) : Φ p s (t p x) = t p (φ p s x) :=
  map_teichmuller p (φ p s).toRingHom x
lemma root (s) (x) : ((φ p s).symm x) ^ (p.val ^ s) = x := by
  exact (φ p s).apply_symm_apply x
def flat (x : ℂ_[p]) : B p :=
  if h : ‖x‖ ≤ 1 then (surj_untilt (p := p) ⟨x,h⟩).choose else 0
lemma untilt_flat (x) (hx : ‖x‖ ≤ 1) :
    ((flat p x).untilt : ℂ_[p]) = x := by
  rw [flat, dif_pos hx]
  exact congrArg Subtype.val (surj_untilt _).choose_spec
lemma lift (m : ℕ) {S : Type} [CommRing S] (hp : (p.val : S) = 0) (c : OC p →+* S) :
    ∃ f : W p →+* WittVector p S, ∀ x ∈ MonoidHom.mrange (t p), ∃ z : OC p,
      f x = WittVector.teichmuller p (c z) ∧ θ p x = (z : ℂ_[p]) ^ (p.val ^ m) := by
  have hc : Ideal.span {(p.val : OC p)} ≤ RingHom.ker c := by
    rwa [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
  let g := Ideal.Quotient.lift _ c hc
  let j := (g.comp (PreTilt.coeff 0)).comp (φ p m).symm.toRingHom
  refine ⟨WittVector.map j, ?_⟩
  rintro _ ⟨x,rfl⟩
  let y := (φ p m).symm x
  refine ⟨y.untilt, (map_teichmuller p j x).trans (congrArg _ ?_), (θ_t x).trans ?_⟩
  · exact congrArg g (PreTilt.mk_untilt_eq_coeff_zero y).symm
  · exact congrArg Subtype.val (show x.untilt = y.untilt ^ (p.val ^ m) from
      (congrArg PreTilt.untilt (root p m x).symm).trans (map_pow _ y _))
def model : Fontaine p where
  A := W p
  θ := θ p
  norm_le := norm_le
  unit := unit
  T := MonoidHom.mrange (t p)
  T_zero := ⟨0, by simp [t]⟩
  T_dvd := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ h
    unfold t at h
    rw [θ_t, θ_t] at h
    exact map_dvd (t p) (dvd_of_untilt h)
  bracket x := t p (flat p x)
  bracket_mem _ := ⟨_, rfl⟩
  bracket_spec hx := (θ_t _).trans (untilt_flat p _ hx)
  ker := ker (untilt_flat p _ (norm_p_lt_one _ _).le)
  frob := Φ p
  frob_mem := by
    rintro s _ ⟨x,rfl⟩
    refine ⟨(φ p s).symm x, (Φ p s).injective ?_⟩
    rw [Φ_t, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  frob_teich := by
    rintro s _ ⟨x,rfl⟩
    rw [Φ_t, ← map_pow]
    rfl
  lift m := lift p m
  hom_ext hp f g h := eq_of_apply_teichmuller_eq f g hp (fun x => h _ ⟨x,rfl⟩)
end WittBuild
theorem nonempty_fontaine (p : Nat.Primes) : Nonempty (Fontaine p) :=
  ⟨WittBuild.model p⟩
end OAI.NumberTheory.Beal.Jets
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
      induction z with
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
section
section
namespace OAI.NumberTheory.Beal.Jets
namespace Fontaine
open DualNumber TrivSqZeroExt
section
variable {K : Type} [Field K] [CharZero K] {S : Type} [CommRing S]
private lemma dual_sq_zero (f : S →+* K) (u : S)
    (surj : Function.Surjective f)
    (ker : ∀ x, f x = 0 ↔ u ∣ x) (hu : u ≠ 0) (hsq : u^2 = 0) :
    ∃ g : S →+* K[ε], (∀ x, fst (g x) = f x) ∧ snd (g u) = -1 := by
  have := OAI.NumberTheory.Transcendence.formallySmooth_charZero ℚ K
  have : Algebra.FormallySmooth ℤ ℚ := .of_isLocalization (nonZeroDivisors ℤ)
  have : Algebra.FormallySmooth ℤ K := .comp ℤ ℚ K
  have nil : IsNilpotent (RingHom.ker f.toIntAlgHom) := by
    have : RingHom.ker f.toIntAlgHom = Ideal.span {u} := by
      ext x
      exact (ker x).trans Ideal.mem_span_singleton.symm
    exact ⟨2, by rw [this, Ideal.span_singleton_pow, hsq, Ideal.span_singleton_eq_bot.mpr rfl]; rfl⟩
  let a := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id ℤ K) f.toIntAlgHom surj nil
  have ha x : f (a x) = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id ℤ K) f.toIntAlgHom surj nil x
  let b := DualNumber.lift ⟨(a,-u), by simpa [sq] using hsq, fun _ => Commute.all ..⟩
  have hb (x : K[ε]) : b x = a (fst x) + a (snd x) * -u := rfl
  have hf x : f (b x) = fst x := by simp [hb, ha, (ker _).mpr dvd_rfl]
  have lift x : u ∣ x - a (f x) := (ker _).mp (by simp [ha])
  have bij : Function.Bijective b := by
    constructor
    · refine (injective_iff_map_eq_zero b).mpr ?_
      intro x hx
      have h : fst x = 0 := by rw [← hf, hx, map_zero]
      refine TrivSqZeroExt.ext h ?_
      change snd x = 0
      by_contra hn
      rw [hb, h, map_zero, zero_add] at hx
      exact neg_ne_zero.mpr hu (((isUnit_iff_ne_zero.mpr hn).map a).mul_right_eq_zero.mp hx)
    · intro x
      obtain ⟨y,hy⟩ := lift x
      obtain ⟨z,hz⟩ := lift y
      refine ⟨⟨f x, -f y⟩, (hb _).trans ?_⟩
      change a (f x) + a (-f y) * -u = x
      rw [map_neg]
      linear_combination -hy - u * hz - z * hsq
  let e := AlgEquiv.ofBijective b bij
  refine ⟨e.symm.toRingEquiv.toRingHom, fun x => ?_, ?_⟩
  · exact (hf (e.symm x)).symm.trans (congrArg f (e.apply_symm_apply x))
  · have : e.symm u = ⟨0,-1⟩ := e.symm_apply_eq.mpr
      ((hb ⟨0,-1⟩).trans (show a 0 + a (-1) * -u = u from by simp)).symm
    exact congrArg snd this
private lemma dual_surj [IsDomain S] (f : S →+* K) (u : S)
    (surj : Function.Surjective f)
    (ker : ∀ x, f x = 0 ↔ u ∣ x) (hu : u ≠ 0) :
    ∃ g : S →+* K[ε], (∀ x, fst (g x) = f x) ∧ snd (g u) = -1 := by
  have h0 := (ker _).mpr dvd_rfl
  let q := Ideal.Quotient.mk (Ideal.span {u^2})
  let f' := Ideal.Quotient.lift (Ideal.span {u^2}) f
    (by
      intro x hx
      exact (ker x).mpr ((dvd_pow_self _ two_ne_zero).trans (Ideal.mem_span_singleton.mp hx)))
  have hne : q u ≠ 0 := by
    intro h
    unfold q at h
    rw [Ideal.Quotient.eq_zero_iff_dvd] at h
    obtain ⟨x,hx⟩ := h
    have : 1 = u*x := mul_left_cancel₀ hu (by linear_combination hx)
    have := congrArg f this
    simp [h0] at this
  have hk y : f' y = 0 ↔ q u ∣ y := by
    constructor
    · obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
      exact fun h => map_dvd q ((ker x).mp h)
    · rintro ⟨z,rfl⟩
      rw [map_mul, show f' (q u) = 0 from h0, zero_mul]
  have hsq : q u ^ 2 = 0 := by
    unfold q
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_dvd]
  obtain ⟨g,hg,hgu⟩ := dual_sq_zero f' (q u)
    (Ideal.Quotient.lift_surjective_of_surjective _ _ surj) hk hne hsq
  exact ⟨g.comp q, fun x => hg (q x), hgu⟩
end
variable {p : Nat.Primes} (F : Fontaine p)
lemma exists_dual :
    ∃ g : F.A →+* DualNumber ℂ_[p], (∀ x, fst (g x) = F.θ x) ∧ snd (g F.param) = -1 := by
  let P := RingHom.ker F.θ
  have : P.IsPrime := RingHom.ker_isPrime _
  let L := Localization.AtPrime P
  let i := algebraMap F.A L
  have hu (y : P.primeCompl) : IsUnit (F.θ y) := isUnit_iff_ne_zero.mpr y.property
  let f : L →+* ℂ_[p] := IsLocalization.lift hu
  have hf x : f (i x) = F.θ x := IsLocalization.lift_eq hu x
  have surj : Function.Surjective f := by
    refine (IsLocalization.lift_surjective_iff hu).mpr (fun x => ?_)
    by_cases hx : ‖x‖ ≤ 1
    · exact ⟨(F.bracket x,1), by simp [F.bracket_spec hx]⟩
    have hn : x ≠ 0 := by rintro rfl; simp at hx
    have he : F.θ (F.bracket x⁻¹) = x⁻¹ :=
      F.bracket_spec (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.mp hx).le)
    have : F.θ (F.bracket x⁻¹) ≠ 0 := he.symm ▸ inv_ne_zero hn
    exact ⟨(1, ⟨F.bracket x⁻¹, this⟩), by simp [he,hn]⟩
  have hk x : f x = 0 ↔ i F.param ∣ x := by
    have h : (RingHom.ker f).under F.A = Ideal.span {F.param} := by
      ext y
      rw [Ideal.mem_span_singleton]
      change f (i y) = 0 ↔ _
      rw [hf]
      refine ⟨F.ker y, ?_⟩
      rintro ⟨z,rfl⟩
      simp
    rw [← RingHom.mem_ker, ← IsLocalization.map_under P.primeCompl L (RingHom.ker f), h,
      Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  have hinj : Function.Injective i := IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors
  obtain ⟨g,hg,hgu⟩ := dual_surj f _ surj hk ((map_ne_zero_iff _ hinj).mpr F.param_ne)
  exact ⟨g.comp i, fun x => (hg (i x)).trans (hf x), hgu⟩
def dual := F.exists_dual.choose
@[simp] lemma fst_dual x : fst (F.dual x) = F.θ x := F.exists_dual.choose_spec.1 x
@[simp] lemma snd_dual_param : snd (F.dual F.param) = -1 := F.exists_dual.choose_spec.2
def Fraction (x : DualNumber ℂ_[p]) : Prop :=
  ∃ a ∈ F.T, ∃ b ∈ F.T, F.θ b ≠ 0 ∧ x * F.dual b = F.dual a
lemma frac_mul {x y} (hx : F.Fraction x) (hy : F.Fraction y) : F.Fraction (x*y) := by
  obtain ⟨a,ha,b,hb,b0,he⟩ := hx
  obtain ⟨c,hc,d,hd,d0,he'⟩ := hy
  exact ⟨_, mul_mem ha hc, _, mul_mem hb hd, by rw [map_mul]; exact mul_ne_zero b0 d0,
    by rw [map_mul, mul_mul_mul_comm, he, he', map_mul]⟩
lemma frac_range {x} (hx : F.Fraction x) (h : ‖fst x‖ ≤ 1) : x ∈ F.dual.range := by
  obtain ⟨a,ha,b,hb,b0,he⟩ := hx
  have hn : ‖F.θ a‖ ≤ ‖F.θ b‖ := by
    rw [← F.fst_dual a, ← he, fst_mul, F.fst_dual, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  obtain ⟨c,rfl⟩ := F.T_dvd hb ha hn
  have hu : IsUnit (F.dual b) := by rwa [isUnit_iff_isUnit_fst, F.fst_dual, isUnit_iff_ne_zero]
  exact ⟨c, hu.mul_left_cancel (by rw [← map_mul, ← he, mul_comm])⟩
def jet (x : ℂ_[p]) : DualNumber ℂ_[p] :=
  if ‖x‖ ≤ 1 then F.dual (F.bracket x) else (F.dual (F.bracket x⁻¹))⁻¹
lemma jet_spec x : fst (F.jet x) = x ∧ F.Fraction (F.jet x) := by
  unfold jet
  split
  next h =>
    rw [F.fst_dual, F.bracket_spec h]
    exact ⟨rfl, _, F.bracket_mem x, _, F.T.one_mem, by simp, by simp⟩
  next h =>
    have hn : x ≠ 0 := by rintro rfl; simp at h
    have hs : F.θ (F.bracket x⁻¹) = x⁻¹ :=
      F.bracket_spec (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.mp h).le)
    rw [fst_inv, F.fst_dual, hs, inv_inv]
    have hne : F.θ (F.bracket x⁻¹) ≠ 0 := by rw [hs]; exact inv_ne_zero hn
    refine ⟨rfl, _, F.T.one_mem, _, F.bracket_mem _, hne, ?_⟩
    rw [map_one]
    exact TrivSqZeroExt.inv_mul_cancel (by rwa [F.fst_dual])
@[simp] lemma fst_jet x : fst (F.jet x) = x := (F.jet_spec x).1
def D (x : ℂ_[p]) := snd (F.jet x)
lemma D_of {x} (hx : ‖x‖ ≤ 1) : snd (F.dual (F.bracket x)) = F.D x := by
  rw [D, jet, if_pos hx]
@[simp] lemma D_zero : F.D 0 = 0 := by rw [← F.D_of (by simp)]; simp
lemma range_bound {x} (hx : x ∈ F.dual.range) (h0 : fst x = 0) : ‖snd x‖ ≤ 1 := by
  obtain ⟨a,rfl⟩ := hx
  rw [F.fst_dual] at h0
  obtain ⟨b,rfl⟩ : F.param ∣ a := F.ker _ h0
  rw [map_mul, DualNumber.snd_mul, F.snd_dual_param, F.fst_dual,
    F.fst_dual, F.θ_param, zero_mul, zero_add, neg_one_mul, norm_neg]
  exact F.norm_le _
lemma scale_mem (z : ℂ_[p]) {x} (hx : F.Fraction x) (h : ‖fst x‖ ≤ ‖z‖) :
    F.jet z⁻¹ * x ∈ F.dual.range := by
  refine F.frac_range (F.frac_mul (F.jet_spec _).2 hx) ?_
  rw [fst_mul, F.fst_jet, norm_mul, norm_inv, ← div_eq_inv_mul]
  exact div_le_one_of_le₀ h (norm_nonneg _)
lemma scale_bound {x} {z : ℂ_[p]} (hz : z ≠ 0) (h0 : fst x = 0)
    (hr : F.jet z⁻¹ * x ∈ F.dual.range) :
    ‖snd x‖ ≤ ‖z‖ := by
  have := F.range_bound hr (by rw [fst_mul, h0, mul_zero])
  rwa [DualNumber.snd_mul, F.fst_jet, h0, mul_zero, add_zero, norm_mul, norm_inv,
    ← div_eq_inv_mul, div_le_one (norm_pos_iff.mpr hz)] at this
lemma D_add x y : ‖F.D (x+y) - F.D x - F.D y‖ ≤ max ‖x‖ ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨z, hz⟩ : ∃ z : ℂ_[p], ‖z‖ = max ‖x‖ ‖y‖ :=
    (max_choice ..).elim (fun h => ⟨x, h.symm⟩) (fun h => ⟨y, h.symm⟩)
  have hn : 0 < ‖z‖ := hz.symm ▸ lt_of_lt_of_le (norm_pos_iff.mpr hx) (le_max_left ..)
  rw [← hz]
  refine F.scale_bound (x := F.jet (x+y) - F.jet x - F.jet y) (norm_pos_iff.mp hn)
    (by simp) ?_
  rw [mul_sub, mul_sub]
  refine sub_mem (sub_mem ?_ ?_) ?_
  all_goals
    apply F.scale_mem _ (F.jet_spec _).2
    rw [F.fst_jet, hz]
  · exact IsUltrametricDist.norm_add_le_max ..
  · exact le_max_left ..
  · exact le_max_right ..
lemma D_mul x y : ‖F.D (x*y) - x * F.D y - y * F.D x‖ ≤ ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have h : ‖snd (F.jet (x*y) - F.jet x * F.jet y)‖ ≤ ‖x*y‖ := by
    refine F.scale_bound (mul_ne_zero hx hy) (by simp) ?_
    rw [mul_sub]
    exact sub_mem (F.scale_mem _ (F.jet_spec _).2 (by simp))
      (F.scale_mem _ (F.frac_mul (F.jet_spec _).2 (F.jet_spec _).2) (by simp))
  rw [snd_sub, DualNumber.snd_mul, F.fst_jet, F.fst_jet, norm_mul] at h
  rw [sub_sub, mul_comm y]
  exact h
end Fontaine
end OAI.NumberTheory.Beal.Jets
end
end
end
section
section
namespace OAI.NumberTheory.Transcendence
variable {R S L M : Type*}
variable [CommRing R] [CommRing S] [CommRing L] [CommRing M]
structure Sol (ι : R →+* L) (A : Type*) [CommRing A] [Algebra R A] extends A →+* L where
  commutes' (r : R) : toRingHom (algebraMap R A r) = ι r
namespace Sol
variable {ι : R →+* L} {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
instance : FunLike (Sol ι A) A L where
  coe x := x.toRingHom
  coe_injective := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have : x = y := DFunLike.coe_injective h
    cases this
    rfl
instance : RingHomClass (Sol ι A) A L where
  map_zero x := map_zero x.toRingHom
  map_one x := map_one x.toRingHom
  map_add x := map_add x.toRingHom
  map_mul x := map_mul x.toRingHom
@[simp] theorem commutes (x : Sol ι A) (r : R) : x (algebraMap R A r) = ι r := x.commutes' r
theorem map_smul (x : Sol ι A) (r : R) (a : A) : x (r • a) = ι r * x a := by
  rw [Algebra.smul_def, map_mul, commutes]
theorem ext {x y : Sol ι A} (h : ∀ a, x a = y a) : x = y := DFunLike.ext _ _ h
@[simp] theorem coe_toRingHom (x : Sol ι A) : ⇑x.toRingHom = x := rfl
@[simp] theorem coe_mk (x : A →+* L) (hx) : ⇑(mk (ι := ι) x hx) = x := rfl
def ofEq (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') : Sol ι' A :=
  ⟨x.toRingHom, e ▸ x.commutes⟩
@[simp] theorem ofEq_apply (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') (a : A) :
    x.ofEq e a = x a := rfl
def equivAlgHom [Algebra R L] :
    Sol (algebraMap R L) A ≃ (A →ₐ[R] L) where
  toFun x := { x.toRingHom with commutes' := x.commutes }
  invFun f := ⟨f.toRingHom, f.commutes⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp] theorem equivAlgHom_apply [Algebra R L] (x : Sol (algebraMap R L) A) (a : A) :
    equivAlgHom x a = x a := rfl
@[simp] theorem equivAlgHom_symm_apply [Algebra R L] (x : A →ₐ[R] L) (a : A) :
    equivAlgHom.symm x a = x a := rfl
def map (x : Sol ι A) (σ : L →+* M) : Sol (σ.comp ι) A :=
  ⟨σ.comp x.toRingHom, fun r => congrArg σ (x.commutes r)⟩
@[simp] theorem map_apply (x : Sol ι A) (σ : L →+* M) (a : A) :
    x.map σ a = σ (x a) := rfl
def comp (x : Sol ι B) (f : A →ₐ[R] B) : Sol ι A :=
  ⟨x.toRingHom.comp f.toRingHom, fun r => by simp⟩
@[simp] theorem comp_apply (x : Sol ι B) (f : A →ₐ[R] B) (a : A) :
    x.comp f a = x (f a) := rfl
def restrictScalars (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) : Sol (ι.comp (algebraMap S R)) A :=
  ⟨x.toRingHom, fun s => by rw [IsScalarTower.algebraMap_apply S R A, x.commutes']; rfl⟩
@[simp] theorem restrictScalars_apply (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) (a : A) :
    x.restrictScalars S a = x a := rfl
section Topology
open Topology
variable [TopologicalSpace L]
instance : TopologicalSpace (Sol ι A) := .induced (fun x => (x : A → L)) inferInstance
theorem isEmbedding : IsEmbedding fun x : Sol ι A => (x : A → L) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩
instance [T2Space L] : T2Space (Sol ι A) := isEmbedding.t2Space
theorem continuous_apply (a : A) : Continuous fun x : Sol ι A => x a :=
  (_root_.continuous_apply _).comp isEmbedding.continuous
theorem continuous_iff {X : Type*} [TopologicalSpace X] (f : X → Sol ι A) :
    Continuous f ↔ ∀ a, Continuous fun x => f x a :=
  isEmbedding.continuous_iff.trans continuous_pi_iff
theorem continuous_comp (f : A →ₐ[R] B) :
    Continuous fun x : Sol ι B => x.comp f :=
  (continuous_iff _).mpr fun _ => continuous_apply _
end Topology
open TensorProduct
section Tensor
variable [Algebra R S] {σ : S →+* L}
def restrictTensor (x : Sol σ (S ⊗[R] A)) : Sol (σ.comp (algebraMap R S)) A :=
  (x.restrictScalars R).comp Algebra.TensorProduct.includeRight
@[simp] theorem restrictTensor_apply (x : Sol σ (S ⊗[R] A)) (a : A) :
    x.restrictTensor a = x (1 ⊗ₜ[R] a) := rfl
noncomputable def extendTensor (x : Sol (σ.comp (algebraMap R S)) A) : Sol σ (S ⊗[R] A) := by
  letI := σ.toAlgebra
  letI := (σ.comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact equivAlgHom.symm <|
    Algebra.TensorProduct.lift (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..)
@[simp] theorem extendTensor_tmul (x : Sol (σ.comp (algebraMap R S)) A) (s : S) (a : A) :
    x.extendTensor (s ⊗ₜ[R] a) = σ s * x a := by
  let := σ.toAlgebra
  let := (σ.comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.TensorProduct.lift_tmul (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..) s a
noncomputable def tensorEquiv : Sol σ (S ⊗[R] A) ≃ Sol (σ.comp (algebraMap R S)) A where
  toFun := restrictTensor
  invFun := extendTensor
  left_inv x := by
    apply Sol.ext; intro v
    induction v with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul s a =>
      rw [extendTensor_tmul, restrictTensor_apply, ← Sol.map_smul]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  right_inv x := by apply Sol.ext; intro; simp
noncomputable def tensorHomeomorph [TopologicalSpace L] [IsTopologicalRing L] :
    Sol σ (S ⊗[R] A) ≃ₜ Sol (σ.comp (algebraMap R S)) A where
  toEquiv := tensorEquiv
  continuous_toFun := (continuous_iff _).mpr fun _ => continuous_apply _
  continuous_invFun := by
    change Continuous extendTensor
    refine (continuous_iff _).mpr fun v => ?_
    induction v with
    | zero => simp; exact continuous_const
    | add a b ha hb => simp only [map_add]; exact ha.add hb
    | tmul => simp only [extendTensor_tmul]; exact continuous_const.mul (continuous_apply _)
end Tensor
end Sol
end OAI.NumberTheory.Transcendence
end
end
section
section
section
namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial
structure Line (k : Type) [Field k] where
  d : k[X]
  ne : d ≠ 0
variable {k : Type} [Field k]
namespace Line
variable (L : Line k)
def R : Type := Localization.Away L.d
instance : CommRing L.R := inferInstanceAs (CommRing (Localization.Away L.d))
instance : Algebra k L.R := inferInstanceAs (Algebra k (Localization.Away L.d))
instance : Algebra k[X] L.R := inferInstanceAs (Algebra k[X] (Localization.Away L.d))
instance : IsScalarTower k k[X] L.R := inferInstanceAs (IsScalarTower k k[X] (Localization.Away L.d))
instance : IsLocalization.Away L.d L.R :=
  inferInstanceAs (IsLocalization.Away L.d (Localization.Away L.d))
instance : IsDomain L.R :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)
theorem injective : Function.Injective (algebraMap k[X] L.R) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)
theorem d_unit : IsUnit (algebraMap k[X] L.R L.d) :=
  IsLocalization.Away.algebraMap_isUnit L.d
instance : IsPrincipalIdealRing L.R := by
  constructor
  intro I
  rw [← IsLocalization.map_under (Submonoid.powers L.d) L.R I]
  infer_instance
def t : L.R := algebraMap k[X] L.R X
variable {M : Type*} [CommRing M] (ι : k →+* M)
def eval (z : M) (hz : IsUnit (L.d.eval₂ ι z)) : Sol ι L.R :=
  ⟨IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz, fun r => by
    erw [IsScalarTower.algebraMap_apply k k[X] L.R, IsLocalization.Away.lift_eq]
    simp⟩
@[simp] theorem eval_t (z : M) (hz) : L.eval ι z hz L.t = z := by
  change (IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz : L.R →+* M) (algebraMap _ _ X) = z
  erw [IsLocalization.Away.lift_eq]
  simp
variable {ι}
theorem sol_poly (p : Sol ι L.R) (f : k[X]) :
    p (algebraMap _ _ f) = f.eval₂ ι (p L.t) := by
  have h : p.toRingHom.comp (algebraMap k[X] L.R) = eval₂RingHom ι (p L.t) := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      simp
    · simp [t]
  exact DFunLike.congr_fun h f
theorem sol_ext {p q : Sol ι L.R} (h : p L.t = q L.t) : p = q := by
  have H : p.toRingHom = q.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers L.d)
    apply DFunLike.ext
    intro f
    simp only [RingHom.coe_comp, Function.comp_apply, Sol.coe_toRingHom]
    rw [L.sol_poly, L.sol_poly, h]
  have := DFunLike.congr_fun H
  exact Sol.ext this
theorem eval_isUnit (p : Sol ι L.R) : IsUnit (L.d.eval₂ ι (p L.t)) := by
  rw [← L.sol_poly]
  exact L.d_unit.map p
def poles (ι : k →+* ℂ) : Finset ℂ :=
  (L.d.map ι).roots.toFinset
theorem mem_poles (ι : k →+* ℂ) (z : ℂ) : z ∈ L.poles ι ↔ L.d.eval₂ ι z = 0 := by
  simp [poles, mem_roots (Polynomial.map_ne_zero L.ne), IsRoot, eval_map]
def map {K : Type} [Field K] (ι : k →+* K) : Line K :=
  ⟨L.d.map ι, Polynomial.map_ne_zero L.ne⟩
def punctured (S : Finset k) : Line k :=
  ⟨∏ a ∈ S, (X - C a), Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _⟩
end Line
structure Cover (L : Line k) where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra L.R carrier]
  [poly : Algebra k[X] carrier]
  [base : Algebra k carrier]
  [towerPoly : IsScalarTower k[X] L.R carrier]
  [tower : IsScalarTower k L.R carrier]
  [finite : Module.Finite L.R carrier]
  [etale : Algebra.Etale L.R carrier]
namespace Cover
variable {L : Line k}
instance autoInstring : type_of% @ring := @ring
instance autoInstalg : type_of% @alg := @alg
instance autoInstpoly : type_of% @poly := @poly
instance autoInstbase : type_of% @base := @base
instance autoInsttowerPoly : type_of% @towerPoly := @towerPoly
instance autoInsttower : type_of% @tower := @tower
instance autoInstfinite : type_of% @finite := @finite
instance autoInstetale : type_of% @etale := @etale
instance : CoeSort (Cover L) Type := ⟨carrier⟩
variable (A : Cover L)
instance : IsScalarTower k k[X] A :=
  .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k L.R A,
      IsScalarTower.algebraMap_apply k k[X] L.R,
      ← IsScalarTower.algebraMap_apply]
instance : Module.Free L.R A := by infer_instance
def deg : ℕ := Module.finrank L.R A
def basis : Module.Basis (Fin A.deg) L.R A := Module.finBasis _ _
def t : A := algebraMap L.R A L.t
theorem t_eq : A.t = algebraMap k[X] A X :=
  (IsScalarTower.algebraMap_apply k[X] L.R A X).symm
variable {M : Type*} [CommRing M]
abbrev Pt (ι : k →+* M) := Sol ι A
def z {ι : k →+* M} (p : A.Pt ι) : M := p A.t
abbrev Fiber (ι : k →+* M) (z₀ : M) := {p : A.Pt ι // A.z p = z₀}
def res {ι : k →+* M} (p : A.Pt ι) : Sol ι L.R :=
  p.comp (IsScalarTower.toAlgHom k L.R A)
theorem eval_isUnit {ι : k →+* M} (p : A.Pt ι) :
    IsUnit (L.d.eval₂ ι (A.z p)) := L.eval_isUnit (A.res p)
theorem z_notMem_poles {ι : k →+* ℂ} (p : A.Pt ι) :
    A.z p ∉ L.poles ι :=
  mt (L.mem_poles ..).mp (A.eval_isUnit p).ne_zero
theorem continuous_z [TopologicalSpace M] (ι : k →+* M) :
    Continuous (A.z (ι := ι)) := Sol.continuous_apply _
variable {A} {B : Cover L}
def pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) : A.Pt ι :=
  p.comp (f.restrictScalars k)
@[simp] theorem pull_apply (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) (a : A) :
    pull f p a = p (f a) := rfl
@[simp] theorem z_pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) :
    A.z (pull f p) = B.z p := by simp [z, t]
theorem continuous_pull [TopologicalSpace M] (f : A →ₐ[L.R] B) (ι : k →+* M) :
    Continuous (pull f (ι := ι)) := Sol.continuous_comp _
def unit (L : Line k) : Cover L where carrier := L.R
def unitPt {ι : k →+* M} (z : M) (hz : IsUnit (L.d.eval₂ ι z)) : (unit L).Pt ι :=
  L.eval ι z hz
def ofRing (L : Line k) (A : Type) [CommRing A] [Algebra L.R A]
    [Module.Finite L.R A] [Algebra.Etale L.R A] : Cover L := by
  letI := Algebra.compHom A (algebraMap k L.R)
  letI := Algebra.compHom A (algebraMap k[X] L.R)
  exact {
    carrier := A
    tower := .of_algebraMap_eq fun _ => rfl
    towerPoly := .of_algebraMap_eq fun _ => rfl }
variable (A) {ι : k →+* M}
def fiberEquiv (z : M) (hz : IsUnit (L.d.eval₂ ι z)) :
    A.Fiber ι z ≃ Sol (L.eval ι z hz).toRingHom A where
  toFun p := ⟨p.val.toRingHom, fun r => by
    have e : A.res p.val = L.eval ι z hz := L.sol_ext (p.2.trans (L.eval_t ..).symm)
    have := DFunLike.congr_fun e r
    exact this⟩
  invFun p :=
    ⟨⟨p.toRingHom, fun a => by
      rw [IsScalarTower.algebraMap_apply k L.R A, p.commutes']
      exact (L.eval ι z hz).commutes a⟩, by
      change p (algebraMap L.R A _) = _
      rw [p.commutes]
      exact L.eval_t ..⟩
  left_inv _ := rfl
  right_inv _ := rfl
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
section
section
namespace OAI.NumberTheory.Transcendence
open TensorProduct Module
variable {R S T K A B C : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing K]
  [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra S B] [Algebra T C]
def Sol.pre (σ : R →+* S) (f : A →+* B)
    (hf : ∀ r, f (algebraMap R A r) = algebraMap S B (σ r))
    {g : S →+* K} (x : Sol g B) : Sol (g.comp σ) A :=
  ⟨x.toRingHom.comp f, fun r => by simp [hf]⟩
structure IsChange (σ : R →+* S) (f : A →+* B) : Prop where
  commutes (r : R) : f (algebraMap R A r) = algebraMap S B (σ r)
  bijective {K : Type} [CommRing K] (g : S →+* K) :
    Function.Bijective (Sol.pre σ f commutes (g := g))
namespace IsChange
variable {σ : R →+* S} {f : A →+* B} (h : IsChange σ f)
def sol (g : S →+* K) : Sol g B ≃ Sol (g.comp σ) A :=
  Equiv.ofBijective _ (h.bijective g)
@[simp] theorem sol_apply (g : S →+* K) (x : Sol g B) (a : A) :
    h.sol g x a = x (f a) := rfl
@[simp] theorem sol_symm_apply (g : S →+* K) (x : Sol (g.comp σ) A) (a : A) :
    (h.sol g).symm x (f a) = x a :=
  DFunLike.congr_fun ((h.sol g).apply_symm_apply x) a
def lift (g : S →+* K) (p : A →+* K) (hp : ∀ r, p (algebraMap R A r) = g (σ r)) : B →+* K :=
  ((h.sol g).symm ⟨p,hp⟩).toRingHom
@[simp] theorem lift_algebraMap (g : S →+* K) (p : A →+* K) (hp) (s : S) :
    h.lift g p hp (algebraMap S B s) = g s := Sol.commutes' _ _
@[simp] theorem lift_apply (g : S →+* K) (p : A →+* K) (hp) (a : A) :
    h.lift g p hp (f a) = p a := h.sol_symm_apply g ⟨p,hp⟩ _
section
include h
theorem sol_ext {g : S →+* K} {x y : Sol g B} (e : ∀ a, x (f a) = y (f a)) : x = y :=
  (h.sol g).injective <| Sol.ext e
theorem hom_ext {x y : B →+* K}
    (e₁ : ∀ s, x (algebraMap S B s) = y (algebraMap S B s))
    (e₂ : ∀ a, x (f a) = y (f a)) : x = y := by
  let g := y.comp (algebraMap S B)
  have : (⟨x,e₁⟩ : Sol g B) = ⟨y, fun _ => rfl⟩ := h.sol_ext e₂
  exact congrArg Sol.toRingHom this
theorem smul (r : R) (a : A) : f (r • a) = σ r • f a := by
  simp [Algebra.smul_def, h.commutes]
end
theorem id (R A : Type) [CommRing R] [CommRing A] [Algebra R A] :
    IsChange (RingHom.id R) (RingHom.id A) :=
  ⟨fun _ => rfl, fun _ => Function.bijective_id⟩
theorem comp {τ : S →+* T} {f' : B →+* C} (h' : IsChange τ f') (h : IsChange σ f) :
    IsChange (τ.comp σ) (f'.comp f) :=
  ⟨by simp [h.commutes, h'.commutes], fun g =>
    (h.bijective (g.comp τ)).comp (h'.bijective g)⟩
theorem ofEquiv {B' : Type} [CommRing B'] [Algebra R B'] (e : A ≃ₐ[R] B') :
    IsChange (RingHom.id R) e.toAlgHom.toRingHom := by
  refine ⟨e.commutes, fun g => ?_⟩
  refine Function.bijective_iff_has_inverse.mpr
    ⟨(fun x => x.comp e.symm.toAlgHom), ?_, ?_⟩ <;>
    intro x <;> apply Sol.ext <;> intro a <;> simp [Sol.pre]
section Vertical
variable {D E : Type} [CommRing D] [CommRing E]
  [Algebra A D] [Algebra R D] [Algebra B E] [Algebra S E]
  [IsScalarTower R A D] [IsScalarTower S B E]
  {p : D →+* E}
include h
theorem vertical (hp : IsChange f p) : IsChange σ p := by
  refine ⟨fun r => ?_, fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · rw [IsScalarTower.algebraMap_apply R A D, hp.commutes, h.commutes,
      IsScalarTower.algebraMap_apply S B E]
  · have e₁ : ∀ a, x (p a) = y (p a) := DFunLike.congr_fun e
    apply Sol.ext
    change ∀ a, x.toRingHom a = y.toRingHom a
    refine DFunLike.congr_fun (hp.hom_ext (x := x.toRingHom) (y := y.toRingHom) ?_ e₁)
    change ∀ b, (x.toRingHom.comp (algebraMap B E)) b = (y.toRingHom.comp (algebraMap B E)) b
    refine DFunLike.congr_fun
      (h.hom_ext (x := x.toRingHom.comp (algebraMap B E)) (y := y.toRingHom.comp (algebraMap B E)) ?_ ?_)
    · intro s
      simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, Sol.coe_toRingHom, Sol.commutes]
    · intro a
      simp only [RingHom.comp_apply, ← hp.commutes, Sol.coe_toRingHom, e₁]
  · let y := (h.sol g).symm (x.comp (IsScalarTower.toAlgHom R A D))
    have u (a : A) : x.toRingHom (algebraMap A D a) = y.toRingHom (f a) := by simp [y]
    refine ⟨⟨hp.lift y.toRingHom x.toRingHom u, fun s => ?_⟩, Sol.ext fun a => hp.lift_apply ..⟩
    rw [IsScalarTower.algebraMap_apply S B E, hp.lift_algebraMap, y.commutes']
theorem of_vertical (hp : IsChange σ p)
    (hp' : ∀ a, p (algebraMap A D a) = algebraMap B E (f a)) : IsChange f p := by
  refine ⟨hp', fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · have u := hp.sol_ext (x := x.restrictScalars S) (y := y.restrictScalars S) (DFunLike.congr_fun e)
    exact Sol.ext fun a => by exact DFunLike.congr_fun u a
  · let t := g.comp (algebraMap S B)
    have ec (r : R) : x.toRingHom (algebraMap R D r) = t (σ r) := by
      rw [IsScalarTower.algebraMap_apply R A D, x.commutes', RingHom.comp_apply, h.commutes]; rfl
    let y := hp.lift t x.toRingHom ec
    refine ⟨⟨y, ?_⟩, Sol.ext fun a => hp.lift_apply ..⟩
    change ∀ b, (y.comp (algebraMap B E)) b = g b
    refine DFunLike.congr_fun (h.hom_ext ?_ ?_)
    · intro s
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, hp.lift_algebraMap]
      rfl
    · intro a
      rw [RingHom.comp_apply, ← hp', hp.lift_apply, x.commutes']
      rfl
end Vertical
section Unique
variable {B' : Type} [CommRing B'] [Algebra S B'] {f' : A →+* B'} (h' : IsChange σ f')
def compareHom : B →ₐ[S] B' where
  __ := h.lift (algebraMap S B') f' h'.commutes
  commutes' _ := h.lift_algebraMap ..
@[simp] theorem compareHom_apply (a : A) : h.compareHom h' (f a) = f' a := h.lift_apply ..
theorem compareHom_inv :
    (h'.compareHom h).comp (h.compareHom h') = AlgHom.id S B := by
  suffices ((h'.compareHom h).comp (h.compareHom h')).toRingHom = RingHom.id B from
    DFunLike.ext _ _ fun b => by exact DFunLike.congr_fun this b
  apply h.hom_ext <;> simp
def compare : B ≃ₐ[S] B' :=
  AlgEquiv.ofAlgHom (h.compareHom h') (h'.compareHom h)
    (h'.compareHom_inv h) (h.compareHom_inv h')
@[simp] theorem compare_apply (a : A) : h.compare h' (f a) = f' a := h.compareHom_apply ..
@[simp] theorem compare_symm : (h.compare h').symm = h'.compare h := rfl
end Unique
section Tensor
variable [Algebra R S]
theorem tensor (R S A : Type) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] :
    IsChange (algebraMap R S) (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom :=
  ⟨by intro; simp [← IsScalarTower.algebraMap_apply],
    fun _ => Sol.tensorEquiv.bijective⟩
variable (h : IsChange (algebraMap R S) f)
def tensorEquiv : S ⊗[R] A ≃ₐ[S] B :=
  (tensor R S A).compare h
@[simp] theorem tensorEquiv_tmul (s : S) (a : A) :
    h.tensorEquiv (s ⊗ₜ[R] a) = s • f a := by
  have : h.tensorEquiv (1 ⊗ₜ[R] a) = f a := (tensor R S A).compare_apply h a
  rw [← this, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
theorem of_tensorEquiv (e : S ⊗[R] A ≃ₐ[S] B) (he : ∀ a, e (1 ⊗ₜ[R] a) = f a) :
    IsChange (algebraMap R S) f := by
  have : f = e.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom :=
    DFunLike.ext _ _ fun a => (he a).symm
  rw [this]
  exact (ofEquiv e).comp (tensor R S A)
end Tensor
include h in
theorem induction {motive : B → Prop}
    (smul : ∀ s : S, ∀ a : A, motive (s • f a))
    (add : ∀ x y, motive x → motive y → motive (x+y)) (b : B) : motive b := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  obtain ⟨b,rfl⟩ := h.tensorEquiv.surjective b
  induction b with
  | zero => simpa using smul 0 0
  | add _ _ ha hb => rw [map_add]; exact add _ _ ha hb
  | tmul => rw [h.tensorEquiv_tmul]; apply smul
include h in
theorem span_range : Submodule.span S (Set.range f) = ⊤ := by
  rw [eq_top_iff]
  rintro b -
  induction b using h.induction with
  | smul => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
section Basis
variable {ι : Type*}
def basis (b : Basis ι R A) : Basis ι S B := by
  letI := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  exact (b.baseChange S).map h'.tensorEquiv.toLinearEquiv
@[simp] theorem basis_apply (b : Basis ι R A) (i : ι) :
    h.basis b i = f (b i) := by
  let := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  rw [basis, Basis.map_apply, Basis.baseChange_apply]
  exact (tensor R S A).compare_apply h' _
theorem basis_repr (b : Basis ι R A) (a : A) (i : ι) :
    (h.basis b).repr (f a) i = σ (b.repr a i) := by
  let := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  rw [basis, Basis.map_repr, LinearEquiv.trans_apply]
  have : h'.tensorEquiv.toLinearEquiv.symm (f a) = 1 ⊗ₜ[R] a := by
    apply h'.tensorEquiv.toLinearEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    exact ((tensor R S A).compare_apply h' _).symm
  rw [this, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  rfl
theorem of_basis (b : Basis ι R A) (c : Basis ι S B)
    (comm : ∀ r, f (algebraMap R A r) = algebraMap S B (σ r)) (hc : ∀ i, f (b i) = c i) :
    IsChange σ f := by
  let := σ.toAlgebra
  let u : S ⊗[R] A →ₐ[S] B :=
    { (tensor R S A).lift (algebraMap S B) f comm with
      commutes' := (tensor R S A).lift_algebraMap _ _ _ }
  have hu (a : A) : u (1 ⊗ₜ[R] a) = f a := (tensor R S A).lift_apply _ _ comm a
  have e : u.toLinearMap = ((b.baseChange S).equiv c (Equiv.refl _)).toLinearMap := by
    refine (b.baseChange S).ext fun i => ?_
    rw [LinearEquiv.coe_coe, Basis.equiv_apply, Basis.baseChange_apply]
    exact (hu _).trans (hc _)
  have bij : Function.Bijective u := by
    change Function.Bijective u.toLinearMap
    rw [e]
    exact ((b.baseChange S).equiv c (Equiv.refl _)).bijective
  exact of_tensorEquiv (AlgEquiv.ofBijective u bij) hu
end Basis
include h in
theorem injective [Module.Free R A] (hi : Function.Injective σ) :
    Function.Injective f := by
  let b := Module.Free.chooseBasis R A
  intro x y e
  apply b.repr.injective
  ext i
  apply hi
  rw [← h.basis_repr, ← h.basis_repr, e]
include h in
theorem surjective (hs : Function.Surjective σ) : Function.Surjective f := by
  intro b
  induction b using h.induction with
  | smul s a =>
    obtain ⟨r,rfl⟩ := hs s
    exact ⟨_, h.smul r a⟩
  | add _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨_, map_add f x y⟩
def solHomeomorph [TopologicalSpace K] [IsTopologicalRing K] (g : S →+* K) :
    Sol g B ≃ₜ Sol (g.comp σ) A where
  toEquiv := h.sol g
  continuous_toFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
  continuous_invFun := by
    change Continuous (h.sol g).symm
    refine (Sol.continuous_iff _).mpr fun b => ?_
    induction b using h.induction with
    | smul =>
      simp only [Sol.map_smul, sol_symm_apply]
      exact continuous_const.mul (Sol.continuous_apply _)
    | add _ _ hx hy =>
      simp only [map_add]
      exact hx.add hy
end IsChange
end OAI.NumberTheory.Transcendence
end
end
end
section
section
section
namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial Module TensorProduct
variable {k K E : Type} [Field k] [Field K] [Field E]
  {S : Type} [CommRing S]
namespace Line
theorem ext {L M : Line k} (h : L.d = M.d) : L = M := by
  cases L; cases M; cases h; rfl
structure Change (σ : k →+* K) (L : Line k) (M : Line K) : Prop where
  d : M.d = L.d.map σ
variable {L : Line k} {M : Line K} {N : Line E} {σ : k →+* K} {τ : K →+* E}
theorem change (L : Line k) (σ : k →+* K) : Change σ L (L.map σ) := ⟨rfl⟩
namespace Change
theorem id (L : Line k) : Change (RingHom.id k) L L := ⟨by simp⟩
theorem comp (h' : Change τ M N) (h : Change σ L M) : Change (τ.comp σ) L N :=
  ⟨by rw [h'.d, h.d, Polynomial.map_map]⟩
variable (h : Change σ L M)
include h
theorem eq : M = L.map σ := ext h.d
theorem eval₂_d (g : K →+* S) (z : S) : M.d.eval₂ g z = L.d.eval₂ (g.comp σ) z := by
  rw [h.d, eval₂_map]
theorem poles (ι : K →+* ℂ) : M.poles ι = L.poles (ι.comp σ) := by
  ext z
  rw [M.mem_poles, L.mem_poles, h.eval₂_d]
def sol : Sol ((algebraMap K M.R).comp σ) L.R :=
  L.eval _ M.t (by
    rw [← h.eval₂_d]
    exact M.eval_isUnit ⟨RingHom.id _, fun _ => rfl⟩)
def hom : L.R →+* M.R := h.sol.toRingHom
@[simp] theorem hom_t : h.hom L.t = M.t := L.eval_t ..
@[simp] theorem hom_base (a : k) : h.hom (algebraMap k L.R a) = algebraMap K M.R (σ a) :=
  h.sol.commutes _
@[simp] theorem hom_poly (p : k[X]) :
    h.hom (algebraMap k[X] L.R p) = algebraMap K[X] M.R (p.map σ) := by
  let y : Sol (algebraMap K M.R) M.R := ⟨RingHom.id _, fun _ => rfl⟩
  change h.sol _ = y (algebraMap K[X] M.R (p.map σ))
  rw [L.sol_poly, M.sol_poly, eval₂_map, show h.sol L.t = M.t from h.hom_t]
  rfl
theorem isChange : IsChange σ h.hom := by
  refine ⟨h.hom_base, fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · apply M.sol_ext
    rw [← h.hom_t]
    exact DFunLike.congr_fun e L.t
  · refine ⟨M.eval g (x L.t) (by rw [h.eval₂_d]; exact L.eval_isUnit x), L.sol_ext ?_⟩
    simp [Sol.pre]
theorem injective : Function.Injective h.hom := h.isChange.injective σ.injective
end Change
theorem hom_ext (L : Line k) {f g : L.R →+* S}
    (hb : ∀ r, f (algebraMap k L.R r) = g (algebraMap k L.R r)) (ht : f L.t = g L.t) :
    f = g := by
  have : (⟨f,hb⟩ : Sol (g.comp (algebraMap k L.R)) L.R) = ⟨g, fun _ => rfl⟩ :=
    L.sol_ext ht
  exact congrArg Sol.toRingHom this
theorem Change.hom_id (L : Line k) : (Change.id L).hom = RingHom.id L.R :=
  L.hom_ext (by simp) (by simp)
theorem Change.hom_comp (h' : Change τ M N) (h : Change σ L M) :
    (h'.comp h).hom = h'.hom.comp h.hom :=
  L.hom_ext (by simp) (by simp)
@[simp] theorem poles_map (L : Line k) (σ : k →+* K) (ι : K →+* ℂ) :
    (L.map σ).poles ι = L.poles (ι.comp σ) :=
  (L.change σ).poles ι
@[simp] theorem map_id (L : Line k) : L.map (RingHom.id k) = L := (Change.id L).eq.symm
theorem map_map (L : Line k) (σ : k →+* K) (τ : K →+* E) :
    (L.map σ).map τ = L.map (τ.comp σ) :=
  (((L.map σ).change τ).comp (L.change σ)).eq
end Line
variable {L : Line k} {M : Line K} {N : Line E} {σ : k →+* K} {τ : K →+* E}
namespace Cover
structure Change (σ : k →+* K) (A : Cover L) (B : Cover M) extends A →+* B where
  line : Line.Change σ L M
  isChangeR : IsChange line.hom toRingHom
variable {A : Cover L} {B : Cover M} {C : Cover N}
namespace Change
instance : FunLike (Change σ A B) A B where
  coe e := e.toRingHom
  coe_injective := by
    rintro ⟨e,_⟩ ⟨f,_⟩ h
    have : e = f := DFunLike.coe_injective h
    cases this; rfl
instance : RingHomClass (Change σ A B) A B where
  map_zero e := map_zero e.toRingHom
  map_add e := map_add e.toRingHom
  map_one e := map_one e.toRingHom
  map_mul e := map_mul e.toRingHom
theorem ext {e f : Change σ A B} (h : ∀ a, e a = f a) : e = f :=
  DFunLike.ext _ _ h
variable (e : Change σ A B)
@[simp] theorem coe_toRingHom : ⇑e.toRingHom = e := rfl
theorem isChange : IsChange σ e.toRingHom := e.line.isChange.vertical e.isChangeR
@[simp] theorem map_L (r : L.R) :
    e (algebraMap L.R A r) = algebraMap M.R B (e.line.hom r) :=
  e.isChangeR.commutes r
@[simp] theorem map_t : e A.t = B.t := by simp [t]
@[simp] theorem map_base (r : k) : e (algebraMap k A r) = algebraMap K B (σ r) :=
  e.isChange.commutes r
@[simp] theorem map_poly (p : k[X]) :
    e (algebraMap k[X] A p) = algebraMap K[X] B (p.map σ) := by
  rw [IsScalarTower.algebraMap_apply k[X] L.R A, map_L, e.line.hom_poly,
    ← IsScalarTower.algebraMap_apply]
theorem smul (r : k) (a : A) : e (r • a) = σ r • e a := e.isChange.smul r a
theorem smul_L (r : L.R) (a : A) : e (r • a) = e.line.hom r • e a := e.isChangeR.smul r a
theorem injective : Function.Injective e := e.isChange.injective σ.injective
theorem surjective (h : Function.Surjective σ) : Function.Surjective e :=
  e.isChange.surjective h
theorem induction {motive : B → Prop}
    (smul : ∀ s : K, ∀ a : A, motive (s • e a))
    (add : ∀ x y, motive x → motive y → motive (x+y)) (b : B) : motive b :=
  e.isChange.induction smul add b
theorem span_range : Submodule.span K (Set.range e) = ⊤ := e.isChange.span_range
def basis {ι : Type*} (b : Basis ι L.R A) : Basis ι M.R B := e.isChangeR.basis b
@[simp] theorem basis_apply {ι : Type*} (b : Basis ι L.R A) (i : ι) :
    e.basis b i = e (b i) := e.isChangeR.basis_apply b i
theorem basis_repr {ι : Type*} (b : Basis ι L.R A) (a : A) (i : ι) :
    (e.basis b).repr (e a) i = e.line.hom (b.repr a i) :=
  e.isChangeR.basis_repr b a i
include e in theorem deg : B.deg = A.deg := by
  change finrank M.R B = A.deg
  simpa using finrank_eq_card_basis (e.basis A.basis)
def pt (ι : K →+* S) : B.Pt ι ≃ A.Pt (ι.comp σ) := e.isChange.sol ι
@[simp] theorem pt_apply (ι : K →+* S) (p : B.Pt ι) (a : A) : e.pt ι p a = p (e a) := rfl
@[simp] theorem pt_symm_apply (ι : K →+* S) (p : A.Pt (ι.comp σ)) (a : A) :
    (e.pt ι).symm p (e a) = p a :=
  e.isChange.sol_symm_apply ι p a
@[simp] theorem z_pt (ι : K →+* S) (p : B.Pt ι) : A.z (e.pt ι p) = B.z p := by simp [z]
@[simp] theorem z_pt_symm (ι : K →+* S) (p : A.Pt (ι.comp σ)) :
    B.z ((e.pt ι).symm p) = A.z p := by
  rw [← e.z_pt, Equiv.apply_symm_apply]
def fiber (ι : K →+* S) (z : S) : B.Fiber ι z ≃ A.Fiber (ι.comp σ) z :=
  Equiv.subtypeEquiv (e.pt ι) (by simp)
@[simp] theorem fiber_apply (ι : K →+* S) (z : S) (p : B.Fiber ι z) :
    (e.fiber ι z p).val = e.pt ι p.val := rfl
@[simp] theorem fiber_symm_apply (ι : K →+* S) (z : S) (p : A.Fiber (ι.comp σ) z) :
    ((e.fiber ι z).symm p).val = (e.pt ι).symm p.val := rfl
section Homeomorph
variable [TopologicalSpace S] [IsTopologicalRing S] {ι : K →+* S} {ι₀ : k →+* S}
def homeo (h : ι.comp σ = ι₀) : B.Pt ι ≃ₜ A.Pt ι₀ :=
  (e.isChange.solHomeomorph ι).trans
    { toFun := fun p => p.ofEq h
      invFun := fun p => p.ofEq h.symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
      continuous_invFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _ }
@[simp] theorem homeo_apply (h : ι.comp σ = ι₀) (p : B.Pt ι) (a : A) :
    e.homeo h p a = p (e a) := rfl
@[simp] theorem homeo_symm_apply (h : ι.comp σ = ι₀) (p : A.Pt ι₀) (a : A) :
    (e.homeo h).symm p (e a) = p a :=
  DFunLike.congr_fun ((e.homeo h).apply_symm_apply p) _
@[simp] theorem z_homeo (h : ι.comp σ = ι₀) (p : B.Pt ι) :
    A.z (e.homeo h p) = B.z p := by simp [z]
@[simp] theorem z_homeo_symm (h : ι.comp σ = ι₀) (p : A.Pt ι₀) :
    B.z ((e.homeo h).symm p) = A.z p := by
  rw [← e.z_homeo h, Homeomorph.apply_symm_apply]
theorem continuous_pt (ι : K →+* S) : Continuous (e.pt ι) :=
  (e.homeo rfl).continuous
theorem continuous_pt_symm (ι : K →+* S) : Continuous (e.pt ι).symm :=
  (e.homeo rfl).symm.continuous
end Homeomorph
section Tensor
variable [Algebra k K]
def tensorEquiv (e : Change (algebraMap k K) A B) : K ⊗[k] A ≃ₐ[K] B :=
  e.isChange.tensorEquiv
@[simp] theorem tensorEquiv_tmul (e : Change (algebraMap k K) A B) (x : K) (a : A) :
    e.tensorEquiv (x ⊗ₜ[k] a) = x • e a :=
  e.isChange.tensorEquiv_tmul _ _
end Tensor
def ofIsChange (h : Line.Change σ L M) (f : A →+* B) (hf : IsChange σ f)
    (ht : f A.t = B.t) : Change σ A B where
  toRingHom := f
  line := h
  isChangeR := by
    refine h.isChange.of_vertical hf ?_
    change ∀ r, (f.comp (algebraMap L.R A)) r = ((algebraMap M.R B).comp h.hom) r
    refine DFunLike.congr_fun (L.hom_ext ?_ ?_)
    · intro r
      simp [← IsScalarTower.algebraMap_apply, hf.commutes]
    · simpa [t] using ht
def comp (d : Change τ B C) (e : Change σ A B) : Change (τ.comp σ) A C :=
  ofIsChange (d.line.comp e.line) _ (d.isChange.comp e.isChange) (by simp)
@[simp] theorem comp_apply (d : Change τ B C) (e : Change σ A B) (a : A) :
    d.comp e a = d (e a) := rfl
def ofEquiv {A' : Cover L} (f : A ≃ₐ[L.R] A') : Change (RingHom.id k) A A' where
  toRingHom := f.toAlgHom.toRingHom
  line := Line.Change.id L
  isChangeR := by
    rw [Line.Change.hom_id]
    exact .ofEquiv f
@[simp] theorem ofEquiv_apply {A' : Cover L} (f : A ≃ₐ[L.R] A') (a : A) :
    ofEquiv f a = f a := rfl
def id (A : Cover L) : Change (RingHom.id k) A A := ofEquiv (AlgEquiv.refl)
@[simp] theorem id_apply (a : A) : id A a = a := rfl
def ofEq {σ' : k →+* K} (h : σ = σ') : Change σ' A B where
  toRingHom := e.toRingHom
  line := h ▸ e.line
  isChangeR := by subst σ'; exact e.isChangeR
@[simp] theorem ofEq_apply {σ' : k →+* K} (h : σ = σ') (a : A) :
    e.ofEq h a = e a := rfl
variable {A' : Cover L} {B' : Cover M}
theorem hom_ext {f g : B →ₐ[M.R] B'} (h : ∀ a, f (e a) = g (e a)) : f = g := by
  have p : f.toRingHom = g.toRingHom := e.isChangeR.hom_ext (by simp) h
  exact DFunLike.ext _ _ fun _ => by exact DFunLike.congr_fun p _
def lift (f : A →+* B')
    (hf : ∀ r, f (algebraMap L.R A r) = algebraMap M.R B' (e.line.hom r)) :
    B →ₐ[M.R] B' where
  __ := e.isChangeR.lift (algebraMap M.R B') f hf
  commutes' := e.isChangeR.lift_algebraMap _ _ _
@[simp] theorem lift_apply (f : A →+* B') (hf) (a : A) :
    e.lift f hf (e a) = f a := e.isChangeR.lift_apply _ f hf a
def hom (e' : Change σ A' B') (f : A →ₐ[L.R] A') : B →ₐ[M.R] B' :=
  e.lift (e'.toRingHom.comp f.toRingHom) (by simp)
@[simp] theorem hom_apply (e' : Change σ A' B') (f : A →ₐ[L.R] A') (a : A) :
    e.hom e' f (e a) = e' (f a) := by simp [hom]
theorem hom_id : e.hom e (AlgHom.id L.R A) = AlgHom.id M.R B :=
  e.hom_ext (by simp)
theorem hom_comp {A'' : Cover L} {B'' : Cover M}
    (e' : Change σ A' B') (e'' : Change σ A'' B'')
    (f : A' →ₐ[L.R] A'') (g : A →ₐ[L.R] A') :
    e.hom e'' (f.comp g) = (e'.hom e'' f).comp (e.hom e' g) :=
  e.hom_ext (by simp)
def equiv (e' : Change σ A' B') (f : A ≃ₐ[L.R] A') : B ≃ₐ[M.R] B' :=
  AlgEquiv.ofAlgHom (e.hom e' f.toAlgHom) (e'.hom e f.symm.toAlgHom)
    (e'.hom_ext (by simp)) (e.hom_ext (by simp))
@[simp] theorem equiv_apply (e' : Change σ A' B') (f : A ≃ₐ[L.R] A') (a : A) :
    e.equiv e' f (e a) = e' (f a) :=
  e.hom_apply e' f.toAlgHom a
@[simp] theorem equiv_symm (e' : Change σ A' B') (f : A ≃ₐ[L.R] A') :
    (e.equiv e' f).symm = e'.equiv e f.symm := rfl
def compare (e' : Change σ A B') : B ≃ₐ[M.R] B' := e.equiv e' .refl
@[simp] theorem compare_apply (e' : Change σ A B') (a : A) :
    e.compare e' (e a) = e' a := e.equiv_apply _ _ _
@[simp] theorem compare_symm (e' : Change σ A B') :
    (e.compare e').symm = e'.compare e := rfl
@[simp] theorem pt_pull (e' : Change σ A' B') (f : A →ₐ[L.R] A')
    (ι : K →+* S) (p : B'.Pt ι) :
    e.pt ι (pull (e.hom e' f) p) = pull f (e'.pt ι p) := by
  apply Sol.ext; intro; simp
@[simp] theorem pt_symm_pull (e' : Change σ A' B') (f : A →ₐ[L.R] A')
    (ι : K →+* S) (p : A'.Pt (ι.comp σ)) :
    (e.pt ι).symm (pull f p) = pull (e.hom e' f) ((e'.pt ι).symm p) := by
  apply (e.pt ι).injective; simp
end Change
end Cover
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.IsChange
open TensorProduct
variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
  {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra S B] {f : A →+* B}
theorem finite (h : IsChange σ f) [Module.Finite R A] : Module.Finite S B := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  exact .equiv h.tensorEquiv.toLinearEquiv
theorem etale (h : IsChange σ f) [Algebra.Etale R A] : Algebra.Etale S B := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  exact .of_equiv h.tensorEquiv
end OAI.NumberTheory.Transcendence.IsChange
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Polynomial TensorProduct
variable {k K : Type} [Field k] [Field K]
  {L : Line k} {M : Line K} {σ : k →+* K} (A : Cover L)
section OfChange
variable (h : Line.Change σ L M)
  {B : Type} [CommRing B] [Algebra K B] {f : A →+* B} (hf : IsChange σ f)
def ofChangeHom : M.R →+* B :=
  h.isChange.lift (algebraMap K B) (f.comp (algebraMap L.R A)) fun r => by
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, hf.commutes]
theorem ofChangeHom_base (r : K) :
    A.ofChangeHom h hf (algebraMap K M.R r) = algebraMap K B r :=
  h.isChange.lift_algebraMap ..
theorem ofChangeHom_hom (r : L.R) :
    A.ofChangeHom h hf (h.hom r) = f (algebraMap L.R A r) :=
  h.isChange.lift_apply ..
def ofChange : Cover M := by
  letI := (A.ofChangeHom h hf).toAlgebra
  letI : IsScalarTower K M.R B :=
    .of_algebraMap_eq fun r => (A.ofChangeHom_base h hf r).symm
  have hb : IsChange h.hom f :=
    h.isChange.of_vertical hf (fun r => (A.ofChangeHom_hom h hf r).symm)
  letI := Algebra.compHom B (algebraMap K[X] M.R)
  exact {
    carrier := B
    towerPoly := .of_algebraMap_eq fun _ => rfl
    finite := hb.finite
    etale := hb.etale }
def ofChangeChange : Change σ A (A.ofChange h hf) :=
  Change.ofIsChange h f hf (by
    change f (algebraMap L.R A L.t) = A.ofChangeHom h hf M.t
    rw [← h.hom_t, ofChangeHom_hom])
end OfChange
section Tensor
variable (K) [Algebra k K]
def tensor : Cover (L.map (algebraMap k K)) :=
  A.ofChange (L.change (algebraMap k K)) (IsChange.tensor k K A)
def tensorChange : Change (algebraMap k K) A (A.tensor K) :=
  A.ofChangeChange (L.change _) (IsChange.tensor k K A)
theorem tensorChange_apply (a : A) :
    (A.tensorChange K a : K ⊗[k] A) = 1 ⊗ₜ[k] a := rfl
end Tensor
def mapTo (h : Line.Change σ L M) : Cover M :=
  letI := σ.toAlgebra
  A.ofChange h (IsChange.tensor k K A)
def changeTo (h : Line.Change σ L M) : Change σ A (A.mapTo h) :=
  letI := σ.toAlgebra
  A.ofChangeChange h (IsChange.tensor k K A)
def map (σ : k →+* K) : Cover (L.map σ) := A.mapTo (L.change σ)
def change (σ : k →+* K) : Change σ A (A.map σ) := A.changeTo (L.change σ)
@[simp] theorem deg_map (σ : k →+* K) : (A.map σ).deg = A.deg := (A.change σ).deg
section Restrict
variable [Algebra k K]
theorem isChange_base (h : Line.Change (algebraMap k K) L M) :
    letI := h.hom.toAlgebra
    IsChange (algebraMap k L.R) (algebraMap K M.R) := by
  let := h.hom.toAlgebra
  refine ⟨fun r => (h.hom_base r).symm, fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · have : x.toRingHom = y.toRingHom := h.isChange.hom_ext
      (DFunLike.congr_fun e) fun r => (x.commutes r).trans (y.commutes r).symm
    exact Sol.ext fun _ => by exact DFunLike.congr_fun this _
  · exact ⟨⟨h.isChange.lift x.toRingHom g (fun r => (x.commutes r).symm),
       fun r => h.isChange.lift_apply ..⟩, Sol.ext fun a => h.isChange.lift_algebraMap ..⟩
variable [CharZero k] [FiniteDimensional k K]
theorem finite_etale_extension : Algebra.Etale k K := by
  have : Algebra.FormallyEtale k K := Algebra.FormallyEtale.of_isSeparable k K
  have : Algebra.FinitePresentation k K :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact {}
variable (h : Line.Change (algebraMap k K) L M)
  (B : Cover M)
def restrict : Cover L := by
  letI := h.hom.toAlgebra
  letI := Algebra.compHom B h.hom
  have : IsScalarTower L.R M.R B := .of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale k K := finite_etale_extension
  have hb : IsChange (algebraMap k L.R) (algebraMap K M.R) := isChange_base h
  have : Module.Finite L.R M.R := hb.finite
  have : Algebra.Etale L.R M.R := hb.etale
  have : Module.Finite L.R B := .trans M.R _
  have : Algebra.Etale L.R B := .comp _ M.R _
  exact Cover.ofRing L B
theorem restrict_algebraMap (a : k) :
    (algebraMap k (B.restrict h) a : B) = algebraMap K B (algebraMap k K a) := by
  change algebraMap M.R B (h.hom (algebraMap k L.R a)) = _
  rw [h.hom_base, ← IsScalarTower.algebraMap_apply]
theorem restrict_t : ((B.restrict h).t : B) = B.t :=
  congrArg (algebraMap M.R B) h.hom_t
variable {S : Type} [CommRing S] {ι : K →+* S}
def restrictPt (p : B.Pt ι) : (B.restrict h).Pt (ι.comp (algebraMap k K)) :=
  ⟨p.toRingHom, fun r => by rw [restrict_algebraMap]; exact p.commutes _⟩
theorem restrictPt_apply (p : B.Pt ι) (b : B) : B.restrictPt h p b = p b := rfl
theorem z_restrictPt (p : B.Pt ι) :
    (B.restrict h).z (B.restrictPt h p) = B.z p :=
  congrArg p (B.restrict_t h)
theorem injective_restrictPt : Function.Injective (B.restrictPt h (ι := ι)) :=
  fun _ _ e => Sol.ext fun b => DFunLike.congr_fun e (show B.restrict h from b)
theorem continuous_restrictPt [TopologicalSpace S] :
    Continuous (B.restrictPt h (ι := ι)) :=
  (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
end Restrict
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end
section
section
section
namespace OAI.NumberTheory.Transcendence
open Module Polynomial
variable {R A S B K : Type} [CommRing R] [CommRing A] [CommRing S]
  [CommRing B] [Field K] [Algebra R A] [Algebra S B]
  {σ : R →+* S} {τ : R →+* K}
namespace IsChange
variable {f : A →+* B} (h : IsChange σ f)
theorem leftMulMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι R A) (a : A) :
    Algebra.leftMulMatrix (h.basis b) (f a) = (Algebra.leftMulMatrix b a).map σ := by
  ext i j
  rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, h.basis_apply, ← map_mul,
    h.basis_repr, Algebra.leftMulMatrix_eq_repr_mul]
include h
variable [Module.Free R A] [Module.Finite R A]
theorem trace (a : A) : σ (Algebra.trace R A a) = Algebra.trace S B (f a) := by
  classical
  let b := Free.chooseBasis R A
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace (h.basis b),
    h.leftMulMatrix]
  simp [Matrix.trace]
theorem charpoly [Module.Free S B] [Module.Finite S B] (a : A) :
    (Algebra.lmul R A a).charpoly.map σ = (Algebra.lmul S B (f a)).charpoly := by
  classical
  let b := Free.chooseBasis R A
  rw [← LinearMap.charpoly_toMatrix _ b,
    ← LinearMap.charpoly_toMatrix _ (h.basis b),
    ← Algebra.leftMulMatrix_apply, ← Algebra.leftMulMatrix_apply,
    h.leftMulMatrix, Matrix.charpoly_map]
end IsChange
namespace Sol
variable {I J : Type}
def evalMap (x : I → Sol σ A) : A →+* (I → S) :=
  RingHom.pi fun i => (x i).toRingHom
@[simp] theorem evalMap_apply (x : I → Sol σ A) (a : A) (i : I) :
    evalMap x a i = x i a := rfl
def IsSplitting (x : I → Sol σ A) : Prop := IsChange σ (evalMap x)
namespace IsSplitting
variable {x : I → Sol σ A} (h : IsSplitting x)
theorem isChange (h : IsSplitting x) : IsChange σ (evalMap x) := h
def basis (b : Basis J R A) : Basis J S (I → S) := h.isChange.basis b
@[simp] theorem basis_apply (b : Basis J R A) (j : J) (i : I) :
    h.basis b j i = x i (b j) := by simp [basis]
theorem of_basis (b : Basis J R A) (c : Basis J S (I → S))
    (hc : ∀ j i, c j i = x i (b j)) : IsSplitting x :=
  IsChange.of_basis b c (by intro; ext; exact Sol.commutes ..) (fun j => funext fun i => (hc j i).symm)
include h in
theorem reindex (e : J ≃ I) : IsSplitting (fun j => x (e j)) := by
  have he := IsChange.ofEquiv (AlgEquiv.piCongrLeft' S (fun _ : I => S) e.symm)
  exact he.comp h.isChange
include h in
theorem injective [Nontrivial S] : Function.Injective x := by
  classical
  intro i j hij
  have H (b : I → S) : b i = b j := by
    induction b using h.isChange.induction with
    | smul => simp [hij]
    | add _ _ h₁ h₂ => simp [h₁,h₂]
  by_contra hne
  simpa [hne] using H (Pi.single j 1)
variable [Fintype I]
theorem leftMulMatrix_pi [DecidableEq I] (a : I → S) :
    Algebra.leftMulMatrix (Pi.basisFun S I) a = Matrix.diagonal a := by
  ext
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp [Pi.single_apply, Matrix.diagonal_apply]
theorem iff_isUnit_det [DecidableEq I] (b : Basis I R A) :
    IsSplitting x ↔ IsUnit (Matrix.of fun i j => x i (b j)).det := by
  let v : I → I → S := fun j i => x i (b j)
  let c := Pi.basisFun S I
  have hv : Matrix.of (fun i j => x i (b j)) = c.toMatrix v := by
    ext; simp [c, Basis.toMatrix_apply, v]
  rw [hv]
  change IsSplitting x ↔ IsUnit (c.det v)
  constructor
  · intro h'
    have : v = h'.basis b := by ext; simp [v]
    rw [this]
    exact c.isUnit_det _
  · intro h'
    obtain ⟨hl, hs⟩ := c.is_basis_iff_det.mpr h'
    exact of_basis b (.mk hl hs.ge) (by simp [v])
variable [Module.Free R A] [Module.Finite R A]
include h
theorem trace (a : A) : σ (Algebra.trace R A a) = ∑ i, x i a := by
  classical
  rw [h.isChange.trace, Algebra.trace_eq_matrix_trace (Pi.basisFun S I),
    leftMulMatrix_pi, Matrix.trace_diagonal]
  rfl
theorem charpoly (a : A) :
    (Algebra.lmul R A a).charpoly.map σ = ∏ i, (X - C (x i a)) := by
  classical
  rw [h.isChange.charpoly,
    ← LinearMap.charpoly_toMatrix _ (Pi.basisFun S I),
    ← Algebra.leftMulMatrix_apply, leftMulMatrix_pi, Matrix.charpoly_diagonal]
  rfl
theorem card [Nontrivial S] : Fintype.card I = finrank R A := by
  have : Nontrivial R := σ.domain_nontrivial
  simpa using finrank_eq_card_basis (h.basis (Module.finBasis R A))
theorem map [Nontrivial S] {T : Type} [CommRing T] (g : S →+* T) :
    IsSplitting (fun i => (x i).map g) := by
  classical
  have : Nontrivial R := σ.domain_nontrivial
  let b := (Module.finBasis R A).reindex (Fintype.equivFinOfCardEq h.card).symm
  rw [iff_isUnit_det b]
  have u := ((iff_isUnit_det b).mp h).map g
  rw [RingHom.map_det] at u
  exact u
end IsSplitting
theorem linearIndependent (b : Basis J R A) :
    LinearIndependent K (fun x : Sol τ A => (fun j => x (b j))) := by
  let := τ.toAlgebra
  change LinearIndependent K (fun x : Sol (algebraMap R K) A => (fun j => x (b j)))
  let f : (A →ₗ[R] K) →ₗ[K] J → K := ⟨⟨fun u j => u (b j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hf : Function.Injective f := fun _ _ e => b.ext (congrFun e)
  exact ((linearIndependent_algHom_toLinearMap R A K).map' f
    (LinearMap.ker_eq_bot.mpr hf)).comp equivAlgHom equivAlgHom.injective
section Field
variable [Module.Free R A] [Module.Finite R A]
theorem finite (τ : R →+* K) : Finite (Sol τ A) :=
  (linearIndependent (Free.chooseBasis R A)).finite
theorem card_le (τ : R →+* K) [Fintype (Sol τ A)] :
    Fintype.card (Sol τ A) ≤ finrank R A := by
  have : Nontrivial R := τ.domain_nontrivial
  simpa using (linearIndependent (τ := τ) (Module.finBasis R A)).fintype_card_le_finrank
namespace IsSplitting
variable {x : I → Sol τ A} [Fintype I]
theorem of_injective (hi : Function.Injective x) (hc : Fintype.card I = finrank R A) :
    IsSplitting x := by
  classical
  have : Nontrivial R := τ.domain_nontrivial
  let b := (Module.finBasis R A).reindex (Fintype.equivFinOfCardEq hc).symm
  rw [iff_isUnit_det b, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact (linearIndependent b).comp x hi
theorem bijective (h : IsSplitting x) : Function.Bijective x := by
  have : Finite (Sol τ A) := finite τ
  let := Fintype.ofFinite (Sol τ A)
  exact (Fintype.bijective_iff_injective_and_card x).mpr ⟨h.injective,
    le_antisymm (Fintype.card_le_of_injective x h.injective)
      (h.card.symm ▸ card_le τ)⟩
theorem card_sol (h : IsSplitting x) [Fintype (Sol τ A)] :
    Fintype.card (Sol τ A) = finrank R A :=
  (Fintype.card_congr (Equiv.ofBijective x h.bijective).symm).trans h.card
end IsSplitting
open TensorProduct
theorem card_of_finiteSplit [Algebra R K] [Algebra.IsFiniteSplit K (K ⊗[R] A)]
    [Fintype (Sol (algebraMap R K) A)] :
    Fintype.card (Sol (algebraMap R K) A) = finrank R A := by
  obtain ⟨n,⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun K (K ⊗[R] A)
  have h := (IsChange.ofEquiv e).comp (IsChange.tensor R K A)
  let f := e.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  let x (i : Fin n) : Sol (algebraMap R K) A :=
    ⟨(Pi.evalRingHom (fun _ => K) i).comp f, fun r => congrFun (h.commutes r) i⟩
  have : IsSplitting x := h
  exact this.card_sol
variable [Algebra.Etale R A] [IsAlgClosed K]
theorem card (τ : R →+* K) [Fintype (Sol τ A)] :
    Fintype.card (Sol τ A) = finrank R A := by
  let := τ.toAlgebra
  change Fintype.card (Sol (algebraMap R K) A) = _
  exact card_of_finiteSplit
theorem isSplitting (τ : R →+* K) : IsSplitting (fun x : Sol τ A => x) := by
  have : Finite (Sol τ A) := finite τ
  let := Fintype.ofFinite (Sol τ A)
  exact .of_injective (fun _ _ h => h) (card τ)
theorem exists_isSplitting [Fintype I] (b : Basis I R A) (τ : R →+* K) :
    ∃ x : I → Sol τ A, IsSplitting x := by
  have : Nontrivial R := τ.domain_nontrivial
  have : Finite (Sol τ A) := finite τ
  let := Fintype.ofFinite (Sol τ A)
  exact ⟨_, (isSplitting τ).reindex (Fintype.equivOfCardEq
    (by rw [card τ, finrank_eq_card_basis b]))⟩
end Field
end Sol
open scoped Matrix
variable {I J : Type}
theorem Sol.IsSplitting.discr [Fintype I] [DecidableEq I]
    [Module.Free R A] [Module.Finite R A]
    {x : I → Sol σ A} (h : Sol.IsSplitting x) (v : I → A) :
    σ (Algebra.discr R v) = (Matrix.of fun i j => x i (v j)).det ^ 2 := by
  rw [Algebra.discr_def, RingHom.map_det, sq]
  let M := Matrix.of fun i j => x i (v j)
  have : σ.mapMatrix (Algebra.traceMatrix R v) = Mᵀ * M := by
    ext i j
    change σ (Algebra.traceMatrix R v i j) = _
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, h.trace, Matrix.mul_apply, M]
  rw [this, Matrix.det_mul, Matrix.det_transpose]
namespace EtaleTrace
theorem isUnit_of_map_ne_zero (r : R)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (τ : R →+* K), τ r ≠ 0) :
    IsUnit r := by
  by_contra hn
  obtain ⟨m,hm,le⟩ :=
    Ideal.exists_le_maximal (Ideal.span {r}) (mt Ideal.span_singleton_eq_top.mp hn)
  let := Ideal.Quotient.field m
  let K := AlgebraicClosure (R ⧸ m)
  apply h K ((algebraMap (R ⧸ m) K).comp (Ideal.Quotient.mk m))
  have : Ideal.Quotient.mk m r = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (le (Ideal.subset_span rfl))
  simp [this]
theorem isUnit_discr [Algebra.Etale R A] [Fintype I] [DecidableEq I] (b : Basis I R A) :
    IsUnit (Algebra.discr R b) := by
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  refine isUnit_of_map_ne_zero _ fun K _ _ τ => ?_
  obtain ⟨x,h⟩ := Sol.exists_isSplitting b τ
  rw [h.discr]
  exact ((Sol.IsSplitting.iff_isUnit_det b).mp h).pow 2 |>.ne_zero
def Dual (b c : Basis I R A) : Prop :=
  ∀ a i, Algebra.trace R A (a * c i) = b.repr a i
theorem dual_iff [DecidableEq I] (b c : Basis I R A) :
    Dual b c ↔ ∀ i j, Algebra.trace R A (b i * c j) = if i = j then 1 else 0 := by
  constructor
  · intro h i j; rw [h (b i) j, Basis.repr_self, Finsupp.single_apply]
  · intro h a i
    have H : Algebra.traceForm R A (c i) = b.coord i := by
      refine b.ext fun j => ?_
      rw [Algebra.traceForm_apply, mul_comm, h]
      simp [Finsupp.single_apply]
    rw [mul_comm, ← Algebra.traceForm_apply, H]
    rfl
theorem exists_dual_of_discr [Fintype I] [DecidableEq I]
    (b : Basis I R A) (h : IsUnit (Algebra.discr R b)) :
    ∃ c : Basis I R A, Dual b c := by
  have hM : IsUnit (LinearMap.toMatrix b b.dualBasis (Algebra.traceForm R A)).det := by
    have eq : LinearMap.toMatrix b b.dualBasis (Algebra.traceForm R A) =
        Algebra.traceMatrix R b := by
      ext i j
      rw [LinearMap.toMatrix_apply, Algebra.traceMatrix_apply]
      simp [Algebra.traceForm_apply, mul_comm]
    rw [eq, ← Algebra.discr_def]
    exact h
  let e := LinearEquiv.ofIsUnitDet hM
  refine ⟨b.dualBasis.map e.symm, fun a i => ?_⟩
  rw [mul_comm, ← Algebra.traceForm_apply, Basis.map_apply]
  change e _ a = _
  rw [LinearEquiv.apply_symm_apply]
  simp
theorem exists_dual [Finite I] [Algebra.Etale R A] (b : Basis I R A) :
    ∃ c : Basis I R A, Dual b c := by
  classical
  let := Fintype.ofFinite I
  exact exists_dual_of_discr b (isUnit_discr b)
def dual [Finite I] [Algebra.Etale R A] (b : Basis I R A) : Basis I R A :=
  (exists_dual b).choose
theorem dual_spec [Finite I] [Algebra.Etale R A] (b : Basis I R A) :
    Dual b (dual b) :=
  (exists_dual b).choose_spec
namespace Dual
variable {b c : Basis I R A} (d : Dual b c)
include d
theorem symm : Dual c b := by
  classical
  rw [dual_iff] at *
  intro i j
  rw [mul_comm, d, eq_comm (a := j)]
theorem trace (a : A) (i : I) : Algebra.trace R A (a * c i) = b.repr a i := d _ _
theorem ext {a a' : A} (h : ∀ y, Algebra.trace R A (a * y) = Algebra.trace R A (a' * y)) :
    a = a' :=
  b.repr.injective <| Finsupp.ext fun i => by rw [← d.trace, ← d.trace]; exact h _
theorem unique {c' : Basis I R A} (d' : Dual b c') : c = c' := by
  ext i
  exact d.ext fun y => by rw [mul_comm, d.trace, mul_comm, d'.trace]
theorem transpose (a : A) (i j : I) :
    b.repr (a * b i) j = c.repr (a * c j) i := by
  rw [← d.trace, ← d.symm.trace, mul_right_comm]
theorem change {f : A →+* B} (h : IsChange σ f) [Finite I] :
    Dual (h.basis b) (h.basis c) := by
  classical
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  rw [dual_iff] at *
  intro i j
  rw [h.basis_apply, h.basis_apply, ← map_mul, ← h.trace, d]
  split <;> simp
variable [Fintype I]
theorem sum_mul : ∑ i, b i * c i = 1 := by
  classical
  refine d.ext fun y => ?_
  rw [one_mul]
  conv_lhs =>
    rw [Finset.sum_mul, map_sum]
    arg 2; ext i
    rw [mul_comm, ← mul_assoc, d.trace]
  rw [Algebra.trace_eq_matrix_trace b y]
  simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul]
theorem casimir {V : Type} [AddCommMonoid V] [Module R V]
    (f : A →ₗ[R] A →ₗ[R] V) (a : A) :
    ∑ i, f (a * b i) (c i) = ∑ i, f (b i) (a * c i) := by
  conv_lhs =>
    arg 2; ext i
    rw [← b.sum_repr (a * b i)]
  conv_rhs =>
    arg 2; ext i
    rw [← c.sum_repr (a * c i)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, d.transpose]
  rw [Finset.sum_comm]
open KaehlerDifferential
theorem D_zero (a : A) : D R A a = 0 := by
  let f : A →ₗ[R] A →ₗ[R] Ω[A⁄R] := LinearMap.mk₂ R (fun x y => x • D R A y)
    (fun _ _ _ => add_smul ..)
    (fun _ _ _ => smul_assoc ..)
    (fun _ _ _ => by simp [smul_add])
    (fun _ _ _ => by rw [Derivation.map_smul, smul_comm])
  have e : ∑ i, (a * b i) • D R A (c i) = ∑ i, b i • D R A (a * c i) :=
    d.casimir f a
  simp only [Derivation.leibniz, smul_add, Finset.sum_add_distrib, ← mul_smul,
    mul_comm (b _) a, ← Finset.sum_smul, d.sum_mul, one_smul] at e
  exact (add_eq_left.mp e.symm)
theorem unramified : Algebra.FormallyUnramified R A := by
  rw [Algebra.formallyUnramified_iff]
  have H (x : Ω[A⁄R]) : x = 0 := by
    have : Submodule.span A (Set.range (D R A)) ≤ ⊥ := by
      rw [Submodule.span_le]
      rintro _ ⟨a,rfl⟩
      exact d.D_zero a
    rw [span_range_derivation] at this
    exact this (Submodule.mem_top (x := x))
  exact ⟨fun x y => (H x).trans (H y).symm⟩
theorem etale : Algebra.Etale R A := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have := d.unramified
  have : Module.FinitePresentation R A := Module.finitePresentation_of_projective _ _
  have := Algebra.FinitePresentation.of_finitePresentation (R := R) (S := A)
  exact .of_formallyUnramified_of_flat
theorem eq_mul (x y : Sol σ A) (a : A) :
    (∑ i, x (b i) * y (c i)) * x a = (∑ i, x (b i) * y (c i)) * y a := by
  let := σ.toAlgebra
  let f : A →ₗ[R] A →ₗ[R] S := LinearMap.mk₂ R (fun a b => x a * y b)
    (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by rw [Sol.map_smul, mul_assoc, Algebra.smul_def]; rfl)
    (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by rw [Sol.map_smul, mul_left_comm, Algebra.smul_def]; rfl)
  have e : ∑ i, x (a * b i) * y (c i) = ∑ i, x (b i) * y (a * c i) := d.casimir f a
  simpa only [Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc, mul_comm, mul_left_comm] using e
theorem dot_self (x : Sol σ A) : ∑ i, x (b i) * x (c i) = 1 := by
  simp only [← map_mul, ← map_sum, d.sum_mul, map_one]
theorem idempotent (x y : Sol σ A) : IsIdempotentElem (∑ i, x (b i) * y (c i)) := by
  unfold IsIdempotentElem
  conv_lhs =>
    rw [Finset.mul_sum]
    arg 2; ext i
    rw [← mul_assoc, d.eq_mul x y (b i), mul_assoc]
  rw [← Finset.mul_sum, d.dot_self, mul_one]
theorem dot_zero [IsDomain S] {x y : Sol σ A} (h : x ≠ y) :
    ∑ i, x (b i) * y (c i) = 0 :=
  by_contra fun hn => h (Sol.ext fun a => mul_left_cancel₀ hn (d.eq_mul x y a))
end Dual
theorem etale_iff_discr [Fintype I] [DecidableEq I] (b : Basis I R A) :
    Algebra.Etale R A ↔ IsUnit (Algebra.discr R b) := by
  constructor
  · intro h
    exact isUnit_discr b
  · intro h
    obtain ⟨_,hd⟩ := exists_dual_of_discr b h
    exact hd.etale
end EtaleTrace
namespace Sol.IsSplitting
variable [Fintype I] {x : I → Sol σ A} (h : Sol.IsSplitting x)
  {b c : Basis J R A} (d : EtaleTrace.Dual b c)
include h d
theorem repr (v : I → S) (j : J) [Finite J] :
    (h.basis b).repr v j = ∑ i, v i * x i (c j) := by
  classical
  rw [basis,
    ← (d.change h.isChange).trace, Algebra.trace_eq_matrix_trace (Pi.basisFun S I),
    leftMulMatrix_pi, Matrix.trace_diagonal]
  simp [Pi.mul_apply, evalMap_apply]
theorem coord [DecidableEq J] [Finite J] (j j' : J) :
    ∑ i, x i (b j) * x i (c j') = if j = j' then 1 else 0 := by
  simp only [← h.basis_apply b]
  rw [← h.repr d, Basis.repr_self, Finsupp.single_apply]
theorem dot [DecidableEq I] [Fintype J] (i i' : I) :
    ∑ j, x i (b j) * x i' (c j) = if i = i' then 1 else 0 := by
  have e := congrFun ((h.basis b).sum_repr (Pi.single i' 1)) i
  simp [Finset.sum_apply, h.repr d, Pi.single_apply] at e
  simpa only [mul_comm] using e
theorem matrix_mul [DecidableEq I] [Fintype J] :
    (Matrix.of fun i j => x i (b j)) * (Matrix.of fun j i => x i (c j)) = 1 := by
  ext i i'
  simp [Matrix.mul_apply, h.dot d, Matrix.one_apply]
theorem mul_matrix [DecidableEq J] [Finite J] :
    (Matrix.of fun j i => x i (c j)) * (Matrix.of fun i j => x i (b j)) = 1 := by
  ext j j'
  simp [Matrix.mul_apply, h.coord d.symm, Matrix.one_apply]
end Sol.IsSplitting
variable [Module.Free R A] [Module.Finite R A]
theorem IsChange.norm {f : A →+* B} (h : IsChange σ f) (a : A) :
    σ (Algebra.norm R a) = Algebra.norm S (f a) := by
  classical
  let b := Free.chooseBasis R A
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det (h.basis b),
    h.leftMulMatrix, RingHom.map_det]
  rfl
namespace Sol.IsSplitting
variable {x : I → Sol σ A} (h : Sol.IsSplitting x)
include h
theorem norm [Fintype I] (a : A) : σ (Algebra.norm R a) = ∏ i, x i a := by
  classical
  rw [h.isChange.norm, Algebra.norm_eq_matrix_det (Pi.basisFun S I),
    leftMulMatrix_pi, Matrix.det_diagonal]
  rfl
theorem idempotent_zero [IsDomain R] [Nontrivial S] {a : A}
    (ha : IsIdempotentElem a) (hx : ∀ i, x i a = 0) : a = 0 := by
  have hn : σ (Algebra.norm R (1 - a)) = 1 := by
    have : evalMap x (1 - a) = 1 := by ext; rw [evalMap_apply]; simp [hx]
    rw [h.isChange.norm, this, map_one]
  have hn' : Algebra.norm R (1 - a) ≠ 0 :=
    fun e => zero_ne_one (by rwa [e, map_zero] at hn)
  rw [Algebra.norm_apply, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot,
    not_ne_iff, LinearMap.ker_eq_bot] at hn'
  apply hn'
  change (1 - a)*a = (1 - a)*0
  simp [sub_mul, ha.eq]
end Sol.IsSplitting
end OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Module Polynomial
variable {k K : Type} [Field k] [Field K] {L : Line k} (A : Cover L)
  {S : Type} [CommRing S] {ι : k →+* S} {z : S}
  {I J : Type}
def charpoly (a : A) : L.R[X] := (Algebra.lmul L.R A a).charpoly
def traceDual (b : Basis J L.R A) : Basis J L.R A :=
  letI := Module.Finite.finite_basis b
  EtaleTrace.dual b
theorem dual (b : Basis J L.R A) : EtaleTrace.Dual b (A.traceDual b) :=
  letI := Module.Finite.finite_basis b
  EtaleTrace.dual_spec b
theorem trace_traceDual (b : Basis J L.R A) (a : A) (i : J) :
    Algebra.trace L.R A (a * A.traceDual b i) = b.repr a i :=
  A.dual b a i
theorem fiber_algebraMap (p : A.Fiber ι z) (hz : IsUnit (L.d.eval₂ ι z)) (r : L.R) :
    p.val (algebraMap L.R A r) = L.eval ι z hz r :=
  (A.fiberEquiv _ hz p).commutes _
structure IsSplitting (x : I → A.Fiber ι z) : Prop where
  good : IsUnit (L.d.eval₂ ι z)
  sol : Sol.IsSplitting (fun i => A.fiberEquiv z good (x i))
variable {A}
namespace IsSplitting
variable {x : I → A.Fiber ι z} (h : A.IsSplitting x)
def basis (b : Basis J L.R A) : Basis J S (I → S) := h.sol.basis b
@[simp] theorem basis_apply (b : Basis J L.R A) (j : J) (i : I) :
    h.basis b j i = (x i).val (b j) := h.sol.basis_apply ..
theorem of_basis (hz : IsUnit (L.d.eval₂ ι z))
    (b : Basis J L.R A) (c : Basis J S (I → S))
    (hc : ∀ j i, c j i = (x i).val (b j)) : A.IsSplitting x :=
  ⟨hz,.of_basis b c hc⟩
theorem iff_isUnit_det [Fintype I] [DecidableEq I] (b : Basis I L.R A)
    (hz : IsUnit (L.d.eval₂ ι z)) :
    A.IsSplitting x ↔ IsUnit (Matrix.of fun i j => (x i).val (b j)).det :=
  ⟨fun h => (Sol.IsSplitting.iff_isUnit_det b).mp h.sol,
    fun hm => ⟨hz,(Sol.IsSplitting.iff_isUnit_det b).mpr hm⟩⟩
include h
theorem reindex (e : J ≃ I) : A.IsSplitting (fun j => x (e j)) :=
  ⟨h.good,h.sol.reindex e⟩
theorem injective [Nontrivial S] : Function.Injective x :=
  fun _ _ e => h.sol.injective (congrArg _ e)
theorem idempotent_zero [Nontrivial S] {a : A}
    (ha : IsIdempotentElem a) (hx : ∀ i, (x i).val a = 0) : a = 0 :=
  h.sol.idempotent_zero ha hx
variable [Fintype I]
theorem card [Nontrivial S] : Fintype.card I = A.deg := h.sol.card
theorem trace (a : A) :
    L.eval ι z h.good (Algebra.trace L.R A a) = ∑ i, (x i).val a :=
  h.sol.trace a
theorem charpoly (a : A) :
    (A.charpoly a).map (L.eval ι z h.good).toRingHom = ∏ i, (X - C ((x i).val a)) :=
  h.sol.charpoly a
theorem norm (a : A) :
    L.eval ι z h.good (Algebra.norm L.R a) = ∏ i, (x i).val a :=
  h.sol.norm a
theorem basis_repr (b : Basis J L.R A) (v : I → S) (j : J) :
    (h.basis b).repr v j = ∑ i, v i * (x i).val (A.traceDual b j) :=
  letI := Module.Finite.finite_basis b
  h.sol.repr (A.dual b) _ _
theorem coord [DecidableEq J] (b : Basis J L.R A) (j j' : J) :
    ∑ i, (x i).val (b j) * (x i).val (A.traceDual b j') =
      if j = j' then 1 else 0 :=
  letI := Module.Finite.finite_basis b
  h.sol.coord (A.dual b) _ _
theorem dot [DecidableEq I] [Fintype J] (b : Basis J L.R A) (i i' : I) :
    ∑ j, (x i).val (b j) * (x i').val (A.traceDual b j) =
      if i = i' then 1 else 0 :=
  h.sol.dot (A.dual b) i i'
theorem matrix_mul [DecidableEq I] [Fintype J] (b : Basis J L.R A) :
    (Matrix.of fun i j => (x i).val (b j)) * (Matrix.of fun j i => (x i).val (A.traceDual b j)) = 1 :=
  h.sol.matrix_mul (A.dual b)
theorem mul_matrix [DecidableEq J] (b : Basis J L.R A) :
    (Matrix.of fun j i => (x i).val (A.traceDual b j)) * (Matrix.of fun i j => (x i).val (b j)) = 1 :=
  letI := Module.Finite.finite_basis b
  h.sol.mul_matrix (A.dual b)
theorem map [Nontrivial S] {T : Type} [CommRing T] {ι' : k →+* T} {w : T}
    (g : S →+* T) (y : I → A.Fiber ι' w)
    (hw : IsUnit (L.d.eval₂ ι' w))
    (hy : ∀ i a, (y i).val a = g ((x i).val a)) : A.IsSplitting y := by
  let h' := h.sol.map g
  exact of_basis hw A.basis (h'.basis A.basis) fun j i => by
    rw [hy]
    exact h'.basis_apply _ _ _
end IsSplitting
section Field
variable (A) (τ : k →+* K) (z : K)
theorem finite_fiber : Finite (A.Fiber τ z) := by
  cases isEmpty_or_nonempty (A.Fiber τ z) with
  | inl => infer_instance
  | inr h =>
    obtain ⟨⟨p,rfl⟩⟩ := h
    let e := A.fiberEquiv _ (A.eval_isUnit p)
    exact @Finite.of_equiv _ _ (Sol.finite _) e.symm
instance : Fintype (A.Fiber τ z) :=
  letI := A.finite_fiber τ z
  Fintype.ofFinite _
theorem card_fiber_le : Fintype.card (A.Fiber τ z) ≤ A.deg := by
  cases isEmpty_or_nonempty (A.Fiber τ z) with
  | inl => simp
  | inr h =>
    obtain ⟨⟨p,rfl⟩⟩ := h
    let e := A.fiberEquiv _ (A.eval_isUnit p)
    let := Fintype.ofEquiv _ e
    rw [Fintype.card_congr e]
    exact Sol.card_le _
variable {A τ z}
theorem IsSplitting.of_injective [Fintype I] {x : I → A.Fiber τ z}
    (hz : L.d.eval₂ τ z ≠ 0)
    (hi : Function.Injective x) (hc : Fintype.card I = A.deg) :
    A.IsSplitting x :=
  ⟨hz.isUnit, .of_injective ((A.fiberEquiv z hz.isUnit).injective.comp hi) hc⟩
theorem IsSplitting.bijective [Fintype I] {x : I → A.Fiber τ z}
    (h : A.IsSplitting x) : Function.Bijective x := by
  refine (Fintype.bijective_iff_injective_and_card x).mpr ⟨h.injective,
    le_antisymm (Fintype.card_le_of_injective x h.injective) ?_⟩
  rw [h.card]; exact A.card_fiber_le ..
theorem isSplitting_of_card (hz : L.d.eval₂ τ z ≠ 0)
    (hc : Fintype.card (A.Fiber τ z) = A.deg) :
    A.IsSplitting (fun p : A.Fiber τ z => p) :=
  .of_injective hz (fun _ _ h => h) hc
variable (A) [IsAlgClosed K]
theorem card_fiber (hz : L.d.eval₂ τ z ≠ 0) : Fintype.card (A.Fiber τ z) = A.deg := by
  let e := A.fiberEquiv _ hz.isUnit
  let := Fintype.ofEquiv _ e
  rw [Fintype.card_congr e]
  exact Sol.card _
theorem isSplitting (hz : L.d.eval₂ τ z ≠ 0) : A.IsSplitting (fun p : A.Fiber τ z => p) :=
  isSplitting_of_card hz (A.card_fiber hz)
end Field
namespace Change
variable {σ : k →+* K} {M : Line K} {B : Cover M} (e : Change σ A B)
theorem charpoly (a : A) :
    B.charpoly (e a) = (A.charpoly a).map e.line.hom :=
  (e.isChangeR.charpoly a).symm
theorem trace (a : A) :
    Algebra.trace M.R B (e a) = e.line.hom (Algebra.trace L.R A a) :=
  (e.isChangeR.trace a).symm
theorem traceDual (b : Basis J L.R A) :
    B.traceDual (e.basis b) = e.basis (A.traceDual b) :=
  letI := Module.Finite.finite_basis b
  (B.dual _).unique ((A.dual b).change e.isChangeR)
theorem isSplitting_iff {τ : K →+* S} (x : I → B.Fiber τ z) :
    A.IsSplitting (fun i => e.fiber τ z (x i)) ↔ B.IsSplitting x := by
  constructor
  · intro h
    refine .of_basis (by rw [e.line.eval₂_d]; exact h.good)
      (e.basis A.basis) (h.basis A.basis) (by simp)
  · intro h
    refine .of_basis (by rw [← e.line.eval₂_d]; exact h.good)
      A.basis (h.basis (e.basis A.basis)) (by simp)
end Change
variable (A)
theorem monic_charpoly (a : A) : (A.charpoly a).Monic :=
  LinearMap.charpoly_monic _
theorem aeval_charpoly (a : A) : aeval a (A.charpoly a) = 0 := by
  have h : Algebra.lmul L.R A (aeval a (A.charpoly a)) = 0 := by
    rw [← aeval_algHom_apply]
    exact LinearMap.aeval_self_charpoly _
  simpa using DFunLike.congr_fun h 1
@[simp] theorem natDegree_charpoly (a : A) : (A.charpoly a).natDegree = A.deg :=
  LinearMap.charpoly_natDegree _
theorem eval₂_charpoly (p : A.Pt ι) (a : A) :
    (A.charpoly a).eval₂ (A.res p).toRingHom (p a) = 0 := by
  have := congrArg p.toRingHom (A.aeval_charpoly a)
  rw [aeval_def, hom_eval₂, map_zero] at this
  exact this
end OAI.NumberTheory.Transcendence.Curves.Cover
namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial
variable {k K : Type} [Field k] [Field K]
  {L : Line k} {U : Set K}
theorem Line.zero_of_eval (L : Line k) (τ : k →+* K) {a : L.R}
    (hU : U.Infinite)
    (h : ∀ z ∈ U, ∀ hz, L.eval τ z hz a = 0) : a = 0 := by
  obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj L.d a
  have H : (f * L.d).map τ = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hU.mono
    intro z hz
    rw [Set.mem_ofPred, IsRoot, eval_map, eval₂_mul]
    by_cases he : L.d.eval₂ τ z = 0
    · rw [he, mul_zero]
    have u := congrArg (L.eval τ z (Ne.isUnit he)) hf
    rw [map_mul, h z hz, zero_mul, L.sol_poly, L.eval_t] at u
    rw [← u, zero_mul]
  have : f = 0 := by simpa [L.ne] using H
  rw [this, map_zero] at hf
  exact (mul_eq_zero.mp hf).resolve_right (L.d_unit.pow _).ne_zero
namespace Cover
variable (A : Cover L) (τ : k →+* K) [IsAlgClosed K]
theorem eq_of_eval (hU : U.Infinite) {a b : A}
    (h : ∀ p : A.Pt τ, A.z p ∈ U → p a = p b) : a = b := by
  refine (A.dual A.basis).ext fun y => sub_eq_zero.mp
    (L.zero_of_eval τ hU (fun z hz hu => ?_))
  rw [map_sub, (A.isSplitting hu.ne_zero).trace, (A.isSplitting hu.ne_zero).trace,
    sub_eq_zero]
  exact Finset.sum_congr rfl fun p _ => by
    rw [map_mul, map_mul, h p.val (p.property.symm ▸ hz)]
theorem pt_ext {a b : A} (h : ∀ p : A.Pt τ, p a = p b) : a = b :=
  A.eq_of_eval τ Set.infinite_univ (fun p _ => h p)
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
section
section
namespace OAI.NumberTheory.Beal.Jets
namespace Fontaine
open NumberField Module
open OAI.NumberTheory.Transcendence Arith
abbrev Branch (p : Nat.Primes) (K : Type) [Field K] := K →+* ℂ_[p]
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
lemma branch_norm (σ : Branch p K) (x : 𝓞 K) : ‖σ x‖ ≤ 1 := by
  rw [← PPlace.abv_ofHom p]
  exact (PPlace.ofHom p σ).val.abv_le_one x
omit [NumberField K] in
def restriction (σ : Branch p K) : 𝓞 K →+* ℂ_[p] :=
  σ.comp (algebraMap (𝓞 K) K)
lemma branch_ext {σ τ : Branch p K} (h : ∀ x : 𝓞 K, σ x = τ x) : σ = τ :=
  IsFractionRing.ringHom_ext (A := 𝓞 K) h
variable (p K) in
lemma branch_card : Fintype.card (Branch p K) = finrank ℤ (𝓞 K) := by
  rw [RingOfIntegers.rank]
  exact NumberField.Embeddings.card ..
variable (p K) in
def arithBasis : Basis (Branch p K) ℤ (𝓞 K) :=
  (Module.finBasis ℤ (𝓞 K)).reindex (Fintype.equivFinOfCardEq (branch_card p K)).symm
lemma branch_det [DecidableEq (Branch p K)] :
    (Matrix.of fun σ τ : Branch p K => σ (arithBasis p K τ)).det ^ 2 =
      (discr K : ℂ_[p]) := by
  let s (σ : Branch p K) : Sol (Int.castRingHom ℂ_[p]) (𝓞 K) :=
    ⟨restriction σ, fun x => by rw [eq_intCast (algebraMap ℤ (𝓞 K)) x, map_intCast]; rfl⟩
  have hs : Sol.IsSplitting s := .of_injective
    (fun _ _ h => branch_ext (fun x => congrArg (fun t => t x) h)) (branch_card ..)
  exact (hs.discr (arithBasis p K)).symm.trans (by rw [discr_eq_discr]; rfl)
open IsLocalRing in
lemma unram_ext (hd : ‖(discr K : ℂ_[p])‖ = 1)
    {σ τ : Branch p K} (h : ∀ x : 𝓞 K, ‖σ x - τ x‖ < 1) : σ = τ := by
  classical
  let s (σ : Branch p K) : Sol (Int.castRingHom (OC p)) (𝓞 K) :=
    ⟨(restriction σ).codRestrict _ (branch_norm σ),
      fun x => by rw [eq_intCast (algebraMap ℤ (𝓞 K)) x, map_intCast]; rfl⟩
  have hs : Sol.IsSplitting s := by
    rw [Sol.IsSplitting.iff_isUnit_det (arithBasis p K), Local.isUnit_iff_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow]
    change ‖algebraMap (OC p) ℂ_[p] _‖ ^ 2 = 1
    rw [RingHom.map_det, ← norm_pow]
    exact (congrArg norm (branch_det (p := p) (K := K))).trans hd
  apply (hs.map (residue (OC p))).injective
  refine Sol.ext (fun x => ?_)
  rw [Sol.map_apply, Sol.map_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    Local.mem_maximalIdeal_iff_norm]
  exact h x
open scoped TensorProduct
variable (F : Fontaine p)
section
omit [NumberField K]
variable (K) in
abbrev R := F.A ⊗[ℤ] 𝓞 K
variable (K) in
def incl := algebraMap F.A (F.R K)
variable (K) in
def const : 𝓞 K →+* F.R K :=
  Algebra.TensorProduct.includeRight.toRingHom
variable {S : Type} [CommRing S]
def pair (f : F.A →+* S) (g : 𝓞 K →+* S) : F.R K →+* S :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom (fun _ _ => Commute.all ..)).toRingHom
@[simp] lemma pair_incl (f : F.A →+* S) (g : 𝓞 K →+* S) (x) :
    F.pair f g (F.incl K x) = f x := by
  change f x * g 1 = _
  simp
@[simp] lemma pair_const (f : F.A →+* S) (g : 𝓞 K →+* S) (x) :
    F.pair f g (F.const K x) = g x := by
  change f 1 * g x = _
  simp
lemma pair_ext {f g : F.R K →+* S}
    (hi : ∀ x, f (F.incl K x) = g (F.incl K x))
    (hc : ∀ x, f (F.const K x) = g (F.const K x)) : f = g :=
  Algebra.TensorProduct.ringHom_ext (RingHom.ext hi) (RingHom.ext hc)
def ev (s : ℕ) (σ : Branch p K) : F.R K →+* ℂ_[p] :=
  F.pair (F.atShift s) (restriction σ)
@[simp] lemma ev_incl (s) (σ : Branch p K) (x) :
    F.ev s σ (F.incl K x) = F.atShift s x := F.pair_incl ..
@[simp] lemma ev_const (s) (σ : Branch p K) (x) :
    F.ev s σ (F.const K x) = σ x := F.pair_const ..
end
lemma norm_ev_le (s) (σ : Branch p K) (x) : ‖F.ev s σ x‖ ≤ 1 := by
  induction x using TensorProduct.induction_on with
  | zero => simp <;> norm_num
  | tmul a b =>
    change ‖F.atShift s a * σ b‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (F.norm_atShift_le ..)).trans (branch_norm ..)
  | add x y hx hy =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
lemma norm_ev_le_of_dvd (s) (σ : Branch p K) {x y} (h : x ∣ y) :
    ‖F.ev s σ y‖ ≤ ‖F.ev s σ x‖ := by
  obtain ⟨_, rfl⟩ := h
  rw [map_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_ev_le ..)
variable (K) in
def basis : Basis (Branch p K) F.A (F.R K) :=
  (arithBasis p K).baseChange F.A
lemma basis_apply (τ : Branch p K) :
    F.basis K τ = F.const K (arithBasis p K τ) :=
  Basis.baseChange_apply ..
omit [NumberField K] in
def point (s) (σ : Branch p K) : Sol (F.atShift s) (F.R K) :=
  ⟨F.ev s σ, F.ev_incl s σ⟩
variable (K) in
lemma split (s) : Sol.IsSplitting (F.point (K := K) s) := by
  refine .of_injective ?_ (finrank_eq_card_basis (F.basis K)).symm
  intro σ τ h
  apply branch_ext
  intro x
  rw [← F.ev_const s σ, ← F.ev_const s τ]
  exact congrArg (fun t => t (F.const K x)) h
lemma norm_prod_ev (s) (x : F.R K) :
    ∏ σ, ‖F.ev s σ x‖ = ‖F.atShift s (Algebra.norm F.A x)‖ := by
  rw [(F.split K s).norm, norm_prod]
  rfl
variable (K) in
def xi (s : ℕ) := F.incl K (F.ξ s)
omit [NumberField K] in
@[simp] lemma ev_xi (s) (σ : Branch p K) : F.ev s σ (F.xi K s) = 0 := by simp [xi]
omit [NumberField K] in
lemma norm_ev_xi_succ (s) (σ : Branch p K) :
    ‖F.ev (s+1) σ (F.xi K s)‖ = ‖(p.val : ℂ_[p])‖ := by
  rw [xi, ev_incl, F.norm_succ_ξ]
lemma xi_dvd (s) (x : F.R K) (h : ∀ σ, F.ev s σ x = 0) : F.xi K s ∣ x := by
  rw [← (F.basis K).sum_repr x]
  refine Finset.dvd_sum fun τ _ => ?_
  rw [Algebra.smul_def _ ((F.basis K) τ)]
  apply dvd_mul_of_dvd_left
  apply map_dvd (F.incl K)
  apply F.dvd_of_atShift
  rw [← (F.split K s).isChange.basis_repr,
    show Sol.evalMap (F.point s) x = 0 from funext h, map_zero]
  rfl
variable (K) in
lemma xi_regular (s) : F.xi K s ∈ nonZeroDivisors _ := by
  rw [mem_nonZeroDivisors_iff_left, xi, incl]
  intro x hx
  rw [← Algebra.smul_def, smul_eq_zero] at hx
  exact hx.resolve_left (F.ξ_ne _)
lemma unit_of_prod (s) (x : F.R K) (h : 1 ≤ ∏ σ, ‖F.ev s σ x‖) : IsUnit x := by
  rw [norm_prod_ev] at h
  have hu := F.unit_atShift ((F.norm_atShift_le ..).antisymm h)
  rw [Algebra.norm_apply, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff] at hu
  obtain ⟨y, hy⟩ := hu.2 1
  exact isUnit_iff_dvd_one.mpr ⟨y, hy.symm⟩
lemma kernel_prod_bound {s} {σ : Branch p K} {x}
    (h : F.ev s σ x = 0) : ∏ τ, ‖F.ev (s+1) τ x‖ ≤ ‖(p.val : ℂ_[p])‖ := by
  obtain ⟨z,hz⟩ : F.ξ s ∣ Algebra.norm F.A x := by
    apply F.dvd_of_atShift
    rw [(F.split K s).norm]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) h
  rw [norm_prod_ev, hz, map_mul, norm_mul, norm_succ_ξ]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_atShift_le ..)
lemma ev_det_bound [DecidableEq (Branch p K)] (s) (x : Branch p K → F.R K) :
    ‖(Matrix.of fun σ τ => F.ev s σ (x τ)).det‖ ^ 2 ≤ ‖(discr K : ℂ_[p])‖ := by
  let E := Matrix.of fun σ τ : Branch p K => σ (arithBasis p K τ)
  let M := Matrix.of fun σ τ => (F.basis K).repr (x τ) σ
  have h : (Matrix.of fun σ τ => F.ev s σ (x τ)) = E * (F.atShift s).mapMatrix M := by
    ext σ τ
    rw [Matrix.of_apply, Matrix.mul_apply, ← (F.basis K).sum_repr (x τ), map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Algebra.smul_def _ (F.basis K j)]
    change F.ev _ _ (F.incl K _ * _) = _
    rw [map_mul, ev_incl, basis_apply, ev_const, mul_comm]
    rfl
  have he : E.det ^ 2 = discr K := branch_det
  rw [h, Matrix.det_mul, ← RingHom.map_det, norm_mul, mul_pow, ← norm_pow E.det, he]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (F.norm_atShift_le ..))
end Fontaine
end OAI.NumberTheory.Beal.Jets
end
end
end
section
section
section
namespace OAI.NumberTheory.Beal.Jets
namespace Fontaine
open NumberField OAI.NumberTheory.Transcendence.Arith
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
def Match (σ τ : Branch p K) :=
  ∀ x : 𝓞 K, ‖τ x - σ x ^ p.val‖ < 1
private lemma residue_trans {x y z : ℂ_[p]} (hx : ‖x-y‖ < 1) (hy : ‖z-y‖ < 1) :
    ‖x-z‖ < 1 := by
  rw [show x-z = _ from (sub_add_sub_cancel x y z).symm]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
    (max_lt hx ((norm_sub_rev ..).trans_lt hy))
omit [NumberField K] in
lemma Match.overlap {σ τ υ : Branch p K} (ht : Match σ τ) (hu : Match σ υ)
    (x : 𝓞 K) : ‖τ x - υ x‖ < 1 :=
  residue_trans (ht x) (hu x)
private def v (σ : Branch p K) : FinPlace K := (PPlace.ofHom p σ).val
@[simp] private lemma v_abv (σ : Branch p K) x : (v σ).abv x = ‖σ x‖ :=
  PPlace.abv_ofHom ..
private lemma Match.place {σ τ : Branch p K} (h : Match σ τ) : v σ = v τ := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  refine Ideal.IsMaximal.eq_of_le inferInstance (v τ).isPrime.ne_top (fun x hx => ?_)
  rw [← FinPlace.abv_lt_one_iff, v_abv] at hx ⊢
  have hlt : ‖σ x ^ p.val‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx p.prop.ne_zero
  rw [← sub_add_cancel (τ x) (σ x ^ p.val)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (h x) hlt)
section Inertia
variable [IsGalois ℚ K]
private lemma card_inertia (P : FinPlace K) :
    Nat.card (P.asIdeal.inertia Gal(K/ℚ)) = P.e := by
  rw [Ideal.card_inertia_eq_ramificationIdxIn (P.asIdeal.under ℤ),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ P.asIdeal Gal(K/ℚ)]
  rfl
private lemma card_match (σ : Branch p K) :
    Nat.card {τ // Match σ τ} ≤ (v σ).e := by
  rcases isEmpty_or_nonempty {τ // Match σ τ} with h|⟨⟨τ,ht⟩⟩
  · simp
  let := τ.toAlgebra
  let e : Branch p K ≃ Gal(K/ℚ) :=
    (RingHom.equivRatAlgHom K ℂ_[p]).trans (Normal.algHomEquivAut ℚ ℂ_[p] K)
  have he υ x : τ (e υ x) = υ x := RingHom.congr_fun (e.symm_apply_apply υ) x
  rw [ht.place, ← card_inertia]
  have hm υ (hu : Match σ υ) : e υ ∈ (v τ).asIdeal.inertia Gal(K/ℚ) := by
    intro x
    change _ ∈ (v τ).asIdeal
    rw [← FinPlace.abv_lt_one_iff, v_abv]
    change ‖τ (e υ x - x)‖ < 1
    rw [map_sub, he]
    exact hu.overlap ht x
  exact Nat.card_le_card_of_injective (fun υ => ⟨_, hm υ υ.property⟩)
    (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))
end Inertia
private def radius (σ : Branch p K) := (v σ).step⁻¹
private lemma rad_pos (σ : Branch p K) : 0 < radius σ :=
  inv_pos.mpr (v σ).step_pos
private lemma rad_lt (σ : Branch p K) : radius σ < 1 :=
  inv_lt_one_of_one_lt₀ (v σ).one_lt_step
private lemma rad_pow (σ : Branch p K) :
    radius σ ^ (v σ).e = ‖(p.val : ℂ_[p])‖ := by
  rw [radius, inv_pow, FinPlace.step_pow_e, Local.norm_p, v, (PPlace.ofHom p σ).property]
private lemma rad_attained (σ : Branch p K) : ∃ x : 𝓞 K, ‖σ x‖ = radius σ := by
  obtain ⟨x,hx⟩ := (v σ).valuation_exists_uniformizer' K
  refine ⟨x, ?_⟩
  rw [← v_abv, radius, ← zpow_neg_one, FinPlace.abv_eq_step_zpow_iff]
  exact hx
variable (F : Fontaine p)
def test (s : ℕ) (σ : Branch p K) (x : 𝓞 K) : F.R K :=
  F.const K x - F.incl K (F.br s (σ x))
lemma ev_test (s) (σ τ : Branch p K) (x) :
    F.ev s τ (F.test s σ x) = τ x - σ x := by
  rw [test, map_sub, ev_const, ev_incl, F.br_spec _ (branch_norm ..)]
lemma ev_test_self (s) (σ : Branch p K) (x) :
    F.ev s σ (F.test s σ x) = 0 := by rw [ev_test, sub_self]
lemma ev_succ_test (s) (σ τ : Branch p K) (x) :
    F.ev (s+1) τ (F.test s σ x) = τ x - σ x ^ p.val := by
  rw [test, map_sub, ev_const, ev_incl, F.br_succ _ (branch_norm ..)]
open Filter in
private lemma mismatch (s) {σ τ : Branch p K} (h : ¬ Match σ τ) :
    ∃ x, F.ev s σ x = 0 ∧ F.ev (s+1) τ x = 1 ∧
       ∀ υ, Match σ υ → ‖F.ev (s+1) υ x‖ < radius σ := by
  have : ∃ y : 𝓞 K, 1 ≤ ‖τ y - σ y ^ p.val‖ := by
    unfold Match at h
    simpa using h
  obtain ⟨y,hy⟩ := this
  rw [← F.ev_succ_test s] at hy
  let c := (F.ev (s+1) τ (F.test s σ y))⁻¹
  have hc : ‖c‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hy
  let z := F.test s σ y * F.incl K (F.br (s+1) c)
  have hp : ∀ᶠ n : ℕ in atTop, ∀ υ, Match σ υ → ‖F.ev (s+1) υ z‖ ^ n < radius σ := by
    refine eventually_all.mpr (fun υ => eventually_all.mpr (fun hu => ?_))
    apply (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ?_).eventually
      (gt_mem_nhds (rad_pos σ))
    calc
      _ ≤ ‖F.ev (s+1) υ (F.test s σ y)‖ := F.norm_ev_le_of_dvd _ _ (dvd_mul_right ..)
      _ < 1 := by rw [ev_succ_test]; exact hu _
  obtain ⟨n,hn,hp'⟩ := ((eventually_gt_atTop 0).and hp).exists
  refine ⟨z ^ n, ?_, ?_, fun υ hu => by rw [map_pow, norm_pow]; exact hp' υ hu⟩
  · rw [map_pow, show F.ev s σ z = 0 by rw [map_mul, ev_test_self, zero_mul], zero_pow hn.ne']
  · rw [map_pow, map_mul, ev_incl, F.br_spec _ hc,
      mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le hy)), one_pow]
private lemma separate (s) (σ : Branch p K) (T : Finset (Branch p K))
    (h : ∀ τ ∈ T, ¬ Match σ τ) :
    ∃ x, F.ev s σ x = 0 ∧ (∀ τ ∈ T, F.ev (s+1) τ x = 1) ∧
       ∀ υ, Match σ υ → ‖F.ev (s+1) υ x‖ = radius σ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨y,hy⟩ := rad_attained σ
    refine ⟨F.test s σ y, F.ev_test_self .., by simp, fun υ hu => ?_⟩
    have h' : ‖υ y‖ = radius σ := by rwa [← v_abv, ← hu.place, v_abv]
    rw [ev_succ_test, norm_sub_of_lt, h']
    rw [norm_pow, hy, h']
    simpa using pow_lt_pow_right_of_lt_one₀ (rad_pos σ) (rad_lt σ) p.prop.one_lt
  | @insert τ T _ ih =>
    obtain ⟨x,hx,hxT,hxm⟩ := ih (fun υ hu => h _ (Finset.mem_insert_of_mem hu))
    obtain ⟨y,hy,hyt,hym⟩ := F.mismatch s (h _ (Finset.mem_insert_self τ T))
    refine ⟨x - (x-1)*y, by simp [hx,hy], ?_, ?_⟩
    · intro υ hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · simp [hyt]
      · simp [hxT _ hu]
    · intro υ hu
      rw [map_sub, norm_sub_of_lt, hxm _ hu]
      rw [hxm _ hu]
      exact (F.norm_ev_le_of_dvd _ _ (dvd_mul_left ..)).trans_lt (hym _ hu)
variable [IsGalois ℚ K]
private lemma candidate (s) (σ : Branch p K) :
    ∃ x, F.ev s σ x = 0 ∧ (∏ τ, ‖F.ev (s+1) τ x‖) = ‖(p.val : ℂ_[p])‖ := by
  classical
  obtain ⟨x,hx,hxt,hxm⟩ := F.separate s σ (Finset.univ.filter (fun τ => ¬ Match σ τ))
    (fun τ ht => (Finset.mem_filter.mp ht).2)
  refine ⟨x,hx,(F.kernel_prod_bound hx).antisymm ?_⟩
  rw [← rad_pow σ, ← Fintype.prod_subtype_mul_prod_subtype (Match σ)]
  have h1 (τ : {τ // Match σ τ}) := hxm τ τ.property
  have h2 (τ : {τ // ¬ Match σ τ}) := hxt τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,τ.property⟩)
  simp only [h1,h2,norm_one,Finset.prod_const,one_pow,mul_one,Finset.card_univ]
  apply pow_le_pow_of_le_one (rad_pos σ).le (rad_lt σ).le
  simpa [Nat.card_eq_fintype_card] using card_match σ
variable (K) in
lemma factor (s) :
    ∃ e : Branch p K → F.R K, F.xi K s = ∏ σ, e σ ∧ ∀ σ, F.ev s σ (e σ) = 0 := by
  classical
  choose e he hp using F.candidate (K := K) s
  obtain ⟨u,hu⟩ := F.xi_dvd s (∏ σ, e σ) (fun σ => by
    rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ _) (he σ))
  have hu' : IsUnit u := by
    apply F.unit_of_prod (s+1)
    have h : (∏ τ, ‖F.ev (s+1) τ (∏ σ, e σ)‖) =
        ‖(p.val : ℂ_[p])‖ ^ Fintype.card (Branch p K) := by
      simp only [map_prod,norm_prod]
      rw [Finset.prod_comm]
      simp only [hp,Finset.prod_const,Finset.card_univ]
    rw [hu] at h
    simp only [map_mul,norm_mul,norm_ev_xi_succ,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ] at h
    exact (mul_eq_left₀ (pow_pos (normP_pos p) _).ne').mp h |>.ge
  obtain ⟨z,hz⟩ := isUnit_iff_dvd_one.mp hu'
  let τ : Branch p K := Classical.ofNonempty
  refine ⟨fun σ => e σ * (if σ = τ then z else 1), ?_, fun σ => by rw [map_mul, he, zero_mul]⟩
  rw [Finset.prod_mul_distrib, hu, mul_assoc, Fintype.prod_ite_eq', ← hz, mul_one]
end Fontaine
end OAI.NumberTheory.Beal.Jets
end
end
end
section
section
namespace OAI.NumberTheory.Beal.Jets
open NumberField
namespace Fontaine
variable {p : Nat.Primes} (F : Fontaine p)
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
def eta (s : ℕ) : Branch p K → F.R K := (F.factor K s).choose
variable (K) in
lemma xi_eq (s) : F.xi K s = ∏ σ, F.eta s σ :=
  (F.factor K s).choose_spec.1
lemma eta_dvd (s) (σ : Branch p K) : F.eta s σ ∣ F.xi K s := by
  rw [F.xi_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ σ)
lemma ev_eta (s) (σ : Branch p K) : F.ev s σ (F.eta s σ) = 0 :=
  (F.factor K s).choose_spec.2 σ
lemma kernel (s) (σ : Branch p K) (x) : F.ev s σ x = 0 ↔ F.eta s σ ∣ x := by
  classical
  constructor
  · intro hx
    let c := ∏ τ ∈ Finset.univ.erase σ, F.eta s τ
    have hc : F.xi K s = F.eta s σ * c := by
      rw [F.xi_eq]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ σ)).symm
    have reg := F.xi_regular K s
    rw [hc, mul_mem_nonZeroDivisors] at reg
    have h (τ) : F.ev s τ (x*c) = 0 := by
      rw [map_mul, mul_eq_zero]
      by_cases h : τ = σ
      · exact Or.inl (by rwa [h])
      right
      unfold c
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩) (F.ev_eta ..)
    obtain ⟨y,hy⟩ := F.xi_dvd s _ h
    exact ⟨y, (mul_cancel_right_mem_nonZeroDivisors reg.2).mp
      (by rw [hy, hc, mul_right_comm])⟩
  · rintro ⟨_,rfl⟩
    rw [map_mul, F.ev_eta, zero_mul]
lemma test_dvd (s) (σ : Branch p K) (x) : F.eta s σ ∣ F.test s σ x :=
  (F.kernel ..).mp (F.ev_test_self ..)
lemma ev_eta_ne {s t} {σ τ : Branch p K} (hne : (s,σ) ≠ (t,τ)) :
    F.ev s σ (F.eta t τ) ≠ 0 := by
  intro h
  have vanish {x} (hx : F.eta t τ ∣ x) : F.ev s σ x = 0 := by
    obtain ⟨_,rfl⟩ := hx
    rw [map_mul, h, zero_mul]
  by_cases hs : s = t
  · subst t
    refine hne (Prod.ext rfl (branch_ext (fun x => sub_eq_zero.mp ?_)))
    rw [← F.ev_test s]
    exact vanish (F.test_dvd ..)
  · have := vanish (F.eta_dvd ..)
    rw [xi, F.ev_incl] at this
    exact F.atShift_ξ_ne hs this
lemma contact_unram (hd : ‖(discr K : ℂ_[p])‖ = 1)
    (s) {σ τ : Branch p K} (hne : σ ≠ τ) : ‖F.ev s σ (F.eta s τ)‖ = 1 := by
  refine (F.norm_ev_le ..).eq_or_lt.resolve_right (fun h => ?_)
  refine hne (unram_ext hd (fun x => ?_))
  rw [← F.ev_test s]
  exact lt_of_le_of_lt (F.norm_ev_le_of_dvd _ _ (F.test_dvd ..)) h
lemma contact_frob (hd : ‖(discr K : ℂ_[p])‖ = 1)
    (s) (σ τ : Branch p K) (hm : Match σ τ) :
    ‖F.ev (s+1) τ (F.eta s σ)‖ = ‖(p.val : ℂ_[p])‖ := by
  refine le_antisymm ?_ ?_
  · have := F.kernel_prod_bound (F.ev_eta s σ)
    rwa [Finset.prod_eq_single_of_mem τ (Finset.mem_univ _) ?_] at this
    intro υ _ hne
    refine (F.norm_ev_le ..).eq_or_lt.resolve_right (fun h => ?_)
    have hu : Match σ υ := by
      intro x
      rw [← F.ev_succ_test s]
      exact lt_of_le_of_lt (F.norm_ev_le_of_dvd _ _ (F.test_dvd ..)) h
    exact hne (unram_ext hd (hu.overlap hm))
  · rw [← F.norm_ev_xi_succ s τ]
    exact F.norm_ev_le_of_dvd _ _ (F.eta_dvd ..)
variable (K) in
lemma contact_discr [LinearOrder (Branch p K)] (s) :
    Real.log ‖(discr K : ℂ_[p])‖ ≥
      2 * ∑ σ : Branch p K, ∑ τ ∈ Finset.univ.filter (· < σ),
        Real.log ‖F.ev s σ (F.eta s τ)‖ := by
  let T (σ : Branch p K) := Finset.univ.filter (· < σ)
  let x σ := ∏ τ ∈ T σ, F.eta s τ
  let M := Matrix.of fun σ τ => F.ev s σ (x τ)
  have ht : M.BlockTriangular OrderDual.toDual := by
    intro σ τ h
    change F.ev s σ (∏ υ ∈ T τ, F.eta s υ) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ σ,h⟩) (F.ev_eta ..)
  have hm σ : ‖M σ σ‖ = ∏ τ ∈ T σ, ‖F.ev s σ (F.eta s τ)‖ := by
    rw [← norm_prod, ← map_prod]
    rfl
  have hp σ τ (h : τ ∈ T σ) : 0 < ‖F.ev s σ (F.eta s τ)‖ := by
    have : τ < σ := (Finset.mem_filter.mp h).2
    exact norm_pos_iff.mpr (F.ev_eta_ne (fun e => this.ne' (congrArg Prod.snd e)))
  have hdiag σ : 0 < ‖M σ σ‖ := (hm σ).symm ▸ Finset.prod_pos (hp σ)
  have h : ‖M.det‖ ^ 2 ≤ _ := F.ev_det_bound s x
  rw [M.det_of_isLowerTriangular ht, norm_prod] at h
  refine le_trans (le_of_eq ?_) (Real.log_le_log
    (pow_pos (Finset.prod_pos (fun σ _ => hdiag σ)) _) h)
  rw [Real.log_pow, Real.log_prod (fun σ _ => (hdiag σ).ne'), Nat.cast_ofNat]
  refine congrArg _ (Finset.sum_congr rfl (fun σ _ => ?_))
  rw [hm, Real.log_prod (fun τ h => (hp σ τ h).ne')]
open DualNumber TrivSqZeroExt
omit [NumberField K] [IsGalois ℚ K] in
def dualEv (s : ℕ) (σ : Branch p K) : F.R K →+* DualNumber ℂ_[p] :=
  F.pair (F.dual.comp (F.frob s).toRingHom)
    ((algebraMap ℂ_[p] _).comp (restriction σ))
section
omit [NumberField K] [IsGalois ℚ K]
lemma dualEv_incl (s) (σ : Branch p K) (x) :
    F.dualEv s σ (F.incl K x) = F.dual (F.frob s x) := F.pair_incl ..
lemma dualEv_const (s) (σ : Branch p K) (x) :
    F.dualEv s σ (F.const K x) = ⟨σ x, 0⟩ := F.pair_const ..
lemma fst_dualEv (s) (σ : Branch p K) (x) : fst (F.dualEv s σ x) = F.ev s σ x := by
  let r := (fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom
  have : r.comp (F.dualEv s σ) = F.ev s σ := by
    apply F.pair_ext <;> intro y
    · rw [RingHom.comp_apply, dualEv_incl, ev_incl]
      exact F.fst_dual _
    · rw [RingHom.comp_apply, dualEv_const, ev_const]; rfl
  exact RingHom.congr_fun this x
lemma dualEv_xi (s) (σ : Branch p K) :
    F.dualEv s σ (F.xi K s) = ⟨0,-1⟩ := by
  rw [xi, dualEv_incl, F.frob_ξ]
  ext <;> simp
variable (K) in
def teich (s) (x) := F.incl K (F.br s x)
lemma dualEv_teich (s) (σ : Branch p K) {x} (hx : ‖x‖ ≤ 1) :
    F.dualEv s σ (F.teich K s x) = ⟨x, F.D x⟩ := by
  rw [teich, dualEv_incl, F.frob_br]
  exact TrivSqZeroExt.ext ((F.fst_dual _).trans (F.bracket_spec hx)) (F.D_of hx)
end
lemma dualSq (s) (σ : Branch p K) (x) (h : F.dualEv s σ x = 0) :
    F.eta s σ ^ 2 ∣ x := by
  obtain ⟨y,rfl⟩ := (F.kernel s σ x).mp (by rw [← fst_dualEv, h]; rfl)
  obtain ⟨z,hz⟩ := F.eta_dvd s σ
  have : snd (F.dualEv s σ (F.xi K s * y)) = 0 := by
    rw [hz, mul_right_comm, map_mul, h, zero_mul]
    rfl
  rw [map_mul, DualNumber.snd_mul, dualEv_xi, fst_dualEv] at this
  rw [sq]
  exact mul_dvd_mul_left _ ((F.kernel s σ y).mp (by simpa using this))
variable (K)
def prism : Prism p K where
  R := F.R K
  of := F.const K
  ev i := F.ev i.1 i.2
  ev_of i := F.ev_const i.1 i.2
  norm_ev_le_one i := F.norm_ev_le i.1 i.2
  isTeich x := ∃ y ∈ F.T, F.incl K y = x
  teich_zero := ⟨_, F.T_zero, map_zero _⟩
  teich_one := ⟨_, F.T.one_mem, map_one _⟩
  teich_mul := by
    rintro _ _ ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩
    exact ⟨_, F.T.mul_mem hx hy, map_mul ..⟩
  teich_ne := by
    rintro _ ⟨y,hy,rfl⟩ hn i
    rw [ev_incl]
    exact F.atShift_T_ne _ hy (fun h => hn (by rw [h, map_zero]))
  teich_consistent := by
    rintro _ ⟨y,hy,rfl⟩ s n σ τ
    rw [ev_incl, ev_incl]
    exact F.atShift_add_T s n hy
  teich := F.teich K
  isTeich_teich s x := ⟨_, F.br_mem s x, rfl⟩
  ev_teich s σ x hx := (F.ev_incl ..).trans (F.br_spec s hx)
  xi := F.xi K
  xi_def s := by rw [xi, ξ, map_sub, map_natCast]; rfl
  eta i := F.eta i.1 i.2
  xi_eq_prod := F.xi_eq K
  xi_regular := F.xi_regular K
  ker i := F.kernel i.1 i.2
  ev_eta_ne h := F.ev_eta_ne h
  D := F.D
  D_zero := F.D_zero
  D_add := F.D_add
  D_mul := F.D_mul
  clear i a b x z hx hz h he := by
    apply F.dualSq
    rw [map_sub, map_mul, map_mul, map_add, map_mul, map_mul]
    apply TrivSqZeroExt.ext <;>
      simp only [fst_sub, snd_sub, fst_add, snd_add, fst_mul, DualNumber.snd_mul] <;>
      simp [dualEv_teich _ _ _ hz, dualEv_teich _ _ _ hx, dualEv_teich _ _ _ h,
        dualEv_const, dualEv_xi, he] <;> ring
  contact_discr := F.contact_discr K
  contact_unram := F.contact_unram
  contact_frob := F.contact_frob
lemma lifts : (F.prism K).Lifts where
  lift m A B _ _ hp c o f := by
    obtain ⟨g,hg⟩ := F.lift m hp c
    refine ⟨F.pair (f.comp g) o, F.pair_const _ _, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,hθ⟩ := hg y hy
    refine ⟨z,(F.pair_incl ..).trans (congrArg f hz), fun σ => (F.ev_incl ..).trans ?_⟩
    rw [F.atShift_T _ hy, hθ, pow_zero, pow_one]
  hom_ext hp f g ho ht := by
    have h := F.hom_ext hp (f.comp (F.incl K)) (g.comp (F.incl K)) (fun x hx =>
      ht _ ⟨x,hx,rfl⟩)
    exact F.pair_ext (RingHom.congr_fun h) ho
end Fontaine
theorem prisms (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] : Prisms K := by
  intro p
  obtain ⟨F⟩ := nonempty_fontaine p
  exact ⟨_, F.lifts K⟩
end OAI.NumberTheory.Beal.Jets
end
end

namespace OMA.R_oeis_a359945_R3_H1_R1_H2_R1_H2_R1_H1_R1
open OAI.NumberTheory.Beal.Jets NumberField
set_option maxHeartbeats 1500000 in
lemma from_prisms (h : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Prisms K) :
    ∀ (K : Type) [f : Field K] [NumberField K] [IsGalois ℚ K], ∀ p : Nat.Primes, prismTest.choose K p ⟨p.prop⟩ := by
  intro K f n g p
  refine (prismTest.choose_spec K p).mpr ?_
  intro OC Slot C yieldP
  obtain ⟨P,T⟩ := h K p
  exact yieldP P.R P.ring P.of P.ev P.isTeich P.teich P.xi P.eta P.D (@P.ev_of) (@P.norm_ev_le_one) (@P.teich_zero) (@P.teich_one) (@P.teich_mul) (@P.teich_ne) (@P.teich_consistent) (@P.isTeich_teich) (@P.ev_teich) (@P.xi_def) (@P.xi_eq_prod) (@P.xi_regular) (@P.ker) (@P.ev_eta_ne) (@P.D_zero) (@P.D_add) (@P.D_mul) (@P.clear) (@P.contact_discr) (@P.contact_unram) (@P.contact_frob) (@T.lift) (@T.hom_ext)
end OMA.R_oeis_a359945_R3_H1_R1_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a359945_R3_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  exact OMA.R_oeis_a359945_R3_H1_R1_H2_R1_H2_R1_H1_R1.from_prisms OAI.NumberTheory.Beal.Jets.prisms
