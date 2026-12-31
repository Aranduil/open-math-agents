import OMAReductions.R_mse_2148523_R3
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
lemma normed_embedding : ∃ φ : K →+* PadicAlgCl p, ∀ t, ‖φ t‖ = v.val.abv t :=
  ⟨_, (ofHom_eq_iff _ _).mp ((v.extensionEquiv _).symm IsAlgClosed.lift).property⟩
def embedding : K →+* PadicAlgCl p := v.normed_embedding.choose
@[simp] lemma ofHom_embedding : ofHom p v.embedding = v :=
  (ofHom_eq_iff _ _).mpr v.normed_embedding.choose_spec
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
/- Adapted from openai/math, d8a83e95, Apache-2.0, modified for Lean 4.33.1. -/
noncomputable section
section
section
namespace OAI.NumberTheory.Transcendence.Arith
section
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
local instance (p : Nat.Primes) : Fact p.val.Prime := primes_fact p
abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val
abbrev completedAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => ℂ_[p.val]
section
variable (p : Option Nat.Primes)
instance : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance
instance : NontriviallyNormedField (completedAt p) := by cases p <;> infer_instance
instance : CharZero (closureAt p) := by cases p <;> infer_instance
instance : CharZero (completedAt p) := by cases p <;> infer_instance
instance : IsAlgClosed (closureAt p) := by cases p <;> infer_instance
instance : IsAlgClosed (completedAt p) := by cases p <;> infer_instance
instance : CompleteSpace (completedAt p) := by cases p <;> infer_instance
instance : NormedAlgebra (closureAt p) (completedAt p) := by cases p <;> infer_instance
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
structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base
namespace Emb
variable {K L : Type*} [Field K] [Field L] (v : Emb K)
def cHom : K →+* completedAt v.base :=
  (algebraMap _ _).comp v.hom
lemma cHom_apply (x : K) : v.cHom x = algebraMap _ _ (v.hom x) := rfl
def abv : AbsoluteValue K ℝ := NumberField.place v.hom
@[simp] lemma norm_hom (x : K) : ‖v.hom x‖ = v.abv x := rfl
@[simp] lemma norm_cHom (x : K) : ‖v.cHom x‖ = v.abv x := by
  rw [cHom_apply, norm_algebraMap', norm_hom]
lemma isNonarchimedean (h : v.base ≠ none) : IsNonarchimedean v.abv := by
  have := closureAt.isUltrametricDist h
  intro x y
  rw [← norm_hom, ← norm_hom, ← norm_hom, map_add]
  exact IsUltrametricDist.norm_add_le_max ..
def arch (c : ℝ) : ℝ := if v.base = none then c else 0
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
def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩
section
variable (f : K →+* L) (w : Emb L)
@[simp] lemma base_comap : (w.comap f).base = w.base := rfl
lemma hom_comap : (w.comap f).hom = w.hom.comp f := rfl
lemma cHom_comap : (w.comap f).cHom = w.cHom.comp f := rfl
@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl
@[simp] lemma arch_comap (c : ℝ) : (w.comap f).arch c = w.arch c := rfl
end
def light (f : Emb K → ℝ) : Prop :=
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
def limLinear : (ι → ℝ) →ₗ[ℝ] ℝ := (exists_limLinear l).choose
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
structure Stage where
  field : IntermediateField ℚ K
  fd : FiniteDimensional ℚ field
namespace Stage
variable {K}
instance (s : Stage K) : NumberField s.field :=
  @NumberField.mk _ _ _ s.fd
instance : Nonempty (Stage K) := ⟨⟨⊥, inferInstance⟩⟩
instance : Preorder (Stage K) := Preorder.lift field
instance : IsDirectedOrder (Stage K) :=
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
def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose
lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x
variable [CharZero A]
def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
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
def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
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
def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))
lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl
variable (K) in
def mean : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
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
section
open NumberField
open scoped Classical BigOperators
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Place
omit [NumberField K] in
lemma inf_injective : Function.Injective (inf (K := K)) := fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective : Function.Injective (fin (K := K)) := fun _ _ => fin.inj
lemma finsum_split {M : Type*} [AddCommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteSupport f) :
    ∑ᶠ v, f v = (∑ w : InfinitePlace K, f (inf w)) + ∑ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finsum_mem_univ f, ← he, finsum_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finsum_mem_range inf_injective, finsum_mem_range fin_injective,
    finsum_eq_sum_of_fintype]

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
local instance (p : Nat.Primes) : Fact p.val.Prime := primes_fact p
def place : Emb K → Place K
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
section
section
namespace OAI.NumberTheory.Beal.Weighted
open Function Filter Topology Real OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators
variable {K : Type*} [Field K] [NumberField K]
def wsum (f : FinPlace K → ℝ) : ℝ :=
  ∑ᶠ v, v.place.weight * f v
structure Total (f : FinPlace K → ℝ) (a : ℝ) : Prop where
  finite : f.HasFiniteSupport
  eq : wsum f = a
variable {f g : FinPlace K → ℝ} {a b : ℝ}
lemma total_wsum (h : f.HasFiniteSupport) : Total f (wsum f) := ⟨h, rfl⟩
lemma total_wsum' (h : ∀ᶠ v in cofinite, f v = 0) : Total f (wsum f) :=
  total_wsum (eventually_cofinite.mp h)
lemma total_zero : Total (fun _ : FinPlace K ↦ 0) 0 :=
  ⟨hasFiniteSupport_zero, by simp [wsum]⟩
namespace Total
lemma eventually (h : Total f a) : ∀ᶠ v in cofinite, f v = 0 :=
  eventually_cofinite.mpr h.finite
lemma finite' (h : Total f a) :
    HasFiniteSupport (fun v ↦ v.place.weight * f v) :=
  h.finite.mul_right (fun v ↦ v.place.weight)
lemma unique (h : Total f a) (h' : Total f b) : a = b := h.eq.symm.trans h'.eq
lemma congr (h : Total f a) (he : ∀ v, f v = g v) : Total g a :=
  funext he ▸ h
lemma le (hf : Total f a) (hg : Total g b) (h : ∀ v, f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact finsum_le_finsum' hf.finite' hg.finite' fun v ↦
    mul_le_mul_of_nonneg_left (h v) v.place.weight_pos.le
lemma add (hf : Total f a) (hg : Total g b) : Total (fun v ↦ f v + g v) (a + b) := by
  refine ⟨hf.finite.add hg.finite, ?_⟩
  rw [← hf.eq, ← hg.eq]
  simp only [wsum, mul_add]
  exact finsum_add_distrib hf.finite' hg.finite'
lemma mul (c : ℝ) (hf : Total f a) : Total (fun v ↦ c * f v) (c * a) := by
  refine ⟨hf.finite.mul_right (fun _ ↦ c), ?_⟩
  rw [← hf.eq, wsum, wsum, mul_finsum]
  exact finsum_congr fun v ↦ mul_left_comm ..
lemma neg (hf : Total f a) : Total (fun v ↦ -f v) (-a) := by simpa using hf.mul (-1)
lemma sub (hf : Total f a) (hg : Total g b) : Total (fun v ↦ f v - g v) (a - b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
lemma div (hf : Total f a) (b : ℝ) : Total (fun v ↦ f v / b) (a / b) := by
  simpa only [div_eq_inv_mul] using hf.mul b⁻¹
lemma sum {ι : Type*} {s : Finset ι} {f : ι → FinPlace K → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Total (f i) (a i)) :
    Total (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact total_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
end Total
lemma total_resPrime (K : Type*) [Field K] [NumberField K]
    {f : Nat.Primes → ℝ} (hf : f.HasFiniteSupport) :
    Total (fun v : FinPlace K ↦ f v.resPrime) (∑ᶠ p, f p) := by
  let g (o : Option Nat.Primes) := o.elim 0 f
  have hg : g.HasFiniteSupport := by
    refine (hf.image some).subset ?_
    rintro (_ | p) hp
    · exact (hp rfl).elim
    · exact ⟨p, hp, rfl⟩
  have h := Place.hasFiniteSupport_base (K := K) hg
  refine ⟨h.preimage Place.fin_injective.injOn, ?_⟩
  have h' := Place.weighted_base K hg
  rw [finsum_option (f := g) hf, Place.finsum_split] at h'
  · simpa [g, wsum] using h'
  · exact h.mul_right Place.weight
lemma total_log (x : K) :
    Total (fun v ↦ log (v.abv x)) (-(𝔼 σ : K →+* ℂ, log ‖σ x‖)) := by
  have h := Place.hasFiniteSupport_log x
  refine ⟨h.preimage Place.fin_injective.injOn, ?_⟩
  apply eq_neg_of_add_eq_zero_right
  have he : (𝔼 σ : K →+* ℂ, log ‖σ x‖) =
      ∑ᶠ v : Place K, (if v.base = none then v.weight * log (v.abv x) else 0) :=
    Emb.expect_place none (fun v ↦ log (v.abv x))
  rw [he, Place.finsum_split]
  · have hp := Place.product_formula x
    rw [Place.finsum_split] at hp
    · simpa [wsum] using hp
    · exact h.mul_right Place.weight
  · exact (Place.finite_base K none).subset (fun v hv ↦ Classical.byContradiction fun hn ↦ hv (if_neg hn))
lemma tendsto_wsum {ι : Type*} {l : Filter ι} {g : ι → FinPlace K → ℝ}
    (h : ∀ v, Tendsto (fun i ↦ g i v) l (𝓝 (f v)))
    (hf : ∀ᶠ v in cofinite, f v = 0 ∧ ∀ i, g i v = 0) :
    Tendsto (fun i ↦ wsum (g i)) l (𝓝 (wsum f)) := by
  let s := (eventually_cofinite.mp hf).toFinset
  have hout (v : FinPlace K) (hv : v ∉ s) : f v = 0 ∧ ∀ i, g i v = 0 := by
    simpa [s] using hv
  have he (k : FinPlace K → ℝ) (hk : ∀ v ∉ s, k v = 0) :
      wsum k = ∑ v ∈ s, v.place.weight * k v := by
    exact finsum_eq_sum_of_support_subset _ (fun v hv ↦ Classical.byContradiction
      fun hn ↦ hv (by simp [hk v hn]))
  have hg (i : ι) := he (g i) (fun v hv ↦ (hout v hv).2 i)
  simp only [he f (fun v hv ↦ (hout v hv).1), hg]
  exact tendsto_finsetSum _ (fun v _ ↦ (h v).const_mul _)
end OAI.NumberTheory.Beal.Weighted
end
end
end
section
section
section
namespace OAI.NumberTheory.Beal.Weighted
open Function OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
theorem Total.eq_sum {f : FinPlace K → ℝ} {c : ℝ} (hf : Total f c)
    (s : Finset (FinPlace K)) (hs : ∀ v ∉ s, f v = 0) :
    c = ∑ v ∈ s, v.place.weight * f v := by
  rw [← hf.eq]
  exact finsum_eq_sum_of_support_subset _ (fun v hv =>
    by_contra fun h => hv (by simp [hs v h]))
theorem finite_preimage (s : Finset Nat.Primes) :
    {v : FinPlace K | v.resPrime ∈ s}.Finite :=
  s.finite_toSet.preimage' fun p _ =>
    (FinPlace.finite_resPrime K p.val).subset fun _ h => congrArg Subtype.val h
variable (K) in
def overPrimes (s : Finset Nat.Primes) : Finset (FinPlace K) :=
  (finite_preimage s).toFinset
@[simp] theorem mem_overPrimes {s : Finset Nat.Primes} {v : FinPlace K} :
    v ∈ overPrimes K s ↔ v.resPrime ∈ s :=
  Set.Finite.mem_toFinset _
variable (K) in
theorem sum_overPrimes (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ v ∈ overPrimes K s, v.place.weight * f v.resPrime = ∑ p ∈ s, f p := by
  let g := (s : Set Nat.Primes).indicator f
  have hg : support g ⊆ s := Set.support_indicator_subset ..
  have he := (total_resPrime K (s.finite_toSet.subset hg)).eq_sum (overPrimes K s)
    (fun v hv => Set.indicator_of_notMem (mt mem_overPrimes.mpr hv) _)
  rw [finsum_eq_sum_of_support_subset _ hg] at he
  refine Eq.trans ?_ (he.symm.trans ?_)
  · exact Finset.sum_congr rfl fun v hv =>
      congrArg _ (Set.indicator_of_mem (mem_overPrimes.mp hv) _).symm
  · exact Finset.sum_congr rfl fun p hp => Set.indicator_of_mem hp _
end OAI.NumberTheory.Beal.Weighted
end
end
end
section
section
section
namespace OAI.NumberTheory.Beal.Spectral
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter Function
open scoped Matrix
variable {K : Type} [Field K] [NumberField K]
namespace Flag
variable (F : Flag)
section Map
variable {R S : Type*}
theorem map_pivot [Ring R] [Ring S] (f : R →+* S) (z : Fin 2 → R) :
    f (F.pivot z) = F.pivot (fun i ↦ f (z i)) := by simp [pivot]
theorem map_cross [Ring R] [Ring S] (f : R →+* S) (z : Fin 2 → R) :
    f (F.cross z) = F.cross (fun i ↦ f (z i)) := by simp [cross]
theorem map_slope [Field R] [Field S] (f : R →+* S) (z : Fin 2 → R) :
    f (F.slope z) = F.slope (fun i ↦ f (z i)) := by
  rw [slope, map_div₀, map_cross, map_pivot, slope]
end Map
section Coords
variable {R : Type*} [CommRing R] (a b : R)
theorem det_cast :
    (F.α 0 : R) * F.β 1 - F.α 1 * F.β 0 = 1 := by
  have h := F.det
  rw [Matrix.det_fin_two] at h
  simpa using congrArg (fun z : ℤ ↦ (z : R)) h
theorem α_ne_zero [Nontrivial R] : (fun i ↦ (F.α i : R)) ≠ 0 := by
  intro h
  have hc : ∀ i, (F.α i : R) = 0 := congrFun h
  have hd := F.det_cast (R := R)
  simp [hc] at hd
theorem β_ne_zero [Nontrivial R] : (fun i ↦ (F.β i : R)) ≠ 0 := by
  intro h
  have hc : ∀ i, (F.β i : R) = 0 := congrFun h
  have hd := F.det_cast (R := R)
  simp [hc] at hd
theorem coords (z : Fin 2 → R) (i : Fin 2) :
    z i = F.pivot z * F.α i + F.cross z * F.β i := by
  rw [pivot, cross]
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · linear_combination -z 0 * F.det_cast (R := R)
  · linear_combination -z 1 * F.det_cast (R := R)
theorem pivot_coords :
    F.pivot (fun i ↦ a * F.α i + b * F.β i) = a := by
  rw [pivot]
  linear_combination a * F.det_cast (R := R)
theorem cross_coords :
    F.cross (fun i ↦ a * F.α i + b * F.β i) = b := by
  rw [cross]
  linear_combination b * F.det_cast (R := R)
theorem pivot_smul (z : Fin 2 → R) : F.pivot (a • z) = a * F.pivot z := by
  simp [pivot, mul_assoc, mul_sub]
theorem cross_smul (z : Fin 2 → R) : F.cross (a • z) = a * F.cross z := by
  simp only [cross, Pi.smul_apply, smul_eq_mul]
  ring
end Coords
theorem slope_coords {E : Type*} [Field E] {z : Fin 2 → E} (hp : F.pivot z ≠ 0)
    (i : Fin 2) : z i = F.pivot z * (F.α i + F.slope z * F.β i) := by
  rw [mul_add, slope, ← mul_assoc _ (_ / _), mul_div_cancel₀ _ hp]
  exact F.coords _ _
theorem slope_smul {E : Type*} [Field E] (z : Fin 2 → E) {a : E} (ha : a ≠ 0) :
    F.slope (a • z) = F.slope z := by
  rw [slope, pivot_smul, cross_smul, mul_div_mul_left _ _ ha, slope]
theorem fits_iff (v : FinPlace K) (z : Fin 2 → K) :
    F.Fits v z ↔ F.FitsLocal (fun i ↦ v.embedding (z i)) := by
  rw [FitsLocal, ← map_pivot, map_ne_zero_iff _ v.embedding.injective,
    ← map_slope, Fits]
theorem Fits.smul {v : FinPlace K} {z : Fin 2 → K} {F : Flag}
    (h : F.Fits v z) {a : K} (ha : a ≠ 0) :
    F.Fits v (a • z) := by
  rw [Fits, pivot_smul, slope_smul _ _ ha]
  exact ⟨mul_ne_zero ha h.1, h.2⟩
theorem Null.psi_eq_zero {F : Flag} (h : F.Null) (band : Band) :
    F.psi band = 0 := by simp [psi, h.1, h.2.1, h.2.2]
end Flag
theorem max_abv_pos (v : FinPlace K) {z : Fin 2 → K} (hz : z ≠ 0) :
    0 < max (v.abv (z 0)) (v.abv (z 1)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact (v.abv.pos hi).trans_le (le_max_left _ _)
  · exact (v.abv.pos hi).trans_le (le_max_right _ _)
theorem exp_neg_delta (v : FinPlace K) {z : Fin 2 → K} (hz : z ≠ 0) :
    exp (-delta v z) = max (v.abv (z 0)) (v.abv (z 1)) := by
  rw [delta, neg_neg, exp_log (max_abv_pos v hz)]
theorem delta_smul (v : FinPlace K) {z : Fin 2 → K} (hz : z ≠ 0) {a : K} (ha : a ≠ 0) :
    delta v (a • z) = -log (v.abv a) + delta v z := by
  simp only [delta, Pi.smul_apply, smul_eq_mul, map_mul]
  rw [← mul_max_of_nonneg _ _ (v.abv.nonneg _),
    log_mul (v.abv.pos ha).ne' (max_abv_pos v hz).ne']
  ring
theorem eventually_delta (z : Fin 2 → K) : ∀ᶠ v in cofinite, delta v z = 0 := by
  filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_log (z 0)),
    Place.eventually_iff_fin.mp (Place.eventually_log (z 1))] with v h₀ h₁
  rw [delta, neg_eq_zero]
  rcases max_choice (v.abv (z 0)) (v.abv (z 1)) with h | h
  · rw [h]; exact h₀
  · rw [h]; exact h₁
theorem finite_delta (z : Fin 2 → K) : HasFiniteSupport (fun v ↦ delta v z) :=
  eventually_cofinite.mp (eventually_delta z)
namespace Flag
private theorem abv_int_mul_le (v : FinPlace K) (x : K) (i : ℤ) :
    v.abv (x * i) ≤ v.abv x := by
  rw [map_mul]
  exact mul_le_of_le_one_right (v.abv.nonneg _) (v.isNonarchimedean.apply_intCast_le_one)
theorem abv_pivot_le (F : Flag) (v : FinPlace K) (z : Fin 2 → K) :
    v.abv (F.pivot z) ≤ max (v.abv (z 0)) (v.abv (z 1)) := by
  rw [pivot, sub_eq_add_neg]
  apply (v.isNonarchimedean _ _).trans
  rw [v.abv.map_neg]
  exact max_le_max (abv_int_mul_le ..) (abv_int_mul_le ..)
theorem abv_cross_le (F : Flag) (v : FinPlace K) (z : Fin 2 → K) :
    v.abv (F.cross z) ≤ max (v.abv (z 0)) (v.abv (z 1)) := by
  rw [cross, sub_eq_add_neg, max_comm]
  apply (v.isNonarchimedean _ _).trans
  rw [v.abv.map_neg, mul_comm _ (z 0), mul_comm _ (z 1)]
  exact max_le_max (abv_int_mul_le ..) (abv_int_mul_le ..)
theorem max_abv_eq (F : Flag) (v : FinPlace K) (z : Fin 2 → K) :
    max (v.abv (z 0)) (v.abv (z 1)) = max (v.abv (F.pivot z)) (v.abv (F.cross z)) := by
  have h (i : Fin 2) : v.abv (z i) ≤ max (v.abv (F.pivot z)) (v.abv (F.cross z)) := by
    rw [F.coords z i]
    exact (v.isNonarchimedean _ _).trans (max_le_max (abv_int_mul_le ..) (abv_int_mul_le ..))
  exact le_antisymm (max_le (h 0) (h 1)) (max_le (F.abv_pivot_le ..) (F.abv_cross_le ..))
variable {F : Flag} {v : FinPlace K} {z : Fin 2 → K}
private theorem vBound_iff {p : Nat.Primes} {E : Type*} [Norm E] {x : E} {e : ℝ} :
    VBound p.val x (e / log p.val) ↔ ‖x‖ ≤ exp (-e) := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  rw [VBound, Real.rpow_def_of_pos (zero_lt_one.trans hp), mul_neg,
    mul_div_cancel₀ _ (log_pos hp).ne']
theorem Fits.abv_slope (h : F.Fits v z) : v.abv (F.slope z) ≤ exp (-F.c) := by
  rw [← v.norm_embedding]
  exact (vBound_iff (p := v.resPrime)).mp h.2.val
theorem Fits.der_slope (h : F.Fits v z) (j : Jet v.resPrime.val) :
    ‖j.D (v.embedding (F.slope z))‖ ≤ exp (-F.d) :=
  (vBound_iff (p := v.resPrime)).mp (h.2.der _)
theorem Fits.abv_cross (h : F.Fits v z) :
    v.abv (F.cross z) ≤ exp (-F.c) * v.abv (F.pivot z) :=
  (div_le_iff₀ (v.abv.pos h.1)).mp (by simpa [slope] using h.abv_slope)
theorem Fits.delta_eq (h : F.Fits v z) : delta v z = -log (v.abv (F.pivot z)) := by
  rw [delta, F.max_abv_eq, max_eq_left]
  exact h.abv_cross.trans (mul_le_of_le_one_left (v.abv.nonneg _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr F.c_nonneg)))
end Flag
namespace Input
variable (s : Input K)
theorem x_coe_ne_zero : (fun i ↦ (s.x i : K)) ≠ 0 :=
  fun h ↦ s.x_ne_zero (funext fun i ↦ RingOfIntegers.ext (congrFun h i))
theorem slot_ne_zero (τ : Gal(K/ℚ)) : s.L (s.slot τ) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp s.x_coe_ne_zero
  intro he
  refine (map_ne_zero τ).mpr hi ?_
  rw [← s.slot_eq, he]
  rfl
theorem δ_nonneg (v : FinPlace K) : 0 ≤ s.δ v :=
  neg_nonneg.mpr <| log_nonpos (max_abv_pos v s.x_coe_ne_zero).le
    (max_le (v.abv_le_one _) (v.abv_le_one _))
def pivot (v : FinPlace K) : 𝓞 K := (s.flag v).pivot s.x
theorem coe_pivot (v : FinPlace K) :
    (s.pivot v : K) = (s.flag v).pivot (fun i ↦ (s.x i : K)) :=
  (s.flag v).map_pivot (algebraMap (𝓞 K) K) _
theorem log_pivot (v : FinPlace K) :
    -log (v.abv (s.pivot v)) = s.δ v := by rw [coe_pivot, δ, (s.fits v).delta_eq]
theorem finite_δ : HasFiniteSupport s.δ := finite_delta _
theorem finite_w : HasFiniteSupport (fun v ↦ (s.flag v).w) :=
  s.finite.subset fun _ hv hn ↦ hv hn.1
theorem finite_psi : HasFiniteSupport (fun v ↦ (s.flag v).psi s.band) :=
  s.finite.subset fun _ hv hn ↦ hv (hn.psi_eq_zero s.band)
theorem exists_bound_w : ∃ t, ∀ v, (s.flag v).w ≤ t := by
  obtain ⟨t, ht⟩ := ((s.finite.image (fun v ↦ (s.flag v).w)).insert 0).bddAbove
  refine ⟨t, fun v ↦ ht ?_⟩
  by_cases hv : (s.flag v).Null
  · exact Or.inl hv.1
  · exact Or.inr ⟨v, hv, rfl⟩
end Input
end OAI.NumberTheory.Beal.Spectral
end
end
end
namespace OMA.R_mse_2148523_R3
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith NumberField
open scoped Classical
set_option maxHeartbeats 1500000 in
theorem to_spectral (hs : ∀ z ∈ spectralPairs.choose, z.1 ≤ z.2) :
    Spectral.SpectralInequality := by
  intro K _ _ _ _ s
  let z := (∑ᶠ v, v.place.weight *
    ((s.flag v).psi s.band + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v),
    s.band.width * (s.j + 2 * s.band.len + 4 * Spectral.theta s.band))
  apply hs z
  apply (spectralPairs.choose_spec z).mpr
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    s.band.lo,s.band.hi,s.x,fun v => (s.flag v).mat,fun v => (s.flag v).w,
    fun v => (s.flag v).c,fun v => (s.flag v).d,s.m,s.L,s.slot,s.band.pos,s.band.lt,
    s.x_ne_zero,fun v => ⟨(s.flag v).det,(s.flag v).w_nonneg,(s.flag v).c_nonneg,(s.flag v).d_le⟩,
    ?_,s.stable,s.finite,s.slot_eq,s.Ldummy,rfl⟩
  intro v
  have h := s.fits v
  exact ⟨h.1, ⟨FinPlace.embedding v, FinPlace.norm_embedding v⟩, h.2.val,
    fun D a b => h.2.der ⟨D,a,b⟩⟩
end OMA.R_mse_2148523_R3
/- Adapted from Siddhartha Mahajan, suranyi-lean (4bed305b), Apache-2.0.
   https://github.com/Siddhartha-Mahajan/suranyi-lean
   Modified for Mathlib on Lean 4.33.1 and the consecutive product statement. -/
namespace SuranyiAsymptotic

open Real Chebyshev

def lowDeficitTQ : ℕ → ℚ
  | 1 => 0.81718
  | 2 => 0.63436
  | 3 => 0.5308
  | 4 => 0.3687
  | 5 => 0.2836
  | 6 => 0.2295
  | 7 => 0.1915
  | 8 => 0.1630
  | 9 => 0.1407
  | 10 => 0.1226
  | 11 => 0.1076
  | 12 => 0.0948
  | 13 => 0.0836
  | 14 => 0.0739
  | 15 => 0.0651
  | 16 => 0.0573
  | 17 => 0.0501
  | 18 => 0.0435
  | 19 => 0.0375
  | 20 => 0.0318
  | 21 => 0.0265
  | 22 => 0.0215
  | 23 => 0.0168
  | 24 => 0.0123
  | 25 => 0.0080
  | 26 => 0.0039
  | _ => 0

def lowDeficitFQ : ℕ → ℚ
  | 1 => 0.64899
  | 2 => 0.29798
  | 3 => 0.4033
  | 4 => 0.2802
  | 5 => 0.2155
  | 6 => 0.1744
  | 7 => 0.1455
  | 8 => 0.1239
  | 9 => 0.1070
  | 10 => 0.0932
  | 11 => 0.0818
  | 12 => 0.0720
  | 13 => 0.0636
  | 14 => 0.0562
  | 15 => 0.0495
  | 16 => 0.0436
  | 17 => 0.0381
  | 18 => 0.0332
  | 19 => 0.0285
  | 20 => 0.0242
  | 21 => 0.0202
  | 22 => 0.0164
  | 23 => 0.0128
  | 24 => 0.0094
  | 25 => 0.0062
  | 26 => 0.0030
  | _ => 0

noncomputable def lowDeficitT (v : ℕ) : ℝ := (lowDeficitTQ v : ℝ)
noncomputable def lowDeficitF (v : ℕ) : ℝ := (lowDeficitFQ v : ℝ)

lemma lowDeficitTQ_nonneg (v : ℕ) : 0 ≤ lowDeficitTQ v := by
  unfold lowDeficitTQ; split <;> first | omega | norm_num

lemma lowDeficitFQ_nonneg (v : ℕ) : 0 ≤ lowDeficitFQ v := by
  unfold lowDeficitFQ; split <;> first | omega | norm_num

lemma lowDeficitTQ_of_ge {v : ℕ} (hv : 27 ≤ v) : lowDeficitTQ v = 0 := by
  unfold lowDeficitTQ; split <;> first | omega | norm_num

lemma lowDeficitFQ_of_ge {v : ℕ} (hv : 27 ≤ v) : lowDeficitFQ v = 0 := by
  unfold lowDeficitFQ; split <;> first | omega | norm_num

lemma lowDeficitT_of_ge {v : ℕ} (hv : 27 ≤ v) : lowDeficitT v = 0 := by
  unfold lowDeficitT; rw [lowDeficitTQ_of_ge hv, Rat.cast_zero]

lemma lowDeficitF_of_ge {v : ℕ} (hv : 27 ≤ v) : lowDeficitF v = 0 := by
  unfold lowDeficitF; rw [lowDeficitFQ_of_ge hv, Rat.cast_zero]

noncomputable def blockDeficit (Q L : ℕ) (swap : Bool) (p : ℕ) : ℝ :=
  if swap then lowDeficitF (Q.factorization p) + lowDeficitT (L.factorization p)
  else lowDeficitT (Q.factorization p) + lowDeficitF (L.factorization p)

lemma blockDeficit_nonneg (Q L : ℕ) (swap : Bool) (p : ℕ) : 0 ≤ blockDeficit Q L swap p := by
  unfold blockDeficit lowDeficitT lowDeficitF
  cases swap
  · exact add_nonneg (by exact_mod_cast lowDeficitTQ_nonneg _) (by exact_mod_cast lowDeficitFQ_nonneg _)
  · exact add_nonneg (by exact_mod_cast lowDeficitFQ_nonneg _) (by exact_mod_cast lowDeficitTQ_nonneg _)

lemma blockDeficit_zero {Q L : ℕ} (swap : Bool) {p : ℕ}
    (hQ : Q.factorization p = 0) (hL : L.factorization p = 0) :
    blockDeficit Q L swap p = 0 := by
  unfold blockDeficit lowDeficitT lowDeficitF
  rw [hQ, hL]
  split_ifs <;> norm_num [lowDeficitTQ, lowDeficitFQ]

end SuranyiAsymptotic
/- Portions adapted from openai/math (d8a83e95), Apache-2.0.
   Cyclic height estimates and number field and jet lemmas, modified for Lean 4.33.1. -/
noncomputable section
section
section
section
namespace OAI.NumberTheory.Beal.Cyclic

scoped instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

inductive Shape
  | square
  | hex
  deriving DecidableEq

namespace Shape

def n : Shape → ℕ
  | .square => 2
  | .hex => 3

def e : Shape → ℕ
  | .square => 0
  | .hex => 1

def Root (s : Shape) {K : Type*} [Field K] (w : K) : Prop :=
  w^2 + (s.e : K) * w + 1 = 0

def row (s : Shape) {K : Type*} [Field K] (w z : K) : Fin 2 → K :=
  ![1 - z, w - (-w - s.e)*z]

def delta (s : Shape) : ℝ :=
  Real.log (Real.sqrt (4 - (s.e : ℝ)^2))

def weightLog : Shape → (short : Bool) → ℝ
  | .square, true => 0
  | .square, false => Real.log 2 / 2
  | .hex, true => Real.log (4/3) / 4
  | .hex, false => Real.log 12 / 4

end Shape

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal.Cyclic

open Real

abbrev Qbar := AlgebraicClosure ℚ

def primeSum (g : Nat.Primes → ℝ) : ℝ :=
  ∑ᶠ p : Nat.Primes, g p * log p.val

def budget (q : ℝ) : ℝ :=
  2 * log q + 2 * (q / (q-1) * log q - log (q-1)) - 4.83

abbrev LocalPred :=
  Shape → (p : Nat.Primes) → ℝ → PadicAlgCl p.val → ℝ → Prop

def inverseStable (w : Qbar) (R : Finset Qbar) : Prop :=
  ∀ t ∈ R, ∀ σ : Qbar →+* Qbar,
    (σ w = w → σ t ∈ R) ∧ (σ w ≠ w → (σ t)⁻¹ ∈ R)

def padVal {p : ℕ} [Fact p.Prime] (x : PadicAlgCl p) : ℝ :=
  -log ‖x‖ / log p

def Shape.padMin (s : Shape) {p : ℕ} [Fact p.Prime] (a b : PadicAlgCl p) : ℝ :=
  2 / s.n * min (padVal a) (padVal b)

def Global (Local : LocalPred) : Prop :=
  ∀ (s : Shape) (w : Qbar) (R : Finset Qbar)
    {ι : Type} [Fintype ι] [Nonempty ι]
    (a b : ι → Qbar) (q A : ℝ) (g cap : Nat.Primes → ℝ),
    s.Root w →
    inverseStable w R →
    (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) →
    (∀ i, a i / b i ∈ R) →
    1 < q →
    g.HasFiniteSupport → cap.HasFiniteSupport →
    (∀ i (σ : Qbar →+* ℂ),
      log (‖σ (a i)‖ ^ ((2:ℝ)/s.n) + ‖σ (b i)‖ ^ ((2:ℝ)/s.n)) ≤ A) →
    (∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : ι → ℝ,
        (∀ i, Local s p q (σ (a i) / σ (b i)) (d i) ∧
          s.padMin (σ (a i)) (σ (b i)) ≤ cap p) ∧
        Fintype.card ι * g p ≤
          ∑ i, (d i + s.padMin (σ (a i)) (σ (b i)))) →

    9 + primeSum cap ≤ A →
    primeSum g ≤
      A + s.delta + max 0 (log ((s.n : ℝ) * R.card / 2) + budget q)

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real

def wild (s : Shape) (p : ℕ) : ℝ := if p = s.n then 1 else 0

def vd (s : Shape) (p : ℕ) : ℝ :=
  match s with
  | .square => s.wild p
  | .hex => s.wild p / 2

def vf (s : Shape) (p : ℕ) (short : Bool) : ℝ :=
  if short then s.vd p else if s = .square then s.vd p / 2 else 0

def depth (s : Shape) (p : ℕ) (short : Bool) (m : ℝ) : ℝ :=
  m - s.wild p + s.vd p - 2 * s.vf p short

def ε {R : Type*} [One R] [Neg R] (short : Bool) : R :=
  if short then 1 else -1

def score (q σ c d : ℝ) : ℝ :=
  2 * (exp (-σ / 2) * sqrt q * sqrt (d * (2*c - d)) - c) / (q - 1)

inductive Local (s : Shape) (p : Nat.Primes) (q : ℝ) (x : PadicAlgCl p.val) (gain : ℝ) : Prop where
  | inactive {m D : ℝ} (h : JExact x m (m - D)) (hD : 0 ≤ D)
      (hg : gain ≤ min (-s.vd p.val)
        (s.vd p.val - s.wild p.val - D + |m|/s.n))
  | active (short : Bool) {m : ℝ} (c d : ℝ)
      (h : JBound (x - ε short) m (m - 1))
      (hm : s.vd p.val < m - s.wild p.val)
      (hc : c ≤ s.depth p.val short m)
      (hd : d ≤ s.depth p.val short m - 1)
      (hd0 : 0 ≤ d)
      (hdc : d ≤ c)
      (hg : gain ≤ 2 * s.vf p.val short + score q (s.weightLog short) c d)
  | light (short : Bool) {m : ℝ}
      (h : JBound (x - ε short) m (m - 1))
      (hm : s.vd p.val < m - s.wild p.val)
      (hg : gain ≤ 2 * s.vf p.val short + min 0 (s.depth p.val short m - 1))

theorem Local.mono {s : Shape} {p : Nat.Primes} {q : ℝ} {x : PadicAlgCl p.val} {g g' : ℝ}
    (h : Local s p q x g) (hle : g' ≤ g) : Local s p q x g' := by
  cases h with
  | inactive h hd hg => exact .inactive h hd (hle.trans hg)
  | active b c d h hm hc hd hd₀ hdc hg =>
      exact .active b c d h hm hc hd hd₀ hdc (hle.trans hg)
  | light b h hm hg => exact .light b h hm (hle.trans hg)

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal.Cyclic

open Real Spectral

def freq (q : ℝ) (hq : 1 < q) : Band where
  lo := q⁻¹
  hi := 1
  pos := by exact inv_pos.mpr (zero_lt_one.trans hq)
  lt := inv_lt_one_of_one_lt₀ hq

structure Credible (F : Flag) (σ q : ℝ) (hq : 1 < q) (g : ℝ) : Prop where
  gain : (q - 1) * g ≤ F.psi (freq q hq) - F.w * σ
  nonneg (h : 0 < F.w) : 0 ≤ σ
  bound_w : F.w ≤ sqrt q * exp (-σ / 2) * F.c
  bound_g : (q - 1) * g ≤ 2 * (1 - 1 / sqrt q) * F.w

def Shape.penalty (s : Shape) (F : Flag) : ℝ :=
  let a : ℝ := F.α 0
  let b : ℝ := F.α 1
  (log (a^2 + s.e * a * b + b^2) + log 2 - s.delta) / 2

def Shape.corr (s : Shape) {p : ℕ} [Fact p.Prime] (w z : PadicAlgCl p) : ℝ :=
  log (max 1 ‖z‖) - log (max ‖s.row w z 0‖ ‖s.row w z 1‖)

def LocalBridge : Prop :=
  ∀ (s : Shape) (p : Nat.Primes) (q : ℝ) (hq : 1 < q) (w z t : PadicAlgCl p.val)
    (d : ℝ),
    s.Root w →
    z ^ s.n = t → t ≠ 0 → t ≠ 1 → t ≠ -1 →
    s.Local p q t d →
    s.corr w z ≤ s.vd p.val * log p.val ∧
    ∃ F : Flag,
      F.FitsLocal (s.row w z) ∧
      Credible F (s.penalty F) q hq (d * log p.val - 2 * s.corr w z) ∧
      (0 < F.w → F.cross (s.row w z) ≠ 0) ∧
      (p.val ≠ s.n → ‖t - 1‖ = 1 → ‖t + 1‖ = 1 →
        d ≤ 0 ∧ (d = 0 → F.Null))

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal.Cyclic.Shape

variable (s : Shape) {K L : Type*} [Field K] [Field L]

lemma n_prime : s.n.Prime := by cases s <;> unfold n <;> decide

lemma n_pos : 0 < s.n := s.n_prime.pos

lemma map_row (σ : K →+* L) (w z : K) (i : Fin 2) :
    σ (s.row w z i) = s.row (σ w) (σ z) i := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [row]

lemma exists_root (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ w : K, s.Root w := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((s.e:K)^2 - 4) (show 0 < 2 by decide)
  exact ⟨(d - s.e)/2, by unfold Root; linear_combination hd / 4⟩

lemma no_real_root (w : ℝ) : ¬ s.Root w := by
  cases s <;> simp [Root, e] <;> nlinarith [sq_nonneg (w + 1/2)]

namespace Root

variable {s} {w z : K}

lemma map (h : s.Root w) (σ : K →+* L) : s.Root (σ w) := by
  simpa [Root] using congrArg σ h

lemma cases (h : s.Root w) (hz : s.Root z) : z = w ∨ z = -w - s.e := by
  rw [← sub_eq_zero (a := z), ← sub_eq_zero (a := z) (b := -w - _), ← mul_eq_zero]
  unfold Root at *
  linear_combination hz - h

lemma mul (h : s.Root w) : w * (-w - s.e) = 1 := by
  unfold Root at *
  linear_combination -h

lemma inv (h : s.Root w) : w⁻¹ = -w - s.e := inv_eq_of_mul_eq_one_right h.mul

lemma ne_zero (h : s.Root w) : w ≠ 0 := by rintro rfl; simp [Root] at h

open scoped ComplexConjugate

lemma conj_ne {w : ℂ} (h : s.Root w) : conj w ≠ w := by
  intro he
  obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.mp he
  apply s.no_real_root x
  unfold Root at *
  exact_mod_cast h

lemma «conj» {w : ℂ} (h : s.Root w) : conj w = -w - s.e :=
  (h.cases (h.map (starRingEnd ℂ))).resolve_left h.conj_ne

lemma norm {w : ℂ} (h : s.Root w) : ‖w‖ = 1 := by
  have hh := congrArg (‖·‖) h.mul
  rw [← h.conj, norm_mul, norm_one, Complex.norm_conj] at hh
  nlinarith [norm_nonneg w]

end Root
end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real Spectral
open scoped ComplexConjugate Matrix

variable (s : Shape)

def D : ℝ := sqrt (4 - (s.e : ℝ)^2)

lemma D_pos : 0 < s.D := by cases s <;> norm_num [D, e]

lemma D_sq : s.D^2 = 4 - (s.e : ℝ)^2 := sq_sqrt (by cases s <;> norm_num [e])

lemma delta_eq : s.delta = log s.D := rfl

def Q (y : Fin 2 → ℂ) : ℝ :=
  ((s.D * ‖y 0‖)^2 + ‖2 * y 1 + s.e * y 0‖^2) / (2 * s.D)

lemma Q_pos {y : Fin 2 → ℂ} (hy : y ≠ 0) : 0 < s.Q y := by
  have := s.D_pos
  unfold Q
  by_cases h : y 0 = 0
  · have h' : y 1 ≠ 0 := by
      intro h1
      apply hy; funext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption
    rw [h, mul_zero, add_zero, norm_mul, Complex.norm_ofNat]
    positivity
  positivity

lemma Q_smul (a : ℂ) (y : Fin 2 → ℂ) :
    s.Q (a • y) = ‖a‖^2 * s.Q y := by
  simp only [Q, Pi.smul_apply, smul_eq_mul]
  rw [show 2 * (a * y 1) + s.e * (a * y 0) = a * (2 * y 1 + s.e * y 0) by ring,
    norm_mul, norm_mul a]
  ring

lemma Q_conj (y : Fin 2 → ℂ) :
    s.Q (fun i ↦ conj (y i)) = s.Q y := by
  have h : 2 * conj (y 1) + s.e * conj (y 0) = conj (2 * y 1 + s.e * y 0) := by simp [map_ofNat]
  rw [Q, Q, h, Complex.norm_conj, Complex.norm_conj]

lemma continuous_Q : Continuous s.Q := by unfold Q; fun_prop

lemma Q_row {w : ℂ} (hw : s.Root w) (z : ℂ) :
    s.Q (s.row w z) = s.D * (1 + ‖z‖^2) := by
  have he : (2 * w + s.e)^2 = -((s.D:ℂ)^2) := by
    rw [← Complex.ofReal_pow, D_sq]
    push_cast
    unfold Root at hw
    linear_combination 4 * hw
  have hn : ‖2 * w + s.e‖^2 = s.D^2 := by
    simpa using congrArg (‖·‖) he
  have hl : 2 * s.row w z 1 + s.e * s.row w z 0 =
      (2 * w + s.e) * (1 + z) := by simp [row]; ring
  rw [Q, hl, norm_mul, mul_pow, mul_pow, hn]
  rw [show s.row w z 0 = 1 - z from rfl]
  apply (div_eq_iff (by have := s.D_pos; positivity)).mpr
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_add, map_one]
  ring

lemma Q_alpha (F : Flag) :
    s.Q (fun i ↦ F.α i) =
      (2 * ((F.α 0:ℝ)^2 + s.e * (F.α 0:ℝ) * F.α 1 + (F.α 1:ℝ)^2)) / s.D := by
  simp only [Q, mul_pow, s.D_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

lemma penalty_eq (F : Flag) :
    s.penalty F = log (s.Q (fun i ↦ F.α i)) / 2 := by
  have hp := s.Q_pos (F.α_ne_zero (R := ℂ))
  rw [Q_alpha, lt_div_iff₀ s.D_pos, zero_mul, mul_pos_iff_of_pos_left zero_lt_two] at hp
  rw [Q_alpha, log_div (mul_ne_zero (by norm_num) hp.ne') s.D_pos.ne',
    log_mul (by norm_num) hp.ne', penalty, delta_eq]
  ring

lemma wedge_le (x y : Fin 2 → ℂ) :
    ‖x 0 * y 1 - x 1 * y 0‖^2 ≤ s.Q x * s.Q y := by
  let a := s.D * ‖x 0‖
  let b := ‖2 * x 1 + s.e * x 0‖
  let c := s.D * ‖y 0‖
  let d := ‖2 * y 1 + s.e * y 0‖
  have h : 2 * ‖x 0 * y 1 - x 1 * y 0‖ ≤ ‖x 0‖ * d + b * ‖y 0‖ := by
    have e : 2 * (x 0 * y 1 - x 1 * y 0) =
        x 0 * (2 * y 1 + s.e * y 0) - (2 * x 1 + s.e * x 0) * y 0 := by ring
    rw [← Complex.norm_ofNat 2, ← norm_mul, e]
    simpa only [norm_mul] using norm_sub_le (x 0 * (2 * y 1 + s.e * y 0))
      ((2 * x 1 + s.e * x 0) * y 0)
  have := s.D_pos
  rw [Q, Q, div_mul_div_comm, ← sq, le_div_iff₀ (by positivity), ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) (show _ ≤ a*d + b*c from ?_) _).trans ?_
  · dsimp only [a,c]
    linear_combination s.D * h
  · change _ ≤ (a^2 + b^2) * (c^2 + d^2)
    linear_combination sq_nonneg (a*c - b*d)

def target : Matrix (Fin 2) (Fin 2) ℂ :=
  ((s.D : ℂ)⁻¹) • !![2, -(s.e : ℂ); -(s.e : ℂ), 2]

lemma det_target : s.target.det = 1 := by
  have h : (s.D : ℂ) ≠ 0 := by exact_mod_cast s.D_pos.ne'
  rw [target, Matrix.det_smul, Fintype.card_fin, inv_pow,
    inv_mul_eq_one₀ (pow_ne_zero _ h), Matrix.det_fin_two]
  rw [← Complex.ofReal_pow, D_sq]
  simp; ring

private def adjQuad (F : Flag) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  let a : Fin 2 → ℂ := fun i ↦ F.α i
  (a ᵥ* M.adjugate) ⬝ᵥ a

private lemma adjQuad_target (F : Flag) :
    adjQuad F s.target = s.Q (fun i ↦ F.α i) := by
  dsimp only [adjQuad]
  rw [Q_alpha, Matrix.adjugate_fin_two]
  simp [target, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

private lemma adjQuad_smul (F : Flag) (r : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    adjQuad F (r • M) = r * adjQuad F M := by
  dsimp only [adjQuad]
  rw [Matrix.adjugate_smul, Matrix.vecMul_smul, smul_dotProduct]
  simp

private lemma logdet_smul (r : ℝ) (hr : 0 < r) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ‖((r : ℂ) • M).det‖ ≠ 0) :
    log ‖((r : ℂ) • M).det‖ = 2 * log r + log ‖M.det‖ := by
  rw [Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr] at h ⊢
  rw [log_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), log_pow]
  norm_num

private lemma fee_eq (F : Flag) (r : ℝ) (hr : 0 < r) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hd : ‖((r : ℂ) • M).det‖ ≠ 0)
    (ha : ‖adjQuad F ((r : ℂ) • M)‖ ≠ 0) :
    F.fee M = log ‖adjQuad F ((r : ℂ) • M)‖ / 2 - log ‖((r : ℂ) • M).det‖ / 4 := by
  rw [logdet_smul _ hr M hd]
  rw [Matrix.det_smul, norm_mul] at hd
  rw [adjQuad_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at ha ⊢
  dsimp only [Flag.fee]
  dsimp only [adjQuad] at ha ⊢
  rw [log_mul hr.ne' (right_ne_zero_of_mul ha), Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul, norm_mul, norm_inv,
    log_mul (inv_ne_zero (right_ne_zero_of_mul hd)) (right_ne_zero_of_mul ha), log_inv]
  ring

open Filter Topology

lemma tendsto_fees {ι : Type*} {l : Filter ι} {M : ι → Matrix (Fin 2) (Fin 2) ℂ} {r : ι → ℝ}
    (hr : ∀ᶠ i in l, 0 < r i)
    (hc : Tendsto (fun i ↦ (r i : ℂ) • M i) l (𝓝 s.target)) :
    Tendsto (fun i ↦ log ‖(M i).det‖ / 2 + log (r i)) l (𝓝 0) ∧
      ∀ F : Flag, Tendsto (fun i ↦ F.fee (M i)) l (𝓝 (s.penalty F)) := by
  let P := fun i ↦ (r i : ℂ) • M i
  have hd : Tendsto (fun i ↦ ‖(P i).det‖) l (𝓝 1) := by
    simpa only [id_eq, norm_one, Function.comp_def, det_target] using
      (continuous_id.matrix_det.continuousAt.tendsto.comp hc).norm
  constructor
  · simpa using ((hd.log one_ne_zero).div_const 2).congr'
      (show (fun i ↦ log ‖(P i).det‖ / 2) =ᶠ[l]
          (fun i ↦ log ‖(M i).det‖ / 2 + log (r i)) by
        filter_upwards [hr, hd.eventually_ne one_ne_zero] with i hp hn
        dsimp only [P]
        rw [logdet_smul _ hp _ hn]; ring)
  · intro F
    rw [s.penalty_eq]
    let b := s.Q (fun i ↦ F.α i)
    have hb : 0 < b := s.Q_pos F.α_ne_zero
    have ha : Tendsto (fun i ↦ ‖adjQuad F (P i)‖) l (𝓝 b) := by
      have hcon : Continuous (adjQuad F) :=
        (continuous_const.matrix_vecMul continuous_id.matrix_adjugate).dotProduct continuous_const
      have h := (hcon.continuousAt.tendsto.comp hc).norm
      rw [adjQuad_target, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb] at h
      exact h
    have h := ((ha.log hb.ne').div_const 2).sub ((hd.log one_ne_zero).div_const 4)
    rw [log_one, zero_div, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hr, hd.eventually_ne one_ne_zero, ha.eventually_ne hb.ne'] with i hp h₁ h₂
    exact (fee_eq _ _ hp _ h₁ h₂).symm

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal.Cyclic

open Real Filter Topology NumberField
open scoped ComplexConjugate nonZeroDivisors

private theorem interpolate (f : ℂ → ℝ) (hf : ∀ z, f (conj z) = f z) (Z : Finset ℂ) :
    ∃ n, ∃ c : Fin n → ℝ, ∀ z ∈ Z, ∑ k, (c k : ℂ) * z^k.val = (f z : ℂ) := by
  classical
  let T := Z ∪ Z.image (conj)
  let p := Lagrange.interpolate T id (fun z ↦ (f z : ℂ))
  let n := p.natDegree + 1
  let b (k : Fin n) := p.coeff k.val
  have h (z : ℂ) (hz : z ∈ T) : ∑ k, b k * z^k.val = (f z : ℂ) := by
    have hp : p.eval z = (f z : ℂ) :=
      Lagrange.eval_interpolate_at_node (v := id) _ (Set.injOn_id _) hz
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hp
    exact hp
  refine ⟨n, fun k ↦ (b k).re, fun z hz ↦ ?_⟩
  have h' := congrArg (conj) (h (conj z)
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)))
  simp only [map_sum, map_mul, map_pow, starRingEnd_self_apply, hf, Complex.conj_ofReal] at h'
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by simp)
  rw [Finset.mul_sum, two_mul (f z : ℂ)]
  have h'' (k : Fin n) : (2:ℂ) * ((b k).re * z^k.val) =
      b k * z^k.val + conj (b k) * z^k.val := by
    rw [← add_mul, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc]
  simp_rw [h'']
  rw [Finset.sum_add_distrib, h z (Finset.mem_union_left _ hz), h']

variable {K : Type} [Field K] [NumberField K] {ι : Type*} [Finite ι]

private theorem clear_denoms (u : ι → K) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ v : ι → 𝓞 K, ∀ i, v i = d * u i := by
  obtain ⟨⟨b, d, hd, hb⟩, hi⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) u
  subst b
  choose v hv using hi
  refine ⟨d, nonZeroDivisors.ne_zero hd, v, fun i ↦ ?_⟩
  simpa [Algebra.smul_def] using hv i

private theorem round_coeff (x : ℝ) (d : ℤ) (hd : d ≠ 0) :
    ∃ a : ℕ → ℤ, Tendsto (fun n : ℕ ↦ (n:ℂ)⁻¹ * (a n * (d:ℂ))) atTop (𝓝 (x:ℂ)) := by
  let y := x / (d:ℝ)
  let a (n : ℕ) := ⌊(n:ℝ) * y⌋
  have h : Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹ * a n) atTop (𝓝 y) := by
    have hi := tendsto_natCast_atTop_atTop (R := ℝ)
    have hl : Tendsto (fun n : ℕ ↦ y - (n:ℝ)⁻¹) atTop (𝓝 y) := by
      simpa using (tendsto_const_nhds (x := y)).sub (tendsto_inv_atTop_zero.comp hi)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [le_inv_mul_iff₀ (by positivity), mul_sub, mul_inv_cancel₀ (by positivity)]
      exact (Int.sub_one_lt_floor _).le
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact (inv_mul_le_iff₀ (by positivity)).mpr (Int.floor_le _)
  refine ⟨a, ?_⟩
  have h' := h.mul_const (d:ℝ)
  rw [show y * d = x from div_mul_cancel₀ x (by exact_mod_cast hd)] at h'
  simpa [mul_assoc] using h'.ofReal

theorem exists_balancing {κ : Type*} [Finite κ]
    (t : ι → K) (u : ι → κ → K) (f : ℂ → ℝ) (hf : ∀ z, f (conj z) = f z) :
    ∃ h : ℕ → K → K, ∃ v : ℕ → ι → κ → 𝓞 K,
      (∀ n i j, (v n i j : K) = h n (t i) * u i j) ∧
      (∀ n z (τ : Gal(K/ℚ)), τ (h n z) = h n (τ z)) ∧
      (∀ i (σ : K →+* ℂ), Tendsto (fun n : ℕ ↦ (n:ℂ)⁻¹ * σ (h n (t i)))
        atTop (𝓝 (f (σ (t i)) : ℂ))) := by
  let emb (p : ι × (K →+* ℂ)) := p.2 (t p.1)
  obtain ⟨m, c, hc⟩ := interpolate f hf (Set.finite_range emb).toFinset
  obtain ⟨d, hd, b, hb⟩ := clear_denoms (fun p : ι × κ × Fin m ↦
    t p.1 ^ p.2.2.val * u p.1 p.2.1)
  choose a ha using fun k ↦ round_coeff (c k) d hd
  let h (n : ℕ) (z : K) := ∑ k : Fin m, ((a k n:K) * d) * z^k.val
  refine ⟨h, fun n i j ↦ ∑ k, a k n * b (i, j, k), ?_, ?_, ?_⟩
  · intro n i j
    change algebraMap (𝓞 K) K _ = _
    dsimp only [h]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [map_mul, map_intCast]
    change _ * (b (i, j, k) : K) = _
    rw [hb]
    simp only [mul_assoc]
  · simp [h]
  · intro i σ
    rw [← hc _ ((Set.finite_range emb).mem_toFinset.mpr ⟨(i, σ), rfl⟩)]
    simp only [h, map_sum, map_mul, map_pow, map_intCast, Finset.mul_sum]
    exact tendsto_finsetSum _ fun k _ ↦ by
      simpa only [mul_assoc] using (ha k).mul_const (σ (t i) ^ k.val)

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal.Cyclic.Bridge

open Spectral Weighted NumberField OAI.NumberTheory.Transcendence.Arith
open Filter Topology Real
open scoped ComplexConjugate Matrix BigOperators

variable {K : Type} [Field K] [NumberField K]

variable (s : Shape)

def size (σ : K →+* ℂ) (y : Fin 2 → K) : ℝ :=
  s.Q (fun i ↦ σ (y i))

omit [NumberField K] in
lemma size_pos (σ : K →+* ℂ) {y : Fin 2 → K} (hy : y ≠ 0) :
    0 < size s σ y := by
  apply s.Q_pos
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Function.ne_iff.mpr ⟨i, (map_ne_zero σ).mpr hi⟩

omit [NumberField K] in
lemma size_smul (σ : K →+* ℂ) (a : K) (y : Fin 2 → K) :
    size s σ (a • y) = ‖σ a‖^2 * size s σ y := by
  simp only [size, Pi.smul_apply, smul_eq_mul, map_mul]
  exact s.Q_smul _ _

def ht (y : Fin 2 → K) : ℝ :=
  (𝔼 σ : K →+* ℂ, log (size s σ y)) - 2 * wsum (fun v ↦ delta v y)

lemma ht_smul {a : K} (ha : a ≠ 0) {y : Fin 2 → K} (hy : y ≠ 0) :
    ht s (a • y) = ht s y := by
  have he (σ : K →+* ℂ) : log (size s σ (a • y)) =
      2 * log ‖σ a‖ + log (size s σ y) := by
    rw [size_smul, log_mul (by simp [ha]) (size_pos s σ hy).ne', log_pow]
    norm_num
  have hd := (total_log a).neg.add (total_wsum (finite_delta y))
  rw [neg_neg] at hd
  unfold ht
  rw [(hd.congr (fun v ↦ (delta_smul v hy ha).symm)).eq]
  simp only [he, Finset.expect_add_distrib, ← Finset.mul_expect]
  ring

def Framed (y : Fin 2 → K) (L : ℝ) : Prop :=
  0 < L ∧ ∃ (ι : Type) (_ : Fintype ι) (z : ι → Fin 2 → K),
    (∃ i, y = z i) ∧
    (∀ i, z i 0 ≠ 0) ∧
    (∀ τ : Gal(K/ℚ), ∃ i, τ (y 1 / y 0) = z i 1 / z i 0) ∧
    ∀ (σ : K →+* ℂ) r t,
      ∑ i, conj (σ (z i r)) * σ (z i t) / (size s σ (z i) : ℂ) =
        L * s.target r t

variable {s}

lemma Framed.ne_zero {y : Fin 2 → K} {L : ℝ} (h : Framed s y L) : y ≠ 0 := by
  obtain ⟨-, ι, _, _, ⟨i, rfl⟩, hz, -⟩ := h
  exact Function.ne_iff.mpr ⟨0, hz i⟩

variable {ι : Type} [Fintype ι]

private def lift (x : Fin 2 → 𝓞 K) : Fin 2 → K :=
  fun i ↦ x i

private def orbit (v : ι → Fin 2 → 𝓞 K) (i : ι) : Prop :=
  ∀ τ : Gal(K/ℚ), ∃ j, ∀ k, (v j k : K) = τ (v i k)

private lemma exists_balanced (s : Shape) (z : ι → Fin 2 → K)
    (hz : ∀ j, z j 0 ≠ 0) (i : ι)
    (hor : ∀ τ : Gal(K/ℚ), ∃ j, τ (z i 1 / z i 0) = z j 1 / z j 0) :
    ∃ v : ℕ → ι → Fin 2 → 𝓞 K, (∀ n, orbit (v n) i) ∧
      (∀ n j, ∃ a : K, lift (v n j) = a • z j) ∧
      ∀ j (σ : K →+* ℂ), Tendsto (fun n : ℕ ↦ size s σ (lift (v n j)) / (n:ℝ)^2)
        atTop (𝓝 1) := by
  let t (j : ι) := z j 1 / z j 0
  let u (j : ι) := ![1, t j]
  let f (x : ℂ) := (sqrt (s.Q ![1, x]))⁻¹
  have hf (x : ℂ) : f (conj x) = f x := by
    have h : ![1, conj x] = fun k ↦ conj (![1, x] k) := by
      funext k; fin_cases k <;> simp
    simp only [f, h, Shape.Q_conj]
  obtain ⟨h, v, hv, hm, hc⟩ := exists_balancing t u f hf
  have he (n : ℕ) (j : ι) : lift (v n j) = h n (t j) • u j := funext (hv n j)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro n τ
    obtain ⟨j, hj : τ (t i) = t j⟩ := hor τ
    refine ⟨j, fun k ↦ ?_⟩
    rw [hv, hv, map_mul, hm, hj]
    fin_cases k <;> simp [u, hj]
  · intro n j
    use h n (t j) * (z j 0)⁻¹
    rw [he, mul_smul]
    congr 1
    funext k
    fin_cases k <;> simp [u, t, hz, div_eq_inv_mul]
  · intro j σ
    let B := size s σ (u j)
    have hp : 0 < B := size_pos _ _ (Function.ne_iff.mpr ⟨0, one_ne_zero⟩)
    have hf' : f (σ (t j)) = (sqrt B)⁻¹ := by
      have hu : ![1, σ (t j)] = fun k ↦ σ (u j k) := by
        funext k; fin_cases k <;> simp [u]
      dsimp only [f]; rw [hu]
      rfl
    have h' := ((hc j σ).norm.pow 2).mul_const B
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hf', inv_pow,
      sq_sqrt hp.le, inv_mul_cancel₀ hp.ne'] at h'
    refine h'.congr fun n ↦ ?_
    rw [norm_mul, norm_inv, Complex.norm_natCast, he, size_smul]
    dsimp only [B]
    ring

private def outer (σ : K →+* ℂ) (y : Fin 2 → K) (r t : Fin 2) : ℂ :=
  conj (σ (y r)) * σ (y t)

omit [NumberField K] in
private lemma outer_eq (s : Shape) (σ : K →+* ℂ) {y z : Fin 2 → K} (hy : y ≠ 0)
    (h : ∃ a : K, z = a • y) (r t : Fin 2) :
    outer σ z r t = (size s σ z:ℂ) * (outer σ y r t / (size s σ y:ℂ)) := by
  obtain ⟨a, rfl⟩ := h
  have hn : (size s σ y:ℂ) ≠ 0 := by exact_mod_cast (size_pos s σ hy).ne'
  rw [size_smul, Complex.ofReal_mul, mul_assoc, mul_div_cancel₀ _ hn,
    Complex.ofReal_pow, ← Complex.conj_mul']
  simp only [outer, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

private def gram (σ : K →+* ℂ) (v : ι → Fin 2 → 𝓞 K) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + Matrix.of (fun r t ↦ ∑ j, outer σ (lift (v j)) r t)

private def scale (L : ℝ) (n : ℕ) := L⁻¹ * ((n:ℝ)^2)⁻¹

omit [NumberField K] in
private lemma tendsto_gram (σ : K →+* ℂ) {L : ℝ} (hL : 0 < L)
    {z : ι → Fin 2 → K} {v : ℕ → ι → Fin 2 → 𝓞 K} (hz : ∀ j, z j ≠ 0)
    (hs : ∀ r t, ∑ j, outer σ (z j) r t / (size s σ (z j):ℂ) = L * s.target r t)
    (hv : ∀ n j, ∃ a : K, lift (v n j) = a • z j)
    (hc : ∀ j, Tendsto (fun n : ℕ ↦ size s σ (lift (v n j)) / (n:ℝ)^2) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (scale L n:ℂ) • gram σ (v n)) atTop (𝓝 s.target) := by
  refine tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun t ↦ ?_
  have hi : Tendsto (fun n : ℕ ↦ ((n:ℂ)^2)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using (h.pow 2).ofReal
  have ho (j : ι) :
      Tendsto (fun n : ℕ ↦ ((n:ℂ)^2)⁻¹ * outer σ (lift (v n j)) r t) atTop
        (𝓝 (outer σ (z j) r t / (size s σ (z j):ℂ))) := by
    rw [← one_mul (_ / _), ← Complex.ofReal_one]
    refine (((hc j).ofReal).mul_const _).congr fun n ↦ ?_
    rw [outer_eq s σ (hz j) (hv n j)]
    push_cast; ring
  have h := ((hi.mul_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) r t)).add
    (tendsto_finsetSum Finset.univ (fun j _ ↦ ho j))).const_mul (L:ℂ)⁻¹
  rw [zero_mul, zero_add, hs, inv_mul_cancel_left₀ (by exact_mod_cast hL.ne')] at h
  simpa only [← Finset.mul_sum, ← mul_add, Matrix.smul_apply, scale, gram, Matrix.add_apply,
    Matrix.of_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast, mul_assoc] using h

private def rebate (s : Shape) (y : Fin 2 → K) (σ : K →+* ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  log ‖M.det‖ / 2 - log (size s σ y)

private def charge (band : Band) (F : Flag) (c : ℝ) : ℝ :=
  F.psi band - F.w * c

private lemma charge_null {F : Flag} (h : F.Null) (band : Band) (c : ℝ) :
    charge band F c = 0 := by simp [charge, h.psi_eq_zero, h.1]

private lemma input_le (s : Shape) (b : Input K) (hb : b.Bound) :
    wsum (fun v ↦ charge b.band (b.flag v) (b.S v)) ≤
      b.band.width * (ht s (lift b.x) + (𝔼 σ, rebate s (lift b.x) σ (b.Xi σ))
        + 2 * b.band.len + 4 * theta b.band) := by
  have hc := total_wsum (f := fun v ↦ charge b.band (b.flag v) (b.S v))
    (b.finite_psi.sub (b.finite_w.mul_left b.S))
  have h := hc.add ((total_wsum b.finite_δ).mul (2 * b.band.width))
  have he (v) : charge b.band (b.flag v) (b.S v) + 2 * b.band.width * b.δ v =
      (b.flag v).psi b.band + 2 * b.band.width * b.δ v - (b.flag v).w * b.S v := by
    unfold charge; ring
  have he' := (h.congr he).eq
  rw [wsum] at he'
  rw [Input.Bound, he'] at hb
  unfold rebate ht
  rw [Finset.expect_sub_distrib]
  change _ + 2 * b.band.width * wsum (fun v ↦ delta v (lift b.x)) ≤ _ at hb
  unfold Input.j at hb
  linear_combination hb

private lemma padded_le [IsGalois ℚ K] [IsTotallyComplex K] (hsi : SpectralInequality)
    (s : Shape) (band : Band) (F : FinPlace K → Flag) (u : ι → Fin 2 → 𝓞 K) (i : ι)
    (hstable : Stable band F) (hf : ∀ᶠ v in cofinite, (F v).Null)
    (hor : orbit u i)
    (hu : lift (u i) ≠ 0)
    (hfits : ∀ v, (F v).Fits v (lift (u i))) :
    wsum (fun v ↦ charge band (F v) (𝔼 σ, (F v).fee (gram σ u))) ≤
      band.width * (ht s (lift (u i)) + (𝔼 σ, rebate s (lift (u i)) σ (gram σ u))
        + 2 * band.len + 4 * theta band) := by
  choose j hj using hor
  let e := Fintype.equivFin ι
  let L := Matrix.of (Sum.elim (u ∘ ⇑e.symm) (fun _ : Fin 2 ↦ 0))
  let b : Input K := {
    band
    x := u i
    x_ne_zero := fun h ↦ hu (by rw [h]; rfl)
    flag := F
    fits := hfits
    stable := hstable
    finite := eventually_cofinite.mp hf
    m := Fintype.card ι
    L
    slot := fun τ ↦ .inl (e (j τ))
    slot_eq := fun τ k ↦ by simpa [L] using hj τ k
    Ldummy := fun _ _ ↦ rfl
  }
  have hXi (σ) : b.Xi σ = gram σ u := by
    unfold Input.Xi gram
    dsimp only
    congr 1
    ext r t
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simpa [b, L, outer, lift] using e.symm.sum_comp (fun i ↦ outer σ (lift (u i)) r t)
  simpa only [Input.S, hXi] using input_le s b (hsi b)

omit [NumberField K] in
private lemma tendsto_rebate {L : ℝ} (hL : 0 < L) (σ : K →+* ℂ)
    {y : ℕ → Fin 2 → K} {M : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : Tendsto (fun n ↦ log ‖(M n).det‖ / 2 + log (scale L n)) atTop (𝓝 0))
    (hy : Tendsto (fun n ↦ size s σ (y n) / (n:ℝ)^2) atTop (𝓝 1)) :
    Tendsto (fun n ↦ rebate s (y n) σ (M n)) atTop (𝓝 (log L)) := by
  have h' := (h.sub (hy.log one_ne_zero)).add_const (log L)
  rw [log_one, sub_zero, zero_add] at h'
  refine h'.congr' ?_
  filter_upwards [hy.eventually_ne one_ne_zero] with n hn
  rw [div_ne_zero_iff] at hn
  rw [rebate, scale, log_div hn.1 hn.2, log_mul (inv_ne_zero hL.ne') (inv_ne_zero hn.2),
    log_inv, log_inv]
  ring

private lemma tendsto_mean {ι : Type} [Fintype ι] [Nonempty ι] {f : ℕ → ι → ℝ} {a : ℝ}
    (h : ∀ i, Tendsto (fun n ↦ f n i) atTop (𝓝 a)) :
    Tendsto (fun n ↦ 𝔼 i, f n i) atTop (𝓝 a) := by
  suffices Tendsto (fun n ↦ 𝔼 i, f n i) atTop (𝓝 (𝔼 _i : ι, a)) by
    rwa [Finset.expect_const Finset.univ_nonempty] at this
  simp only [Finset.expect_eq_sum_div_card]
  exact (tendsto_finsetSum _ (fun i _ ↦ h i)).div_const _

private lemma eventually_ne {y : ℕ → Fin 2 → K}
    (h : ∀ σ : K →+* ℂ, Tendsto (fun n ↦ size s σ (y n) / (n:ℝ)^2) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, y n ≠ 0 := by
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  filter_upwards [(h σ).eventually_ne one_ne_zero] with n hn he
  exact hn (by simp [he, size, Shape.Q])

theorem stable_le [IsGalois ℚ K] [IsTotallyComplex K] (hsi : SpectralInequality)
    (band : Band) (F : FinPlace K → Flag) {y : Fin 2 → K} {L : ℝ}
    (hy : Framed s y L)
    (hstable : Stable band F) (hf : ∀ᶠ v in cofinite, (F v).Null)
    (hfits : ∀ v, (F v).Fits v y) :
    wsum (fun v ↦ (F v).psi band - (F v).w * s.penalty (F v)) ≤
      band.width * (ht s y + log L + 2 * band.len + 4 * theta band) := by
  obtain ⟨hL, ι, _, z, ⟨i, rfl⟩, hz, hor, hs⟩ := hy
  have hz' (j) : z j ≠ 0 := Function.ne_iff.mpr ⟨0, hz j⟩
  obtain ⟨u, hor', hu, hc⟩ := exists_balanced s z hz i hor
  have hpos : ∀ᶠ n in atTop, 0 < scale L n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold scale; positivity
  have hh (σ) := s.tendsto_fees hpos
    (tendsto_gram σ hL hz' (hs σ) hu (fun j ↦ hc j σ))
  have hl :
      Tendsto (fun n ↦ wsum (fun v ↦ charge band (F v) (𝔼 σ, (F v).fee (gram σ (u n)))))
        atTop (𝓝 (wsum fun v ↦ charge band (F v) (s.penalty (F v)))) := by
    refine tendsto_wsum (fun v ↦ ?_) ?_
    · exact tendsto_const_nhds.sub ((tendsto_mean (fun σ ↦ (hh σ).2 (F v))).const_mul _)
    filter_upwards [hf] with v hv
    simp [charge_null hv]
  have hr :
      Tendsto (fun n ↦ 𝔼 σ, rebate s (lift (u n i)) σ (gram σ (u n))) atTop (𝓝 (log L)) :=
    tendsto_mean (fun σ ↦ tendsto_rebate hL σ (hh σ).1 (hc i σ))
  refine le_of_tendsto_of_tendsto hl
    ((((hr.const_add _).add_const _).add_const _).const_mul _) ?_
  filter_upwards [eventually_ne (hc i)] with n hn
  obtain ⟨a, ha⟩ := hu n i
  have ha' : a ≠ 0 := fun he ↦ hn (by rw [ha, he, zero_smul])
  have hht : ht s (lift (u n i)) = ht s (z i) := by rw [ha, ht_smul s ha' (hz' i)]
  rw [← hht]
  apply padded_le hsi s band F _ _ hstable hf (hor' n) hn
  rw [ha]
  exact fun v ↦ (hfits v).smul ha'

end OAI.NumberTheory.Beal.Cyclic.Bridge
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal.Cyclic.Bridge

open Spectral Weighted NumberField OAI.NumberTheory.Transcendence.Arith
open Filter Topology Real
open scoped ComplexConjugate Matrix BigOperators

variable {K : Type} [Field K] [NumberField K]

private lemma log_step {x : ℝ} (hx : 0 < x) :
    log (x+1) - log x ≤ (x⁻¹ + (x+1)⁻¹) / 2 := by
  rw [← log_div (by positivity) hx.ne']
  refine (self_le_sinh_iff.mpr (log_nonneg ((one_le_div hx).mpr (by linarith)))).trans ?_
  rw [sinh_log (by positivity)]
  exact le_of_eq (by field_simp; ring)

private lemma euler_lower : 0.57713 ≤ eulerMascheroniConstant := by
  let f (n : ℕ) := (harmonic n : ℝ) - log n - (n:ℝ)⁻¹/2
  have h : Tendsto f atTop (𝓝 eulerMascheroniConstant) := by
    simpa using tendsto_harmonic_sub_log.sub
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).div_const 2)
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop 32] with n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hh : 4.058495 ≤ (harmonic 32 : ℝ) := by norm_num
    have hl := log_pow (2:ℝ) 5
    norm_num at hl
    dsimp only [f]; rw [Nat.cast_ofNat]
    linarith only [hh, hl, log_two_lt_d9]
  | succ n hn ih =>
    refine ih.trans ?_
    have hn' : 0 < n := by omega
    dsimp only [f]
    rw [harmonic_succ]
    push_cast
    linear_combination log_step (x := n) (by positivity)

private lemma log_lower : 1.83787 ≤ log (2 * π) := by
  have h : log ((2:ℝ)^37 * (1+0.08743)) ≤ log ((2 * π)^14) :=
    log_le_log (by positivity)
      ((show _ ≤ (6.28318:ℝ)^14 by norm_num).trans
        (pow_le_pow_left₀ (by positivity) (by linarith [pi_gt_d6]) _))
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at h
  linarith only [h, log_two_gt_d9, le_log_one_add_of_nonneg (x := 0.08743) (by norm_num)]

private lemma budget_lower {q : ℝ} (hq : 1 < q) :
    2 * (freq q hq).len + 4 * theta (freq q hq) ≤ budget q := by
  simp [freq, Band.len, theta, budget]
  rw [log_mul (by positivity) (by positivity), log_exp]
  linarith only [log_lower, euler_lower]

private lemma width_eq {q : ℝ} (hq : 1 < q) : (freq q hq).width = q - 1 := by
  simp [freq, Band.width]

private def depth (A : Flag) (y : Fin 2 → K) (v : FinPlace K) : ℝ :=
  -log (v.abv (A.cross y)) - delta v y

variable {y : Fin 2 → K}

private lemma depth_nonneg (A : Flag) (hA : A.cross y ≠ 0) (v : FinPlace K) :
    0 ≤ depth A y v :=
  sub_nonneg.mpr (neg_le_neg (log_le_log (v.abv.pos hA) (A.abv_cross_le ..)))

private lemma total_depth (s : Shape) (A : Flag) (hA : A.cross y ≠ 0) (hy : y ≠ 0) :
    ∃ D, Weighted.Total (depth A y) D ∧ D ≤ ht s y / 2 + s.penalty A := by
  refine ⟨_, (total_log (A.cross y)).neg.sub (total_wsum (finite_delta y)), ?_⟩
  have h (σ : K →+* ℂ) : log ‖σ (A.cross y)‖ ≤ log (size s σ y) / 2 + s.penalty A := by
    have hw : ‖σ (A.cross y)‖^2 ≤ s.Q (fun k ↦ A.α k) * size s σ y := by
      rw [A.map_cross]
      exact s.wedge_le (fun i ↦ A.α i) (fun i ↦ σ (y i))
    have hl := log_le_log (pow_pos (norm_pos_iff.mpr ((map_ne_zero σ).mpr hA)) 2) hw
    rw [log_pow, log_mul (s.Q_pos A.α_ne_zero).ne' (size_pos s σ hy).ne'] at hl
    rw [s.penalty_eq]
    rw [Nat.cast_ofNat] at hl; linear_combination hl / 2
  have he := Finset.expect_le_expect (s := Finset.univ) (fun σ _ ↦ h σ)
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    ← Finset.expect_div] at he
  unfold ht
  linarith only [he]

private lemma depth_ge (A B : Flag) (hA : A.cross y ≠ 0)
    {z : Fin 2 → K} (hz : z ≠ 0) (ha : A.cross z = 0) (hb : B.cross z = 0)
    (v : FinPlace K) (hf : B.Fits v y) :
    B.c ≤ depth A y v := by
  let a : Fin 2 → K := fun i ↦ A.α i
  have hz' : z = A.pivot z • a := funext fun i ↦ by
    simpa only [ha, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul, a] using A.coords z i
  have hp : A.pivot z ≠ 0 := fun he ↦ hz (by rw [hz', he, zero_smul])
  rw [hz', B.cross_smul] at hb
  have hu (i) : (A.α i : K) = B.pivot a * B.α i := by
    simpa only [show B.cross a = 0 from (mul_eq_zero.mp hb).resolve_left hp,
      zero_mul, add_zero] using B.coords a i
  have he : A.cross y = B.pivot a * B.cross y := by
    rw [Flag.cross, hu, hu, mul_assoc, mul_assoc, ← mul_sub, Flag.cross]
  have hx : v.abv (A.cross y) ≤ v.abv (B.cross y) := by
    have hc (i) : v.abv (a i) ≤ 1 := (v.isNonarchimedean.apply_intCast_le_one)
    rw [he, map_mul]
    exact mul_le_of_le_one_left (v.abv.nonneg _)
      ((B.abv_pivot_le ..).trans (max_le (hc _) (hc _)))
  have hl := log_le_log (v.abv.pos hA) (hx.trans hf.abv_cross)
  rw [log_mul (by positivity) (v.abv.pos hf.1).ne', log_exp] at hl
  rw [depth, hf.delta_eq]
  linear_combination hl

structure Admissible (s : Shape) (q : ℝ) (hq : 1 < q)
    (y : Fin 2 → K) (F : FinPlace K → Flag) (g : FinPlace K → ℝ) : Prop where
  fits : ∀ v, (F v).Fits v y
  cross : ∀ v, 0 < (F v).w → (F v).cross y ≠ 0
  credible : ∀ v, Credible (F v) (s.penalty (F v)) q hq (g v)
  finite : ∀ᶠ v in cofinite, (F v).Null

namespace Admissible

variable {s : Shape} {q : ℝ} {hq : 1 < q} {F : FinPlace K → Flag} {g : FinPlace K → ℝ}

private lemma exp_factor {H σ : ℝ} (hH : 8 ≤ H) (hσ : 0 ≤ σ) :
    exp (-σ / 2) * (H / 2 + σ) ≤ H / 2 := by
  have hH' : 4 ≤ H := by linarith
  have hH'' : 0 ≤ H := by linarith
  rw [neg_div, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  linear_combination (σ / 4) * hH' + (H / 2) * add_one_le_exp (σ / 2)

open scoped Classical

private lemma line_le (h : Admissible s q hq y F g)
    (hy : y ≠ 0) {H : ℝ} (hH : 8 ≤ H) (hh : ht s y ≤ H)
    (z : Fin 2 → K) (hz : z ≠ 0) :
    ∃ l ≤ sqrt q * (H / 2), Weighted.Total
      (fun v ↦ if (F v).cross z = 0 then (F v).w else 0) l := by
  let f v := if (F v).cross z = 0 then (F v).w else 0
  have ht : Weighted.Total f (wsum f) := total_wsum' (by
    filter_upwards [h.finite] with v hv
    simp [f, hv.1])
  refine ⟨_, ?_, ht⟩
  let S : Set (FinPlace K) := {v | (F v).cross z = 0 ∧ 0 < (F v).w}
  have ho (v) (hv : v ∉ S) : f v ≤ 0 := by
    dsimp only [f]
    split
    · exact not_lt.mp (fun hp ↦ hv ⟨by assumption, hp⟩)
    · exact le_rfl
  by_cases hem : ¬S.Nonempty
  · have hH' : 0 ≤ H := by linarith
    exact (ht.le total_zero (fun v ↦ ho v (fun hv ↦ hem ⟨v, hv⟩))).trans (by positivity)
  have hf : S.Finite :=
    (eventually_cofinite.mp h.finite).subset (fun v hv hn ↦ hv.2.ne' hn.1)
  obtain ⟨w, ⟨hw, hp⟩, hw'⟩ :=
    Set.exists_min_image S (fun v ↦ s.penalty (F v)) hf (not_not.mp hem)
  obtain ⟨D, hD, hle⟩ := total_depth s (F w) (h.cross w hp) hy
  let σ := s.penalty (F w)
  refine (ht.le (hD.mul (sqrt q * exp (-σ / 2))) ?_).trans ?_
  · intro v
    have hd := depth_nonneg (F w) (h.cross w hp) v
    by_cases hv : v ∈ S
    · simp only [f, if_pos hv.1]
      refine (h.credible v).bound_w.trans ?_
      have := (F v).c_nonneg
      gcongr
      · exact hw' v hv
      · exact depth_ge _ _ (h.cross w hp) hz hw hv.1 v (h.fits v)
    exact (ho v hv).trans (by positivity)
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    apply le_trans _ (exp_factor hH ((h.credible w).nonneg hp))
    exact mul_le_mul_of_nonneg_left (hle.trans (by gcongr)) (exp_pos _).le

private lemma stable_of_large (h : Admissible s q hq y F g) (hy : y ≠ 0)
    {H W : ℝ} (hH : 8 ≤ H) (hh : ht s y ≤ H)
    (hw : Weighted.Total (fun v ↦ (F v).w) W)
    (hl : sqrt q * H + 2 * (q - 1) < W) :
    Stable (freq q hq) F := by
  refine ⟨W / 2 - sqrt q * (H / 2), ?_, fun z hz ↦ ?_⟩
  · rw [width_eq]; linarith only [hl]
  obtain ⟨l, hle, ht⟩ := h.line_le hy hH hh z hz
  apply (sub_le_sub_left hle (W / 2)).trans
  apply le_of_eq
  rw [← ((hw.div 2).sub ht).eq]
  exact finsum_congr fun v ↦ by dsimp only; split <;> ring

private lemma small_bound {q H W : ℝ} (hq : 1 < q) (hH : 8 ≤ H)
    (hW : W ≤ sqrt q * H + 2 * (q - 1)) :
    2 * (1 - 1 / sqrt q) * W ≤ (q - 1) * H := by
  obtain ⟨r, hr, hr', hrq⟩ : ∃ r : ℝ, r = sqrt q ∧ 1 < r ∧ q = r^2 :=
    ⟨_, rfl, (lt_sqrt zero_le_one).mpr (by linarith), (sq_sqrt (by linarith)).symm⟩
  have hr0 : 0 < r := by linarith
  rw [← hr, hrq] at hW ⊢
  rw [one_sub_div hr0.ne', ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hr0]
  have : 0 < r - 1 := by linarith
  linear_combination 2 * (r - 1) * hW + (r - 1)^2 * r * hH + 4 * (r - 1)^2 * hr'.le

theorem bound [IsGalois ℚ K] [IsTotallyComplex K]
    (h : Admissible s q hq y F g) (hsi : SpectralInequality)
    {H L G : ℝ} (hy : Framed s y L) (hH : 8 ≤ H) (hh : ht s y ≤ H)
    (hg : Weighted.Total g G) :
    G ≤ H + max 0 (log L + budget q) := by
  have hq' : 0 < q - 1 := sub_pos.mpr hq
  let W := wsum (fun v ↦ (F v).w)
  have hw : Weighted.Total (fun v ↦ (F v).w) W :=
    total_wsum' (h.finite.mono fun v hv ↦ hv.1)
  rcases le_or_gt W (sqrt q * H + 2 * (q - 1)) with hW | hW
  · apply le_trans _ (le_add_of_nonneg_right (le_max_left ..))
    exact le_of_mul_le_mul_left
      (((hg.mul _).le (hw.mul _) (fun v ↦ (h.credible v).bound_g)).trans
        (small_bound hq hH hW)) hq'
  have hu := stable_le hsi (freq q hq) F hy
    (h.stable_of_large hy.ne_zero hH hh hw hW) h.finite h.fits
  rw [width_eq] at hu
  apply le_of_mul_le_mul_left _ hq'
  refine (((hg.mul _).le (total_wsum' ?_) (fun v ↦ (h.credible v).gain)).trans hu).trans ?_
  · filter_upwards [h.finite] with v hv
    simp [hv.1, hv.psi_eq_zero]
  · apply mul_le_mul_of_nonneg_left _ hq'.le
    linear_combination hh + budget_lower hq + le_max_right 0 (log L + budget q)

end Admissible
end OAI.NumberTheory.Beal.Cyclic.Bridge
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal.Cyclic.Bridge

open Spectral Weighted NumberField OAI.NumberTheory.Transcendence.Arith
open Filter Topology Real
open scoped ComplexConjugate Matrix BigOperators

variable {K : Type} [Field K] [NumberField K]

private def lp (v : FinPlace K) := log v.resPrime.val

private lemma lp_pos (v : FinPlace K) : 0 < lp v :=
  log_pos (by exact_mod_cast v.resPrime.property.one_lt)

private lemma total_primes (K : Type) [Field K] [NumberField K]
    {g : Nat.Primes → ℝ} (hg : g.HasFiniteSupport) :
    Weighted.Total (fun v : FinPlace K ↦ g v.resPrime * lp v) (primeSum g) :=
  total_resPrime K (hg.mul_left (fun p ↦ log p.val))

private lemma total_vd (K : Type) [Field K] [NumberField K] (s : Shape) :
    Weighted.Total (fun v : FinPlace K ↦ s.vd v.resPrime.val * lp v) s.delta := by
  let p : Nat.Primes := ⟨s.n, s.n_prime⟩
  have he (q : Nat.Primes) (h : q ≠ p) : s.vd q.val = 0 := by
    have h' : q.val ≠ s.n := fun he ↦ h (Subtype.ext he)
    cases s <;> simp [Shape.vd, Shape.wild, h']
  have hf : Function.HasFiniteSupport (fun q : Nat.Primes ↦ s.vd q.val) :=
    (Set.finite_singleton p).subset (fun q h ↦ not_not.mp (fun hn ↦ h (he q hn)))
  have h := total_primes K hf
  rw [primeSum, finsum_eq_single _ p (fun q h ↦ by rw [he q h, zero_mul])] at h
  have hv : s.vd p.val * log p.val = s.delta := by
    change s.vd s.n * log s.n = s.delta
    cases s
    · norm_num [Shape.vd, Shape.wild, Shape.n, Shape.delta, Shape.e]
    · norm_num [Shape.vd, Shape.wild, Shape.n, Shape.delta, Shape.e]
      rw [log_sqrt (by norm_num)]
      ring
  rwa [hv] at h

private lemma delta_le_one (s : Shape) : s.delta ≤ 1 := by
  rw [s.delta_eq]
  refine (log_le_log s.D_pos (show _ ≤ 2 from ?_)).trans (by linarith [log_two_lt_d9])
  nlinarith [s.D_sq, sq_nonneg (s.e:ℝ)]

private def content (s : Shape) (a b : K) (v : FinPlace K) : ℝ :=
  s.padMin (v.embedding a) (v.embedding b)

private def corr (s : Shape) (w z : K) (v : FinPlace K) : ℝ :=
  s.corr (v.embedding w) (v.embedding z)

variable {s : Shape} {w z a b : K}

private lemma corr_eq (s : Shape) (w z : K) (v : FinPlace K) :
    corr s w z v = log (max 1 (v.abv z)) + delta v (s.row w z) := by
  rw [corr, Shape.corr, ← s.map_row, ← s.map_row]
  simp [delta, sub_eq_add_neg]

private lemma content_eq (hb : b ≠ 0) (hz : z ≠ 0) (ha : z^s.n * b = a) (v : FinPlace K) :
    content s a b v * lp v =
      -(2 / s.n * log (v.abv b)) - 2 * log (max 1 (v.abv z)) := by
  have hn : 0 < (s.n:ℝ) := by exact_mod_cast s.n_pos
  have hp : 0 < log (v.resPrime.val:ℝ) := lp_pos v
  rw [← ha, content, Shape.padMin, padVal, padVal, lp, v.norm_embedding, v.norm_embedding,
    map_mul, map_pow, log_mul (pow_ne_zero _ (v.abv.pos hz).ne') (v.abv.pos hb).ne', log_pow]
  rcases le_total 1 (v.abv z) with h | h
  · rw [max_eq_right h, min_eq_left, mul_assoc, div_mul_cancel₀ _ hp.ne']
    · field_simp; ring
    · gcongr; exact le_add_of_nonneg_left (mul_nonneg hn.le (log_nonneg h))
  · rw [max_eq_left h, log_one, min_eq_right, mul_assoc, div_mul_cancel₀ _ hp.ne']
    · ring
    · gcongr
      exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hn.le
        (log_nonpos (v.abv.nonneg _) h))

omit [NumberField K] in
private lemma arch_eq (hw : s.Root w) (hb : b ≠ 0) (ha : z^s.n * b = a)
    (σ : K →+* ℂ) :
    log (size s σ (s.row w z)) + 2 / s.n * log ‖σ b‖ =
      s.delta + log (‖σ a‖ ^ ((2:ℝ)/s.n) + ‖σ b‖ ^ ((2:ℝ)/s.n)) := by
  have hn : 0 < (s.n:ℝ) := by exact_mod_cast s.n_pos
  have hp : 0 < ‖σ b‖ := by simp [hb]
  have he : ‖σ a‖ ^ ((2:ℝ)/s.n) = ‖σ z‖^2 * ‖σ b‖ ^ ((2:ℝ)/s.n) := by
    rw [← ha, map_mul, map_pow, norm_mul, norm_pow, mul_rpow (by positivity) hp.le,
      ← rpow_natCast_mul (norm_nonneg _), mul_div_cancel₀ _ hn.ne', rpow_two]
  simp only [size, Shape.map_row]
  rw [s.Q_row (hw.map σ), he,
    show ‖σ z‖^2 * ‖σ b‖ ^ ((2:ℝ)/s.n) + ‖σ b‖ ^ ((2:ℝ)/s.n) =
      (1 + ‖σ z‖^2) * ‖σ b‖ ^ ((2:ℝ)/s.n) by ring,
    log_mul s.D_pos.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hp, s.delta_eq]
  ring

private lemma total_correction (hw : s.Root w) (hb : b ≠ 0) (hz : z ≠ 0)
    (ha : z^s.n * b = a)
    {A : ℝ} (hA : ∀ σ : K →+* ℂ,
      log (‖σ a‖ ^ ((2:ℝ)/s.n) + ‖σ b‖ ^ ((2:ℝ)/s.n)) ≤ A) :
    ∃ C, Weighted.Total (fun v ↦ content s a b v * lp v + 2 * corr s w z v) C ∧
      ht s (s.row w z) ≤ A + s.delta - C := by
  have hd := (total_wsum (finite_delta (s.row w z))).mul 2
  refine ⟨_, (hd.sub ((total_log b).mul (2 / s.n))).congr ?_, ?_⟩
  · intro v
    rw [content_eq hb hz ha, corr_eq]
    ring
  · have he : (𝔼 σ : K →+* ℂ, (log (size s σ (s.row w z)) + 2 / s.n * log ‖σ b‖)) ≤
        s.delta + A :=
      Finset.expect_le Finset.univ_nonempty fun σ _ ↦ by rw [arch_eq hw hb ha]; gcongr; apply hA
    rw [Finset.expect_add_distrib, ← Finset.mul_expect] at he
    unfold ht
    linear_combination he

private def payment (s : Shape) (a b : K) (d : FinPlace K → ℝ) (v : FinPlace K) : ℝ :=
  (d v + content s a b v) * lp v

private lemma eventually_norm (x : K) (hx : x ≠ 0) :
    ∀ᶠ v : FinPlace K in cofinite, ‖v.embedding x‖ = 1 := by
  simpa using Place.eventually_iff_fin.mp (Place.eventually_one hx)

private lemma choose_flags (hlb : LocalBridge) {q : ℝ} (hq : 1 < q)
    (hw : s.Root w) (hz : z^s.n = a/b) (hr : a/b ≠ 0 ∧ a/b ≠ 1 ∧ a/b ≠ -1)
    {d : FinPlace K → ℝ}
    (hd : ∀ v : FinPlace K, s.Local v.resPrime q (v.embedding a / v.embedding b) (d v)) :
    (∀ v, corr s w z v ≤ s.vd v.resPrime.val * lp v) ∧
    (∀ᶠ v in cofinite, payment s a b d v ≤ 0) ∧
    ((∀ᶠ v in cofinite, payment s a b d v = 0) →
      ∃ F, Admissible s q hq (s.row w z) F (fun v ↦ d v * lp v - 2 * corr s w z v)) := by
  have hh (v : FinPlace K) :=
    hlb s v.resPrime q hq (v.embedding w) (v.embedding z) (v.embedding (a/b)) (d v)
      (hw.map _) (by rw [← map_pow, hz]) ((map_ne_zero _).mpr hr.1)
      (by rw [← map_one v.embedding]; exact v.embedding.injective.ne hr.2.1)
      (by simpa using v.embedding.injective.ne hr.2.2)
      (by rw [map_div₀]; exact hd v)
  refine ⟨fun v ↦ (hh v).1, ?_⟩
  choose F hfits hc hn he using fun v ↦ (hh v).2
  have hf : ∀ᶠ v in cofinite, payment s a b d v ≤ 0 ∧
      (payment s a b d v = 0 → (F v).Null) := by
    obtain ⟨ha, hb⟩ := div_ne_zero_iff.mp hr.1
    have hp : ∀ᶠ v : FinPlace K in cofinite, v.resPrime.val ≠ s.n := by
      simpa [eventually_cofinite] using FinPlace.finite_resPrime K s.n
    filter_upwards [hp, eventually_norm a ha, eventually_norm b hb,
      eventually_norm (a/b - 1) (sub_ne_zero.mpr hr.2.1),
      eventually_norm (a/b + 1) (by simpa only [← sub_neg_eq_add, ne_eq, sub_eq_zero]
        using hr.2.2)] with v hv hva hvb h₁ h₂
    rw [map_sub, map_one] at h₁
    rw [map_add, map_one] at h₂
    have hx : content s a b v = 0 := by
      rw [content, Shape.padMin, padVal, padVal, hva, hvb]
      simp
    rw [payment, hx, add_zero]
    obtain ⟨hd', hn'⟩ := he v hv h₁ h₂
    exact ⟨mul_nonpos_of_nonpos_of_nonneg hd' (lp_pos v).le, fun he ↦
      hn' ((mul_eq_zero.mp he).resolve_right (lp_pos v).ne')⟩
  refine ⟨hf.mono (fun v hv ↦ hv.1), fun hp ↦ ⟨F, ?_, ?_, hc, ?_⟩⟩
  · intro v
    rw [Flag.fits_iff]
    simpa only [s.map_row v.embedding] using hfits v
  · intro v hv he
    apply hn v hv
    simpa only [Flag.map_cross, s.map_row v.embedding, map_zero] using congrArg v.embedding he
  · filter_upwards [hf, hp] with v hv he
    exact hv.2 he

private def JetBounds (f : FinPlace K → ℝ) (B : ℝ) : Prop :=
  (∀ᶠ v in cofinite, f v ≤ 0) ∧ (∀ G, Weighted.Total f G → G ≤ B)

private lemma single_bound [IsGalois ℚ K] [IsTotallyComplex K]
    (hsi : SpectralInequality) (hlb : LocalBridge) {q : ℝ} (hq : 1 < q)
    (hw : s.Root w) (hz : z^s.n = a/b) (hr : a/b ≠ 0 ∧ a/b ≠ 1 ∧ a/b ≠ -1)
    {L : ℝ} (hf : Framed s (s.row w z) L)
    {A : ℝ} (hA : ∀ σ : K →+* ℂ,
      log (‖σ a‖ ^ ((2:ℝ)/s.n) + ‖σ b‖ ^ ((2:ℝ)/s.n)) ≤ A)
    {d : FinPlace K → ℝ} {cap : Nat.Primes → ℝ}
    (hd : ∀ v : FinPlace K, s.Local v.resPrime q (v.embedding a / v.embedding b) (d v) ∧
      content s a b v ≤ cap v.resPrime)
    (hc : cap.HasFiniteSupport) (hcap : 9 + primeSum cap ≤ A) :
    JetBounds (payment s a b d) (A + s.delta + max 0 (log L + budget q)) := by
  obtain ⟨hd', hn, he⟩ := choose_flags hlb hq hw hz hr (fun v ↦ (hd v).1)
  refine ⟨hn, fun G hG ↦ ?_⟩
  obtain ⟨F, hF⟩ := he hG.eventually
  have hb := (div_ne_zero_iff.mp hr.1).2
  have hz' : z ≠ 0 := fun h ↦ hr.1 (by rw [← hz, h, zero_pow s.n_pos.ne'])
  obtain ⟨C, hC, hht⟩ := total_correction hw hb hz' ((eq_div_iff hb).mp hz) hA
  have hcle : C ≤ primeSum cap + 2 * s.delta := hC.le
    ((total_primes K hc).add ((total_vd K s).mul 2)) fun v ↦
      add_le_add (mul_le_mul_of_nonneg_right (hd v).2 (lp_pos v).le)
        (mul_le_mul_of_nonneg_left (hd' v) (by norm_num))
  have hH : 8 ≤ A + s.delta - C := by linarith only [hcle, hcap, delta_le_one s]
  have h := hF.bound hsi hf hH hht ((hG.sub hC).congr (fun v ↦ by unfold payment; ring))
  linear_combination h

variable {ι : Type} [Fintype ι] [Nonempty ι]

private lemma combine {f : ι → FinPlace K → ℝ} {g : FinPlace K → ℝ} {G B : ℝ}
    (hu : ∀ i, JetBounds (f i) B) (hg : Weighted.Total g G)
    (h : ∀ v, Fintype.card ι * g v ≤ ∑ i, f i v) :
    G ≤ B := by
  have he (i) : ∀ᶠ v in cofinite, f i v = 0 := by
    filter_upwards [hg.eventually, eventually_all.mpr (fun j ↦ (hu j).1)] with v hv hn
    have hpos := h v
    rw [hv, mul_zero] at hpos
    have hs : ∑ j, f j v = 0 :=
      le_antisymm (Finset.sum_nonpos (fun j _ ↦ hn j)) hpos
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ ↦ hn j)).mp hs i (Finset.mem_univ i)
  have ht (i) := total_wsum' (he i)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card ι:ℝ))
  refine ((hg.mul _).le (Weighted.Total.sum (fun i _ ↦ ht i)) h).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (hu i).2 _ (ht i))

theorem field_bound [IsGalois ℚ K] [IsTotallyComplex K]
    (hsi : SpectralInequality) (hlb : LocalBridge) {q A L : ℝ} (hq : 1 < q)
    (a b z : ι → K)
    (hw : s.Root w) (hz : ∀ i, z i ^ s.n = a i / b i)
    (hr : ∀ i, a i / b i ≠ 0 ∧ a i / b i ≠ 1 ∧ a i / b i ≠ -1)
    (hf : ∀ i, Framed s (s.row w (z i)) L)
    {g cap : Nat.Primes → ℝ} (hg : g.HasFiniteSupport) (hc : cap.HasFiniteSupport)
    (hA : ∀ i (σ : K →+* ℂ),
      log (‖σ (a i)‖ ^ ((2:ℝ)/s.n) + ‖σ (b i)‖ ^ ((2:ℝ)/s.n)) ≤ A)
    (hl : ∀ (p : Nat.Primes) (σ : K →+* PadicAlgCl p.val),
      ∃ d : ι → ℝ,
        (∀ i, s.Local p q (σ (a i) / σ (b i)) (d i) ∧
          s.padMin (σ (a i)) (σ (b i)) ≤ cap p) ∧
        Fintype.card ι * g p ≤
          ∑ i, (d i + s.padMin (σ (a i)) (σ (b i))))
    (hcap : 9 + primeSum cap ≤ A) :
    primeSum g ≤ A + s.delta + max 0 (log L + budget q) := by
  choose d hd hd' using fun v : FinPlace K ↦ hl v.resPrime v.embedding
  apply combine (fun i ↦ single_bound hsi hlb hq hw (hz i) (hr i) (hf i) (hA i)
    (d := fun v ↦ d v i) (fun v ↦ hd v i) hc hcap) (total_primes K hg)
  intro v
  simp only [payment, ← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd' v) (lp_pos v).le

end OAI.NumberTheory.Beal.Cyclic.Bridge
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal.Cyclic.Bridge

open Spectral Weighted NumberField OAI.NumberTheory.Transcendence.Arith
open Filter Topology Real
open scoped ComplexConjugate Matrix BigOperators

variable {K : Type} [Field K] [NumberField K]

private lemma sum_perm {α : Type*} (Z : Finset α) (f : α → ℂ) (g : α → α)
    (hin : ∀ x ∈ Z, g x ∈ Z) (hi : Function.Injective g) :
    ∑ x ∈ Z, f (g x) = ∑ x ∈ Z, f x := by
  classical
  rw [← Finset.sum_image hi.injOn, Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr hin) (Finset.card_image_of_injective _ hi).ge]

private structure Orbit (s : Shape) (w : K) (Z : Finset K) : Prop where
  root : s.Root w
  regular : ∀ z ∈ Z, z ≠ 0 ∧ z ≠ 1
  rotate : ∀ η : K, η ^ s.n = 1 → ∀ z ∈ Z, η * z ∈ Z
  galois : ∀ τ : Gal(K/ℚ), ∀ z ∈ Z,
    (τ w = w → τ z ∈ Z) ∧ (τ w ≠ w → (τ z)⁻¹ ∈ Z)

namespace Orbit

variable {s : Shape} {w : K} {Z : Finset K}

private lemma exists_rotation (hw : s.Root w) : ∃ η : K, η ^ s.n = 1 ∧ η ≠ 1 := by
  cases s with
  | square => exact ⟨-1, by norm_num [Shape.n], by norm_num⟩
  | hex =>
    simp only [Shape.Root, Shape.e, Nat.cast_one, one_mul] at hw
    refine ⟨w, ?_, ?_⟩
    · rw [Shape.n]; linear_combination (w - 1) * hw
    · rintro rfl; norm_num at hw

private def k (z : ℂ) : ℂ := (1 + (‖z‖:ℂ)^2)⁻¹

private lemma sum_rotate (h : Orbit s w Z) (σ : K →+* ℂ) :
    ∑ z ∈ Z, σ z * k (σ z) = 0 := by
  obtain ⟨η, heta, hne⟩ := exists_rotation h.root
  have hn : ‖σ η‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one s.n_pos.ne').mp
    rw [one_pow, ← norm_pow, ← map_pow, heta, map_one, norm_one]
  have hn' : η ≠ 0 := by rintro rfl; simp at hn
  have he := sum_perm Z (fun z ↦ σ z * k (σ z)) (fun z ↦ η * z)
    (h.rotate _ heta) (fun _ _ h ↦ mul_left_cancel₀ hn' h)
  simp only [k, map_mul, norm_mul, hn, one_mul, mul_assoc, ← Finset.mul_sum] at he
  by_contra hc
  apply hne
  apply σ.injective
  apply mul_right_cancel₀ hc
  rw [map_one, one_mul]
  exact he

private lemma k_id (z : ℂ) : k z + (‖z‖:ℂ)^2 * k z = 1 := by
  have hn : 1 + (‖z‖:ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : (1 + ‖z‖^2) ≠ 0)
  unfold k; field_simp

private lemma k_inv {z : ℂ} (hz : z ≠ 0) :
    k (conj z)⁻¹ = (‖z‖:ℂ)^2 * k z := by
  simp only [k, norm_inv, Complex.norm_conj, Complex.ofReal_inv, inv_pow]
  rw [← one_div ((‖z‖:ℂ)^2), one_add_div (by simp [hz]), inv_div, add_comm, div_eq_mul_inv]

private lemma sum_diag [IsGalois ℚ K] (h : Orbit s w Z) (σ : K →+* ℂ) :
    (∑ z ∈ Z, k (σ z)) = (Z.card:ℂ) / 2 ∧
    (∑ z ∈ Z, (‖σ z‖:ℂ)^2 * k (σ z)) = (Z.card:ℂ) / 2 := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Gal(K/ℚ), ∀ x, σ (τ x) = conj (σ x) := by
    obtain ⟨τ, hτ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) σ
      ((starRingEnd ℂ).comp σ) (Subsingleton.elim ..)
    exact ⟨τ.symm, RingHom.congr_fun hτ⟩
  have hn : τ w ≠ w := fun he ↦ (h.root.map σ).conj_ne (by rw [← hτ, he])
  have he : (∑ z ∈ Z, (‖σ z‖:ℂ)^2 * k (σ z)) = ∑ z ∈ Z, k (σ z) := by
    refine Eq.trans ?_ (sum_perm Z (fun z ↦ k (σ z)) (fun z ↦ (τ z)⁻¹)
      (fun z hz ↦ (h.galois τ z hz).2 hn) (inv_injective.comp τ.injective))
    exact Finset.sum_congr rfl (fun z hz ↦ by
      rw [map_inv₀, hτ, k_inv ((map_ne_zero σ).mpr (h.regular z hz).1)])
  have he' : (∑ z ∈ Z, k (σ z)) + (∑ z ∈ Z, (‖σ z‖:ℂ)^2 * k (σ z)) = (Z.card:ℂ) := by
    rw [← Finset.sum_add_distrib]; simp only [k_id]; simp
  rw [he] at he' ⊢
  constructor <;> linear_combination he' / 2

private def u (w : ℂ) : Fin 2 → ℂ := ![1, w]

private lemma row_eq {w : ℂ} (hw : s.Root w) (z : ℂ) (r : Fin 2) :
    s.row w z r = u w r - conj (u w r) * z := by
  fin_cases r <;> simp [u, Shape.row, hw.conj]

private lemma target_eq {w : ℂ} (hw : s.Root w) (r t : Fin 2) :
    s.target r t =
    (s.D:ℂ)⁻¹ * (conj (u w r) * u w t + u w r * conj (u w t)) := by
  rw [Shape.target, Matrix.smul_apply, smul_eq_mul]
  congr 1
  have hn : conj w * w = 1 := by rw [hw.conj, mul_comm, hw.mul]
  have hn' : w * conj w = 1 := by rw [mul_comm, hn]
  fin_cases r <;> fin_cases t <;>
    simp [u, hn, hn'] <;> try rw [hw.conj]
  all_goals ring

private lemma frame_eq [IsGalois ℚ K] (h : Orbit s w Z) (σ : K →+* ℂ) (r t : Fin 2) :
    (∑ z ∈ Z, conj (σ (s.row w z r)) * σ (s.row w z t) / (size s σ (s.row w z):ℂ)) =
      (Z.card:ℂ) / 2 * s.target r t := by
  let a := u (σ w) r
  let b := u (σ w) t
  have hw := h.root.map σ
  have he (z) : conj (σ (s.row w z r)) * σ (s.row w z t) / (size s σ (s.row w z):ℂ) =
      (s.D:ℂ)⁻¹ * (conj a * b * k (σ z) + a * conj b * ((‖σ z‖:ℂ)^2 * k (σ z)) -
        conj a * conj b * (σ z * k (σ z)) - a * b * (conj (σ z) * k (σ z))) := by
    simp only [size, s.map_row σ]
    rw [s.Q_row hw, row_eq hw, row_eq hw, map_sub, map_mul, starRingEnd_self_apply]
    rw [div_eq_mul_inv, Complex.ofReal_mul, mul_inv, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_pow]
    change (conj a - a * conj (σ z)) * (b - conj b * σ z) * ((s.D:ℂ)⁻¹ * k (σ z)) = _
    rw [← Complex.conj_mul']
    ring
  have hc : (∑ z ∈ Z, conj (σ z) * k (σ z)) = 0 := by
    simpa [k] using congrArg (conj) (h.sum_rotate σ)
  simp_rw [he]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    (h.sum_diag σ).1, (h.sum_diag σ).2, h.sum_rotate σ, hc, target_eq hw]
  dsimp only [a, b]
  ring

omit [NumberField K] in
private lemma slope_swap (s : Shape) (w z : K) (hz : z ≠ 0) :
    s.row (-w - s.e) z 1 / s.row (-w - s.e) z 0 =
    s.row w z⁻¹ 1 / s.row w z⁻¹ 0 := by
  have he (r : Fin 2) : s.row (-w - s.e) z r = -z * s.row w z⁻¹ r := by
    fin_cases r <;> simp [Shape.row] <;> field_simp <;> ring
  rw [he, he, mul_div_mul_left _ _ (neg_ne_zero.mpr hz)]

private lemma framed [IsGalois ℚ K] (h : Orbit s w Z) {z : K} (hz : z ∈ Z) :
    Framed s (s.row w z) ((Z.card:ℝ) / 2) := by
  have : 0 < Z.card := Finset.card_pos.mpr ⟨z, hz⟩
  refine ⟨by positivity, Z, inferInstance, (fun t ↦ s.row w t), ⟨⟨z, hz⟩, rfl⟩,
    (fun t ↦ sub_ne_zero.mpr (h.regular t t.property).2.symm), ?_, ?_⟩
  · intro τ
    have he (r : Fin 2) : τ (s.row w z r) = s.row (τ w) (τ z) r := s.map_row (τ : K →+* K) w z r
    by_cases ht : τ w = w
    · refine ⟨⟨τ z, (h.galois τ z hz).1 ht⟩, ?_⟩
      dsimp only
      rw [map_div₀, he, he, ht]
    · refine ⟨⟨(τ z)⁻¹, (h.galois τ z hz).2 ht⟩, ?_⟩
      have ht' : τ w = -w - s.e :=
        (h.root.cases (h.root.map (τ : K →+* K))).resolve_left ht
      dsimp only
      rw [map_div₀, he, he, ht', slope_swap _ _ _ ((map_ne_zero τ).mpr (h.regular z hz).1)]
  · intro σ r t
    push_cast
    rw [← h.frame_eq σ r t, ← Finset.sum_attach Z]
    rfl

end Orbit

lemma qbar_algClosure [Algebra ℚ Qbar] : IsAlgClosure ℚ Qbar := by
  convert! AlgebraicClosure.instIsAlgClosure ℚ using 1
  exact Subsingleton.elim ..

lemma qbar_alg [Algebra ℚ Qbar] : Algebra.IsAlgebraic ℚ Qbar :=
  qbar_algClosure.isAlgebraic

local instance [Algebra ℚ Qbar] : Algebra.IsAlgebraic ℚ Qbar := qbar_alg

theorem cyclic_framed [IsGalois ℚ K]
    (s : Shape) (f : K →+* Qbar) (R : Finset Qbar) (w : K)
    (hw : s.Root w)
    (hs : inverseStable (f w) R)
    (hr : ∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) :
    ∃ L ≤ (s.n:ℝ) * R.card / 2, ∀ z : K, f (z^s.n) ∈ R → Framed s (s.row w z) L := by
  classical
  let Y := R.biUnion (Polynomial.nthRootsFinset s.n ·)
  let Z := Y.preimage f f.injective.injOn
  have hz (z) : z ∈ Z ↔ f (z^s.n) ∈ R := by
    simp [Z, Y, Polynomial.mem_nthRootsFinset s.n_pos]
  have hcard : Z.card ≤ s.n * R.card := by
    apply le_trans (b := Y.card)
    · exact Finset.card_le_card_of_injOn f (fun _ e ↦ Finset.mem_preimage.mp e) f.injective.injOn
    refine Finset.card_biUnion_le.trans ?_
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro t _
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots s.n t)
  have hZ : Orbit s w Z := by
    refine ⟨hw, ?_, ?_, ?_⟩
    · intro z he
      obtain ⟨h₀, h₁, -⟩ := hr _ ((hz z).mp he)
      exact ⟨fun h ↦ h₀ (by rw [h, zero_pow s.n_pos.ne', map_zero]),
        fun h ↦ h₁ (by rw [h, one_pow, map_one])⟩
    · intro η heta z he
      rw [hz, mul_pow, heta, one_mul]
      exact (hz z).mp he
    · intro τ z he
      obtain ⟨σ, hσ⟩ := Emb.exists_comp_eq f (f.comp (τ : K →+* K))
      have hf (x) : σ (f x) = f (τ x) := RingHom.congr_fun hσ x
      have hh := hs _ ((hz z).mp he) σ
      rw [hf, f.injective.eq_iff, hf, map_pow] at hh
      rw [hz, hz, inv_pow, map_inv₀]
      exact ⟨hh.1, fun h ↦ hh.2 (f.injective.ne h)⟩
  refine ⟨_, ?_, fun z h ↦ hZ.framed ((hz z).mpr h)⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end OAI.NumberTheory.Beal.Cyclic.Bridge
end
end
end

section
section
namespace OAI.NumberTheory.Beal.Cyclic

open Bridge Spectral Real OAI.NumberTheory.Transcendence.Arith NumberField

local instance [Algebra ℚ Qbar] : Algebra.IsAlgebraic ℚ Qbar := Bridge.qbar_alg
local instance [Algebra ℚ Qbar] : IsAlgClosure ℚ Qbar := Bridge.qbar_algClosure

private lemma exists_field {S : Set Qbar} (h : S.Finite) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (f : K →+* Qbar), S ⊆ Set.range f := by
  have := h.to_subtype
  let K := FiniteGaloisIntermediateField.adjoin ℚ S
  have hK : NumberField K := NumberField.of_module_finite ℚ K
  refine ⟨K, inferInstance, hK, ?_, K.toIntermediateField.val.toRingHom, ?_⟩
  · exact K.isGalois
  exact fun x hx ↦ ⟨⟨x, FiniteGaloisIntermediateField.subset_adjoin ℚ S hx⟩, rfl⟩

private lemma totally_complex {K : Type} [Field K] {s : Shape} {w : K} (h : s.Root w) :
    IsTotallyComplex K := by
  constructor
  intro v
  refine ⟨v.embedding, fun hv ↦ ?_, v.mk_embedding⟩
  exact (h.map v.embedding).conj_ne (RingHom.congr_fun hv w)

theorem global_of_spectral (hsi : SpectralInequality) (hlb : LocalBridge) :
    Global Shape.Local := by
  intro s w R ι _ _ a b q A g cap hw hs hr hab hq hg hc hA hl hcap
  choose z hz using fun i ↦ IsAlgClosed.exists_pow_nat_eq (a i / b i) s.n_pos
  obtain ⟨K, _, _, _, f, hf⟩ := exists_field
    ((((Set.finite_range a).union (Set.finite_range b)).union (Set.finite_range z)).insert w)
  obtain ⟨w', rfl⟩ := hf (Set.mem_insert _ _)
  choose a' ha using fun i ↦ hf (show a i ∈ _ from .inr (.inl (.inl ⟨i, rfl⟩)))
  choose b' hb using fun i ↦ hf (show b i ∈ _ from .inr (.inl (.inr ⟨i, rfl⟩)))
  choose z' he using fun i ↦ hf (show z i ∈ _ from .inr (.inr ⟨i, rfl⟩))
  have hw' : s.Root w' := f.injective (by simpa [Shape.Root] using hw)
  have := totally_complex hw'
  have hz' (i) : z' i ^ s.n = a' i / b' i :=
    f.injective (by rw [map_pow, he, hz, map_div₀, ha, hb])
  have hm (i) : f (a' i / b' i) ∈ R := by rw [map_div₀, ha, hb]; exact hab i
  obtain ⟨L, hL, hf'⟩ := cyclic_framed s f R w' hw' hs hr
  have hframe (i) := hf' (z' i) (by rw [hz']; exact hm i)
  refine (field_bound hsi hlb hq a' b' z' hw' hz' ?_ hframe hg hc ?_ ?_ hcap).trans ?_
  · intro i
    obtain ⟨h₀, h₁, h₂⟩ := hr _ (hm i)
    exact ⟨fun h ↦ h₀ (by rw [h, map_zero]), fun h ↦ h₁ (by rw [h, map_one]),
      fun h ↦ h₂ (by rw [h, map_neg, map_one])⟩
  · intro i σ
    obtain ⟨τ, rfl⟩ := Emb.exists_comp_eq f σ
    simpa only [RingHom.comp_apply, ha, hb] using hA i τ
  · intro p σ
    obtain ⟨τ, rfl⟩ := Emb.exists_comp_eq f σ
    simpa only [RingHom.comp_apply, ha, hb] using hl p τ
  · obtain ⟨i⟩ : Nonempty ι := inferInstance
    have hp := (hframe i).1
    gcongr

end OAI.NumberTheory.Beal.Cyclic
end
end

section
section
section
namespace OAI.NumberTheory.Beal

open Real

variable {p : ℕ} {a b c : ℝ}

variable {K : Type*} [NormedField K] {x y : K}

theorem VBound.zero : VBound p (0 : K) a := by
  rw [VBound, norm_zero]
  positivity

theorem VExact.one : VExact p (1 : K) 0 := by simp [VExact]

theorem VBound.of_norm_le (hx : VBound p x a) (h : ‖y‖ ≤ ‖x‖) : VBound p y a :=
  h.trans hx

theorem VExact.bound (hx : VExact p x a) : VBound p x a := le_of_eq hx

theorem VBound.neg (hx : VBound p x a) : VBound p (-x) a := by
  rwa [VBound, norm_neg]

theorem VExact.neg (hx : VExact p x a) : VExact p (-x) a := by
  rwa [VExact, norm_neg]

theorem VBound.add [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y a) : VBound p (x + y) a :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem VBound.sub [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y a) : VBound p (x - y) a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

variable [hp : Fact p.Prime]

private theorem p_one : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt

private theorem p_pos : 0 < (p : ℝ) := zero_lt_one.trans p_one

theorem VBound.mono (hx : VBound p x a) (h : b ≤ a) : VBound p x b :=
  le_trans hx ((Real.rpow_le_rpow_left_iff p_one).2 (neg_le_neg h))

theorem VBound.add_min [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y b) : VBound p (x + y) (min a b) :=
  (hx.mono (min_le_left ..)).add (hy.mono (min_le_right ..))

theorem VBound.sub_min [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y b) : VBound p (x - y) (min a b) :=
  (hx.mono (min_le_left ..)).sub (hy.mono (min_le_right ..))

theorem VExact.bound_iff (hx : VExact p x a) : VBound p x b ↔ b ≤ a := by
  rw [VBound, hx, Real.rpow_le_rpow_left_iff p_one, neg_le_neg_iff]

theorem VExact.unique (hx : VExact p x a) (hx' : VExact p x b) : a = b :=
  le_antisymm (hx'.bound_iff.mp hx.bound) (hx.bound_iff.mp hx'.bound)

theorem VExact.norm_lt (hx : VExact p x a) (hy : VBound p y b) (h : a < b) :
    ‖y‖ < ‖x‖ := by
  rw [hx]
  exact lt_of_le_of_lt hy ((Real.rpow_lt_rpow_left_iff p_one).mpr (neg_lt_neg h))

theorem VExact.add_of_lt [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VBound p y b) (h : a < b) : VExact p (x + y) a := by
  have hlt := hx.norm_lt hy h
  rw [VExact, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
    max_eq_left hlt.le, hx]

theorem VExact.sub_of_lt [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VBound p y b) (h : a < b) : VExact p (x - y) a := by
  rw [sub_eq_add_neg]
  exact hx.add_of_lt hy.neg h

theorem VExact.add_of_ne [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VExact p y b) (h : a ≠ b) :
    VExact p (x + y) (min a b) := by
  rcases h.lt_or_gt with h|h
  · rw [min_eq_left h.le]
    exact hx.add_of_lt hy.bound h
  · rw [add_comm, min_eq_right h.le]
    exact hy.add_of_lt hx.bound h

theorem VExact.sub_of_ne [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VExact p y b) (h : a ≠ b) :
    VExact p (x - y) (min a b) := by
  rw [sub_eq_add_neg]
  exact hx.add_of_ne hy.neg h

theorem VExact.ne (hx : VExact p x a) : x ≠ 0 := by
  rw [← norm_pos_iff, hx]
  exact Real.rpow_pos_of_pos p_pos _

theorem VBound.mul (hx : VBound p x a) (hy : VBound p y b) :
    VBound p (x * y) (a + b) := by
  rw [VBound, norm_mul, neg_add, Real.rpow_add p_pos]
  exact mul_le_mul hx hy (norm_nonneg _) (by positivity)

theorem VExact.mul (hx : VExact p x a) (hy : VExact p y b) :
    VExact p (x * y) (a + b) := by
  rw [VExact, norm_mul, neg_add, Real.rpow_add p_pos, hx, hy]

theorem VExact.inv (hx : VExact p x a) : VExact p x⁻¹ (-a) := by
  rw [VExact, norm_inv, hx, ← Real.rpow_neg p_pos.le]

theorem VBound.div (hx : VBound p x a) (hy : VExact p y b) :
    VBound p (x / y) (a - b) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv.bound

theorem VExact.div (hx : VExact p x a) (hy : VExact p y b) :
    VExact p (x / y) (a - b) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv

theorem VExact.cancel_left (hx : VExact p x a) (h : VBound p (x * y) (a + b)) :
    VBound p y b := by
  simpa only [mul_div_cancel_left₀ _ hx.ne, add_sub_cancel_left] using h.div hx

theorem VBound.pow (hx : VBound p x a) (n : ℕ) : VBound p (x^n) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact VExact.one.bound
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

theorem VExact.pow (hx : VExact p x a) (n : ℕ) : VExact p (x^n) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact VExact.one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

theorem VExact.log_eq (hx : VExact p x a) : -log ‖x‖ / log p = a := by
  rw [hx, Real.log_rpow p_pos]
  field_simp [(Real.log_pos p_one).ne']

theorem VExact.of_log (hx : x ≠ 0) : VExact p x (-log ‖x‖ / log p) := by
  rw [VExact, Real.rpow_def_of_pos p_pos, neg_div, neg_neg, mul_div_cancel₀ _
    (Real.log_pos p_one).ne', Real.exp_log (norm_pos_iff.mpr hx)]

theorem VExact.exists (hx : x ≠ 0) : ∃ a, VExact p x a :=
  ⟨_, VExact.of_log hx⟩

theorem VExact.of_pow {n : ℕ} (hx : VExact p (x^n) a) (hn : n ≠ 0) :
    VExact p x (a/n) := by
  obtain ⟨b,hb⟩ := VExact.exists (p:=p) (x:=x)
    (fun h => hx.ne (by rw [h, zero_pow hn]))
  rw [hx.unique (hb.pow n), mul_div_cancel_left₀ _ (by exact_mod_cast hn)]
  exact hb

omit hp in
theorem VBound.natCast [IsUltrametricDist K] (n : ℕ) : VBound p (n : K) 0 := by
  rw [VBound, neg_zero, Real.rpow_zero]
  exact IsUltrametricDist.norm_natCast_le_one _ _

theorem VBound.coe {x : PadicAlgCl p} (h : VBound p x a) :
    VBound p (x : ℂ_[p]) a := by simpa [VBound] using h

theorem VExact.coe {x : PadicAlgCl p} (h : VExact p x a) :
    VExact p (x : ℂ_[p]) a := by simpa [VExact] using h

theorem VExact.padic {x : ℚ_[p]} (hx : x ≠ 0) :
    VExact p (algebraMap ℚ_[p] (PadicAlgCl p) x) x.valuation := by
  rw [VExact, norm_algebraMap', Padic.norm_eq_zpow_neg_valuation hx,
    ← Int.cast_neg, Real.rpow_intCast]

theorem VExact.natCast {n : ℕ} (hn : n ≠ 0) :
    VExact p (n : PadicAlgCl p) (padicValNat p n) := by
  simpa only [map_natCast, Padic.valuation_natCast, Int.cast_natCast] using
    VExact.padic (x := (n : ℚ_[p])) (by exact_mod_cast hn)

theorem VExact.intCast {n : ℤ} (hn : n ≠ 0) :
    VExact p (n : PadicAlgCl p) (padicValInt p n) := by
  simpa only [map_intCast, Padic.valuation_intCast, Int.cast_natCast] using
    VExact.padic (x := (n : ℚ_[p])) (by exact_mod_cast hn)

theorem VExact.ratCast {n : ℚ} (hn : n ≠ 0) :
    VExact p (n : PadicAlgCl p) (padicValRat p n) := by
  simpa only [map_ratCast, Padic.valuation_ratCast] using
    VExact.padic (x := (n : ℚ_[p])) (by exact_mod_cast hn)

theorem VExact.self : VExact p (p : PadicAlgCl p) 1 := by
  simpa only [padicValNat.self hp.out.one_lt, Nat.cast_one] using
    VExact.natCast (p:=p) hp.out.ne_zero

theorem VExact.prime {q : ℕ} (hq : Nat.Prime q) :
    VExact p (q : PadicAlgCl p) (if p = q then 1 else 0) := by
  split
  next h => subst q; exact VExact.self
  next h =>
    have hv : padicValNat p q = 0 := padicValNat.eq_zero_of_not_dvd
      ((Nat.prime_dvd_prime_iff_eq hp.out hq).not.mpr h)
    simpa only [hv, Nat.cast_zero] using VExact.natCast (p:=p) hq.ne_zero

end OAI.NumberTheory.Beal
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {a b c d e f : ℝ}

theorem VBound.congr {K : Type*} [Norm K] {x y : K} {p : ℕ}
    (hx : VBound p x a) (h : y = x) : VBound p y a := h.symm ▸ hx

namespace Jet

structure Proxy (j : Jet p) (x : PadicAlgCl p) (dx : ℂ_[p]) (a : ℝ) : Prop where
  val : VBound p x a
  err : VBound p (j.D x - dx) a

theorem D_zero (j : Jet p) : j.D 0 = 0 := by
  simpa using j.add 0 0

theorem D_one (j : Jet p) : VBound p (j.D 1) 0 := by
  simpa [VBound, PadicComplex.coe_eq] using j.mul 1 1

theorem add_err (j : Jet p) (hx : VBound p x a) (hy : VBound p y a) :
    VBound p (j.D (x + y) - j.D x - j.D y) a :=
  (j.add x y).trans (max_le hx hy)

theorem mul_err (j : Jet p) (hx : VBound p x a) (hy : VBound p y b) :
    VBound p (j.D (x * y) - x * j.D y - y * j.D x) (a + b) := by
  have h := j.mul x y
  rw [← norm_mul] at h
  exact h.trans (hx.mul hy)

theorem proxy (j : Jet p) (hx : VBound p x a) : j.Proxy x (j.D x) a :=
  ⟨hx, by rw [sub_self]; exact VBound.zero⟩

namespace Proxy

variable {j : Jet p} {dx dy : ℂ_[p]}

theorem mono (hx : j.Proxy x dx a) (h : b ≤ a) : j.Proxy x dx b :=
  ⟨hx.val.mono h, hx.err.mono h⟩

theorem zero : j.Proxy 0 0 a :=
  ⟨VBound.zero, by rw [D_zero, sub_zero]; exact VBound.zero⟩

theorem one : j.Proxy 1 0 0 :=
  ⟨VExact.one.bound, by rw [sub_zero]; exact j.D_one⟩

theorem add (hx : j.Proxy x dx a) (hy : j.Proxy y dy a) :
    j.Proxy (x+y) (dx+dy) a := by
  refine ⟨hx.val.add hy.val, ?_⟩
  apply (((j.add_err hx.val hy.val).add hx.err).add hy.err).congr
  ring

theorem neg (hx : j.Proxy x dx a) : j.Proxy (-x) (-dx) a := by
  refine ⟨hx.val.neg, ?_⟩
  have h := j.add_err hx.val.neg hx.val
  rw [neg_add_cancel, D_zero] at h
  apply ((h.add hx.err).neg).congr
  ring

theorem sub (hx : j.Proxy x dx a) (hy : j.Proxy y dy a) :
    j.Proxy (x-y) (dx-dy) a := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul (hx : j.Proxy x dx a) (hy : j.Proxy y dy b) :
    j.Proxy (x*y) (x*dy+y*dx) (a+b) := by
  refine ⟨hx.val.mul hy.val, ?_⟩
  apply (((j.mul_err hx.val hy.val).add (hx.val.coe.mul hy.err)).add
    (hx.err.mul hy.val.coe)).congr
  ring

theorem der_iff (hx : j.Proxy x dx a) (h : b ≤ a) :
    VBound p (j.D x) b ↔ VBound p dx b := by
  constructor
  · intro hD
    simpa using hD.sub (hx.err.mono h)
  · intro hd
    simpa using (hx.err.mono h).add hd

theorem pow (hx : j.Proxy x dx a) (n : ℕ) :
    j.Proxy (x^n) (n * (x : ℂ_[p])^(n-1) * dx) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, zero_mul]; exact one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, Nat.cast_succ, add_mul _ _ a, one_mul a, Nat.add_sub_cancel]
    convert ih.mul hx using 1
    simp only [PadicComplex.coe_eq, map_pow]
    cases n with
    | zero => simp
    | succ n => rw [pow_succ, Nat.succ_sub_one]; ring

theorem inv (hx : j.Proxy x dx a) (he : VExact p x a) :
    j.Proxy x⁻¹ (-(x : ℂ_[p])⁻¹^2 * dx) (-a) := by
  have hv := he.inv.bound
  refine ⟨hv, ?_⟩
  have h := hx.mul (j.proxy hv)
  rw [mul_inv_cancel₀ he.ne, add_neg_cancel] at h
  apply he.coe.cancel_left
  rw [add_neg_cancel]
  apply ((h.der_iff le_rfl).mp j.D_one).congr
  simp only [PadicComplex.coe_eq, map_inv₀]
  have hne := he.coe.ne
  rw [PadicComplex.coe_eq] at hne
  field_simp
  ring

end Proxy

end Jet

theorem JExact.bound (hx : JExact x a d) : JBound x a d :=
  ⟨hx.val.bound, hx.der⟩

theorem JBound.tighten (hx : JBound x a d) (h : VBound p x b) : JBound x b d :=
  ⟨h, hx.der⟩

theorem JBound.exact (hx : JBound x a d) (h : VExact p x b) : JExact x b d :=
  ⟨h, hx.der⟩

theorem JBound.mono (hx : JBound x a d) (h : b ≤ a) (h' : e ≤ d) : JBound x b e :=
  ⟨hx.val.mono h, fun j => (hx.der j).mono h'⟩

theorem JExact.mono (hx : JExact x a d) (h : e ≤ d) : JExact x a e :=
  ⟨hx.val, fun j => (hx.der j).mono h⟩

theorem JBound.der_val (hx : JBound x a d) : VBound p x d := by
  let j : Jet p := {
    D := fun x => (x : ℂ_[p])
    add := by
      intro x y
      simp only [PadicComplex.coe_eq, map_add, add_sub_cancel_left, sub_self, norm_zero]
      positivity
    mul := by
      intro x y
      simp only [PadicComplex.coe_eq, map_mul, sub_self, zero_sub, norm_neg, norm_mul,
        norm_algebraMap']
      exact (mul_comm ..).le
  }
  simpa [VBound, j] using hx.der j

theorem JExact.le (hx : JExact x a d) : d ≤ a :=
  hx.val.bound_iff.mp hx.bound.der_val

theorem JBound.zero : JBound (0 : PadicAlgCl p) a d :=
  ⟨VBound.zero, fun j => by rw [j.D_zero]; exact VBound.zero⟩

theorem JExact.one : JExact (1 : PadicAlgCl p) 0 0 :=
  ⟨VExact.one, Jet.D_one⟩

theorem JBound.add (hx : JBound x a d) (hy : JBound y a d) :
    JBound (x+y) a d := by
  refine ⟨hx.val.add hy.val, fun j => ?_⟩
  have h := (j.proxy hx.der_val).add (j.proxy hy.der_val)
  exact (h.der_iff le_rfl).mpr ((hx.der j).add (hy.der j))

theorem JBound.add_min (hx : JBound x a d) (hy : JBound y b e) :
    JBound (x+y) (min a b) (min d e) :=
  (hx.mono (min_le_left ..) (min_le_left ..)).add
    (hy.mono (min_le_right ..) (min_le_right ..))

theorem JBound.neg (hx : JBound x a d) : JBound (-x) a d :=
  ⟨hx.val.neg, fun j =>
    ((j.proxy hx.der_val).neg.der_iff le_rfl).mpr (hx.der j).neg⟩

theorem JExact.neg (hx : JExact x a d) : JExact (-x) a d :=
  hx.bound.neg.exact hx.val.neg

theorem JBound.sub (hx : JBound x a d) (hy : JBound y a d) :
    JBound (x-y) a d := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem JBound.sub_min (hx : JBound x a d) (hy : JBound y b e) :
    JBound (x-y) (min a b) (min d e) := by
  rw [sub_eq_add_neg]
  exact hx.add_min hy.neg

theorem JExact.add_of_lt (hx : JExact x a d) (hy : JBound y b e) (h : a < b) :
    JExact (x+y) a (min d e) :=
  (hx.bound.add_min hy).exact (hx.val.add_of_lt hy.val h)

theorem JExact.add_of_ne (hx : JExact x a d) (hy : JExact y b e) (h : a ≠ b) :
    JExact (x+y) (min a b) (min d e) :=
  (hx.bound.add_min hy.bound).exact (hx.val.add_of_ne hy.val h)

theorem JExact.sub_of_lt (hx : JExact x a d) (hy : JBound y b e) (h : a < b) :
    JExact (x-y) a (min d e) :=
  (hx.bound.sub_min hy).exact (hx.val.sub_of_lt hy.val h)

theorem JExact.sub_of_ne (hx : JExact x a d) (hy : JExact y b e) (h : a ≠ b) :
    JExact (x-y) (min a b) (min d e) :=
  (hx.bound.sub_min hy.bound).exact (hx.val.sub_of_ne hy.val h)

theorem JBound.mul (hx : JBound x a d) (hy : JBound y b e) :
    JBound (x*y) (a+b) (min (a+e) (b+d)) := by
  refine ⟨hx.val.mul hy.val, fun j => ?_⟩
  have h := (j.proxy hx.val).mul (j.proxy hy.der_val)
  exact (h.der_iff (min_le_left ..)).mpr
    ((hx.val.coe.mul (hy.der j)).add_min (hy.val.coe.mul (hx.der j)))

theorem JExact.mul (hx : JExact x a d) (hy : JExact y b e) :
    JExact (x*y) (a+b) (min (a+e) (b+d)) :=
  (hx.bound.mul hy.bound).exact (hx.val.mul hy.val)

theorem JExact.inv (hx : JExact x a d) : JExact x⁻¹ (-a) (d - 2*a) := by
  refine ⟨hx.val.inv, fun j => ?_⟩
  rw [((j.proxy hx.val.bound).inv hx.val).der_iff (by linarith [hx.le])]
  exact (((hx.val.coe.inv.pow 2).neg.bound).mul (hx.der j)).mono (by push_cast; linarith)

theorem JBound.div (hx : JBound x a d) (hy : JExact y b e) :
    JBound (x/y) (a-b) (min (a+(e-2*b)) (-b+d)) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv.bound

theorem JBound.mul_loss (hx : JBound x a (a-d)) (hy : JBound y b (b-d)) :
    JBound (x*y) (a+b) (a+b-d) :=
  (hx.mul hy).mono le_rfl (le_min (by linarith) (by linarith))

theorem JBound.div_loss (hx : JBound x a (a-d)) (hy : JExact y b (b-d)) :
    JBound (x/y) (a-b) (a-b-d) :=
  (hx.div hy).mono le_rfl (le_min (by linarith) (by linarith))

theorem JExact.div (hx : JExact x a d) (hy : JExact y b e) :
    JExact (x/y) (a-b) (min (a+(e-2*b)) (-b+d)) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv

theorem JExact.mul_loss (hx : JExact x a (a-d)) (hy : JExact y b (b-d)) :
    JExact (x*y) (a+b) (a+b-d) :=
  (hx.mul hy).mono (le_min (by linarith) (by linarith))

theorem JExact.div_loss (hx : JExact x a (a-d)) (hy : JExact y b (b-d)) :
    JExact (x/y) (a-b) (a-b-d) :=
  (hx.div hy).mono (le_min (by linarith) (by linarith))

theorem JExact.inv_loss (hx : JExact x a (a-d)) : JExact x⁻¹ (-a) (-a-d) :=
  hx.inv.mono (by linarith)

theorem JExact.pow_loss (hx : JExact x a (a-d)) (n : ℕ) :
    JExact (x^n) (n*a) (n*a-d) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one.mono (by linarith [hx.le])
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul_loss hx

theorem JExact.of_pow {n : ℕ} (hx : JExact (x^n) a (a-d))
    (hn : VExact p (n : PadicAlgCl p) b) : JExact x (a/n) (a/n-d-b) := by
  have hn0 : n ≠ 0 := by exact_mod_cast hn.ne
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have he := hx.val.of_pow hn0
  refine ⟨he, fun j => ?_⟩
  have hf := hn.coe.mul (he.coe.pow (n-1))
  rw [PadicComplex.coe_eq, map_natCast] at hf
  apply hf.cancel_left
  rw [Nat.cast_sub (by omega), Nat.cast_one, sub_mul, mul_div_cancel₀ _ hnR]
  have hproxy := (j.proxy he.bound).pow n
  rw [mul_div_cancel₀ _ hnR] at hproxy
  exact ((hproxy.der_iff hx.le).mp (hx.der j)).mono (by linarith)

end OAI.NumberTheory.Beal
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime]

theorem JBound.natCast (n : ℕ) : JBound (n : PadicAlgCl p) 0 0 := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact zero
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ih.add JExact.one.bound

theorem JBound.intCast (n : ℤ) : JBound (n : PadicAlgCl p) 0 0 := by
  cases n with
  | ofNat n => simpa using (natCast (p:=p) n)
  | negSucc n => simpa using (natCast (p:=p) (n+1)).neg

theorem JExact.self : JExact (p : PadicAlgCl p) 1 (1-1) := by
  rw [sub_self]
  exact (JBound.natCast p).exact VExact.self

theorem JExact.natCast {n : ℕ} (hn : n ≠ 0) :
    JExact (n : PadicAlgCl p) (padicValNat p n) (padicValNat p n - 1 : ℝ) := by
  refine ⟨VExact.natCast hn, ?_⟩
  generalize hm : padicValNat p n = m
  obtain ⟨k,hk⟩ : p^m ∣ n := hm ▸ pow_padicValNat_dvd
  rw [hk, Nat.cast_mul, Nat.cast_pow]
  have h := (self (p:=p)).pow_loss m
  have h' := h.bound.mul_loss ((JBound.natCast k).mono le_rfl (by norm_num))
  rw [mul_one, add_zero] at h'
  exact h'.der

theorem JExact.intCast {n : ℤ} (hn : n ≠ 0) :
    JExact (n : PadicAlgCl p) (padicValInt p n) (padicValInt p n - 1 : ℝ) := by
  cases n with
  | ofNat n =>
    simpa [padicValInt] using (natCast (p:=p) (n:=n) (by simpa using hn))
  | negSucc n =>
    simpa [padicValInt] using (natCast (p:=p) (n:=n+1) (by omega)).neg

theorem JExact.ratCast {n : ℚ} (hn : n ≠ 0) :
    JExact (n : PadicAlgCl p) (padicValRat p n) (padicValRat p n - 1 : ℝ) := by
  rw [Rat.cast_def, padicValRat, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  exact (intCast (by simpa using hn)).div_loss (natCast n.den_ne_zero)

end OAI.NumberTheory.Beal
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {h m w : ℝ}

theorem Jet.Proxy.pow_sub_one {j : Jet p} {dx : ℂ_[p]}
    (hx : j.Proxy (x - 1) dx h) (hh : 0 ≤ h) (n : ℕ) :
    j.Proxy (x^n - 1) (n * (x : ℂ_[p])^(n-1) * dx) h := by
  have hx' : j.Proxy x dx 0 := by simpa using (hx.mono hh).add one
  induction n with
  | zero => simpa using (zero (j:=j) (a:=h))
  | succ n ih =>
    have h₁ := ih.mul hx'
    rw [add_zero] at h₁
    convert h₁.add hx using 1
    · ring
    · simp only [PadicComplex.coe_eq, map_sub, map_pow, map_one, Nat.cast_succ, Nat.succ_sub_one]
      cases n with
      | zero => simp
      | succ n => rw [pow_succ, Nat.succ_sub_one]; ring

theorem JBound.peel_one {n : ℕ} (hx : JBound (x^n - 1) m (m-1))
    (hn : VExact p (n : PadicAlgCl p) w) (hw : w ≤ 1)
    (hnear : VBound p (x-1) (m-w)) (hm : w < m) :
    JBound (x-1) (m-w) (m-w-1) := by
  have hunit : VExact p x 0 := by
    simpa using VExact.one.add_of_lt hnear (sub_pos.mpr hm)
  refine ⟨hnear, fun j => ?_⟩
  have hproxy := (j.proxy hnear).pow_sub_one (sub_nonneg.mpr hm.le) n
  have hcoeff := hn.coe.mul (hunit.coe.pow (n-1))
  rw [PadicComplex.coe_eq, map_natCast, mul_zero, add_zero] at hcoeff
  apply hcoeff.cancel_left
  rw [show w + (m-w-1) = m-1 by ring]
  exact (hproxy.der_iff (by linarith)).mp (hx.der j)

theorem JBound.peel {n : ℕ} (hx : JBound (x^n - y^n) m (m-1))
    (hy : JExact y 0 (0-1))
    (hn : VExact p (n : PadicAlgCl p) w) (hw : w ≤ 1)
    (hnear : VBound p (x-y) (m-w)) (hm : w < m) :
    JBound (x-y) (m-w) (m-w-1) := by
  have hne := hy.val.ne
  have hz := hx.div_loss (hy.pow_loss n)
  rw [sub_div, div_self (pow_ne_zero n hne), ← div_pow, mul_zero, sub_zero] at hz
  have hnear' := hnear.div hy.val
  rw [sub_div, div_self hne, sub_zero] at hnear'
  have h := (hz.peel_one hn hw hnear' hm).mul_loss hy.bound
  rwa [sub_mul, div_mul_cancel₀ _ hne, one_mul, add_zero] at h

theorem VExact.two : VExact p (2 : PadicAlgCl p) (if p = 2 then 1 else 0) := by
  simpa only [Nat.cast_ofNat] using VExact.prime (p:=p) Nat.prime_two

theorem VExact.two_le (h : VExact p (2 : PadicAlgCl p) w) : w ≤ 1 := by
  rw [h.unique two]
  split <;> norm_num

theorem JExact.two_of (h : VExact p (2 : PadicAlgCl p) w) :
    JExact (2 : PadicAlgCl p) w (w-1) := by
  have hb := JBound.natCast (p:=p) 2
  rw [Nat.cast_ofNat] at hb
  exact (hb.exact h).mono (sub_nonpos.mpr h.two_le)

private theorem peel_sq_aux (hx : JExact (x^2 - y^2) m (m-1))
    (hy : JExact y 0 (0-1)) (ht : VExact p (2 : PadicAlgCl p) w)
    (hm : w < m) (hm' : w ≤ m-w)
    (hl : ‖x-y‖ ≤ ‖x+y‖) :
    JExact (x-y) (m-w) (m-w-1) ∧ JExact (x+y) w (w-1) := by
  have he : JExact (2*y) w (w-1) := by
    simpa only [add_zero] using (JExact.two_of ht).mul_loss hy
  have eq : x+y - (x-y) = 2*y := by ring
  have hle : ‖2*y‖ ≤ ‖x+y‖ := by
    rw [← eq, sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg, max_eq_left hl]
  have near : VBound p (x-y) (m-w) := by
    apply he.val.cancel_left
    rw [add_sub_cancel]
    apply hx.val.bound.of_norm_le
    rw [sq_sub_sq, norm_mul, norm_mul (x+y)]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have h₁ := hx.bound.peel hy (by simpa using ht) ht.two_le near hm
  have h₂ : JBound (x+y) w (w-1) := by
    rw [← sub_add_cancel (x+y) (x-y), eq]
    exact he.bound.add (h₁.mono hm' (by linarith))
  have h₂v : VExact p (x+y) w := le_antisymm h₂.val (by rwa [← he.val])
  have h₁v := hx.val.div h₂v
  rw [sq_sub_sq, mul_div_cancel_left₀ _ h₂v.ne] at h₁v
  exact ⟨h₁.exact h₁v, h₂.exact h₂v⟩

theorem JExact.peel_sq (hx : JExact (x^2 - y^2) m (m-1))
    (hy : JExact y 0 (0-1)) (ht : VExact p (2 : PadicAlgCl p) w)
    (hm : w < m) (hm' : w ≤ m-w) :
    (JExact (x-y) (m-w) (m-w-1) ∧ JExact (x+y) w (w-1)) ∨
    (JExact (x+y) (m-w) (m-w-1) ∧ JExact (x-y) w (w-1)) := by
  rcases le_total ‖x-y‖ ‖x+y‖ with h|h
  · exact Or.inl (peel_sq_aux hx hy ht hm hm' h)
  · right
    rw [← sub_neg_eq_add, sub_eq_add_neg x y]
    exact peel_sq_aux (by rwa [neg_sq]) hy.neg ht hm hm'
      (by rwa [sub_neg_eq_add, ← sub_eq_add_neg])

theorem JExact.peel_sq_one (hx : JExact (x^2 - 1) m (m-1))
    (ht : VExact p (2 : PadicAlgCl p) w)
    (hm : w < m) (hm' : w ≤ m-w) :
    (JExact (x-1) (m-w) (m-w-1) ∧ JExact (x+1) w (w-1)) ∨
    (JExact (x+1) (m-w) (m-w-1) ∧ JExact (x-1) w (w-1)) :=
  peel_sq (by rwa [one_pow]) (one.mono (by norm_num)) ht hm hm'

end OAI.NumberTheory.Beal
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal

theorem Jet.proxy_nat {p : ℕ} [Fact p.Prime] (j : Jet p) (n : ℕ) : j.Proxy (n : PadicAlgCl p) 0 0 :=
  ⟨(JBound.natCast n).val, by rw [sub_zero]; exact (JBound.natCast n).der j⟩

namespace Cyclic.Shape

variable (s : Shape) (p : ℕ)

theorem wild_nonneg : 0 ≤ s.wild p := by unfold wild; split <;> norm_num

theorem wild_le : s.wild p ≤ 1 := by unfold wild; split <;> norm_num

theorem vd_nonneg : 0 ≤ s.vd p := by
  have := s.wild_nonneg p
  cases s <;> simp [vd] <;> linarith

theorem vd_le : s.vd p ≤ 1 := by
  have := s.wild_le p
  cases s <;> simp [vd] <;> linarith

theorem vf_nonneg (b : Bool) : 0 ≤ s.vf p b := by
  unfold vf
  split_ifs <;> linarith [s.vd_nonneg p]

theorem vf_le (b : Bool) : s.vf p b ≤ s.vd p := by
  unfold vf
  split_ifs <;> linarith [s.vd_nonneg p]

theorem depth_pos (b : Bool) {m : ℝ} (h : s.vd p < m - s.wild p) :
    0 < s.depth p b m := by unfold depth; linarith [s.vf_le p b]

variable [Fact p.Prime]

theorem val_n : VExact p (s.n : PadicAlgCl p) (s.wild p) :=
  VExact.prime s.n_prime

theorem exact_eps (b : Bool) : JExact (ε b : PadicAlgCl p) 0 0 := by
  cases b
  · exact JExact.one.neg
  · exact JExact.one

def vel {K : Type*} [Field K] (w : K) : K := w + s.e

def det {K : Type*} [Field K] (w : K) : K := w + s.vel w

theorem row_zero {K : Type*} [Field K] (w z : K) : s.row w z 0 = 1 - z := rfl

theorem row_one {K : Type*} [Field K] (w z : K) :
    s.row w z 1 = w + s.vel w * z := by simp [row, vel]; ring

variable {s p} {w : PadicAlgCl p}

theorem Root.padicUnit (hw : s.Root w) : VExact p w 0 := by
  have h : VExact p (w ^ s.n) 0 := by
    cases s <;> simp [n] <;> simp [Root, e] at hw
    · rw [show w^2 = -1 by linear_combination hw]
      exact VExact.one.neg
    · rw [show w^3 = 1 by linear_combination (w-1)*hw]
      exact VExact.one
  simpa using h.of_pow s.n_pos.ne'

theorem Root.val_det (hw : s.Root w) : VExact p (s.det w) (s.vd p) := by
  cases s with
  | square =>
    rw [show square.det w = 2*w by simp [det, vel, e, two_mul]]
    have h := VExact.two.mul hw.padicUnit
    rw [add_zero] at h
    exact h
  | hex =>
    have h : VExact p ((hex.det w)^2) (hex.wild p) := by
      have hs : (hex.det w)^2 = -(hex.n : PadicAlgCl p) := by
        simp [Root, det, vel, e, n] at *
        linear_combination 4*hw
      rw [hs]
      exact (hex.val_n p).neg
    simpa [vd] using h.of_pow (by decide)

theorem Root.jet (hw : s.Root w) : JExact w 0 (-s.vd p) := by
  refine ⟨hw.padicUnit, fun j ↦ ?_⟩
  apply hw.val_det.coe.cancel_left
  rw [add_neg_cancel]
  have h₁ := j.proxy hw.padicUnit.bound
  have h₂ := h₁.pow 2
  have h₃ := (j.proxy_nat s.e).mul h₁
  rw [mul_zero] at h₂
  rw [add_zero] at h₃
  have h := (h₂.add h₃).add Jet.Proxy.one
  unfold Root at hw
  rw [hw] at h
  apply ((h.der_iff le_rfl).mp (by rw [j.D_zero]; exact VBound.zero)).congr
  simp [PadicComplex.coe_eq, det, vel]
  ring

theorem Root.jet_vel (hw : s.Root w) : JBound (s.vel w) 0 (-s.vd p) :=
  hw.jet.bound.add ((JBound.natCast s.e).mono le_rfl (neg_nonpos.mpr (s.vd_nonneg p)))

theorem Root.loss (hw : s.Root w) : JExact w 0 (0-1) :=
  hw.jet.mono (by linarith [s.vd_le p])

theorem Root.jet_det (hw : s.Root w) : JExact (s.det w) (s.vd p) (s.vd p - 1) := by
  cases s with
  | square =>
    rw [show square.det w = 2*w by simp [det, vel, e, two_mul]]
    have h := (JExact.two_of VExact.two).mul_loss hw.loss
    rw [add_zero] at h
    exact h
  | hex =>
    apply ((hw.jet.bound.add hw.jet_vel).exact hw.val_det).mono
    simp only [vd]
    linarith [hex.wild_le p]

end Cyclic.Shape
end OAI.NumberTheory.Beal
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Finset

variable {p : ℕ} [Fact p.Prime] {s : Shape} {w z x : PadicAlgCl p} {b : Bool}

theorem Root.rotate_pow (hw : s.Root w) : (w^2) ^ s.n = 1 := by
  cases s <;> simp [n, Root, e] at * <;> grind

private def geom (s : Shape) (z y : PadicAlgCl p) :=
  ∑ j ∈ range s.n, z ^ j * y ^ (s.n - 1 - j)

private theorem sum_geom (hw : s.Root w) (z x : PadicAlgCl p) :
    ∑ i ∈ range s.n, geom s z (x * (w^2)^i) = s.n * z ^ (s.n - 1) := by
  cases s <;> norm_num [geom, n, sum_range_succ, Root, e] at * <;> grind

theorem exact_target (hx : x ^ s.n = ε b) : JExact x 0 (0 - 1) := by
  have h : JExact (x ^ s.n) 0 (0 - 0) := by
    rw [hx, sub_self]
    exact exact_eps p b
  have h' := h.of_pow (s.val_n p)
  rw [zero_div, sub_zero] at h'
  exact h'.mono (by linarith [s.wild_le p])

theorem nearest (hw : s.Root w) (hx : x ^ s.n = ε b)
    {m : ℝ} (hz : JBound (z ^ s.n - ε b) m (m - 1)) (hm : s.wild p < m) :
    ∃ i : ℕ, JBound (z - x * (w^2)^i) (m - s.wild p) (m - s.wild p - 1) := by
  have ht := (exact_eps p b).val.add_of_lt hz.val ((s.wild_nonneg p).trans_lt hm)
  rw [add_sub_cancel] at ht
  have hunit := ht.of_pow s.n_pos.ne'
  rw [zero_div] at hunit
  have hn : (range s.n).Nonempty := ⟨0, mem_range.mpr s.n_pos⟩
  obtain ⟨i, _, hi⟩ := (le_sup'_iff hn).mp
    (hn.norm_sum_le_sup'_norm (fun j ↦ geom s z (x * (w^2)^j)))
  rw [sum_geom hw] at hi
  have hx' : (x * (w^2)^i) ^ s.n = ε b := by
    rw [mul_pow, hx, pow_right_comm, hw.rotate_pow, one_pow, mul_one]
  rw [← hx'] at hz
  refine ⟨i, hz.peel (exact_target hx') (s.val_n p) (s.wild_le p) ?_ hm⟩
  have hv := (s.val_n p).mul (hunit.pow (s.n - 1))
  rw [mul_zero, add_zero] at hv
  apply hv.cancel_left
  rw [add_sub_cancel]
  apply hz.val.of_norm_le
  rw [norm_mul, ← geom_sum₂_mul, norm_mul (∑ _ ∈ _, _)]
  exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal.Cyclic

open Real Spectral MeasureTheory Set

variable {q : ℝ}

theorem psi_freq (F : Flag) (hq : 1 < q) :
    F.psi (freq q hq) = ∫ t in -log q..0,
      min F.w (min (2 * F.c * exp (-t) - F.w) (F.d * exp (-t))) := by
  have hpre : exp ⁻¹' (freq q hq) = Set.Ico (-log q) 0 := by
    ext t
    change (q⁻¹ ≤ exp t ∧ exp t < 1) ↔ -log q ≤ t ∧ t < 0
    rw [← exp_le_exp (x := -log q), ← exp_lt_exp (x := t),
      exp_neg, exp_log (zero_lt_one.trans hq), exp_zero]
  rw [Flag.psi, setIntegral_map (by rw [Band.coe_eq]; exact measurableSet_Ico)
    (by fun_prop) (by fun_prop), hpre, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith [log_pos hq])]
  simp only [div_eq_mul_inv, exp_neg]

private theorem integral_exp_neg (x a b : ℝ) :
    (∫ t in a..b, x * exp (-t)) = x * (exp (-a) - exp (-b)) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg, integral_exp]

private theorem up_to_crossing (a b : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ t ≤ b, g t ≤ f t) (h₂ : ∀ t ≥ b, f t ≤ g t) :
    (∫ t in a..b, g t) ≤ ∫ t in a..b, f t := by
  rcases le_total a b with h | h
  · exact intervalIntegral.integral_mono_on h (hg.intervalIntegrable ..)
      (hf.intervalIntegrable ..) (fun t ht ↦ h₁ t ht.2)
  · rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm b a,
      neg_le_neg_iff]
    exact intervalIntegral.integral_mono_on h (hf.intervalIntegrable ..)
      (hg.intervalIntegrable ..) (fun t ht ↦ h₂ t ht.1)

private theorem integral_min (a : ℝ) {x w : ℝ} (hx : 0 < x) (hw : 0 < w) :
    (log x - log w - a)*w + w - x ≤ ∫ t in a..0, min w (x * exp (-t)) := by
  let b := log x - log w
  have hcross : x * exp (-b) = w := by
    dsimp [b]
    rw [neg_sub, exp_sub, exp_log hx, exp_log hw, mul_div_cancel₀ _ hx.ne']
  let f := fun t ↦ min w (x * exp (-t))
  have hf : Continuous f := by unfold f; fun_prop
  have h₁ := up_to_crossing a b f (fun _ ↦ w) hf continuous_const
    (fun _ ht ↦ le_min le_rfl (hcross.ge.trans (by gcongr))) (fun _ _ ↦ min_le_left ..)
  have h₂ := up_to_crossing 0 b (fun t ↦ x * exp (-t)) f (by fun_prop) hf
    (fun _ _ ↦ min_le_right ..)
    (fun _ ht ↦ le_min ((by gcongr : _ ≤ x * exp (-b)).trans hcross.le) le_rfl)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁
  rw [integral_exp_neg, mul_sub, hcross, neg_zero, exp_zero, mul_one] at h₂
  change (b - a)*w + w - x ≤ ∫ t in a..0, f t
  linear_combination h₁ + h₂ -
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable a 0) (hf.intervalIntegrable 0 b)

theorem Credible.zero {F : Flag} (hq : 1 < q) (σ : ℝ)
    (hw : F.w = 0) (hd : F.d ≤ 0)
    {g : ℝ} (hg : g ≤ F.d) :
    Credible F σ q hq g := by
  have hc := F.c_nonneg
  constructor
  · rw [psi_freq, hw, zero_mul, sub_zero]
    have h (t : ℝ) : min 0 (min (2 * F.c * exp (-t) - 0) (F.d * exp (-t))) =
        F.d * exp (-t) := by
      have hn := mul_nonpos_of_nonpos_of_nonneg hd (exp_pos (-t)).le
      rw [sub_zero, min_eq_right (hn.trans (by positivity)), min_eq_right hn]
    simp_rw [h]
    rw [integral_exp_neg, neg_neg, exp_log (zero_lt_one.trans hq), neg_zero, exp_zero,
      mul_comm F.d]
    exact mul_le_mul_of_nonneg_left hg (by linarith)
  · intro h
    exact (ne_of_gt h hw).elim
  · rw [hw]
    positivity
  · rw [hw, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (hg.trans hd)

private theorem psi_split (F : Flag) (hq : 1 < q) :
    F.psi (freq q hq) = ((∫ t in -log q..0, min F.w (F.d * exp (-t))) +
      ∫ t in -log q..0, min F.w ((2 * F.c - F.d) * exp (-t))) - log q * F.w := by
  have hi (x : ℝ) : IntervalIntegrable (fun t ↦ min F.w (x * exp (-t))) volume (-log q) 0 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [psi_freq, ← intervalIntegral.integral_add (hi _) (hi _),
    show log q * F.w = ∫ _t in -log q..0, F.w by simp,
    ← intervalIntegral.integral_sub ((hi _).add (hi _)) intervalIntegrable_const]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp
  rw [sub_mul]
  have h := mul_le_mul_of_nonneg_right F.d_le (exp_pos (-t)).le
  grind

def chosenW (q σ c d : ℝ) : ℝ :=
  exp (-σ / 2) * sqrt q * sqrt (d * (2*c-d))

theorem chosenW_nonneg (q σ c d : ℝ) : 0 ≤ chosenW q σ c d := by
  unfold chosenW; positivity

theorem Credible.chosen {F : Flag} (hq : 1 < q) {σ : ℝ} (hσ : 0 ≤ σ)
    (hw : F.w = chosenW q σ F.c F.d) (hd : 0 ≤ F.d)
    {g : ℝ} (hg : g ≤ Shape.score q σ F.c F.d) :
    Credible F σ q hq g := by
  have hq' : 0 < q := zero_lt_one.trans hq
  change g ≤ 2 * (chosenW q σ F.c F.d - F.c) / (q - 1) at hg
  rw [← hw, le_div_iff₀' (sub_pos.mpr hq)] at hg
  have hc := F.c_nonneg
  rcases hd.eq_or_lt with hd | hd
  · have hw' : F.w = 0 := by simp [hw, chosenW, ← hd]
    exact Credible.zero hq σ hw' hd.ge (by nlinarith)
  have hd' : 0 < 2 * F.c - F.d := by linarith [F.d_le]
  have hw' : 0 < F.w := by rw [hw]; unfold chosenW; positivity
  have hupper : F.w ≤ sqrt q * exp (-σ / 2) * F.c := by
    rw [hw, chosenW, mul_comm (sqrt q)]
    gcongr
    rw [Real.sqrt_le_left hc]
    nlinarith [sq_nonneg (F.c - F.d)]
  constructor
  · apply hg.trans
    have hlog : log F.w =
        -σ / 2 + log q / 2 + (log F.d + log (2 * F.c - F.d)) / 2 := by
      rw [hw, chosenW, log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_exp, log_sqrt hq'.le,
        log_sqrt (by positivity), log_mul hd.ne' hd'.ne']
    rw [psi_split]
    linear_combination integral_min (-log q) hd hw' + integral_min (-log q) hd' hw' +
      2 * F.w * hlog
  · exact fun _ ↦ hσ
  · exact hupper
  · apply hg.trans
    have hlow : (1 / sqrt q) * F.w ≤ F.c := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      exact hupper.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
        (exp_le_one_iff.mpr (by linarith))) hc)
    linear_combination 2 * hlow

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real

theorem score_scale (q σ c d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    score q σ (t*c) (t*d) = t * score q σ c d := by
  unfold score
  rw [show t*d * (2*(t*c)-t*d) = t^2 * (d * (2*c-d)) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  ring

theorem score_scale_one (q σ d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    score q σ t (t*d) = t * score q σ 1 d := by
  simpa using score_scale q σ 1 d ht

theorem Local.scaled {s : Shape} {p : Nat.Primes} {q : ℝ} {x : PadicAlgCl p.val} {gain : ℝ}
    (short : Bool) {m : ℝ} (t d j : ℝ)
    (h : JBound (x - ε short) m (m - 1))
    (hm : s.vd p.val < m - s.wild p.val)
    (ht : 0 ≤ t) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hc : t ≤ s.depth p.val short m)
    (hd : t*d ≤ s.depth p.val short m - 1)
    (hj : j ≤ score q (s.weightLog short) 1 d)
    (hg : gain ≤ 2 * s.vf p.val short + t * j) :
    Local s p q x gain := by
  apply Local.active short t (t*d) h hm hc hd (by positivity) (mul_le_of_le_one_right ht hd1)
  rw [score_scale_one _ _ _ ht]
  exact hg.trans (by gcongr)

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real Spectral

variable {p : ℕ} [Fact p.Prime]

def bare (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det = 1) : Flag where
  mat := M
  det := hM
  w := 0
  c := 0
  d := 0
  w_nonneg := le_rfl
  c_nonneg := le_rfl
  d_le := le_rfl

theorem log_prime_pos (p : ℕ) [Fact p.Prime] : 0 < log p :=
  log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

private theorem norm_pivot (F : Flag) (z : Fin 2 → PadicAlgCl p)
    (h : ‖F.cross z‖ ≤ ‖F.pivot z‖) :
    max ‖z 0‖ ‖z 1‖ = ‖F.pivot z‖ := by
  have aux (x : PadicAlgCl p) (i : ℤ) : ‖x * i‖ ≤ ‖x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (by simpa [VBound] using (JBound.intCast (p:=p) i).val)
  have hh (i) : ‖z i‖ ≤ ‖F.pivot z‖ := by
    conv_lhs => rw [F.coords z i]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (aux ..) ((aux ..).trans h))
  apply le_antisymm (max_le (hh 0) (hh 1))
  rw [Flag.pivot, sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_neg]
  exact max_le_max (aux ..) (aux ..)

def Witness (s : Shape) {q : ℝ} (hq : 1 < q) (w z : PadicAlgCl p) (g : ℝ) : Prop :=
  s.corr w z ≤ s.vd p * log p ∧
    ∃ F : Flag,
      F.FitsLocal (s.row w z) ∧
      Credible F (s.penalty F) q hq (g * log p - 2 * s.corr w z) ∧
      (0 < F.w → F.cross (s.row w z) ≠ 0) ∧
      (p ≠ s.n → ‖z ^ s.n - 1‖ = 1 → ‖z ^ s.n + 1‖ = 1 →
        g ≤ 0 ∧ (g = 0 → F.Null))

variable {s : Shape} {q : ℝ} {w z : PadicAlgCl p} {g a : ℝ}

theorem corr_eq {t b : ℝ} {F : Flag} (hz : VExact p z t)
    (hp : VExact p (F.pivot (s.row w z)) b)
    (hc : VBound p (F.cross (s.row w z)) b) :
    s.corr w z = (b - min 0 t) * log p := by
  have h := hp.log_eq
  have h' := hz.log_eq
  rw [div_eq_iff (log_prime_pos p).ne'] at h h'
  rw [corr, norm_pivot F _ (hc.trans hp.ge)]
  rcases le_total ‖z‖ 1 with hz' | hz'
  · have ht := hz.bound_iff.mp (by simpa [VBound] using hz' : VBound p z 0)
    rw [max_eq_left hz', min_eq_left ht, log_one]
    linear_combination h
  · have ht := (VExact.one (K := PadicAlgCl p) (p:=p)).bound_iff.mp
      (hz.bound.of_norm_le (by simpa using hz'))
    rw [max_eq_right hz', min_eq_right ht]
    linear_combination h - h'

theorem Witness.zero (hq : 1 < q)
    (hcorr : s.corr w z = a * log p) (ha : a ≤ s.vd p)
    (F : Flag) (hp : F.pivot (s.row w z) ≠ 0)
    (hd : g - 2*a ≤ 0) (hs : JBound (F.slope (s.row w z)) 0 (g - 2*a)) :
    s.Witness hq w z g := by
  have hl := log_prime_pos p
  let F' : Flag := { bare F.mat F.det with
    d := (g - 2*a) * log p
    d_le := mul_nonpos_of_nonpos_of_nonneg hd hl.le }
  refine ⟨by rw [hcorr]; gcongr, F', ⟨hp, ?_⟩, ?_, fun h ↦ (lt_irrefl 0 h).elim, ?_⟩
  · change JBound (F.slope _) (0 / _) ((g - 2*a) * _ / _)
    rwa [zero_div, mul_div_cancel_right₀ _ hl.ne']
  · exact Credible.zero hq _ rfl F'.d_le (by rw [hcorr]; dsimp [F']; exact le_of_eq (by ring))
  · intro hn _ _
    have h : s.vd p = 0 := by cases s <;> simp [vd, wild, hn]
    exact ⟨by linarith, fun hg ↦ ⟨rfl, rfl, mul_eq_zero_of_left (by linarith) _⟩⟩

theorem Witness.mark (hq : 1 < q)
    (hcorr : s.corr w z = a * log p) (ha : a ≤ s.vd p)
    (F : Flag) (hp : F.pivot (s.row w z) ≠ 0)
    (hn : F.cross (s.row w z) ≠ 0) (hσ : 0 ≤ s.penalty F)
    {c d : ℝ} (hd : 0 ≤ d) (hc : d ≤ c)
    (hs : JBound (F.slope (s.row w z)) c d)
    (hg : g ≤ 2*a + score q (s.penalty F) c d)
    (b : Bool) (hclose : ‖z ^ s.n - ε b‖ < 1) :
    s.Witness hq w z g := by
  have hl := log_prime_pos p
  let F' : Flag := { F with
    c := log p * c
    d := log p * d
    w := chosenW q (s.penalty F) (log p * c) (log p * d)
    w_nonneg := chosenW_nonneg ..
    c_nonneg := mul_nonneg hl.le (hd.trans hc)
    d_le := by gcongr }
  refine ⟨by rw [hcorr]; gcongr, F', ⟨hp, ?_⟩, ?_, fun _ ↦ hn, ?_⟩
  · change JBound (F.slope _) (_ * c / _) (_ * d / _)
    rwa [mul_div_cancel_left₀ _ hl.ne', mul_div_cancel_left₀ _ hl.ne']
  · apply Credible.chosen hq hσ rfl (mul_nonneg hl.le hd)
    change _ ≤ score q (s.penalty F) (log p * c) (log p * d)
    rw [hcorr, score_scale _ _ _ _ hl.le]
    linear_combination (log p) * hg
  · intro _ h₁ h₂
    exact (hclose.ne (by cases b <;> simpa [ε])).elim

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real Spectral

variable {p : ℕ} [Fact p.Prime]

structure Content (M : PadicAlgCl p) (r δ : ℝ) : Prop where
  jet : JExact M r (2*r - δ - 1)
  sq : JExact (M^2) (2*r) (2*r - 1)

theorem Content.of_loss {M : PadicAlgCl p} {r δ : ℝ}
    (h : JExact M r (r - 1)) (hr : r ≤ δ) : Content M r δ := by
  refine ⟨h.mono (by linarith), ?_⟩
  exact_mod_cast h.pow_loss 2

theorem Content.rotate {M w : PadicAlgCl p} {r δ : ℝ}
    (h : Content M r δ) (hw : JExact w 0 (0 - 1)) (hr : r ≤ δ) :
    Content (w*M) r δ := by
  constructor
  · have hm := hw.mul h.jet
    rw [zero_add] at hm
    exact hm.mono (le_min (by linarith) (by linarith))
  · rw [mul_pow]
    simpa only [mul_zero, zero_add] using (hw.pow_loss 2).mul_loss h.sq

structure TargetRow (s : Shape) (w x : PadicAlgCl p) (b : Bool)
    (F : Flag) (M : PadicAlgCl p) : Prop where
  pow : x ^ s.n = ε b
  penalty : s.penalty F = s.weightLog b
  left : 1 - x = M * F.α 0
  right : w + s.vel w * x = M * F.α 1
  content : Content M (s.vf p b) (s.vd p)

def HasTarget (s : Shape) (w x : PadicAlgCl p) (b : Bool) : Prop :=
  ∃ F M, s.TargetRow w x b F M

variable {s : Shape} {w x : PadicAlgCl p} {b : Bool}

theorem HasTarget.step (h : s.HasTarget w x b) (hw : s.Root w) :
    s.HasTarget w (x * w^2) b := by
  obtain ⟨F, M, h⟩ := h
  let F' := bare (F.mat * !![-(s.e : ℤ), 1; -1, 0]) (by rw [Matrix.det_mul, F.det]; simp [Matrix.det_fin_two])
  have ha : F'.α 0 = F.α 0 * -s.e - F.α 1 := by
    simp [F', Flag.α, bare, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hb : F'.α 1 = F.α 0 := by
    simp [F', Flag.α, bare, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨F', w*M, ?_, ?_, ?_, ?_, h.content.rotate hw.loss (s.vf_le p b)⟩
  · rw [mul_pow, h.pow, hw.rotate_pow, mul_one]
  · rw [← h.penalty]
    simp only [penalty, ha, hb]
    push_cast
    ring_nf
  · rw [ha]
    push_cast
    have hr := h.right
    unfold vel at hr
    unfold Root at hw
    linear_combination hw - w * (s.e : PadicAlgCl p) * h.left - w * hr
  · rw [hb]
    unfold vel
    unfold Root at hw
    linear_combination w * h.left + x*w * hw

theorem HasTarget.rotate (h : s.HasTarget w x b) (hw : s.Root w) (i : ℕ) :
    s.HasTarget w (x * (w^2)^i) b := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ, ← mul_assoc]
    exact ih.step hw

private theorem log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4:ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num), two_mul]

private theorem short (hw : s.Root w) : s.HasTarget w 1 true := by
  refine ⟨bare !![0, 1; -1, 0] (by simp [Matrix.det_fin_two]), s.det w,
    by rw [one_pow]; rfl, ?_, ?_, ?_, Content.of_loss hw.jet_det le_rfl⟩
  · cases s <;> norm_num [penalty, Flag.α, bare, weightLog, delta, e]
    rw [log_div (by norm_num) (by norm_num), log_four_eq, log_sqrt (by norm_num)]
    ring
  · simp [Flag.α, bare]
  · simp [Flag.α, bare, det]

private theorem long_hex (w : PadicAlgCl p) : hex.HasTarget w (-1) false := by
  refine ⟨bare !![2, -1; 1, 0] (by simp [Matrix.det_fin_two]), 1,
    by norm_num [n, ε], ?_, ?_, ?_,
    Content.of_loss (JExact.one.mono (by show (0:ℝ) - 1 ≤ 0; norm_num)) (hex.vd_nonneg p)⟩
  · norm_num [penalty, Flag.α, bare, weightLog, delta, e]
    rw [show (12:ℝ) = 4*3 by norm_num, log_mul (by norm_num) (by norm_num), log_four_eq,
      log_sqrt (by norm_num)]
    ring
  · norm_num [Flag.α, bare]
  · simp [Flag.α, bare, vel, e]

private theorem long_square (hw : square.Root w) : square.HasTarget w w false := by
  have hh := hw
  simp [Root, e] at hh
  refine ⟨bare !![1, -1; 0, 1] (by simp [Matrix.det_fin_two]), 1 - w,
    by simp [n, ε]; linear_combination hh, ?_, ?_, ?_, ?_⟩
  · norm_num [penalty, Flag.α, bare, weightLog, delta, e]
  · simp [Flag.α, bare]
  · simp [Flag.α, bare, vel, e]
    linear_combination hh
  · have hs : JExact ((1-w)^2) (square.vd p) (square.vd p - 1) := by
      have hi : (1-w)^2 = -(square.det w) := by
        simp [det, vel, e]; linear_combination hh
      rw [hi]
      exact hw.jet_det.neg
    change Content _ (square.vd p / 2) _
    constructor
    · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), sub_self]
      apply (((JExact.one.mono (by norm_num)).bound).sub hw.loss.bound).exact
      simpa using hs.val.of_pow (by decide)
    · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact hs

theorem exists_target (hw : s.Root w) (b : Bool) : ∃ x, s.HasTarget w x b := by
  cases b
  · cases s
    · exact ⟨_, long_square hw⟩
    · exact ⟨_, long_hex w⟩
  · exact ⟨_, short hw⟩

theorem exists_near_target {z : PadicAlgCl p} (hw : s.Root w)
    {m : ℝ} (hz : JBound (z ^ s.n - ε b) m (m - 1)) (hm : s.wild p < m) :
    ∃ x F M, s.TargetRow w x b F M ∧
      JBound (z - x) (m - s.wild p) (m - s.wild p - 1) := by
  obtain ⟨x, hx⟩ := exists_target hw b
  have hp : x ^ s.n = ε b := by obtain ⟨_, _, ht⟩ := hx; exact ht.pow
  obtain ⟨i, hi⟩ := nearest hw hp hz hm
  obtain ⟨F, M, ht⟩ := hx.rotate hw i
  exact ⟨_, F, M, ht, hi⟩

theorem weightLog_nonneg (s : Shape) (b : Bool) : 0 ≤ s.weightLog b := by
  cases s <;> cases b <;> simp only [weightLog] <;>
    first | exact le_rfl | exact div_nonneg (log_nonneg (by norm_num)) (by norm_num)

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime]

theorem JBound.of_wronskian {x y : PadicAlgCl p} {b d : ℝ}
    (hx : VExact p x b) (hy : VBound p y b)
    (hd : d ≤ 0)
    (h : ∀ j : Jet p, VBound p (x * j.D y - y * j.D x) (2*b+d)) :
    JBound (y / x) 0 d := by
  rw [div_eq_mul_inv]
  refine ⟨by simpa using hy.mul hx.inv.bound, fun j ↦ ?_⟩
  have hh := (j.proxy hy).mul ((j.proxy hx.bound).inv hx)
  rw [add_neg_cancel] at hh
  rw [hh.der_iff hd]
  have hf := (hx.coe.inv.pow 2).bound.mul (h j)
  rw [Nat.cast_ofNat, mul_neg, neg_add_cancel_left] at hf
  apply hf.congr
  simp only [PadicComplex.coe_eq, map_inv₀]
  have hne := hx.coe.ne
  rw [PadicComplex.coe_eq] at hne
  field_simp
  ring

namespace Cyclic.Shape

open Spectral

variable {s : Shape} {w z : PadicAlgCl p} {t D g : ℝ}

private theorem wronskian (hw : s.Root w)
    (hz : JExact z t (t - D))
    (hg : g ≤ -s.vd p) (hg' : g ≤ s.vd p - D + |t|)
    (j : Jet p) :
    VBound p (s.row w z 0 * j.D (s.row w z 1) -
      s.row w z 1 * j.D (s.row w z 0)) (2 * min 0 t + g) := by
  rw [row_zero, row_one]
  have hn := s.vd_nonneg p
  have hmin := min_le_left 0 t
  have hmin' := min_le_right 0 t
  have hwlock : j.Proxy w 0 (-s.vd p) :=
    ⟨hw.jet.bound.der_val, by rw [sub_zero]; exact hw.jet.der j⟩
  have hvlock : j.Proxy (s.vel w) 0 (-s.vd p) :=
    ⟨hw.jet_vel.der_val, by rw [sub_zero]; exact hw.jet_vel.der j⟩
  have hz' := j.proxy hz.val.bound
  have hx := (Jet.Proxy.one.mono hmin).sub (hz'.mono hmin')
  have hy := (hwlock.mono (show -s.vd p + min 0 t ≤ _ by linarith)).add
    (hvlock.mul (hz'.mono hmin'))
  have herr := (hx.val.coe.mul hy.err).sub_min (hy.val.coe.mul hx.err)
  have hmain := hw.val_det.coe.bound.mul (hz.der j)
  apply ((herr.mono (show 2 * min 0 t + g ≤ _ from le_min (by linarith) (by linarith))).add
    (hmain.mono ?_)).congr
  · simp only [det, PadicComplex.coe_eq, map_sub, map_add, map_mul, map_one]
    ring
  · rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at hg'
      linarith
    · rw [abs_of_nonpos h] at hg'
      linarith

private theorem row_depth (hw : s.Root w) (hz : VExact p z t) (hne : z ^ s.n ≠ 1) :
    ∃ b : ℝ, min 0 t ≤ b ∧ b - min 0 t ≤ s.vd p ∧
      VBound p (s.row w z 0) b ∧ VBound p (s.row w z 1) b ∧
      (VExact p (s.row w z 0) b ∨ VExact p (s.row w z 1) b) := by
  rw [row_zero, row_one]
  have hw' := hw.jet.val.bound
  have hv := hw.jet_vel.val
  have h₀ := VExact.one.bound.sub_min hz.bound
  have h₁ := hw'.add_min (hv.mul hz.bound)
  rw [zero_add] at h₁
  have hx : 1 - z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hne)
  obtain ⟨b, hb, hb₀, hb₁, he⟩ : ∃ b, min 0 t ≤ b ∧
      VBound p (1-z) b ∧ VBound p (w + s.vel w * z) b ∧
      (VExact p (1-z) b ∨ VExact p (w + s.vel w * z) b) := by
    rcases le_total ‖w + s.vel w * z‖ ‖1-z‖ with h | h
    · obtain ⟨b, hb⟩ := VExact.exists (p:=p) hx
      exact ⟨b, hb.bound_iff.mp h₀, hb.bound, hb.bound.of_norm_le h, Or.inl hb⟩
    · obtain ⟨b, hb⟩ := VExact.exists (p:=p)
        (norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le h))
      exact ⟨b, hb.bound_iff.mp h₁, hb.bound.of_norm_le h, hb.bound, Or.inr hb⟩
  refine ⟨b, hb, ?_, hb₀, hb₁, he⟩
  rw [sub_le_iff_le_add, add_min, add_zero, le_min_iff]
  constructor
  · rw [← hw.val_det.bound_iff]
    have h := hv.mul hb₀
    rw [zero_add] at h
    exact (hb₁.add h).congr (by unfold det; ring)
  · rw [← (hw.val_det.mul hz).bound_iff]
    have h := hw'.mul hb₀
    rw [zero_add] at h
    exact (hb₁.sub h).congr (by unfold det; ring)

private theorem inactive_aux {q : ℝ} (hq : 1 < q) (hw : s.Root w)
    (hz : JExact z t (t - D)) (hne : z ^ s.n ≠ 1)
    (hg : g ≤ -s.vd p) (hg' : g ≤ s.vd p - D + |t|) :
    s.Witness hq w z g := by
  obtain ⟨b, blo, bhi, hx, hy, he⟩ := row_depth hw hz.val hne
  have hd : g - 2*(b - min 0 t) ≤ 0 := by linarith [s.vd_nonneg p]
  have h (j : Jet p) := (wronskian hw hz hg hg' j).mono
    (show 2*b + (g - 2*(b - min 0 t)) ≤ _ by linarith)
  rcases he with he | he
  · let F := bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
    have hp : F.pivot (s.row w z) = s.row w z 0 := by simp [F, bare, Flag.pivot, Flag.β]
    have hc : F.cross (s.row w z) = s.row w z 1 := by simp [F, bare, Flag.cross, Flag.α]
    have he' : VExact p (F.pivot (s.row w z)) b := by rwa [hp]
    apply Witness.zero hq (corr_eq hz.val he' (by rwa [hc])) bhi F he'.ne hd
    rw [Flag.slope, hc, hp]
    exact JBound.of_wronskian he hy hd h
  · let F := bare !![0, 1; -1, 0] (by simp [Matrix.det_fin_two])
    have hp : F.pivot (s.row w z) = s.row w z 1 := by simp [F, bare, Flag.pivot, Flag.β]
    have hc : F.cross (s.row w z) = -(s.row w z 0) := by simp [F, bare, Flag.cross, Flag.α]
    have he' : VExact p (F.pivot (s.row w z)) b := by rwa [hp]
    apply Witness.zero hq (corr_eq hz.val he' (by rw [hc]; exact hx.neg)) bhi F he'.ne hd
    rw [Flag.slope, hc, hp, neg_div]
    exact (JBound.of_wronskian he hx hd (fun j ↦ by simpa using (h j).neg)).neg

theorem witness_inactive {q m : ℝ} (hq : 1 < q) (hw : s.Root w) (hne : z ^ s.n ≠ 1)
    (hz : JExact (z ^ s.n) m (m - D))
    (hg : g ≤ min (-s.vd p) (s.vd p - s.wild p - D + |m| / s.n)) :
    s.Witness hq w z g := by
  have h := hz.of_pow (s.val_n p)
  rw [sub_sub] at h
  obtain ⟨hg, hg'⟩ := le_min_iff.mp hg
  apply inactive_aux hq hw h hne hg
  rw [abs_div, Nat.abs_cast]
  linarith

end Cyclic.Shape
end OAI.NumberTheory.Beal
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal.Cyclic

namespace Shape

open Real Spectral

variable {p : ℕ} [Fact p.Prime] {s : Shape} {b : Bool}
  {w x z M : PadicAlgCl p} {F : Flag}

namespace TargetRow

theorem cross_eq (h : s.TargetRow w x b F M) (z : PadicAlgCl p) :
    M * F.cross (s.row w z) = s.det w * (z - x) := by
  rw [Flag.cross, row_zero, row_one, det, mul_sub, ← mul_assoc, ← mul_assoc M,
    ← h.left, ← h.right]
  ring

theorem pivot_err (h : s.TargetRow w x b F M) (hw : s.Root w)
    {t : ℝ} (hz : JBound (z - x) t (t - 1)) :
    JBound (F.pivot (s.row w z) - M) t (t - 1) := by
  have he : F.pivot (s.row w z) - M =
      (z - x) * (-(F.β 1 : PadicAlgCl p) - s.vel w * F.β 0) := by
    rw [Flag.pivot, row_zero, row_one]
    linear_combination (F.β 1 : PadicAlgCl p)*h.left - (F.β 0 : PadicAlgCl p)*h.right +
      M * F.det_cast (R := PadicAlgCl p)
  have hi (i) : JBound (F.β i : PadicAlgCl p) 0 (0 - 1) :=
    (JBound.intCast _).mono le_rfl (by norm_num)
  have hv : JBound (s.vel w) 0 (0 - 1) :=
    hw.jet_vel.mono le_rfl (by linarith [s.vd_le p])
  have hr := hv.mul_loss (hi 0)
  rw [add_zero] at hr
  rw [he]
  simpa only [add_zero] using hz.mul_loss ((hi 1).neg.sub hr)

private theorem denom {P : PadicAlgCl p} {t r δ : ℝ}
    (h : Content M r δ) (he : JBound (P - M) t (t - 1)) (hr : r ≤ δ) (ht : δ < t) :
    JExact (M * P) (2*r) (2*r - 1) := by
  rw [show M * P = M^2 + M * (P - M) by ring]
  exact (h.sq.add_of_lt (h.jet.bound.mul he) (by linarith)).mono
    (le_min le_rfl (le_min (by linarith) (by linarith)))

theorem slope (h : s.TargetRow w x b F M) (hw : s.Root w)
    {m : ℝ} (hz : JBound (z - x) (m - s.wild p) (m - s.wild p - 1))
    (ht : s.vd p < m - s.wild p) :
    JBound (F.slope (s.row w z)) (s.depth p b m) (s.depth p b m - 1) := by
  have hd := denom h.content (h.pivot_err hw hz) (s.vf_le p b) ht
  rw [Flag.slope, ← mul_div_mul_left _ _ h.content.jet.val.ne, h.cross_eq, mul_comm (s.det w)]
  exact (hz.mul_loss hw.jet_det.bound).div_loss hd

end TargetRow

private theorem active_slope (hw : s.Root w)
    {m : ℝ} (hz : JBound (z ^ s.n - ε b) m (m - 1))
    (ht : s.vd p < m - s.wild p) (hne : z ^ s.n ≠ ε b) :
    s.corr w z = s.vf p b * log p ∧ ‖z ^ s.n - ε b‖ < 1 ∧
    ∃ F : Flag, s.penalty F = s.weightLog b ∧
      F.pivot (s.row w z) ≠ 0 ∧ F.cross (s.row w z) ≠ 0 ∧
      JBound (F.slope (s.row w z)) (s.depth p b m) (s.depth p b m - 1) := by
  have ht' := (s.vd_nonneg p).trans_lt ht
  obtain ⟨x', F', M', h, hx⟩ := exists_near_target hw hz (sub_pos.mp ht')
  have hs := h.slope hw hx ht
  have hp := h.content.jet.val.add_of_lt (h.pivot_err hw hx).val ((s.vf_le p b).trans_lt ht)
  have hu := (exact_target h.pow).val.add_of_lt hx.val ht'
  rw [add_sub_cancel] at hp hu
  refine ⟨?_, ?_, F', h.penalty, hp.ne, ?_, hs⟩
  · have hc := (hs.val.mono (s.depth_pos p b ht).le).mul hp.bound
    rw [Flag.slope, div_mul_cancel₀ _ hp.ne, zero_add] at hc
    simpa using corr_eq hu hp hc
  · simpa using VExact.one.norm_lt hz.val (by linarith [s.wild_nonneg p])
  · intro he
    have he' := h.cross_eq z
    rw [he, mul_zero] at he'
    exact (mul_ne_zero hw.val_det.ne (sub_ne_zero.mpr (by rintro rfl; exact hne h.pow))) he'.symm

end Shape

open Shape

theorem localBridge : LocalBridge := by
  intro s p q hq w z t g hw he _ h₁ h₂ h
  subst t
  change s.Witness hq w z g
  have hn (b : Bool) : z ^ s.n ≠ ε b := by cases b <;> assumption
  cases h with
  | inactive hz _ hg => exact witness_inactive hq hw h₁ hz hg
  | active b c d hz ht hc hd hd₀ hdc hg =>
    obtain ⟨hcorr, hcl, F, hσ, hp, hne, hs⟩ := active_slope hw hz ht (hn b)
    rw [← hσ] at hg
    exact Witness.mark hq hcorr (s.vf_le p.val b) F hp hne
      (hσ.ge.trans' (s.weightLog_nonneg b)) hd₀ hdc (hs.mono hc hd) hg b hcl
  | light b hz ht hg =>
    obtain ⟨hcorr, _, F, _, hp, _, hs⟩ := active_slope hw hz ht (hn b)
    rw [← sub_le_iff_le_add', le_min_iff] at hg
    exact Witness.zero hq hcorr (s.vf_le p.val b) F hp hg.1
      (hs.mono (s.depth_pos p.val b ht).le hg.2)

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
section
section
namespace OAI.NumberTheory.Beal.Cyclic

open Real Function

structure HasPrimeSum (f : Nat.Primes → ℝ) (x : ℝ) : Prop where
  fin : f.HasFiniteSupport
  eq : primeSum f = x

namespace HasPrimeSum

variable {f g : Nat.Primes → ℝ} {x y : ℝ}

lemma congr (h : HasPrimeSum f x) (eq : ∀ p, f p = g p) : HasPrimeSum g x :=
  funext eq ▸ h

lemma zero : HasPrimeSum (fun _ => 0) 0 :=
  ⟨hasFiniteSupport_zero, by simp [primeSum]⟩

lemma add (h : HasPrimeSum f x) (k : HasPrimeSum g y) :
    HasPrimeSum (fun p => f p + g p) (x + y) := by
  refine ⟨h.fin.add k.fin, ?_⟩
  rw [← h.eq, ← k.eq]
  simp only [primeSum, add_mul]
  exact finsum_add_distrib (h.fin.mul_left _) (k.fin.mul_left _)

lemma neg (h : HasPrimeSum f x) : HasPrimeSum (fun p => -f p) (-x) := by
  refine ⟨h.fin.neg, ?_⟩
  rw [← h.eq]
  simp only [primeSum, neg_mul, finsum_neg_distrib]

lemma sub (h : HasPrimeSum f x) (k : HasPrimeSum g y) :
    HasPrimeSum (fun p => f p - g p) (x - y) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma const_mul (r : ℝ) (h : HasPrimeSum f x) :
    HasPrimeSum (fun p => r * f p) (r * x) := by
  refine ⟨h.fin.mul_right (fun _ => r), ?_⟩
  rw [← h.eq]
  simp only [primeSum, mul_assoc, ← mul_finsum]

lemma div_const (h : HasPrimeSum f x) (r : ℝ) :
    HasPrimeSum (fun p => f p / r) (x / r) := by
  simpa only [div_eq_inv_mul] using h.const_mul r⁻¹

lemma factorization (n : ℕ) :
    HasPrimeSum (fun p => (n.factorization p.val : ℝ)) (log n) := by
  constructor
  · exact (n.factorization.hasFiniteSupport.comp (g := fun a : ℕ => (a : ℝ)) (by simp))
      |>.comp_of_injective (g := fun p : Nat.Primes => p.val) Subtype.val_injective
  · rw [log_nat_eq_sum_factorization]
    refine (finsum_subtype_eq_finsum_cond (f := fun p => (n.factorization p : ℝ) * log p)
      Nat.Prime).trans (finsum_cond_eq_sum_of_cond_iff _ ?_)
    intro p hp
    have ne : n.factorization p ≠ 0 := by intro h; simp [h] at hp
    exact iff_of_true (by by_contra h; exact ne (Nat.factorization_eq_zero_of_not_prime n h))
      (Finsupp.mem_support_iff.mpr ne)

lemma single {p : ℕ} (hp : p.Prime) (x : ℝ) :
    HasPrimeSum (fun q => if q.val = p then x else 0) (x * log p) := by
  let r : Nat.Primes := ⟨p, hp⟩
  have ne (q : Nat.Primes) (h : q ≠ r) : q.val ≠ p := fun e => h (Subtype.ext e)
  constructor
  · refine (Set.finite_singleton r).subset ?_
    intro q h
    by_contra e
    exact h (if_neg (ne q (by simpa using e)))
  · rw [primeSum, finsum_eq_single _ r]
    · simp [r]
    · exact fun q h => by simp [ne q h]

lemma one {p : ℕ} (hp : p.Prime) :
    HasPrimeSum (fun q => if q.val = p then 1 else 0) (log p) := by
  simpa only [one_mul] using single hp 1

lemma two : HasPrimeSum (fun q => if q.val = 2 then 1 else 0) (log 2) := by
  simpa only [Nat.cast_ofNat] using one Nat.prime_two

lemma three : HasPrimeSum (fun q => if q.val = 3 then 1 else 0) (log 3) := by
  simpa only [Nat.cast_ofNat] using one Nat.prime_three

end HasPrimeSum

variable {p : ℕ} [hp : Fact p.Prime] {x : PadicAlgCl p} {c d : ℝ}

lemma _root_.OAI.NumberTheory.Beal.VExact.padVal (h : VExact p x c) : padVal x = c := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  rw [Cyclic.padVal, h, log_rpow (by linarith), neg_mul, neg_neg,
      mul_div_cancel_right₀ _ (log_pos hp').ne']

lemma _root_.OAI.NumberTheory.Beal.JExact.padVal (h : JExact x c d) : padVal x = c := h.val.padVal

lemma vExact_padVal (hx : x ≠ 0) : VExact p x (padVal x) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  rw [VExact, padVal, neg_div, neg_neg, rpow_def_of_pos (by linarith),
    mul_div_cancel₀ _ (log_pos hp').ne', exp_log (norm_pos_iff.mpr hx)]

end OAI.NumberTheory.Beal.Cyclic
end
end
end


namespace Suranyi
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Real

private noncomputable def w_two (p : Nat.Primes) : ℝ := if p.val = 2 then 1 else 0
private noncomputable def cap_two (p : Nat.Primes) : ℝ := 2 / 3 * w_two p

private lemma v_two (p : Nat.Primes) : VExact p.val ((2 : ℕ) : PadicAlgCl p.val) (w_two p) :=
  VExact.prime Nat.prime_two

private lemma w_two_bounds (p : Nat.Primes) : 0 ≤ w_two p ∧ w_two p ≤ 1 := by
  unfold w_two; split <;> norm_num

private lemma scoreCert {z c d u : ℝ} (hz : 0 < z) (h : 0 ≤ d * (2*c-d))
    (hu : 0 ≤ c + u * (361/100-1) / 2)
    (hn : (c + u * (361/100-1) / 2) ^ 8 * z ≤ (361/100 * (d * (2*c-d))) ^ 4) :
    u ≤ Shape.score (361/100) (Real.log z / 4) c d := by
  have h8 : Real.exp (-(Real.log z / 4) / 2) ^ 8 = z⁻¹ := by
    rw [← Real.exp_nat_mul, show (↑(8 : ℕ) : ℝ) * (-(Real.log z / 4) / 2) = -Real.log z by norm_num; ring,
      Real.exp_neg, Real.exp_log hz]
  have ht : c + u * (361/100-1) / 2 ≤
      Real.exp (-(Real.log z / 4) / 2) * Real.sqrt (361/100) * Real.sqrt (d * (2*c-d)) := by
    apply (pow_le_pow_iff_left₀ hu (by positivity) (by decide : (8 : ℕ) ≠ 0)).mp
    rw [mul_pow, mul_pow, h8, show (8 : ℕ) = 2 * 4 by decide,
      pow_mul (Real.sqrt _), pow_mul (Real.sqrt _), Real.sq_sqrt (by norm_num), Real.sq_sqrt h,
      mul_assoc, ← mul_pow, ← div_eq_inv_mul, le_div_iff₀ hz]
    exact hn
  unfold Shape.score
  rw [le_div_iff₀ (by norm_num)]
  linarith

set_option maxHeartbeats 2400000 in
private lemma score_low_short (m : ℕ) (hm3 : 3 ≤ m) (hm26 : m ≤ 26) :
    0.31718 * (m : ℝ) - SuranyiAsymptotic.lowDeficitT m ≤
      Shape.score (361 / 100) (Shape.hex.weightLog true) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1) := by
  interval_cases m <;>
    simp only [SuranyiAsymptotic.lowDeficitT, SuranyiAsymptotic.lowDeficitTQ,
      Shape.weightLog] <;>
    apply scoreCert <;> norm_num

set_option maxHeartbeats 2400000 in
private lemma score_low_long (m : ℕ) (hm3 : 3 ≤ m) (hm26 : m ≤ 26) :
    0.14899 * (m : ℝ) - SuranyiAsymptotic.lowDeficitF m ≤
      Shape.score (361 / 100) (Shape.hex.weightLog false) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1) := by
  interval_cases m <;>
    simp only [SuranyiAsymptotic.lowDeficitF, SuranyiAsymptotic.lowDeficitFQ,
      Shape.weightLog] <;>
    apply scoreCert <;> norm_num

private lemma score_27_short :
    2 * (0.31718 : ℝ) ≤ Shape.score (361 / 100) (Shape.hex.weightLog true) 1 (1 - 2 / 27) := by
  simp only [Shape.weightLog]; apply scoreCert <;> norm_num

private lemma score_27_long :
    2 * (0.14899 : ℝ) ≤ Shape.score (361 / 100) (Shape.hex.weightLog false) 1 (1 - 2 / 27) := by
  simp only [Shape.weightLog]; apply scoreCert <;> norm_num

private lemma score_p3_mid_short :
    (0.614 : ℝ) ≤ Shape.score (361 / 100) (Shape.hex.weightLog true) 1 (9 / 11) := by
  simp only [Shape.weightLog]; apply scoreCert <;> norm_num

private lemma score_p3_mid_long :
    (0.283 : ℝ) ≤ Shape.score (361 / 100) (Shape.hex.weightLog false) 1 (9 / 11) := by
  simp only [Shape.weightLog]; apply scoreCert <;> norm_num

private lemma local_piecewise_active {p : Nat.Primes} {s : Bool} {m : ℕ} {r t : PadicAlgCl p.val}
    (hp3 : p.val ≠ 3) (hm : 1 ≤ m)
    (h : JBound (r / t - Shape.ε s) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1))
    (hr : VExact p.val r 0) (ht : VExact p.val t 0) :
    Shape.Local Shape.hex p (361 / 100) (r / t)
      ((if s then (0.31718 : ℝ) else 0.14899) * m -
        (if s then SuranyiAsymptotic.lowDeficitT m else SuranyiAsymptotic.lowDeficitF m)) ∧
    Shape.hex.padMin r t ≤ cap_two p := by
  rw [Shape.padMin, hr.padVal, ht.padVal, min_self, mul_zero]
  refine ⟨?_, mul_nonneg (by norm_num) (w_two_bounds p).1⟩
  have hwild : Shape.hex.wild p.val = 0 := by simp [Shape.wild, Shape.n, hp3]
  have hvd : Shape.hex.vd p.val = 0 := by simp [Shape.vd, hwild]
  have hvf : Shape.hex.vf p.val s = 0 := by cases s <;> simp [Shape.vf, hvd]
  have hdepth : Shape.hex.depth p.val s ((m : ℝ) / 2) = (m : ℝ) / 2 := by
    simp [Shape.depth, hwild, hvd, hvf]
  have ha : Shape.hex.vd p.val < (m : ℝ) / 2 - Shape.hex.wild p.val := by
    rw [hvd, hwild, sub_zero]; positivity
  by_cases hm2 : m ≤ 2
  · refine .light s h ha ?_
    rw [hvf, hdepth, mul_zero, zero_add]
    interval_cases m <;> cases s <;>
      simp [SuranyiAsymptotic.lowDeficitT, SuranyiAsymptotic.lowDeficitTQ,
        SuranyiAsymptotic.lowDeficitF, SuranyiAsymptotic.lowDeficitFQ] <;> norm_num
  · push Not at hm2
    by_cases hm26 : m ≤ 26
    · have hd1 : (m : ℝ) / 2 - 1 ≤ Shape.hex.depth p.val s ((m : ℝ) / 2) - 1 := by rw [hdepth]
      have hd0 : (0 : ℝ) ≤ (m : ℝ) / 2 - 1 := by
        have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm2
        linarith
      refine .active s ((m : ℝ) / 2) ((m : ℝ) / 2 - 1) h ha hdepth.symm.le hd1 hd0 (by linarith) ?_
      rw [hvf, mul_zero, zero_add]
      cases s
      · simpa using score_low_long m (by omega) hm26
      · simpa using score_low_short m (by omega) hm26
    · push Not at hm26
      have hm27 : 27 ≤ m := by omega
      let d : ℝ := 1 - 2 / 27
      have hd0 : 0 ≤ d := by norm_num [d]
      have hd1 : d ≤ 1 := by norm_num [d]
      have hsc : 2 * (if s then (0.31718 : ℝ) else 0.14899) ≤
          Shape.score (361 / 100) (Shape.hex.weightLog s) 1 d := by
        cases s
        · simpa [d] using score_27_long
        · simpa [d] using score_27_short
      have hsc' : (if s then (0.31718 : ℝ) else 0.14899) * m ≤
          Shape.score (361 / 100) (Shape.hex.weightLog s) ((m : ℝ) / 2) (((m : ℝ) / 2) * d) := by
        rw [Shape.score_scale_one _ _ _ (by positivity)]
        calc (if s then (0.31718 : ℝ) else 0.14899) * m
            = ((m : ℝ) / 2) * (2 * (if s then (0.31718 : ℝ) else 0.14899)) := by ring
          _ ≤ ((m : ℝ) / 2) * Shape.score (361 / 100) (Shape.hex.weightLog s) 1 d := by
            gcongr
      have hld : (if s then SuranyiAsymptotic.lowDeficitT m else SuranyiAsymptotic.lowDeficitF m) = 0 := by
        cases s
        · exact SuranyiAsymptotic.lowDeficitF_of_ge hm27
        · exact SuranyiAsymptotic.lowDeficitT_of_ge hm27
      rw [hld, sub_zero]
      refine .active s ((m : ℝ) / 2) (((m : ℝ) / 2) * d) h ha hdepth.symm.le ?_
        (by positivity) (mul_le_of_le_one_right (by positivity) hd1) ?_
      · rw [hdepth]
        have : (27 : ℝ) ≤ m := by exact_mod_cast hm27
        dsimp [d]; linarith
      · rw [hvf, mul_zero, zero_add]; exact hsc'

private lemma local_piecewise_p3_mid {p : Nat.Primes} {s : Bool} {m : ℕ} {r t : PadicAlgCl p.val}
    (hp3 : p.val = 3) (hm1 : 11 ≤ m) (hm2 : m ≤ 26)
    (h : JBound (r / t - Shape.ε s) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1))
    (hr : VExact p.val r 0) (ht : VExact p.val t 0) :
    Shape.Local Shape.hex p (361 / 100) (r / t)
      ((if s then (0.31718 : ℝ) else 0.14899) * m - Shape.hex.vd p.val - 1.5) ∧
    Shape.hex.padMin r t ≤ cap_two p := by
  rw [Shape.padMin, hr.padVal, ht.padVal, min_self, mul_zero]
  refine ⟨?_, mul_nonneg (by norm_num) (w_two_bounds p).1⟩
  have hwild : Shape.hex.wild p.val = 1 := by simp [Shape.wild, Shape.n, hp3]
  have hvd : Shape.hex.vd p.val = 1 / 2 := by simp [Shape.vd, hwild]
  have hvf : Shape.hex.vf p.val s = if s then 1 / 2 else 0 := by
    cases s <;> simp [Shape.vf, hvd]
  let δ : ℝ := 1 / 2 + 2 * Shape.hex.vf p.val s
  have hdepth : Shape.hex.depth p.val s ((m : ℝ) / 2) = (m : ℝ) / 2 - δ := by
    rw [Shape.depth, hwild, hvd]; dsimp [δ]; ring
  have ha : Shape.hex.vd p.val < (m : ℝ) / 2 - Shape.hex.wild p.val := by
    rw [hvd, hwild]
    have : (11 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  let d : ℝ := 9 / 11
  let j : ℝ := if s then 0.614 else 0.283
  let t' : ℝ := (m : ℝ) / 2 - δ / d
  have hm11 : (11 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm26 : (m : ℝ) ≤ 26 := by exact_mod_cast hm2
  have hd_eq : d = 9 / 11 := rfl
  have ht0 : 0 ≤ t' := by dsimp [t', δ]; rw [hd_eq, hvf]; cases s <;> norm_num <;> linarith
  have hc : t' ≤ Shape.hex.depth p.val s ((m : ℝ) / 2) := by
    rw [hdepth]; dsimp [t', δ]; rw [hd_eq, hvf]; cases s <;> norm_num <;> linarith
  have hd : t' * d ≤ Shape.hex.depth p.val s ((m : ℝ) / 2) - 1 := by
    rw [hdepth]; dsimp [t']; rw [hd_eq]; linarith
  have hj : j ≤ Shape.score (361 / 100) (Shape.hex.weightLog s) 1 d := by
    cases s
    · simpa [j, d] using score_p3_mid_long
    · simpa [j, d] using score_p3_mid_short
  have hg : (if s then (0.31718 : ℝ) else 0.14899) * m - Shape.hex.vd p.val - 1.5 ≤
      2 * Shape.hex.vf p.val s + t' * j := by
    rw [hvd]; dsimp [t', δ, j]; rw [hvf, hd_eq]
    cases s <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> norm_num <;> linarith
  exact Shape.Local.scaled s t' d j h ha ht0 (by norm_num [d]) (by norm_num [d]) hc hd hj hg

private lemma local_piecewise_p3_large {p : Nat.Primes} {s : Bool} {m : ℕ} {r t : PadicAlgCl p.val}
    (hp3 : p.val = 3) (hm : 27 ≤ m)
    (h : JBound (r / t - Shape.ε s) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1))
    (hr : VExact p.val r 0) (ht : VExact p.val t 0) :
    Shape.Local Shape.hex p (361 / 100) (r / t)
      ((if s then (0.31718 : ℝ) else 0.14899) * m - Shape.hex.vd p.val - 1.5) ∧
    Shape.hex.padMin r t ≤ cap_two p := by
  rw [Shape.padMin, hr.padVal, ht.padVal, min_self, mul_zero]
  refine ⟨?_, mul_nonneg (by norm_num) (w_two_bounds p).1⟩
  have hwild : Shape.hex.wild p.val = 1 := by simp [Shape.wild, Shape.n, hp3]
  have hvd : Shape.hex.vd p.val = 1 / 2 := by simp [Shape.vd, hwild]
  have hvf : Shape.hex.vf p.val s = if s then 1 / 2 else 0 := by
    cases s <;> simp [Shape.vf, hvd]
  let δ : ℝ := 1 / 2 + 2 * Shape.hex.vf p.val s
  have hdepth : Shape.hex.depth p.val s ((m : ℝ) / 2) = (m : ℝ) / 2 - δ := by
    rw [Shape.depth, hwild, hvd]; dsimp [δ]; ring
  have ha : Shape.hex.vd p.val < (m : ℝ) / 2 - Shape.hex.wild p.val := by
    rw [hvd, hwild]
    have : (27 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let d : ℝ := 1 - 2 / 27
  let j : ℝ := 2 * (if s then (0.31718 : ℝ) else 0.14899)
  let t' : ℝ := (m : ℝ) / 2 - δ / d
  have hm27 : (27 : ℝ) ≤ m := by exact_mod_cast hm
  have hd_eq : d = 25 / 27 := by norm_num [d]
  have ht0 : 0 ≤ t' := by dsimp [t', δ]; rw [hd_eq, hvf]; cases s <;> norm_num <;> linarith
  have hc : t' ≤ Shape.hex.depth p.val s ((m : ℝ) / 2) := by
    rw [hdepth]; dsimp [t', δ]; rw [hd_eq, hvf]; cases s <;> norm_num <;> linarith
  have hd : t' * d ≤ Shape.hex.depth p.val s ((m : ℝ) / 2) - 1 := by
    rw [hdepth]; dsimp [t']; rw [hd_eq]; linarith
  have hj : j ≤ Shape.score (361 / 100) (Shape.hex.weightLog s) 1 d := by
    cases s
    · simpa [j, d] using score_27_long
    · simpa [j, d] using score_27_short
  have hg : (if s then (0.31718 : ℝ) else 0.14899) * m - Shape.hex.vd p.val - 1.5 ≤
      2 * Shape.hex.vf p.val s + t' * j := by
    rw [hvd]; dsimp [t', δ, j]; rw [hvf, hd_eq]
    cases s <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> norm_num <;> linarith
  exact Shape.Local.scaled s t' d j h ha ht0 (by norm_num [d]) (by norm_num [d]) hc hd hj hg

private lemma deg6_unit_factors {p : Nat.Primes} {x y : PadicAlgCl p.val}
    (h : VExact p.val (x * y) 0) (hx : VBound p.val x 0) (hy : VBound p.val y 0) :
    VExact p.val x 0 ∧ VExact p.val y 0 := by
  simp [VExact, VBound] at *
  exact ⟨hx.antisymm (h ▸ mul_le_of_le_one_right (norm_nonneg _) hy),
    hy.antisymm (h ▸ mul_le_of_le_one_left (norm_nonneg _) hx)⟩

private lemma deg6_int_exact (p : Nat.Primes) {N : ℕ} (hN : 0 < N) :
    JExact (N : PadicAlgCl p.val) (N.factorization p.val) ((N.factorization p.val : ℝ) - 1) := by
  rw [Nat.factorization_def _ p.property]
  simpa using JExact.intCast (p := p.val) (n := (N : ℤ)) (Int.ofNat_ne_zero.mpr hN.ne')

private lemma deg6_input_val {p : Nat.Primes} {N : ℕ} {x : PadicAlgCl p.val}
    (hN : 0 < N) (hx : x ^ 2 = (N : PadicAlgCl p.val)) :
    JExact x ((N.factorization p.val : ℝ) / 2)
      ((N.factorization p.val : ℝ) / 2 - 1 - w_two p) ∧ VBound p.val x 0 := by
  have hh := deg6_int_exact p hN
  rw [← hx] at hh
  have hpow := hh.of_pow (v_two p)
  simp only [Nat.cast_ofNat] at hpow
  refine ⟨hpow, hpow.val.bound.mono (by positivity)⟩

private lemma deg6_input_zero {p : Nat.Primes} {N : ℕ} {x : PadicAlgCl p.val}
    (hN : 0 < N) (hp : ¬ p.val ∣ N) (hx : x ^ 2 = (N : PadicAlgCl p.val)) :
    JExact x 0 (-w_two p) := by
  have hh := deg6_int_exact p hN
  rw [← hx, Nat.factorization_eq_zero_of_not_dvd hp, Nat.cast_zero] at hh
  have hpow := hh.of_pow (v_two p)
  have hu : JExact (x ^ 2) 0 (0 - 0) := by
    rw [hx] at hh ⊢
    rw [sub_zero]
    have hxv : VExact p.val (x ^ 2) 0 := by simpa [zero_div] using hpow.val.pow 2
    rw [hx] at hxv
    exact (JBound.intCast (p := p.val) (N : ℤ)).exact hxv
  have hpow0 := hu.of_pow (v_two p)
  simpa only [Nat.cast_ofNat, zero_div, zero_sub, sub_zero] using hpow0

private lemma deg6_two_div {p : Nat.Primes} {N : ℕ} {x y : PadicAlgCl p.val}
    (hx_ex : JExact x ((N.factorization p.val : ℝ) / 2)
      ((N.factorization p.val : ℝ) / 2 - 1 - w_two p))
    (hy : JExact y 0 (-1 / 2 - w_two p)) :
    JBound (2 * x / y) ((N.factorization p.val : ℝ) / 2)
      ((N.factorization p.val : ℝ) / 2 - 1) := by
  have h₂ := (JBound.natCast (p := p.val) 2).exact (v_two p)
  rw [Nat.cast_ofNat] at h₂
  have hw := w_two_bounds p
  apply ((h₂.mul hx_ex).div hy).bound.mono (by linarith)
  simp only [neg_zero, zero_add]
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

private lemma deg6_arch {B C : ℕ} (hB : 0 < B) (hC : 0 < C) (hBC : 1 + B = C)
    {x y : ℂ} (hx : x ^ 2 = (B : ℂ)) (hy : y ^ 2 = (C : ℂ)) :
    Real.log (‖y + x‖ ^ ((2 : ℝ) / Shape.hex.n) + ‖y - x‖ ^ ((2 : ℝ) / Shape.hex.n)) ≤
      Real.log 2 + Real.log C / 3 := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hpx : ‖x‖ ^ 2 = B := by
    have : ‖x ^ 2‖ = ‖(B : ℂ)‖ := congrArg norm hx
    simpa [norm_pow, Real.norm_natCast] using this
  have hpy : ‖y‖ ^ 2 = C := by
    have : ‖y ^ 2‖ = ‖(C : ℂ)‖ := congrArg norm hy
    simpa [norm_pow, Real.norm_natCast] using this
  have hprod : ‖y + x‖ * ‖y - x‖ = 1 := by
    rw [← norm_mul, ← sq_sub_sq, hy, hx]
    have : (C : ℂ) - (B : ℂ) = 1 := by exact_mod_cast (by omega : (C : ℤ) - B = 1)
    rw [this]; simp
  have hs : (1 / 2 * ‖y + x‖ + 1 / 2 * ‖y - x‖) ^ 2 = (C : ℝ) := by
    have he : (B : ℝ) + (C : ℝ) + 1 = 2 * (C : ℝ) := by exact_mod_cast (by omega : B + C + 1 = 2 * C)
    have hp := parallelogram_law_with_norm ℂ y x
    rw [hpx, hpy] at hp
    linear_combination hp / 4 + hprod / 2 + he / 2
  have hpos1 : 0 < ‖y + x‖ := pos_of_mul_pos_left (hprod ▸ one_pos) (norm_nonneg _)
  have hpos2 : 0 < ‖y - x‖ := pos_of_mul_pos_right (hprod ▸ one_pos) (norm_nonneg _)
  have hh := (concaveOn_rpow (p := (2 : ℝ) / 3) (by norm_num) (by norm_num)).2
    (Set.mem_Ici.mpr (norm_nonneg (y + x))) (Set.mem_Ici.mpr (norm_nonneg (y - x)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hh
  rw [show (Shape.hex.n : ℝ) = 3 by norm_num [Shape.n]]
  calc Real.log (‖y + x‖ ^ ((2 : ℝ) / 3) + ‖y - x‖ ^ ((2 : ℝ) / 3))
      ≤ Real.log (2 * ((1 / 2 * ‖y + x‖ + 1 / 2 * ‖y - x‖) ^ ((2 : ℝ) / 3))) :=
        Real.log_le_log (by positivity) (by linear_combination 2 * hh)
    _ = Real.log 2 + Real.log C / 3 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by positivity),
        ← hs, Real.log_pow, Nat.cast_ofNat]
      ring

private lemma deg6_envelope (swap : Bool) {B C : ℕ} {x y : Qbar}
    (hx : x ^ 2 = (B : Qbar)) (hy : y ^ 2 = (C : Qbar))
    (hB0 : (B : ℤ) ≠ 0) (hC0 : (C : ℤ) ≠ 0) (hd : (C : ℤ) ≠ B) (ω : Qbar) :
    ∃ R : Finset Qbar, R.card = 2 ∧
      (if swap then -(y + x) else (y + x)) / (y - x) ∈ R ∧ inverseStable ω R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) := by
  classical
  let a : Qbar := if swap then -(y + x) else (y + x)
  let t : Qbar := a / (y - x)
  have hne : t ≠ t⁻¹ := by
    have hx0 : x ≠ 0 := by rintro rfl; exact hB0 (by simpa using hx.symm)
    have hy0 : y ≠ 0 := by rintro rfl; exact hC0 (by simpa using hy.symm)
    have hr : (y + x) * (y - x) ≠ 0 := by
      rw [← sq_sub_sq, hy, hx, sub_ne_zero]
      exact_mod_cast hd
    obtain ⟨ha0, hb0⟩ := mul_ne_zero_iff.mp hr
    have ha : a ≠ 0 := by
      cases swap
      · exact ha0
      · exact neg_ne_zero.mpr ha0
    unfold t
    rw [Ne, inv_div, div_eq_div_iff hb0 ha]
    intro he
    cases swap <;> simp only [a, Bool.false_eq_true, ↓reduceIte] at he
    · exact mul_ne_zero hx0 hy0 (by linear_combination he / 4)
    · exact mul_ne_zero hx0 hy0 (by linear_combination he / 4)
  refine ⟨{t, t⁻¹}, Finset.card_pair hne, Finset.mem_insert_self .., ?_, ?_⟩
  · intro z hz σ
    have fixed {u : Qbar} {U : ℤ} (h : u ^ 2 = U) : σ u = u ∨ σ u = -u := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, h, map_intCast]
    let t₀ := (y + x) / (y - x)
    have ht₀ : σ t₀ = t₀ ∨ σ t₀ = t₀⁻¹ := by
      unfold t₀
      rw [map_div₀, map_add, map_sub, inv_div]
      rcases fixed (U := (B : ℤ)) (by simpa using hx) with ex | ex <;>
        rcases fixed (U := (C : ℤ)) (by simpa using hy) with ey | ey <;> rw [ex, ey]
      · exact Or.inl rfl
      · right; rw [show (-y + x) = -(y - x) by ring, show (-y - x) = -(y + x) by ring, neg_div_neg_eq]
      · right; rw [show (y + -x) = (y - x) by ring, show (y - -x) = (y + x) by ring]
      · left; rw [show (-y + -x) = -(y + x) by ring, show (-y - -x) = -(y - x) by ring, neg_div_neg_eq]
    have ht : σ t = t ∨ σ t = t⁻¹ := by
      cases swap
      · exact ht₀
      · have hteq : t = -t₀ := neg_div _ _
        rw [hteq, map_neg, ← neg_inv]
        rcases ht₀ with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (by rw [h])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl <;> rcases ht with ht | ht <;> simp [ht]
  · intro z hz
    have : z⁻¹ ≠ z := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> rw [hz]
      · exact hne.symm
      · rwa [inv_inv]
    simpa [Ne, inv_eq_self₀, and_comm, and_left_comm, and_assoc] using this

set_option maxHeartbeats 1800000 in
lemma degreeSix_piecewise (swap : Bool)
    (hg : Global Shape.Local)
    {B C : ℕ} (hBC : 1 + B = C) (hB : 0 < B) :
    (if swap then (0.14899 : ℝ) else 0.31718) * Real.log B
      + (if swap then (0.31718 : ℝ) else 0.14899) * Real.log C
      - ∑ p ∈ (B * C).primeFactors, SuranyiAsymptotic.blockDeficit B C swap p * Real.log p
      ≤ max (Real.log C / 3) 8.8 + 7 := by
  have hC : 0 < C := by omega
  have hcop : Nat.Coprime B C := by
    simpa [hBC.symm] using (Nat.coprime_add_self_right (n := B) (m := 1)).mpr (by simp)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (B : Qbar) (show 0 < 2 by decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (C : Qbar) (show 0 < 2 by decide)
  obtain ⟨ω, hω⟩ := Shape.hex.exists_root Qbar
  obtain ⟨R, card, mem, stable, avoid⟩ :=
    deg6_envelope swap hx hy (by omega) (by omega) (by omega) ω
  let cB : ℝ := if swap then 0.14899 else 0.31718
  let cC : ℝ := if swap then 0.31718 else 0.14899
  let p3Corr : Nat.Primes → ℝ := fun p =>
    if p.val = 3 then
      if (B * C).factorization p.val ≤ 10 then
        cB * B.factorization p.val + cC * C.factorization p.val
          - SuranyiAsymptotic.blockDeficit B C swap p.val + 1
      else 1.5
    else 0
  let g : Nat.Primes → ℝ := fun p =>
    cB * B.factorization p.val + cC * C.factorization p.val
      - SuranyiAsymptotic.blockDeficit B C swap p.val - Shape.hex.vd p.val - p3Corr p
  let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
  let S : Finset Nat.Primes := (B * C).primeFactors.attach.map
    ⟨fun ⟨p, hp⟩ => ⟨p, Nat.prime_of_mem_primeFactors hp⟩, fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hdef_supp : ∀ p : Nat.Primes, SuranyiAsymptotic.blockDeficit B C swap p.val ≠ 0 →
      p.val ∈ (B * C).primeFactors := by
    intro p hp
    by_contra hnot
    have hbc0 : (B * C).factorization p.val = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h => hnot (Nat.mem_primeFactors.mpr ⟨p.property, h, by positivity⟩)
    rw [Nat.factorization_mul hB.ne' hC.ne', Finsupp.coe_add, Pi.add_apply] at hbc0
    exact hp (SuranyiAsymptotic.blockDeficit_zero swap (by omega) (by omega))
  have hlow : HasPrimeSum (fun p : Nat.Primes => SuranyiAsymptotic.blockDeficit B C swap p.val)
      (∑ p ∈ (B * C).primeFactors, SuranyiAsymptotic.blockDeficit B C swap p * Real.log p) := by
    have hfin : (fun p : Nat.Primes => SuranyiAsymptotic.blockDeficit B C swap p.val).HasFiniteSupport := by
      refine S.finite_toSet.subset ?_
      intro p hp
      simp only [Function.mem_support, ne_eq] at hp
      simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_attach,
        true_and, Subtype.exists, S]
      exact ⟨p.val, hdef_supp p hp, Subtype.ext rfl⟩
    refine ⟨hfin, ?_⟩
    unfold primeSum
    rw [finsum_eq_sum_of_support_subset
      (fun p : Nat.Primes => SuranyiAsymptotic.blockDeficit B C swap p.val * Real.log p.val) (s := S)]
    · rw [Finset.sum_map]
      dsimp
      exact Finset.sum_attach (B * C).primeFactors
        (fun p => SuranyiAsymptotic.blockDeficit B C swap p * Real.log p)
    · intro p hp
      simp only [Function.mem_support, ne_eq] at hp
      simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_attach,
        true_and, Subtype.exists, S]
      exact ⟨p.val, hdef_supp p (left_ne_zero_of_mul hp), Subtype.ext rfl⟩
  have hp3fin : p3Corr.HasFiniteSupport := by
    refine (Set.finite_singleton p3).subset ?_
    intro p hp
    simp only [Function.mem_support, ne_eq, p3Corr] at hp
    split_ifs at hp with h
    · exact Set.mem_singleton_iff.mpr (Subtype.ext h)
    · exact Set.mem_singleton_iff.mpr (Subtype.ext h)
    · exact False.elim (hp rfl)
  have hp3_bound : primeSum p3Corr ≤ 4.65 := by
    unfold primeSum
    rw [finsum_eq_sum_of_support_subset _ (s := {p3})]
    · rw [Finset.sum_singleton]
      dsimp only [p3Corr, p3]
      simp only [ite_true]
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hlog3 : Real.log 3 < 1.11 := by linarith only [Real.log_three_lt_d9, Real.log_two_gt_d9]
      split_ifs with h
      · have hle : cB * (B.factorization 3 : ℝ) + cC * (C.factorization 3 : ℝ) ≤ 0.31718 * 10 := by
          have hBC3 : B.factorization 3 + C.factorization 3 = (B * C).factorization 3 := by
            rw [Nat.factorization_mul (by omega) (by omega), Finsupp.coe_add, Pi.add_apply]
          have : (B.factorization 3 : ℝ) + C.factorization 3 ≤ 10 := by
            exact_mod_cast (by omega : B.factorization 3 + C.factorization 3 ≤ 10)
          have hb_nn : (0 : ℝ) ≤ B.factorization 3 := by positivity
          have hc_nn : (0 : ℝ) ≤ C.factorization 3 := by positivity
          cases swap <;> simp only [cB, cC, ite_true, Bool.false_eq_true, ite_false] <;> nlinarith
        have hld : 0 ≤ SuranyiAsymptotic.blockDeficit B C swap 3 :=
          SuranyiAsymptotic.blockDeficit_nonneg B C swap 3
        nlinarith
      · nlinarith
    · intro p hp
      simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      by_contra hne
      apply hp
      have hp3 : p.val ≠ 3 := fun h => hne (Subtype.ext h)
      simp [p3Corr, hp3]
  have hs : HasPrimeSum g
      (cB * Real.log B + cC * Real.log C
        - ∑ p ∈ (B * C).primeFactors, SuranyiAsymptotic.blockDeficit B C swap p * Real.log p
        - Real.log 3 / 2 - primeSum p3Corr) :=
    (((((HasPrimeSum.factorization B).const_mul cB).add
      ((HasPrimeSum.factorization C).const_mul cC)).sub hlow).sub
      (HasPrimeSum.three.div_const 2)).sub ⟨hp3fin, rfl⟩
  have hc : HasPrimeSum cap_two (2 / 3 * Real.log 2) := HasPrimeSum.two.const_mul _
  let L := max (Real.log C / 3) 8.8
  have hb : primeSum g ≤
      Real.log 2 + L + Shape.hex.delta + max 0 (Real.log ((Shape.hex.n : ℝ) * R.card / 2) + budget (361 / 100)) := by
    apply hg Shape.hex ω R (fun _ : Unit ↦ if swap then -(y + x) else (y + x)) (fun _ ↦ y - x)
      (361 / 100) _ g cap_two hω stable avoid (fun _ ↦ mem) (by norm_num) hs.fin hc.fin
    · intro _ σ
      cases swap
      · simp only [Bool.false_eq_true, ↓reduceIte, map_add, map_sub]
        exact (deg6_arch hB hC hBC (by rw [← map_pow, hx, map_natCast])
          (by rw [← map_pow, hy, map_natCast])).trans (add_le_add le_rfl (le_max_left ..))
      · simp only [↓reduceIte, map_neg, map_add, map_sub, norm_neg]
        exact (deg6_arch hB hC hBC (by rw [← map_pow, hx, map_natCast])
          (by rw [← map_pow, hy, map_natCast])).trans (add_le_add le_rfl (le_max_left ..))
    · intro p σ
      let num : PadicAlgCl p.val := if swap then -(σ y + σ x) else σ y + σ x
      have hnum_eq : σ (if swap then -(y + x) else y + x) = num := by
        cases swap <;> simp [num]
      refine ⟨fun _ ↦ g p - Shape.hex.padMin num (σ y - σ x), fun _ ↦ ?_, by cases swap <;> simp [num]⟩
      rw [hnum_eq, map_sub]
      have hx' : (σ x) ^ 2 = (B : PadicAlgCl p.val) := by rw [← map_pow, hx, map_natCast]
      have hy' : (σ y) ^ 2 = (C : PadicAlgCl p.val) := by rw [← map_pow, hy, map_natCast]
      have hxa := deg6_input_val hB hx'
      have hya := deg6_input_val hC hy'
      have hc := deg6_int_exact p (N := 1) one_pos
      rw [Nat.cast_one, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero,
        zero_sub] at hc
      have hdiff : (σ y) ^ 2 - (σ x) ^ 2 = (1 : PadicAlgCl p.val) := by
        rw [hy', hx']
        exact_mod_cast (by omega : (C : ℤ) - B = 1)
      rw [← hdiff, sq_sub_sq] at hc
      obtain ⟨hr0, ht⟩ := deg6_unit_factors hc.val (hya.2.add hxa.2) (hya.2.sub hxa.2)
      have hr : VExact p.val num 0 := by
        cases swap
        · exact hr0
        · exact hr0.neg
      rw [Shape.padMin, hr.padVal, ht.padVal, min_self, mul_zero, sub_zero]
      have hne_sub : σ y - σ x ≠ 0 := ht.ne
      by_cases hp3 : p.val = 3 ∧ (B * C).factorization p.val ≤ 10
      · have hg_eq : g p = -1 - Shape.hex.vd p.val := by
          dsimp only [g, p3Corr]
          rw [if_pos hp3.1, if_pos hp3.2]
          ring
        rw [hg_eq]
        have hw0 : w_two p = 0 := by simp [w_two, hp3.1]
        have hxa_b : JBound (σ x) 0 (-1 / 2) := by
          by_cases hpb : p.val ∣ B
          · have hm : (1 : ℝ) ≤ B.factorization p.val := by
              exact_mod_cast Nat.Prime.factorization_pos_of_dvd p.property hB.ne' hpb
            exact hxa.1.bound.mono (by positivity) (by rw [hw0]; linarith)
          · exact (deg6_input_zero hB hpb hx').bound.mono le_rfl (by rw [hw0]; norm_num)
        have hya_b : JBound (σ y) 0 (-1 / 2) := by
          by_cases hpc : p.val ∣ C
          · have hm : (1 : ℝ) ≤ C.factorization p.val := by
              exact_mod_cast Nat.Prime.factorization_pos_of_dvd p.property hC.ne' hpc
            exact hya.1.bound.mono (by positivity) (by rw [hw0]; linarith)
          · exact (deg6_input_zero hC hpc hy').bound.mono le_rfl (by rw [hw0]; norm_num)
        have hnum_b : JBound num 0 (-1 / 2) := by
          cases swap <;> simp only [num, Bool.false_eq_true, ↓reduceIte]
          · exact hya_b.add hxa_b
          · exact (hya_b.add hxa_b).neg
        have hden : JExact (σ y - σ x) 0 (-1 / 2) := (hya_b.sub hxa_b).exact ht
        have hdiv : JExact (num / (σ y - σ x)) 0 (0 - 1 / 2) :=
          ((hnum_b.div hden).mono le_rfl (by norm_num)).exact (by simpa using hr.div ht)
        refine ⟨.inactive (m := 0) (D := 1 / 2) hdiv (by norm_num) ?_,
          mul_nonneg (by norm_num) (w_two_bounds p).1⟩
        have hvd3 : Shape.hex.vd p.val = 1 / 2 := by simp [Shape.vd, Shape.wild, Shape.n, hp3.1]
        have hw3 : Shape.hex.wild p.val = 1 := by simp [Shape.wild, Shape.n, hp3.1]
        rw [hvd3, hw3, show (Shape.hex.n : ℝ) = 3 by norm_num [Shape.n]]
        norm_num
      · by_cases hpb : p.val ∣ B
        · have hpc_ndvd : ¬ p.val ∣ C := fun h =>
            p.property.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpb h)
          have hpc : C.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd hpc_ndvd
          have hbc : (B * C).factorization p.val = B.factorization p.val := by
            rw [Nat.factorization_mul hB.ne' hC.ne', Finsupp.coe_add, Pi.add_apply, hpc, add_zero]
          have hy0 := deg6_input_zero hC hpc_ndvd hy'
          have hxb : JBound (σ x) 0 (-1 / 2 - w_two p) := by
            have hm : (1 : ℝ) ≤ B.factorization p.val :=
              by exact_mod_cast Nat.Prime.factorization_pos_of_dvd p.property hB.ne' hpb
            exact hxa.1.bound.mono (by positivity) (by linarith)
          have hy0' : JBound (σ y) 0 (-1 / 2 - w_two p) := hy0.bound.mono le_rfl (by linarith)
          have ht' : JExact (σ y - σ x) 0 (-1 / 2 - w_two p) := (hy0'.sub hxb).exact ht
          have near := deg6_two_div hxa.1 ht'
          have near_s : JBound (num / (σ y - σ x) - Shape.ε (!swap))
              ((B.factorization p.val : ℝ) / 2) ((B.factorization p.val : ℝ) / 2 - 1) := by
            cases swap <;> simp only [num, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            · have heq : 2 * σ x / (σ y - σ x) = (σ y + σ x) / (σ y - σ x) - Shape.ε true := by
                simp only [Shape.ε, ite_true]; rw [div_sub_one hne_sub]; congr 1; ring
              rwa [← heq]
            · have heq : -(2 * σ x / (σ y - σ x)) = -(σ y + σ x) / (σ y - σ x) - Shape.ε false := by
                simp only [Shape.ε, Bool.false_eq_true, ite_false, sub_neg_eq_add]
                rw [div_add_one hne_sub]; congr 1; ring
              rw [← heq]; exact near.neg
          by_cases hp3' : p.val = 3
          · have hm11 : 11 ≤ B.factorization p.val := by omega
            have hld0 : 0 ≤ SuranyiAsymptotic.blockDeficit B C swap p.val :=
              SuranyiAsymptotic.blockDeficit_nonneg B C swap p.val
            have hg_le : g p ≤ (if !swap then (0.31718 : ℝ) else 0.14899) * B.factorization p.val -
                Shape.hex.vd p.val - 1.5 := by
              dsimp only [g, p3Corr, cB, cC]
              rw [if_pos hp3', if_neg (show ¬ (B * C).factorization p.val ≤ 10 by omega), hpc]
              cases swap <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
                Nat.cast_zero, mul_zero, add_zero] <;> linarith
            by_cases hm26 : B.factorization p.val ≤ 26
            · have hloc := local_piecewise_p3_mid (s := !swap) hp3' hm11 hm26 near_s hr ht
              exact ⟨hloc.1.mono hg_le, mul_nonneg (by norm_num) (w_two_bounds p).1⟩
            · have hm27 : 27 ≤ B.factorization p.val := by omega
              have hloc := local_piecewise_p3_large (s := !swap) hp3' hm27 near_s hr ht
              exact ⟨hloc.1.mono hg_le, mul_nonneg (by norm_num) (w_two_bounds p).1⟩
          · have hg_eq : g p = (if !swap then (0.31718 : ℝ) else 0.14899) * B.factorization p.val -
                (if !swap then SuranyiAsymptotic.lowDeficitT (B.factorization p.val)
                  else SuranyiAsymptotic.lowDeficitF (B.factorization p.val)) - Shape.hex.vd p.val := by
              dsimp only [g, p3Corr, cB, cC]
              unfold SuranyiAsymptotic.blockDeficit
              rw [if_neg hp3', hpc]
              cases swap <;> simp [SuranyiAsymptotic.lowDeficitT_of_ge,
                SuranyiAsymptotic.lowDeficitF_of_ge, SuranyiAsymptotic.lowDeficitT,
                SuranyiAsymptotic.lowDeficitF, SuranyiAsymptotic.lowDeficitTQ,
                SuranyiAsymptotic.lowDeficitFQ]
            have hm : 1 ≤ B.factorization p.val := Nat.Prime.factorization_pos_of_dvd p.property hB.ne' hpb
            have hloc := local_piecewise_active (s := !swap) hp3' hm near_s hr ht
            rw [hg_eq]
            exact ⟨hloc.1.mono (by linarith [Shape.hex.vd_nonneg p.val]),
              mul_nonneg (by norm_num) (w_two_bounds p).1⟩
        · by_cases hpc : p.val ∣ C
          · have hpb0 : B.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd hpb
            have hbc : (B * C).factorization p.val = C.factorization p.val := by
              rw [Nat.factorization_mul hB.ne' hC.ne', Finsupp.coe_add, Pi.add_apply, hpb0, zero_add]
            have hx0 := deg6_input_zero hB hpb hx'
            have hyb : JBound (σ y) 0 (-1 / 2 - w_two p) := by
              have hm : (1 : ℝ) ≤ C.factorization p.val :=
                by exact_mod_cast Nat.Prime.factorization_pos_of_dvd p.property hC.ne' hpc
              exact hya.1.bound.mono (by positivity) (by linarith)
            have hx0' : JBound (σ x) 0 (-1 / 2 - w_two p) := hx0.bound.mono le_rfl (by linarith)
            have ht' : JExact (σ y - σ x) 0 (-1 / 2 - w_two p) := (hyb.sub hx0').exact ht
            have near := deg6_two_div hya.1 ht'
            have near_s : JBound (num / (σ y - σ x) - Shape.ε swap)
                ((C.factorization p.val : ℝ) / 2) ((C.factorization p.val : ℝ) / 2 - 1) := by
              cases swap <;> simp only [num, Bool.false_eq_true, ↓reduceIte]
              · have heq : 2 * σ y / (σ y - σ x) = (σ y + σ x) / (σ y - σ x) - Shape.ε false := by
                  simp only [Shape.ε, Bool.false_eq_true, ite_false, sub_neg_eq_add]
                  rw [div_add_one hne_sub]; congr 1; ring
                rwa [← heq]
              · have heq : -(2 * σ y / (σ y - σ x)) = -(σ y + σ x) / (σ y - σ x) - Shape.ε true := by
                  simp only [Shape.ε, ite_true]
                  rw [div_sub_one hne_sub]; congr 1; ring
                rw [← heq]; exact near.neg
            by_cases hp3' : p.val = 3
            · have hm11 : 11 ≤ C.factorization p.val := by omega
              have hld0 : 0 ≤ SuranyiAsymptotic.blockDeficit B C swap p.val :=
                SuranyiAsymptotic.blockDeficit_nonneg B C swap p.val
              have hg_le : g p ≤ (if swap then (0.31718 : ℝ) else 0.14899) * C.factorization p.val -
                  Shape.hex.vd p.val - 1.5 := by
                dsimp only [g, p3Corr, cB, cC]
                rw [if_pos hp3', if_neg (show ¬ (B * C).factorization p.val ≤ 10 by omega), hpb0]
                cases swap <;> simp only [Bool.false_eq_true, ite_true, ite_false,
                  Nat.cast_zero, mul_zero, zero_add] <;> linarith
              by_cases hm26 : C.factorization p.val ≤ 26
              · have hloc := local_piecewise_p3_mid (s := swap) hp3' hm11 hm26 near_s hr ht
                exact ⟨hloc.1.mono hg_le, mul_nonneg (by norm_num) (w_two_bounds p).1⟩
              · have hm27 : 27 ≤ C.factorization p.val := by omega
                have hloc := local_piecewise_p3_large (s := swap) hp3' hm27 near_s hr ht
                exact ⟨hloc.1.mono hg_le, mul_nonneg (by norm_num) (w_two_bounds p).1⟩
            · have hg_eq : g p = (if swap then (0.31718 : ℝ) else 0.14899) * C.factorization p.val -
                  (if swap then SuranyiAsymptotic.lowDeficitT (C.factorization p.val)
                    else SuranyiAsymptotic.lowDeficitF (C.factorization p.val)) - Shape.hex.vd p.val := by
                dsimp only [g, p3Corr, cB, cC]
                unfold SuranyiAsymptotic.blockDeficit
                rw [if_neg hp3', hpb0]
                cases swap <;> simp [SuranyiAsymptotic.lowDeficitT,
                  SuranyiAsymptotic.lowDeficitF, SuranyiAsymptotic.lowDeficitTQ,
                  SuranyiAsymptotic.lowDeficitFQ]
              have hm : 1 ≤ C.factorization p.val := Nat.Prime.factorization_pos_of_dvd p.property hC.ne' hpc
              have hloc := local_piecewise_active (s := swap) hp3' hm near_s hr ht
              rw [hg_eq]
              exact ⟨hloc.1.mono (by linarith [Shape.hex.vd_nonneg p.val]),
                mul_nonneg (by norm_num) (w_two_bounds p).1⟩
          · have hpb0 : B.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd hpb
            have hpc0 : C.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd hpc
            have hbc0 : (B * C).factorization p.val = 0 := by
              rw [Nat.factorization_mul hB.ne' hC.ne', Finsupp.coe_add, Pi.add_apply, hpb0, hpc0]
            have hp3_ne : p.val ≠ 3 := by
              intro h3; apply hp3; exact ⟨h3, by rw [hbc0]; norm_num⟩
            have hg_eq : g p = -Shape.hex.vd p.val := by
              dsimp only [g, p3Corr]
              rw [if_neg hp3_ne, hpb0, hpc0, SuranyiAsymptotic.blockDeficit_zero swap hpb0 hpc0]
              ring
            rw [hg_eq]
            have hp2_ne : p.val ≠ 2 := by
              intro h2
              rw [h2] at hpb hpc
              omega
            have hw0 : w_two p = 0 := by simp [w_two, hp2_ne]
            have hx0 : JExact (σ x) 0 0 := by simpa [hw0] using deg6_input_zero hB hpb hx'
            have hy0 : JExact (σ y) 0 0 := by simpa [hw0] using deg6_input_zero hC hpc hy'
            have hnum_b : JBound num 0 0 := by
              cases swap <;> simp only [num, Bool.false_eq_true, ↓reduceIte]
              · exact hy0.bound.add hx0.bound
              · exact (hy0.bound.add hx0.bound).neg
            have hden : JExact (σ y - σ x) 0 0 := (hy0.bound.sub hx0.bound).exact ht
            have hdiv : JExact (num / (σ y - σ x)) 0 (0 - 0) :=
              ((hnum_b.div hden).mono le_rfl (by norm_num)).exact (by simpa using hr.div ht)
            refine ⟨.inactive (m := 0) (D := 0) hdiv (by norm_num) (le_min le_rfl ?_),
              mul_nonneg (by norm_num) (w_two_bounds p).1⟩
            have hvd0 : Shape.hex.vd p.val = 0 := by simp [Shape.vd, Shape.wild, Shape.n, hp3_ne]
            have hw3 : Shape.hex.wild p.val = 0 := by simp [Shape.wild, Shape.n, hp3_ne]
            rw [hvd0, hw3, show (Shape.hex.n : ℝ) = 3 by norm_num [Shape.n]]
            norm_num
    · have hL88 : 8.8 ≤ L := le_max_right ..
      have hlog2_gt : 0.65 < Real.log 2 := by linarith only [Real.log_three_lt_d9, Real.log_two_gt_d9]
      rw [hc.eq]
      linarith
  rw [hs.eq, card, show (Shape.hex.n : ℝ) * ((2 : ℕ) : ℝ) / 2 = 3 by norm_num [Shape.n]] at hb
  have hov : Real.log 2 + Shape.hex.delta + max 0 (Real.log 3 + budget (361 / 100)) + Real.log 3 / 2 ≤ 2.27 := by
    have hq : Real.log (361 / 100) ≤ Real.log 2 + 2 * Real.log 3 - Real.log 5 + 1 / 360 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (361 / 100) / (2 * 3^2 / 5) by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num : (2:ℝ) * 3^2 ≠ 0) (by norm_num : (5:ℝ) ≠ 0),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h
      push_cast at h
      linarith only [h]
    have ht : 3 * Real.log 5 - (4 * Real.log 2 + Real.log 3) ≤ Real.log (361 / 100 - 1) := by
      have h := Real.log_le_log (by norm_num : (0:ℝ) < 5 ^ 3 / (2 ^ 4 * 3))
        (by norm_num : (5 : ℝ) ^ 3 / (2 ^ 4 * 3) ≤ 361 / 100 - 1)
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow] at h
      push_cast at h
      exact h
    have hd : Shape.hex.delta = Real.log 3 / 2 := by
      rw [Shape.delta, show (4 - (Shape.hex.e : ℝ) ^ 2) = 3 by norm_num [Shape.e],
        Real.log_sqrt (by norm_num)]
    rw [hd, budget]
    rcases le_total (Real.log 3 + (2 * Real.log (361 / 100) +
      2 * (361 / 100 / (361 / 100 - 1) * Real.log (361 / 100) - Real.log (361 / 100 - 1)) - 4.83)) 0 with u|u
    · rw [max_eq_left u]
      linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9]
    · rw [max_eq_right u]
      linarith only [hq, ht, Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]
  change cB * Real.log B + cC * Real.log C
      - ∑ p ∈ (B * C).primeFactors, SuranyiAsymptotic.blockDeficit B C swap p * Real.log p ≤ L + 7
  linarith [hb, hov, hp3_bound]

end Suranyi

namespace ChebyshevBound

open Real Chebyshev ArithmeticFunction

private lemma log6_eq : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

private lemma log30_eq : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  rw [← log6_eq, ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

noncomputable def T (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, Real.log k

lemma T_succ (n : ℕ) : T (n + 1) = T n + Real.log (n + 1) := by
  simp only [T, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
  push_cast; rfl

lemma T_bound_lo : ∀ (n : ℕ), (n : ℝ) * Real.log n - n ≤ T n
  | 0 => by simp [T]
  | 1 => by simp [T]
  | n + 2 => by
    have ih := T_bound_lo (n + 1)
    rw [T_succ]
    set m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm_pos : (0 : ℝ) < m := by dsimp [m]; positivity
    have hlog : Real.log (m + 1) - Real.log m ≤ 1 / m := by
      rw [← Real.log_div (by positivity) hm_pos.ne', show (m + 1) / m = 1 + 1 / m by field_simp]
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / m by positivity)]
    have hmul : m * (Real.log (m + 1) - Real.log m) ≤ 1 := by
      calc m * (Real.log (m + 1) - Real.log m) ≤ m * (1 / m) := by gcongr
        _ = 1 := mul_one_div_cancel hm_pos.ne'
    have hm1 : ((n + 2 : ℕ) : ℝ) = m + 1 := by dsimp [m]; push_cast; ring
    have hm_eq : ((n + 1 : ℕ) : ℝ) = m := rfl
    rw [hm1]
    have halg : (m + 1) * Real.log (m + 1) - (m + 1) =
        (m * Real.log m - m) + m * (Real.log (m + 1) - Real.log m) + Real.log (m + 1) - 1 := by ring
    linarith

lemma T_bound_hi : ∀ (n : ℕ), 1 ≤ n → T n ≤ (n : ℝ) * Real.log n - n + Real.log n + 1
  | 0, hn => by omega
  | 1, _ => by simp [T]
  | n + 2, _ => by
    have ih := T_bound_hi (n + 1) (by omega)
    rw [T_succ]
    set m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm_pos : (0 : ℝ) < m := by dsimp [m]; positivity
    have hlog : 1 / (m + 1) ≤ Real.log (m + 1) - Real.log m := by
      have h1 : Real.log (m / (m + 1)) ≤ m / (m + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hm_pos.ne' (by positivity)] at h1
      have h2 : m / (m + 1) - 1 = -(1 / (m + 1)) := by field_simp; ring
      linarith
    have hmul : 1 ≤ (m + 1) * (Real.log (m + 1) - Real.log m) := by
      calc 1 = (m + 1) * (1 / (m + 1)) := (mul_one_div_cancel (by positivity)).symm
        _ ≤ (m + 1) * (Real.log (m + 1) - Real.log m) := by gcongr
    have hm1 : ((n + 2 : ℕ) : ℝ) = m + 1 := by dsimp [m]; push_cast; ring
    have hm_eq : ((n + 1 : ℕ) : ℝ) = m := rfl
    rw [hm1]
    have halg : (m + 1) * Real.log (m + 1) - (m + 1) + Real.log (m + 1) + 1 =
        (m * Real.log m - m + Real.log m + 1) + (m + 1) * (Real.log (m + 1) - Real.log m) +
        Real.log (m + 1) - 1 := by ring
    have hlog_nn : 0 ≤ Real.log (m + 1) - Real.log m := by
      have : 0 < 1 / (m + 1) := by positivity
      linarith
    linarith

lemma T_eq_sum_vonMangoldt (n : ℕ) :
    T n = ∑ d ∈ Finset.Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) := by
  unfold T
  have h1 : ∑ k ∈ Finset.Icc 1 n, Real.log k =
      ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, Λ d := by
    refine Finset.sum_congr rfl fun k _ => (vonMangoldt_sum (n := k)).symm
  rw [h1]
  have h2 : ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, Λ d =
      ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n, if d ∣ k then Λ d else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    constructor
    · rintro ⟨hd, hk0⟩
      exact ⟨⟨Nat.pos_of_ne_zero (fun h => by simp [h] at hd; omega),
        (Nat.le_of_dvd (by omega) hd).trans hkn⟩, hd⟩
    · rintro ⟨⟨hd1, _⟩, hd⟩
      exact ⟨hd, by omega⟩
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : (Finset.filter (fun k => d ∣ k) (Finset.Icc 1 n)).card = n / d := by
    have : Finset.filter (fun k => d ∣ k) (Finset.Icc 1 n) =
        (Finset.Icc 1 (n / d)).image (fun q => d * q) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hk1, hkn⟩, q, rfl⟩
        exact ⟨q, ⟨by nlinarith, (Nat.le_div_iff_mul_le hd1).mpr (by linarith)⟩, rfl⟩
      · rintro ⟨q, ⟨hq1, hqn⟩, rfl⟩
        exact ⟨⟨by nlinarith, mul_comm d q ▸ (Nat.le_div_iff_mul_le hd1).mp hqn⟩, ⟨q, rfl⟩⟩
    have hinj : Function.Injective (fun q => d * q) :=
      fun a b h => Nat.eq_of_mul_eq_mul_left hd1 h
    rw [this, Finset.card_image_of_injective _ hinj, Nat.card_Icc]
    simp
  rw [hcard]

private lemma cheb_coeff_nonneg (x : ℕ) :
    (0 : ℤ) ≤ (x : ℤ) - (x / 2 : ℕ) - (x / 3 : ℕ) - (x / 5 : ℕ) + (x / 30 : ℕ) := by omega

private lemma cheb_coeff_pos {x : ℕ} (hx1 : 1 ≤ x) (hx5 : x ≤ 5) :
    (1 : ℤ) ≤ (x : ℤ) - (x / 2 : ℕ) - (x / 3 : ℕ) - (x / 5 : ℕ) + (x / 30 : ℕ) := by omega

lemma psi_sub_psi_div6_le (n : ℕ) :
    ψ n - ψ (n / 6 : ℕ) ≤ T n - T (n / 2) - T (n / 3) - T (n / 5) + T (n / 30) := by
  have hsub : ψ n - ψ (n / 6 : ℕ) =
      ∑ d ∈ Finset.Icc (n / 6 + 1) n, Λ d := by
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc]
    rw [Nat.floor_natCast n, Nat.floor_natCast (n / 6)]
    have hsplit (m : ℕ) : ∑ d ∈ Finset.Icc 0 m, Λ d = ∑ d ∈ Finset.Icc 1 m, Λ d := by
      have h0 : Finset.Icc 0 m = insert 0 (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
    rw [hsplit n, hsplit (n / 6)]
    rw [← Finset.Ico_succ_right_eq_Icc, ← Finset.Ico_succ_right_eq_Icc,
      ← Finset.Ico_succ_right_eq_Icc]
    have hle : n / 6 ≤ n := Nat.div_le_self n 6
    have h1 := Finset.sum_Ico_consecutive (fun d => Λ d) (show 1 ≤ Order.succ (n / 6) by
      rw [Order.succ_eq_add_one]; omega)
      (show Order.succ (n / 6) ≤ Order.succ n by rw [Order.succ_eq_add_one, Order.succ_eq_add_one]; omega)
    simp only [Order.succ_eq_add_one] at h1 ⊢
    linarith
  have hT : T n - T (n / 2) - T (n / 3) - T (n / 5) + T (n / 30) =
      ∑ d ∈ Finset.Icc 1 n, Λ d *
        ((((n / d : ℕ) : ℤ) - ((n / 2 / d : ℕ) : ℤ) - ((n / 3 / d : ℕ) : ℤ) -
          ((n / 5 / d : ℕ) : ℤ) + ((n / 30 / d : ℕ) : ℤ) : ℤ) : ℝ) := by
    have hexpand (m : ℕ) (hm : m ≤ n) :
        T m = ∑ d ∈ Finset.Icc 1 n, Λ d * ((m / d : ℕ) : ℝ) := by
      rw [T_eq_sum_vonMangoldt]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hm) fun d hd hnd => ?_
      simp only [Finset.mem_Icc, not_and, not_le] at hnd hd
      rw [Nat.div_eq_of_lt (hnd hd.1), Nat.cast_zero, mul_zero]
    rw [hexpand n le_rfl, hexpand (n / 2) (Nat.div_le_self n 2),
      hexpand (n / 3) (Nat.div_le_self n 3), hexpand (n / 5) (Nat.div_le_self n 5),
      hexpand (n / 30) (Nat.div_le_self n 30)]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
    ring
  rw [hsub, hT]
  have hdiv_eq (k d : ℕ) : n / k / d = n / d / k := by
    rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
  calc ∑ d ∈ Finset.Icc (n / 6 + 1) n, Λ d
      ≤ ∑ d ∈ Finset.Icc (n / 6 + 1) n, Λ d *
          ((((n / d : ℕ) : ℤ) - ((n / 2 / d : ℕ) : ℤ) - ((n / 3 / d : ℕ) : ℤ) -
            ((n / 5 / d : ℕ) : ℤ) + ((n / 30 / d : ℕ) : ℤ) : ℤ) : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : n / 6 + 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hdn : d ≤ n := (Finset.mem_Icc.mp hd).2
        have hx1 : 1 ≤ n / d := Nat.div_pos hdn (by omega)
        have hx5 : n / d ≤ 5 := by
          by_contra h5
          push Not at h5
          have : 6 * d ≤ n := by nlinarith [Nat.div_mul_le_self n d]
          have : d ≤ n / 6 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
          omega
        rw [hdiv_eq 2 d, hdiv_eq 3 d, hdiv_eq 5 d, hdiv_eq 30 d]
        have hcr : (1 : ℝ) ≤ ((((n / d : ℕ) : ℤ) - ((n / d / 2 : ℕ) : ℤ) -
            ((n / d / 3 : ℕ) : ℤ) - ((n / d / 5 : ℕ) : ℤ) + ((n / d / 30 : ℕ) : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast cheb_coeff_pos hx1 hx5
        exact le_mul_of_one_le_right vonMangoldt_nonneg hcr
    _ ≤ ∑ d ∈ Finset.Icc 1 n, Λ d *
          ((((n / d : ℕ) : ℤ) - ((n / 2 / d : ℕ) : ℤ) - ((n / 3 / d : ℕ) : ℤ) -
            ((n / 5 / d : ℕ) : ℤ) + ((n / 30 / d : ℕ) : ℤ) : ℤ) : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega)) ?_
        intro d _ _
        rw [hdiv_eq 2 d, hdiv_eq 3 d, hdiv_eq 5 d, hdiv_eq 30 d]
        have hc : (0 : ℝ) ≤ ((((n / d : ℕ) : ℤ) - ((n / d / 2 : ℕ) : ℤ) -
            ((n / d / 3 : ℕ) : ℤ) - ((n / d / 5 : ℕ) : ℤ) + ((n / d / 30 : ℕ) : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast cheb_coeff_nonneg (n / d)
        exact mul_nonneg vonMangoldt_nonneg hc

private lemma T_div_lo (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    ((n : ℝ) / k) * Real.log ((n : ℝ) / k) - (n : ℝ) / k - Real.log n - 1 ≤ T (n / k) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hnk_pos : (0 : ℝ) < (n : ℝ) / k := div_pos hn_pos hk_pos
  have hm_ge1 : 1 ≤ n / k := Nat.div_pos hn hk
  have hm_le : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := Nat.cast_div_le
  have hm_gt : (n : ℝ) / k - 1 < ((n / k : ℕ) : ℝ) := by
    have : n < k * (n / k + 1) := by linarith [Nat.lt_div_mul_add hk (a := n)]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hk_pos]
    exact_mod_cast (by linarith : n < (n / k + 1) * k)
  have hm_pos : (0 : ℝ) < ((n / k : ℕ) : ℝ) := by exact_mod_cast hm_ge1
  have hlog : ((n / k : ℕ) : ℝ) * (Real.log ((n : ℝ) / k) - Real.log ((n / k : ℕ) : ℝ)) ≤ 1 := by
    rw [← Real.log_div hnk_pos.ne' hm_pos.ne']
    have h1 : Real.log (((n : ℝ) / k) / ((n / k : ℕ) : ℝ)) ≤ ((n : ℝ) / k) / ((n / k : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hnk_pos hm_pos)
    calc ((n / k : ℕ) : ℝ) * Real.log (((n : ℝ) / k) / ((n / k : ℕ) : ℝ))
        ≤ ((n / k : ℕ) : ℝ) * (((n : ℝ) / k) / ((n / k : ℕ) : ℝ) - 1) := by gcongr
      _ = (n : ℝ) / k - ((n / k : ℕ) : ℝ) := by field_simp
      _ ≤ 1 := by linarith
  have hlog_nk_nn : 0 ≤ Real.log ((n : ℝ) / k) := by
    apply Real.log_nonneg
    rw [one_le_div hk_pos]
    exact_mod_cast hn
  have hlog_le : Real.log ((n : ℝ) / k) ≤ Real.log n := by
    apply Real.log_le_log hnk_pos
    exact div_le_self hn_pos.le (by exact_mod_cast hk)
  have hprod : ((n : ℝ) / k) * Real.log ((n : ℝ) / k) - Real.log n ≤
      ((n / k : ℕ) : ℝ) * Real.log ((n : ℝ) / k) := by
    have h1 : ((n : ℝ) / k - ((n / k : ℕ) : ℝ)) * Real.log ((n : ℝ) / k) ≤ 1 * Real.log n :=
      mul_le_mul (by linarith) hlog_le hlog_nk_nn (by norm_num)
    linarith
  linarith [T_bound_lo (n / k)]

private lemma T_div_hi (n : ℕ) (hn : 1 ≤ n) :
    T (n / 30) ≤ ((n : ℝ) / 30) * Real.log ((n : ℝ) / 30) - (n : ℝ) / 30 + Real.log n + 5 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases h30 : n < 30
  · rw [Nat.div_eq_of_lt h30]
    simp only [T, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty]
    have hlog30 : Real.log 30 ≤ 3.5 := by linarith only [log6_eq, log30_eq, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
    have hlog_ge : -Real.log 30 ≤ Real.log ((n : ℝ) / 30) := by
      rw [Real.log_div hn_pos.ne' (by norm_num)]
      linarith [Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
    have h1 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have h2 : (n : ℝ) / 30 ≤ 1 := by
      rw [div_le_one (by norm_num)]; exact_mod_cast h30.le
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) / 30 by positivity]
  · push Not at h30
    have hm_ge1 : 1 ≤ n / 30 := Nat.div_pos h30 (by norm_num)
    have hhi := T_bound_hi (n / 30) hm_ge1
    have hm_le : ((n / 30 : ℕ) : ℝ) ≤ (n : ℝ) / 30 := Nat.cast_div_le
    have hm_pos : (0 : ℝ) < ((n / 30 : ℕ) : ℝ) := by exact_mod_cast hm_ge1
    have hlog_m : Real.log ((n / 30 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) / 30) :=
      Real.log_le_log hm_pos hm_le
    have hlog_n : Real.log ((n : ℝ) / 30) ≤ Real.log n :=
      Real.log_le_log (by positivity) (div_le_self hn_pos.le (by norm_num))
    have hlog_m_n : Real.log ((n / 30 : ℕ) : ℝ) ≤ Real.log n := hlog_m.trans hlog_n
    have h0 : 0 ≤ Real.log ((n : ℝ) / 30) := by
      apply Real.log_nonneg; rw [one_le_div (by norm_num)]; exact_mod_cast h30
    have h1 : ((n / 30 : ℕ) : ℝ) * Real.log ((n / 30 : ℕ) : ℝ) ≤
        ((n : ℝ) / 30) * Real.log ((n : ℝ) / 30) := by
      calc ((n / 30 : ℕ) : ℝ) * Real.log ((n / 30 : ℕ) : ℝ)
          ≤ ((n / 30 : ℕ) : ℝ) * Real.log ((n : ℝ) / 30) := by gcongr
        _ ≤ ((n : ℝ) / 30) * Real.log ((n : ℝ) / 30) := by gcongr
    have h2 : (n : ℝ) / 30 - 1 < ((n / 30 : ℕ) : ℝ) := by
      have : n < 30 * (n / 30 + 1) := by linarith [Nat.lt_div_mul_add (by norm_num : 0 < 30) (a := n)]
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num)]
      exact_mod_cast (by linarith : n < (n / 30 + 1) * 30)
    linarith

lemma psi_le_chebyshev : ∀ (n : ℕ), 1 ≤ n →
    ψ n ≤ 1.1056 * (n : ℝ) + 2 * (Real.log n) ^ 2 + 10 * Real.log n + 35 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h N ih_all =>
    intro hN1
    by_cases hN5 : N < 6
    · have hpsi : ψ (N : ℕ) ≤ 5 * Real.log 5 := by
        calc ψ (N : ℕ) ≤ ψ 5 := Chebyshev.psi_mono (by exact_mod_cast (by omega : N ≤ 5))
          _ ≤ (Nat.primeCounting 5 : ℝ) * Real.log 5 := Chebyshev.psi_le_primeCounting_mul_log 5
          _ ≤ 5 * Real.log 5 := by
              gcongr
              exact_mod_cast (by decide : Nat.primeCounting 5 ≤ 5)
      have hlog5 : Real.log 5 ≤ 2 := by linarith only [log6_eq, log30_eq, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
      have hsq_nn : 0 ≤ (Real.log (N : ℝ)) ^ 2 := sq_nonneg _
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
      have hn_nn : (0 : ℝ) ≤ (N : ℝ) := by positivity
      linarith
    · push Not at hN5
      have hN6 : 6 ≤ N := hN5
      have hdiv6_ge1 : 1 ≤ N / 6 := Nat.div_pos hN6 (by norm_num)
      have hdiv6_lt : N / 6 < N := Nat.div_lt_self (by omega) (by norm_num)
      have ih := ih_all (N / 6) hdiv6_lt hdiv6_ge1
      have hsub := psi_sub_psi_div6_le N
      have hTn := T_bound_hi N hN1
      have hT2 := T_div_lo N 2 (by norm_num) (by omega)
      have hT3 := T_div_lo N 3 (by norm_num) (by omega)
      have hT5 := T_div_lo N 5 (by norm_num) (by omega)
      have hT30 := T_div_hi N hN1
      push_cast at hT2 hT3 hT5
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have hlog_sub (k : ℝ) (hk : 0 < k) :
          Real.log ((N : ℝ) / k) = Real.log N - Real.log k :=
        Real.log_div hN_pos.ne' hk.ne'
      rw [hlog_sub 2 (by norm_num)] at hT2
      rw [hlog_sub 3 (by norm_num)] at hT3
      rw [hlog_sub 5 (by norm_num)] at hT5
      rw [hlog_sub 30 (by norm_num)] at hT30
      have hcomb : T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30) ≤
          (1 / 2 * Real.log 2 + 1 / 3 * Real.log 3 + 1 / 5 * Real.log 5 -
            1 / 30 * Real.log 30) * (N : ℝ) + 5 * Real.log N + 9 := by
        linarith
      have hconst : 1 / 2 * Real.log 2 + 1 / 3 * Real.log 3 + 1 / 5 * Real.log 5 -
          1 / 30 * Real.log 30 ≤ 0.92130 := by linarith only [log6_eq, log30_eq, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
      have hmul : (1 / 2 * Real.log 2 + 1 / 3 * Real.log 3 + 1 / 5 * Real.log 5 -
          1 / 30 * Real.log 30) * (N : ℝ) ≤ 0.92130 * (N : ℝ) := by gcongr
      have hdiv6_le : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := Nat.cast_div_le
      have h11 : 1.1056 * ((N / 6 : ℕ) : ℝ) ≤ 1.1056 * ((N : ℝ) / 6) := by gcongr
      have hlog_div6_le : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / 6) :=
        Real.log_le_log (by exact_mod_cast hdiv6_ge1) hdiv6_le
      have hlog_div6_nn : 0 ≤ Real.log ((N / 6 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hdiv6_ge1)
      have hsq_le : (Real.log ((N / 6 : ℕ) : ℝ)) ^ 2 ≤ (Real.log N - Real.log 6) ^ 2 := by
        rw [← hlog_sub 6 (by norm_num)]
        exact pow_le_pow_left₀ hlog_div6_nn hlog_div6_le 2
      have hlin_le : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log N - Real.log 6 := by
        rw [← hlog_sub 6 (by norm_num)]; exact hlog_div6_le
      have hlog6_lo : 1.79 ≤ Real.log 6 := by linarith only [log6_eq, log30_eq, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
      have hlog6_hi : Real.log 6 ≤ 1.80 := by linarith only [log6_eq, log30_eq, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
      have hlogN_ge : 1.79 ≤ Real.log N := by
        have : Real.log 6 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN6)
        linarith
      have hsq_expand : 2 * (Real.log N - Real.log 6) ^ 2 + 10 * (Real.log N - Real.log 6) +
          5 * Real.log N + 9 ≤ 2 * (Real.log N) ^ 2 + 10 * Real.log N := by
        nlinarith
      linarith

theorem theta_le_chebyshev (x : ℝ) (hx : 2 ≤ x) :
    θ x ≤ 1.1056 * x + 2 * (Real.log x) ^ 2 + 10 * Real.log x + 35 := by
  have hx0 : 0 ≤ x := by linarith
  have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hfl_pos : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast hfl1
  have hfl_nn : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast hfl1)
  have hlog : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log hfl_pos hfl_le
  have hsq : (Real.log (⌊x⌋₊ : ℝ)) ^ 2 ≤ (Real.log x) ^ 2 := pow_le_pow_left₀ hfl_nn hlog 2
  calc θ x = θ (⌊x⌋₊ : ℝ) := Chebyshev.theta_eq_theta_coe_floor x
    _ ≤ ψ (⌊x⌋₊ : ℝ) := Chebyshev.theta_le_psi _
    _ ≤ 1.1056 * (⌊x⌋₊ : ℝ) + 2 * (Real.log (⌊x⌋₊ : ℝ)) ^ 2 + 10 * Real.log (⌊x⌋₊ : ℝ) + 35 :=
        psi_le_chebyshev ⌊x⌋₊ hfl1
    _ ≤ 1.1056 * x + 2 * (Real.log x) ^ 2 + 10 * Real.log x + 35 := by gcongr

private lemma psi_rpow_le {x : ℝ} (hx : 2 ≤ x) {k : ℕ} (hk : 2 ≤ k) :
    ψ (x ^ ((k : ℝ)⁻¹)) ≤
      1.1056 * (x ^ ((k : ℝ)⁻¹)) + 2 * (Real.log x / k) ^ 2 + 10 * (Real.log x / k) + 35 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set y := x ^ ((k : ℝ)⁻¹)
  by_cases hy2 : y < 2
  · rw [Chebyshev.psi_eq_zero_of_lt_two hy2]
    have h1 : 0 ≤ y := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    positivity
  · push Not at hy2
    have hy0 : 0 ≤ y := by linarith
    have hfl1 : 1 ≤ ⌊y⌋₊ := Nat.floor_pos.mpr (by linarith)
    have hfl_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
    have hfl_pos : (0 : ℝ) < ⌊y⌋₊ := by exact_mod_cast hfl1
    have hfl_nn : 0 ≤ Real.log (⌊y⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast hfl1)
    have hlog_y : Real.log y = Real.log x / k := by
      rw [show y = x ^ ((k : ℝ)⁻¹) from rfl, Real.log_rpow (by linarith), inv_mul_eq_div]
    have hlog_le : Real.log (⌊y⌋₊ : ℝ) ≤ Real.log x / k :=
      (Real.log_le_log hfl_pos hfl_le).trans_eq hlog_y
    have hsq : (Real.log (⌊y⌋₊ : ℝ)) ^ 2 ≤ (Real.log x / k) ^ 2 :=
      pow_le_pow_left₀ hfl_nn hlog_le 2
    calc ψ y = ψ (⌊y⌋₊ : ℝ) := Chebyshev.psi_eq_psi_coe_floor y
      _ ≤ 1.1056 * (⌊y⌋₊ : ℝ) + 2 * (Real.log (⌊y⌋₊ : ℝ)) ^ 2 + 10 * Real.log (⌊y⌋₊ : ℝ) + 35 :=
          psi_le_chebyshev ⌊y⌋₊ hfl1
      _ ≤ 1.1056 * y + 2 * (Real.log x / k) ^ 2 + 10 * (Real.log x / k) + 35 := by gcongr

private lemma cheb_coeff_le_one (x : ℕ) :
    (x : ℤ) - (x / 2 : ℕ) - (x / 3 : ℕ) - (x / 5 : ℕ) + (x / 30 : ℕ) ≤ 1 := by omega

theorem theta_ge_chebyshev (x : ℝ) (hx : 2 ≤ x) :
    0.9212 * x - 1.1056 * √x - 2.2112 * (x ^ ((1 : ℝ) / 3)) -
      0.81 * (Real.log x) ^ 2 - 14.4 * Real.log x - 115 ≤ θ x := by
  have hx0 : 0 ≤ x := by linarith
  set N := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN1 : 1 ≤ N := by omega
  have hT_le : T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30) ≤ ψ N := by
    have hexpand (m : ℕ) (hm : m ≤ N) :
        T m = ∑ d ∈ Finset.Icc 1 N, Λ d * ((m / d : ℕ) : ℝ) := by
      rw [T_eq_sum_vonMangoldt]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hm) fun d hd hnd => ?_
      simp only [Finset.mem_Icc, not_and, not_le] at hnd hd
      rw [Nat.div_eq_of_lt (hnd hd.1), Nat.cast_zero, mul_zero]
    rw [hexpand N le_rfl, hexpand (N / 2) (Nat.div_le_self N 2),
      hexpand (N / 3) (Nat.div_le_self N 3), hexpand (N / 5) (Nat.div_le_self N 5),
      hexpand (N / 30) (Nat.div_le_self N 30)]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hdiv_eq (k d : ℕ) : N / k / d = N / d / k := by
      rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
    calc ∑ d ∈ Finset.Icc 1 N, (Λ d * ((N / d : ℕ) : ℝ) - Λ d * ((N / 2 / d : ℕ) : ℝ) -
            Λ d * ((N / 3 / d : ℕ) : ℝ) - Λ d * ((N / 5 / d : ℕ) : ℝ) + Λ d * ((N / 30 / d : ℕ) : ℝ))
        = ∑ d ∈ Finset.Icc 1 N, Λ d *
            ((((N / d : ℕ) : ℤ) - ((N / d / 2 : ℕ) : ℤ) - ((N / d / 3 : ℕ) : ℤ) -
              ((N / d / 5 : ℕ) : ℤ) + ((N / d / 30 : ℕ) : ℤ) : ℤ) : ℝ) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [hdiv_eq 2 d, hdiv_eq 3 d, hdiv_eq 5 d, hdiv_eq 30 d]
          simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]; ring
      _ ≤ ∑ d ∈ Finset.Icc 1 N, Λ d := by
          refine Finset.sum_le_sum fun d _ => ?_
          have h1 : ((((N / d : ℕ) : ℤ) - ((N / d / 2 : ℕ) : ℤ) - ((N / d / 3 : ℕ) : ℤ) -
              ((N / d / 5 : ℕ) : ℤ) + ((N / d / 30 : ℕ) : ℤ) : ℤ) : ℝ) ≤ 1 := by
            exact_mod_cast cheb_coeff_le_one (N / d)
          exact mul_le_of_le_one_right vonMangoldt_nonneg h1
      _ = ψ N := by
          rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast N]
          have h0 : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
            ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  have hTn := T_bound_lo N
  have hT2 := T_bound_hi (N / 2) (Nat.div_pos hN2 (by norm_num))
  have hT3 : T (N / 3) ≤ ((N : ℝ) / 3) * Real.log ((N : ℝ) / 3) - (N : ℝ) / 3 + Real.log N + 3 := by
    by_cases h3 : N < 3
    · rw [Nat.div_eq_of_lt h3]
      simp only [T, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty]
      have hlog3 : Real.log 3 ≤ 1.11 := by linarith only [log6_eq, log30_eq, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have : -Real.log 3 ≤ Real.log ((N : ℝ) / 3) := by
        rw [Real.log_div hN_pos.ne' (by norm_num)]; linarith [Real.log_nonneg (by exact_mod_cast hN1 : (1 : ℝ) ≤ N)]
      have : (N : ℝ) / 3 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast h3.le
      have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) / 3 by positivity]
    · push Not at h3
      have hm1 : 1 ≤ N / 3 := Nat.div_pos h3 (by norm_num)
      have hhi := T_bound_hi (N / 3) hm1
      have hm_le : ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) / 3 := Nat.cast_div_le
      have hm_pos : (0 : ℝ) < ((N / 3 : ℕ) : ℝ) := by exact_mod_cast hm1
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have h0 : 0 ≤ Real.log ((N : ℝ) / 3) := by
        apply Real.log_nonneg; rw [one_le_div (by norm_num)]; exact_mod_cast h3
      have hlog_m : Real.log ((N / 3 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / 3) := Real.log_le_log hm_pos hm_le
      have hlog_n : Real.log ((N : ℝ) / 3) ≤ Real.log N :=
        Real.log_le_log (by positivity) (div_le_self hN_pos.le (by norm_num))
      have h1 : ((N / 3 : ℕ) : ℝ) * Real.log ((N / 3 : ℕ) : ℝ) ≤
          ((N : ℝ) / 3) * Real.log ((N : ℝ) / 3) := by
        calc ((N / 3 : ℕ) : ℝ) * Real.log ((N / 3 : ℕ) : ℝ)
            ≤ ((N / 3 : ℕ) : ℝ) * Real.log ((N : ℝ) / 3) := by gcongr
          _ ≤ ((N : ℝ) / 3) * Real.log ((N : ℝ) / 3) := by gcongr
      have h2 : (N : ℝ) / 3 - 1 < ((N / 3 : ℕ) : ℝ) := by
        have : N < 3 * (N / 3 + 1) := by linarith [Nat.lt_div_mul_add (by norm_num : 0 < 3) (a := N)]
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num)]; exact_mod_cast (by linarith : N < (N / 3 + 1) * 3)
      linarith
  have hT5 : T (N / 5) ≤ ((N : ℝ) / 5) * Real.log ((N : ℝ) / 5) - (N : ℝ) / 5 + Real.log N + 3 := by
    by_cases h5 : N < 5
    · rw [Nat.div_eq_of_lt h5]
      simp only [T, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty]
      have hlog5 : Real.log 5 ≤ 1.62 := by linarith only [log6_eq, log30_eq, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have : -Real.log 5 ≤ Real.log ((N : ℝ) / 5) := by
        rw [Real.log_div hN_pos.ne' (by norm_num)]; linarith [Real.log_nonneg (by exact_mod_cast hN1 : (1 : ℝ) ≤ N)]
      have : (N : ℝ) / 5 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast h5.le
      have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) / 5 by positivity]
    · push Not at h5
      have hm1 : 1 ≤ N / 5 := Nat.div_pos h5 (by norm_num)
      have hhi := T_bound_hi (N / 5) hm1
      have hm_le : ((N / 5 : ℕ) : ℝ) ≤ (N : ℝ) / 5 := Nat.cast_div_le
      have hm_pos : (0 : ℝ) < ((N / 5 : ℕ) : ℝ) := by exact_mod_cast hm1
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have h0 : 0 ≤ Real.log ((N : ℝ) / 5) := by
        apply Real.log_nonneg; rw [one_le_div (by norm_num)]; exact_mod_cast h5
      have hlog_m : Real.log ((N / 5 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / 5) := Real.log_le_log hm_pos hm_le
      have hlog_n : Real.log ((N : ℝ) / 5) ≤ Real.log N :=
        Real.log_le_log (by positivity) (div_le_self hN_pos.le (by norm_num))
      have h1 : ((N / 5 : ℕ) : ℝ) * Real.log ((N / 5 : ℕ) : ℝ) ≤
          ((N : ℝ) / 5) * Real.log ((N : ℝ) / 5) := by
        calc ((N / 5 : ℕ) : ℝ) * Real.log ((N / 5 : ℕ) : ℝ)
            ≤ ((N / 5 : ℕ) : ℝ) * Real.log ((N : ℝ) / 5) := by gcongr
          _ ≤ ((N : ℝ) / 5) * Real.log ((N : ℝ) / 5) := by gcongr
      have h2 : (N : ℝ) / 5 - 1 < ((N / 5 : ℕ) : ℝ) := by
        have : N < 5 * (N / 5 + 1) := by linarith [Nat.lt_div_mul_add (by norm_num : 0 < 5) (a := N)]
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num)]; exact_mod_cast (by linarith : N < (N / 5 + 1) * 5)
      linarith
  have hT30 : ((N : ℝ) / 30) * Real.log ((N : ℝ) / 30) - (N : ℝ) / 30 - Real.log N - 1 ≤ T (N / 30) := by
    by_cases h30 : N < 30
    · have : T (N / 30) = 0 := by
        rw [Nat.div_eq_of_lt h30]
        simp [T]
      rw [this]
      have hlog_neg : Real.log ((N : ℝ) / 30) ≤ 0 := by
        apply Real.log_nonpos (by positivity)
        rw [div_le_one (by norm_num)]; exact_mod_cast h30.le
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have h1 : ((N : ℝ) / 30) * Real.log ((N : ℝ) / 30) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_neg
      have h2 : (N : ℝ) / 30 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast h30.le
      have h3 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
      linarith
    · exact T_div_lo N 30 (by norm_num) (by omega)
  have hT2' : T (N / 2) ≤ ((N : ℝ) / 2) * Real.log ((N : ℝ) / 2) - (N : ℝ) / 2 + Real.log N + 2 := by
    have hm1 : 1 ≤ N / 2 := Nat.div_pos hN2 (by norm_num)
    have hm_le : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := Nat.cast_div_le
    have hm_pos : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hm1
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
    have h0 : 0 ≤ Real.log ((N : ℝ) / 2) := by
      apply Real.log_nonneg; rw [one_le_div (by norm_num)]; exact_mod_cast hN2
    have hlog_m : Real.log ((N / 2 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / 2) := Real.log_le_log hm_pos hm_le
    have hlog_n : Real.log ((N : ℝ) / 2) ≤ Real.log N :=
      Real.log_le_log (by positivity) (div_le_self hN_pos.le (by norm_num))
    have h1 : ((N / 2 : ℕ) : ℝ) * Real.log ((N / 2 : ℕ) : ℝ) ≤
        ((N : ℝ) / 2) * Real.log ((N : ℝ) / 2) := by
      calc ((N / 2 : ℕ) : ℝ) * Real.log ((N / 2 : ℕ) : ℝ)
          ≤ ((N / 2 : ℕ) : ℝ) * Real.log ((N : ℝ) / 2) := by gcongr
        _ ≤ ((N : ℝ) / 2) * Real.log ((N : ℝ) / 2) := by gcongr
    have h2 : (N : ℝ) / 2 - 1 < ((N / 2 : ℕ) : ℝ) := by
      have : N < 2 * (N / 2 + 1) := by linarith [Nat.lt_div_mul_add (by norm_num : 0 < 2) (a := N)]
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num)]; exact_mod_cast (by linarith : N < (N / 2 + 1) * 2)
    linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlog_sub (k : ℝ) (hk : 0 < k) : Real.log ((N : ℝ) / k) = Real.log N - Real.log k :=
    Real.log_div hN_pos.ne' hk.ne'
  rw [hlog_sub 2 (by norm_num)] at hT2'
  rw [hlog_sub 3 (by norm_num)] at hT3
  rw [hlog_sub 5 (by norm_num)] at hT5
  rw [hlog_sub 30 (by norm_num)] at hT30
  have hconst : 0.9212 ≤ 1 / 2 * Real.log 2 + 1 / 3 * Real.log 3 + 1 / 5 * Real.log 5 -
      1 / 30 * Real.log 30 := by linarith only [log6_eq, log30_eq, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
  have hmul : 0.9212 * (N : ℝ) ≤ (1 / 2 * Real.log 2 + 1 / 3 * Real.log 3 + 1 / 5 * Real.log 5 -
      1 / 30 * Real.log 30) * (N : ℝ) := by gcongr
  have hpsi_ge : 0.9212 * (N : ℝ) - 4 * Real.log N - 9 ≤ ψ N := by linarith
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have h2 := psi_rpow_le hx (k := 2) (by norm_num)
  have h3 := psi_rpow_le hx (k := 3) (by norm_num)
  have h5 := psi_rpow_le hx (k := 5) (by norm_num)
  have h5_le_3 : x ^ ((5 : ℝ)⁻¹) ≤ x ^ ((3 : ℝ)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  norm_num at hcp h2 h3 h5 h5_le_3
  have h2_sqrt : x ^ (1 / 2 : ℝ) = √x := (Real.sqrt_eq_rpow x).symm
  rw [h2_sqrt] at h2 hcp
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hxN : x - 1 < (N : ℝ) := Nat.lt_floor_add_one x |> fun h => by linarith
  have hlogN : Real.log N ≤ Real.log x := Real.log_le_log hN_pos hNx
  have hpsi_eq : ψ x = ψ (N : ℝ) := Chebyshev.psi_eq_psi_coe_floor x
  have htheta_eq : θ x = θ (N : ℝ) := Chebyshev.theta_eq_theta_coe_floor x
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq_nn : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
  linarith

end ChebyshevBound

namespace SuranyiAsymptotic

open Real Chebyshev

lemma lowDeficitTQ_le (v : ℕ) : lowDeficitTQ v ≤ 0.81718 := by
  unfold lowDeficitTQ; split <;> first | omega | norm_num

lemma lowDeficitFQ_le (v : ℕ) : lowDeficitFQ v ≤ 0.64899 := by
  unfold lowDeficitFQ; split <;> first | omega | norm_num

lemma blockDeficit_le_max {Q L p : ℕ} (hcop : Nat.Coprime Q L) (swap : Bool) (hp : Nat.Prime p) :
    blockDeficit Q L swap p ≤ 0.81718 := by
  unfold blockDeficit lowDeficitT lowDeficitF
  have hTle : (lowDeficitTQ (Q.factorization p) : ℝ) ≤ 0.81718 :=
    (by exact_mod_cast lowDeficitTQ_le _ : (lowDeficitTQ _ : ℝ) ≤ ((0.81718 : ℚ) : ℝ)).trans (by norm_num)
  have hFle : (lowDeficitFQ (Q.factorization p) : ℝ) ≤ 0.81718 :=
    (by exact_mod_cast (lowDeficitFQ_le _).trans (by norm_num : (0.64899 : ℚ) ≤ 0.81718) :
      (lowDeficitFQ _ : ℝ) ≤ ((0.81718 : ℚ) : ℝ)).trans (by norm_num)
  have hTleL : (lowDeficitTQ (L.factorization p) : ℝ) ≤ 0.81718 :=
    (by exact_mod_cast lowDeficitTQ_le _ : (lowDeficitTQ _ : ℝ) ≤ ((0.81718 : ℚ) : ℝ)).trans (by norm_num)
  have hFleL : (lowDeficitFQ (L.factorization p) : ℝ) ≤ 0.81718 :=
    (by exact_mod_cast (lowDeficitFQ_le _).trans (by norm_num : (0.64899 : ℚ) ≤ 0.81718) :
      (lowDeficitFQ _ : ℝ) ≤ ((0.81718 : ℚ) : ℝ)).trans (by norm_num)
  by_cases hQ : p ∣ Q
  · have hL : ¬ p ∣ L := fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hQ h)
    rw [Nat.factorization_eq_zero_of_not_dvd hL]
    cases swap
    · have h0 : lowDeficitFQ 0 = 0 := by norm_num [lowDeficitFQ]
      simp only [Bool.false_eq_true, ite_false, h0, Rat.cast_zero, add_zero]
      exact hTle
    · have h0 : lowDeficitTQ 0 = 0 := by norm_num [lowDeficitTQ]
      simp only [ite_true, h0, Rat.cast_zero, add_zero]
      exact hFle
  · rw [Nat.factorization_eq_zero_of_not_dvd hQ]
    cases swap
    · have h0 : lowDeficitTQ 0 = 0 := by norm_num [lowDeficitTQ]
      simp only [Bool.false_eq_true, ite_false, h0, Rat.cast_zero, zero_add]
      exact hFleL
    · have h0 : lowDeficitFQ 0 = 0 := by norm_num [lowDeficitFQ]
      simp only [ite_true, h0, Rat.cast_zero, zero_add]
      exact hTleL

lemma log_factorial_ge (A : ℕ) : (A : ℝ) * Real.log A - A ≤ Real.log (A.factorial) := by
  have hT : Real.log (A.factorial) = ChebyshevBound.T A := by
    induction A with
    | zero => simp [ChebyshevBound.T]
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
        ChebyshevBound.T_succ, ih, add_comm]
      push_cast; rfl
  rw [hT]
  exact ChebyshevBound.T_bound_lo A

structure BlockEntry where
  w : ℕ
  Q : ℕ
  L : ℕ
  swap : Bool

def blocks (B : ℕ) : ℕ → List BlockEntry
  | 0 => []
  | 1 => []
  | 2 => [⟨1, B + 1, B + 2, false⟩, ⟨1, B + 1, B + 2, true⟩]
  | 3 => [⟨2, (B + 1) * (B + 3), (B + 2) ^ 2, true⟩]
  | 4 => [⟨1, (B + 1) * (B + 3), (B + 2) ^ 2, true⟩,
          ⟨1, (B + 2) * (B + 4), (B + 3) ^ 2, true⟩]
  | 5 => [⟨2, (B + 1) * (B + 3), (B + 2) ^ 2, true⟩,
          ⟨1, B + 4, B + 5, false⟩, ⟨1, B + 4, B + 5, true⟩,
          ⟨1, B + 1, B + 2, false⟩, ⟨1, B + 1, B + 2, true⟩,
          ⟨2, (B + 3) * (B + 5), (B + 4) ^ 2, true⟩]
  | k' + 6 =>
      let w := if (k' + 6) % 3 = 2 then 4 else 2
      ⟨w, (B + 1) * (B + 3), (B + 2) ^ 2, true⟩ :: blocks (B + 3) (k' + 3)

lemma blocks_valid (B k : ℕ) : ∀ e ∈ blocks B k, 1 + e.Q = e.L ∧ 0 < e.Q ∧ 0 < e.L := by
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    match k with
    | 0 | 1 => simp [blocks]
    | 2 =>
      intro e he
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact ⟨by ring, by positivity, by positivity⟩
    | 3 =>
      intro e he
      simp only [blocks, List.mem_singleton] at he
      subst he; exact ⟨by ring, by positivity, by positivity⟩
    | 4 =>
      intro e he
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact ⟨by ring, by positivity, by positivity⟩
    | 5 =>
      intro e he
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by ring, by positivity, by positivity⟩
      · exact ⟨by ring, by positivity, by positivity⟩
      · exact ⟨by ring, by positivity, by positivity⟩
      · exact ⟨by ring, by positivity, by positivity⟩
      · exact ⟨by ring, by positivity, by positivity⟩
      · exact ⟨by ring, by positivity, by positivity⟩
    | k' + 6 =>
      intro e he
      simp only [blocks, List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨by ring, by positivity, by positivity⟩
      · exact ih (k' + 3) (by omega) (B + 3) e he'

def sumW : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 8
  | k' + 6 => (if (k' + 6) % 3 = 2 then 4 else 2) + sumW (k' + 3)

lemma sumW_eq_foldl_real (B k : ℕ) : (blocks B k).foldl (fun acc e => acc + (e.w : ℝ)) 0 = (sumW k : ℝ) := by
  have hadd (l : List BlockEntry) (init : ℝ) :
      l.foldl (fun acc e => acc + (e.w : ℝ)) init = init + l.foldl (fun acc e => acc + (e.w : ℝ)) 0 := by
    induction l generalizing init with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, zero_add]
      rw [ih (init + (x.w : ℝ)), ih (x.w : ℝ)]; ring
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [blocks, sumW]; try norm_num
    | k' + 6 =>
      simp only [blocks, sumW, List.foldl_cons, zero_add]
      rw [hadd, ih (k' + 3) (by omega) (B + 3)]
      push_cast; ring

lemma sumW_bounds (k : ℕ) :
    (k % 3 = 0 → 3 ≤ k → sumW k = 2 * (k / 3)) ∧
    (k % 3 = 1 → 4 ≤ k → sumW k = 2 * ((k - 1) / 3)) ∧
    (k % 3 = 2 → 5 ≤ k → sumW k = 4 * ((k + 1) / 3)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 | 2 => refine ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
    | 3 => refine ⟨fun _ _ => by simp [sumW], fun h => by omega, fun h => by omega⟩
    | 4 => refine ⟨fun h => by omega, fun _ _ => by simp [sumW], fun h => by omega⟩
    | 5 => refine ⟨fun h => by omega, fun h => by omega, fun _ _ => by simp [sumW]⟩
    | k' + 6 =>
      have ⟨h0, h1, h2⟩ := ih (k' + 3) (by omega)
      refine ⟨fun hm _ => ?_, fun hm _ => ?_, fun hm _ => ?_⟩
      · have := h0 (by omega) (by omega); simp only [sumW]; split_ifs <;> omega
      · have := h1 (by omega) (by omega); simp only [sumW]; split_ifs <;> omega
      · have := h2 (by omega) (by omega); simp only [sumW]; split_ifs <;> omega

def logWeight : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 4
  | 4 => 4
  | 5 => 12
  | k' + 6 => (if (k' + 6) % 3 = 2 then 8 else 4) + logWeight (k' + 3)

lemma blocks_log_sum_ge (B k : ℕ) (hB : 1 ≤ B) :
    (logWeight k : ℝ) * Real.log (B + 1) ≤ (blocks B k).foldl (fun acc e => acc + (e.w : ℝ) * Real.log e.Q) 0 := by
  have hadd (l : List BlockEntry) (init : ℝ) :
      l.foldl (fun acc e => acc + (e.w : ℝ) * Real.log e.Q) init =
        init + l.foldl (fun acc e => acc + (e.w : ℝ) * Real.log e.Q) 0 := by
    induction l generalizing init with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, zero_add]
      rw [ih (init + (x.w : ℝ) * Real.log x.Q), ih ((x.w : ℝ) * Real.log x.Q)]
      ring
  have hlog_ge (B₀ n : ℕ) (hB₀ : 1 ≤ B₀) (hn : B₀ + 1 ≤ n) : Real.log (B₀ + 1) ≤ Real.log n :=
    Real.log_le_log (by positivity) (by exact_mod_cast hn)
  have hmul_ge (B₀ a b : ℕ) (hB₀ : 1 ≤ B₀) (ha : B₀ + 1 ≤ a) (hb : B₀ + 1 ≤ b) :
      2 * Real.log (B₀ + 1) ≤ Real.log ((a : ℝ) * (b : ℝ)) := by
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    rw [Real.log_mul ha0.ne' hb0.ne']
    linarith [hlog_ge B₀ a hB₀ ha, hlog_ge B₀ b hB₀ hb]
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    match k with
    | 0 | 1 => simp [blocks, logWeight]
    | 2 =>
      simp only [blocks, logWeight, List.foldl_cons, List.foldl_nil, zero_add, Nat.cast_one, one_mul]
      push_cast; norm_num; linarith
    | 3 =>
      simp only [blocks, logWeight, List.foldl_cons, List.foldl_nil, zero_add]
      have h13 := hmul_ge B (B + 1) (B + 3) hB (by omega) (by omega)
      push_cast at h13 ⊢; linarith
    | 4 =>
      simp only [blocks, logWeight, List.foldl_cons, List.foldl_nil, zero_add]
      have h13 := hmul_ge B (B + 1) (B + 3) hB (by omega) (by omega)
      have h24 := hmul_ge B (B + 2) (B + 4) hB (by omega) (by omega)
      push_cast at h13 h24 ⊢; linarith
    | 5 =>
      simp only [blocks, logWeight, List.foldl_cons, List.foldl_nil, zero_add]
      have h13 := hmul_ge B (B + 1) (B + 3) hB (by omega) (by omega)
      have h4 := hlog_ge B (B + 4) hB (by omega)
      have h1 := hlog_ge B (B + 1) hB (by omega)
      have h35 := hmul_ge B (B + 3) (B + 5) hB (by omega) (by omega)
      push_cast at h13 h4 h1 h35 ⊢; linarith
    | k' + 6 =>
      simp only [blocks, logWeight, List.foldl_cons, zero_add]
      rw [hadd]
      have ih' := ih (k' + 3) (by omega) (B + 3) (by omega)
      have hmul3 := hmul_ge B (B + 1) (B + 3) hB (by omega) (by omega)
      have hB4 : Real.log (B + 1) ≤ Real.log ((B + 3 : ℕ) + 1) := by
        apply Real.log_le_log (by positivity); push_cast; linarith
      have hlw : (logWeight (k' + 3) : ℝ) * Real.log (B + 1) ≤
          (logWeight (k' + 3) : ℝ) * Real.log ((B + 3 : ℕ) + 1) := by gcongr
      split_ifs with hmod <;> (push_cast at hmul3 ih' hB4 hlw ⊢; linarith)

lemma logWeight_eq_mod (k : ℕ) :
    (k = 2 → logWeight k = 2) ∧
    (k % 3 = 0 → 3 ≤ k → 3 * logWeight k = 4 * k) ∧
    (k % 3 = 1 → 4 ≤ k → 3 * logWeight k = 4 * k - 4) ∧
    (k % 3 = 2 → 5 ≤ k → 3 * logWeight k = 8 * k - 4) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 => refine ⟨fun h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
    | 2 => refine ⟨fun _ => by simp [logWeight], fun h => by omega, fun _ h => by omega, fun _ h => by omega⟩
    | 3 => refine ⟨fun h => by omega, fun _ _ => by simp [logWeight], fun h => by omega, fun _ h => by omega⟩
    | 4 => refine ⟨fun h => by omega, fun h => by omega, fun _ _ => by simp [logWeight], fun h => by omega⟩
    | 5 => refine ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ _ => by simp [logWeight]⟩
    | k' + 6 =>
      have ⟨_, h0, h1, h2⟩ := ih (k' + 3) (by omega)
      refine ⟨fun h => by omega, fun hm _ => ?_, fun hm _ => ?_, fun hm _ => ?_⟩
      · have := h0 (by omega) (by omega); simp only [logWeight]; split_ifs <;> omega
      · have := h1 (by omega) (by omega); simp only [logWeight]; split_ifs <;> omega
      · have := h2 (by omega) (by omega); simp only [logWeight]; split_ifs <;> omega

noncomputable def blockPrimeSum (B k : ℕ) : ℝ :=
  (blocks B k).foldl (fun acc e =>
    acc + (e.w : ℝ) * ∑ q ∈ ((e.Q * e.L).primeFactors : Finset ℕ), blockDeficit e.Q e.L e.swap q * Real.log (q : ℝ)) 0

private lemma foldl_add_const {α : Type*} (l : List α) (f : α → ℝ) (init : ℝ) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f x), ih (f x)]
    ring

private lemma blocks_dvd_prod_sq (B k : ℕ) :
    ∀ e ∈ blocks B k, e.Q * e.L ∣ (∏ i ∈ Finset.range k, (B + 1 + i)) ^ 2 := by
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    match k with
    | 0 | 1 => simp [blocks]
    | 2 =>
      intro e he
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;>
        · simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
          exact dvd_pow_self _ (by norm_num)
    | 3 =>
      intro e he
      simp only [blocks, List.mem_singleton] at he
      subst he
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      refine ⟨(B + 1) * (B + 3), by ring⟩
    | 4 =>
      intro e he
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at he
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      rcases he with rfl | rfl
      · exact ⟨(B + 1) * (B + 3) * (B + 4) ^ 2, by ring⟩
      · exact ⟨(B + 1) ^ 2 * (B + 2) * (B + 4), by ring⟩
    | 5 =>
      intro e he
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at he
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(B + 1) * (B + 3) * (B + 4) ^ 2 * (B + 5) ^ 2, by ring⟩
      · exact ⟨(B + 1) ^ 2 * (B + 2) ^ 2 * (B + 3) ^ 2 * (B + 4) * (B + 5), by ring⟩
      · exact ⟨(B + 1) ^ 2 * (B + 2) ^ 2 * (B + 3) ^ 2 * (B + 4) * (B + 5), by ring⟩
      · exact ⟨(B + 1) * (B + 2) * (B + 3) ^ 2 * (B + 4) ^ 2 * (B + 5) ^ 2, by ring⟩
      · exact ⟨(B + 1) * (B + 2) * (B + 3) ^ 2 * (B + 4) ^ 2 * (B + 5) ^ 2, by ring⟩
      · exact ⟨(B + 1) ^ 2 * (B + 2) ^ 2 * (B + 3) * (B + 5), by ring⟩
    | k' + 6 =>
      intro e he
      simp only [blocks, List.mem_cons] at he
      have hsplit : ∏ i ∈ Finset.range (k' + 6), (B + 1 + i) =
          (∏ i ∈ Finset.range 3, (B + 1 + i)) * (∏ i ∈ Finset.range (k' + 3), (B + 3 + 1 + i)) := by
        rw [show k' + 6 = 3 + (k' + 3) by omega, Finset.prod_range_add]
        congr 1; refine Finset.prod_congr rfl fun i _ => by omega
      rw [hsplit, mul_pow]
      rcases he with rfl | he'
      · refine dvd_mul_of_dvd_left ?_ _
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
        exact ⟨(B + 1) * (B + 3), by ring⟩
      · exact dvd_mul_of_dvd_right (ih (k' + 3) (by omega) (B + 3) e he') _

private lemma prod_consec_prime_unique {B k p i j : ℕ} (hp : Nat.Prime p) (hpk : k < p)
    (hi : i < k) (hj : j < k) (hpi : p ∣ B + 1 + i) (hpj : p ∣ B + 1 + j) : i = j := by
  by_contra hne
  wlog hij : i < j with H
  · exact H hp hpk hj hi hpj hpi (Ne.symm hne) (by omega)
  have hdvd : p ∣ (j - i) := by
    have h1 : (B + 1 + j) - (B + 1 + i) = j - i := by omega
    rw [← h1]
    exact Nat.dvd_sub hpj hpi
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

def D_avg2Q (v : ℕ) : ℚ := lowDeficitTQ v + lowDeficitFQ v
def D_ov4Q (v : ℕ) : ℚ := lowDeficitFQ v + lowDeficitTQ (2 * v)
def D_mod01Q (v : ℕ) : ℚ := 2 * max (lowDeficitFQ v) (lowDeficitTQ (2 * v))
def D_mod2Q (v : ℕ) : ℚ :=
  max (max (4 * max (lowDeficitFQ v) (lowDeficitTQ (2 * v)))
           (3 * lowDeficitFQ v + lowDeficitTQ v))
      (max (2 * lowDeficitTQ (2 * v) + lowDeficitTQ v + lowDeficitFQ v)
           (4 * lowDeficitFQ v))

def regimeDeficitQ (k : ℕ) : ℕ → ℚ :=
  if k = 2 then D_avg2Q
  else if k = 4 then D_ov4Q
  else if k % 3 = 2 then D_mod2Q
  else D_mod01Q


private lemma D_ov4_le_mod01 (v : ℕ) : D_ov4Q v ≤ D_mod01Q v := by
  unfold D_ov4Q D_mod01Q
  have h1 := le_max_left (lowDeficitFQ v) (lowDeficitTQ (2 * v))
  have h2 := le_max_right (lowDeficitFQ v) (lowDeficitTQ (2 * v))
  linarith

private lemma fac_prod3 {a b c p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * b * c).factorization p = a.factorization p + b.factorization p + c.factorization p := by
  rw [Nat.factorization_mul (mul_ne_zero ha hb) hc, Nat.factorization_mul ha hb]
  simp only [Finsupp.coe_add, Pi.add_apply]

private lemma fac_prod4 {a b c d p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a * b * c * d).factorization p = a.factorization p + b.factorization p + c.factorization p + d.factorization p := by
  rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero ha hb) hc) hd]
  simp only [Finsupp.coe_add, Pi.add_apply]
  rw [fac_prod3 ha hb hc]

private lemma fac_prod5 {a b c d e p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
    (a * b * c * d * e).factorization p =
      a.factorization p + b.factorization p + c.factorization p + d.factorization p + e.factorization p := by
  rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd) he]
  simp only [Finsupp.coe_add, Pi.add_apply]
  rw [fac_prod4 ha hb hc hd]

private lemma prod3_swap_bound {B p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) :
    let v := ((B + 1) * (B + 2) * (B + 3)).factorization p
    (blockDeficit ((B + 1) * (B + 3)) ((B + 2) ^ 2) true p : ℝ) ≤
      (max (lowDeficitFQ v) (lowDeficitTQ (2 * v)) : ℝ) := by
  intro v
  have hdvd_not_both : ¬ (p ∣ (B + 1) * (B + 3) ∧ p ∣ (B + 2) ^ 2) := by
    rintro ⟨h13, h2sq⟩
    have h2 := hp.dvd_of_dvd_pow h2sq
    rcases hp.dvd_mul.mp h13 with h1 | h3'
    · exact absurd (prod_consec_prime_unique hp h3 (by omega : 0 < 3) (by omega : 1 < 3) h1 h2) (by omega)
    · exact absurd (prod_consec_prime_unique hp h3 (by omega : 2 < 3) (by omega : 1 < 3) h3' h2) (by omega)
  unfold blockDeficit lowDeficitT lowDeficitF
  simp only [ite_true]
  by_cases h13 : p ∣ (B + 1) * (B + 3)
  · have h2nd : ¬ p ∣ (B + 2) ^ 2 := fun h => hdvd_not_both ⟨h13, h⟩
    have h2' : ¬ p ∣ (B + 2) := fun h => h2nd (dvd_pow h (by norm_num))
    have h2z : (B + 2).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h2'
    have hv_eq : ((B + 1) * (B + 3)).factorization p = v := by
      dsimp [v]
      rw [Nat.factorization_mul (by positivity) (by positivity),
        fac_prod3 (by positivity) (by positivity) (by positivity), h2z]
      simp only [Finsupp.coe_add, Pi.add_apply]; omega
    rw [Nat.factorization_eq_zero_of_not_dvd h2nd, hv_eq]
    norm_num [lowDeficitTQ]
  · have h1nd : ¬ p ∣ B + 1 := fun h => h13 (dvd_mul_of_dvd_left h _)
    have h3nd : ¬ p ∣ B + 3 := fun h => h13 (dvd_mul_of_dvd_right h _)
    have h1z : (B + 1).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h1nd
    have h3z : (B + 3).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h3nd
    have hv_eq : ((B + 2) ^ 2).factorization p = 2 * v := by
      dsimp [v]
      rw [Nat.factorization_pow, fac_prod3 (by positivity) (by positivity) (by positivity), h1z, h3z]
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; omega
    rw [Nat.factorization_eq_zero_of_not_dvd h13, hv_eq]
    norm_num [lowDeficitFQ]

private lemma blocks_prime_sum_le (B k p : ℕ) (hp : Nat.Prime p) (hpk : k < p) :
    (blocks B k).foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 ≤
      (regimeDeficitQ k ((∏ i ∈ Finset.range k, (B + 1 + i)).factorization p) : ℝ) := by
  have haux : ∀ (B₀ k₀ : ℕ), k₀ ≤ k → 2 ≤ k₀ →
      (blocks B₀ k₀).foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 ≤
        (regimeDeficitQ k₀ ((∏ i ∈ Finset.range k₀, (B₀ + 1 + i)).factorization p) : ℝ) := by
    intro B₀ k₀ hk₀ hk₀2
    induction k₀ using Nat.strong_induction_on generalizing B₀ with
    | h k₀ ih =>
      have hk₀p : k₀ < p := lt_of_le_of_lt hk₀ hpk
      match k₀ with
      | 0 | 1 => omega
      | 2 =>
        have hprod2 : (∏ i ∈ Finset.range 2, (B₀ + 1 + i)) = (B₀ + 1) * (B₀ + 2) := by
          simp [Finset.prod_range_succ, Nat.add_assoc]
        rw [hprod2]
        simp only [blocks, List.foldl_cons, List.foldl_nil, zero_add, Nat.cast_one, one_mul,
          regimeDeficitQ, ite_true]
        unfold D_avg2Q blockDeficit lowDeficitT lowDeficitF
        simp only [Bool.false_eq_true, ite_false, ite_true]
        have hnot : ¬ (p ∣ B₀ + 1 ∧ p ∣ B₀ + 2) := by
          rintro ⟨h1, h2⟩
          exact absurd (prod_consec_prime_unique hp hk₀p (by omega : 0 < 2) (by omega : 1 < 2) h1 h2) (by omega)
        by_cases h1 : p ∣ B₀ + 1
        · have h2 : ¬ p ∣ B₀ + 2 := fun h => hnot ⟨h1, h⟩
          have h2z : (B₀ + 2).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h2
          rw [Nat.factorization_mul (by positivity) (by positivity)]
          simp only [Finsupp.coe_add, Pi.add_apply, h2z, add_zero, show lowDeficitTQ 0 = 0 from rfl, show lowDeficitFQ 0 = 0 from rfl]
          push_cast; linarith
        · have h1z : (B₀ + 1).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h1
          rw [Nat.factorization_mul (by positivity) (by positivity)]
          simp only [Finsupp.coe_add, Pi.add_apply, h1z, zero_add, show lowDeficitTQ 0 = 0 from rfl, show lowDeficitFQ 0 = 0 from rfl]
          push_cast; linarith
      | 3 =>
        have hprod3 : (∏ i ∈ Finset.range 3, (B₀ + 1 + i)) = (B₀ + 1) * (B₀ + 2) * (B₀ + 3) := by
          simp [Finset.prod_range_succ, Nat.add_assoc]
        rw [hprod3]
        simp only [blocks, List.foldl_cons, List.foldl_nil, zero_add, Nat.cast_ofNat,
          regimeDeficitQ, show (3 : ℕ) ≠ 2 by omega, show (3 : ℕ) ≠ 4 by omega, ite_false, Nat.mod_self]
        unfold D_mod01Q
        have hb3 := prod3_swap_bound (B := B₀) hp hk₀p
        push_cast
        exact mul_le_mul_of_nonneg_left hb3 (by norm_num : (0 : ℝ) ≤ 2)
      | 4 =>
        have hprod4 : (∏ i ∈ Finset.range 4, (B₀ + 1 + i)) = (B₀ + 1) * (B₀ + 2) * (B₀ + 3) * (B₀ + 4) := by
          simp [Finset.prod_range_succ, Nat.add_assoc]
        rw [hprod4]
        simp only [blocks, List.foldl_cons, List.foldl_nil, zero_add, Nat.cast_one, one_mul,
          regimeDeficitQ, show (4 : ℕ) ≠ 2 by omega, ite_false, ite_true, D_ov4Q]
        let v := ((B₀ + 1) * (B₀ + 2) * (B₀ + 3) * (B₀ + 4)).factorization p
        have hv_fac : v = (B₀ + 1).factorization p + (B₀ + 2).factorization p +
            (B₀ + 3).factorization p + (B₀ + 4).factorization p :=
          fac_prod4 (by positivity) (by positivity) (by positivity) (by positivity)
        have hd : ∀ i < 4, p ∣ B₀ + 1 + i →
            ∀ j < 4, j ≠ i → ¬ p ∣ B₀ + 1 + j := by
          intro i hi hpi j hj hne hpj
          exact hne (prod_consec_prime_unique hp hk₀p hj hi hpj hpi)
        have hzero_block (Q L : ℕ) (hQ : ¬ p ∣ Q) (hL : ¬ p ∣ L) :
            blockDeficit Q L true p = 0 :=
          blockDeficit_zero true (Nat.factorization_eq_zero_of_not_dvd hQ) (Nat.factorization_eq_zero_of_not_dvd hL)
        by_cases h1 : p ∣ B₀ + 1
        · have h2 : ¬ p ∣ B₀ + 2 := by simpa [Nat.add_assoc] using hd 0 (by omega) h1 1 (by omega) (by omega)
          have h3 : ¬ p ∣ B₀ + 3 := by simpa [Nat.add_assoc] using hd 0 (by omega) h1 2 (by omega) (by omega)
          have h4 : ¬ p ∣ B₀ + 4 := by simpa [Nat.add_assoc] using hd 0 (by omega) h1 3 (by omega) (by omega)
          have hb2 : blockDeficit ((B₀ + 2) * (B₀ + 4)) ((B₀ + 3) ^ 2) true p = 0 :=
            hzero_block _ _ (hp.not_dvd_mul h2 h4) (fun h => h3 (hp.dvd_of_dvd_pow h))
          have hveq : ((B₀ + 1) * (B₀ + 3)).factorization p = v := by
            have h2z : (B₀ + 2).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h2
            have h3z : (B₀ + 3).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h3
            have h4z : (B₀ + 4).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h4
            rw [hv_fac, Nat.factorization_mul (by positivity) (by positivity), h2z, h3z, h4z]
            simp only [Finsupp.coe_add, Pi.add_apply]; omega
          simp only [blockDeficit, lowDeficitT, lowDeficitF, ite_true] at hb2 ⊢
          rw [hb2, add_zero, Nat.factorization_eq_zero_of_not_dvd (fun h => h2 (hp.dvd_of_dvd_pow h)), hveq]
          simp only [show lowDeficitTQ 0 = 0 from rfl, Rat.cast_zero, add_zero]
          have hnn : (0 : ℝ) ≤ (lowDeficitTQ (2 * v) : ℝ) := by exact_mod_cast lowDeficitTQ_nonneg (2 * v)
          push_cast; linarith
        · by_cases h2 : p ∣ B₀ + 2
          · have h2' : p ∣ B₀ + 1 + 1 := by simpa [Nat.add_assoc] using h2
            have h3 : ¬ p ∣ B₀ + 3 := by simpa [Nat.add_assoc] using hd 1 (by omega) h2' 2 (by omega) (by omega)
            have h4 : ¬ p ∣ B₀ + 4 := by simpa [Nat.add_assoc] using hd 1 (by omega) h2' 3 (by omega) (by omega)
            have hveq : (B₀ + 2).factorization p = v := by
              have h1z : (B₀ + 1).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h1
              have h3z : (B₀ + 3).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h3
              have h4z : (B₀ + 4).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h4
              rw [hv_fac, h1z, h3z, h4z]; omega
            simp only [blockDeficit, lowDeficitT, lowDeficitF, ite_true]
            rw [Nat.factorization_eq_zero_of_not_dvd (hp.not_dvd_mul h1 h3),
              Nat.factorization_eq_zero_of_not_dvd (fun h => h3 (hp.dvd_of_dvd_pow h)),
              Nat.factorization_pow, Nat.factorization_mul (by positivity) (by positivity)]
            simp only [Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
            rw [Nat.factorization_eq_zero_of_not_dvd h4, hveq]
            simp only [add_zero, show lowDeficitFQ 0 = 0 from rfl, show lowDeficitTQ 0 = 0 from rfl, Rat.cast_zero, zero_add]
            push_cast; linarith
          · by_cases h3 : p ∣ B₀ + 3
            · have h3' : p ∣ B₀ + 1 + 2 := by simpa [Nat.add_assoc] using h3
              have h4 : ¬ p ∣ B₀ + 4 := by simpa [Nat.add_assoc] using hd 2 (by omega) h3' 3 (by omega) (by omega)
              have hveq : (B₀ + 3).factorization p = v := by
                rw [hv_fac, Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2,
                  Nat.factorization_eq_zero_of_not_dvd h4]; omega
              simp only [blockDeficit, lowDeficitT, lowDeficitF, ite_true]
              rw [Nat.factorization_eq_zero_of_not_dvd (fun h => h2 (hp.dvd_of_dvd_pow h)),
                Nat.factorization_eq_zero_of_not_dvd (hp.not_dvd_mul h2 h4),
                Nat.factorization_pow, Nat.factorization_mul (by positivity) (by positivity)]
              simp only [Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
              rw [Nat.factorization_eq_zero_of_not_dvd h1, hveq]
              simp only [zero_add, show lowDeficitFQ 0 = 0 from rfl, show lowDeficitTQ 0 = 0 from rfl, Rat.cast_zero, add_zero]
              push_cast; linarith
            · by_cases h4 : p ∣ B₀ + 4
              · have hb1 : blockDeficit ((B₀ + 1) * (B₀ + 3)) ((B₀ + 2) ^ 2) true p = 0 :=
                  hzero_block _ _ (hp.not_dvd_mul h1 h3) (fun h => h2 (hp.dvd_of_dvd_pow h))
                have hveq : ((B₀ + 2) * (B₀ + 4)).factorization p = v := by
                  rw [hv_fac, Nat.factorization_mul (by positivity) (by positivity)]
                  simp only [Finsupp.coe_add, Pi.add_apply]
                  rw [Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2,
                    Nat.factorization_eq_zero_of_not_dvd h3]
                simp only [blockDeficit, lowDeficitT, lowDeficitF, ite_true] at hb1 ⊢
                rw [hb1, zero_add, Nat.factorization_eq_zero_of_not_dvd (fun h => h3 (hp.dvd_of_dvd_pow h)), hveq]
                simp only [show lowDeficitTQ 0 = 0 from rfl, Rat.cast_zero, add_zero]
                have hnn : (0 : ℝ) ≤ (lowDeficitTQ (2 * v) : ℝ) := by exact_mod_cast lowDeficitTQ_nonneg (2 * v)
                push_cast; linarith
              · have hb1 := hzero_block ((B₀ + 1) * (B₀ + 3)) ((B₀ + 2) ^ 2) (hp.not_dvd_mul h1 h3) (fun h => h2 (hp.dvd_of_dvd_pow h))
                have hb2 := hzero_block ((B₀ + 2) * (B₀ + 4)) ((B₀ + 3) ^ 2) (hp.not_dvd_mul h2 h4) (fun h => h3 (hp.dvd_of_dvd_pow h))
                rw [hb1, hb2, add_zero]
                exact_mod_cast add_nonneg (lowDeficitFQ_nonneg _) (lowDeficitTQ_nonneg _)
      | 5 =>
        have hprod5 : (∏ i ∈ Finset.range 5, (B₀ + 1 + i)) =
            (B₀ + 1) * (B₀ + 2) * (B₀ + 3) * (B₀ + 4) * (B₀ + 5) := by
          simp [Finset.prod_range_succ, Nat.add_assoc]
        rw [hprod5]
        simp only [blocks, List.foldl_cons, List.foldl_nil, zero_add, Nat.cast_one, one_mul, Nat.cast_ofNat,
          regimeDeficitQ, show (5 : ℕ) ≠ 2 by omega, show (5 : ℕ) ≠ 4 by omega, ite_false,
          show (5 : ℕ) % 3 = 2 by omega, ite_true, D_mod2Q]
        let v := ((B₀ + 1) * (B₀ + 2) * (B₀ + 3) * (B₀ + 4) * (B₀ + 5)).factorization p
        have hv_fac : v = (B₀ + 1).factorization p + (B₀ + 2).factorization p +
            (B₀ + 3).factorization p + (B₀ + 4).factorization p + (B₀ + 5).factorization p :=
          fac_prod5 (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        have hd : ∀ i < 5, p ∣ B₀ + 1 + i → ∀ j < 5, j ≠ i → ¬ p ∣ B₀ + 1 + j := by
          intro i hi hpi j hj hne hpj
          exact hne (prod_consec_prime_unique hp hk₀p hj hi hpj hpi)
        have hzero_block (Q L : ℕ) (sw : Bool) (hQ : ¬ p ∣ Q) (hL : ¬ p ∣ L) :
            blockDeficit Q L sw p = 0 :=
          blockDeficit_zero sw (Nat.factorization_eq_zero_of_not_dvd hQ) (Nat.factorization_eq_zero_of_not_dvd hL)
        have hd_max_nn : 0 ≤ (D_mod2Q v : ℝ) := by
          have : 0 ≤ 4 * lowDeficitFQ v := mul_nonneg (by norm_num) (lowDeficitFQ_nonneg v)
          exact_mod_cast this.trans (le_trans (le_max_right _ _) (le_max_right _ _))
        by_cases h1 : p ∣ B₀ + 1
        · have h2 : ¬ p ∣ B₀ + 2 := by simpa [Nat.add_assoc] using hd 0 (by omega) h1 1 (by omega) (by omega)
          have h3 : ¬ p ∣ B₀ + 3 := by simpa [Nat.add_assoc] using hd 0 (by omega) h1 2 (by omega) (by omega)
          have h4 : ¬ p ∣ B₀ + 4 := by simpa [Nat.add_assoc] using hd 0 (by omega) h1 3 (by omega) (by omega)
          have h5 : ¬ p ∣ B₀ + 5 := by simpa [Nat.add_assoc] using hd 0 (by omega) h1 4 (by omega) (by omega)
          have hb2 := hzero_block (B₀ + 4) (B₀ + 5) false h4 h5
          have hb3 := hzero_block (B₀ + 4) (B₀ + 5) true h4 h5
          have hb6 := hzero_block ((B₀ + 3) * (B₀ + 5)) ((B₀ + 4) ^ 2) true (hp.not_dvd_mul h3 h5) (fun h => h4 (hp.dvd_of_dvd_pow h))
          have hv1 : (B₀ + 1).factorization p = v := by
            rw [hv_fac, Nat.factorization_eq_zero_of_not_dvd h2, Nat.factorization_eq_zero_of_not_dvd h3,
              Nat.factorization_eq_zero_of_not_dvd h4, Nat.factorization_eq_zero_of_not_dvd h5]; omega
          simp only [blockDeficit, lowDeficitT, lowDeficitF, ite_true, Bool.false_eq_true, ite_false] at hb2 hb3 hb6 ⊢
          rw [hb2, hb3, hb6, Nat.factorization_eq_zero_of_not_dvd (fun h => h2 (hp.dvd_of_dvd_pow h)),
            Nat.factorization_eq_zero_of_not_dvd h2,
            Nat.factorization_mul (by positivity) (by positivity)]
          simp only [Finsupp.coe_add, Pi.add_apply]
          rw [Nat.factorization_eq_zero_of_not_dvd h3, hv1]
          simp only [add_zero, show lowDeficitTQ 0 = 0 from rfl, show lowDeficitFQ 0 = 0 from rfl, Rat.cast_zero, mul_zero, zero_add]
          have hle : (3 * lowDeficitFQ v + lowDeficitTQ v : ℚ) ≤ D_mod2Q v :=
            (le_max_right _ _).trans (le_max_left _ _)
          have hle' : ((3 * lowDeficitFQ v + lowDeficitTQ v : ℚ) : ℝ) ≤ (D_mod2Q v : ℝ) := by exact_mod_cast hle
          unfold D_mod2Q at hle'
          push_cast at hle' ⊢; linarith
        · by_cases h2 : p ∣ B₀ + 2
          · have h2' : p ∣ B₀ + 1 + 1 := by simpa [Nat.add_assoc] using h2
            have h3 : ¬ p ∣ B₀ + 3 := by simpa [Nat.add_assoc] using hd 1 (by omega) h2' 2 (by omega) (by omega)
            have h4 : ¬ p ∣ B₀ + 4 := by simpa [Nat.add_assoc] using hd 1 (by omega) h2' 3 (by omega) (by omega)
            have h5 : ¬ p ∣ B₀ + 5 := by simpa [Nat.add_assoc] using hd 1 (by omega) h2' 4 (by omega) (by omega)
            have hb2 := hzero_block (B₀ + 4) (B₀ + 5) false h4 h5
            have hb3 := hzero_block (B₀ + 4) (B₀ + 5) true h4 h5
            have hb6 := hzero_block ((B₀ + 3) * (B₀ + 5)) ((B₀ + 4) ^ 2) true (hp.not_dvd_mul h3 h5) (fun h => h4 (hp.dvd_of_dvd_pow h))
            have hv2 : (B₀ + 2).factorization p = v := by
              rw [hv_fac, Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h3,
                Nat.factorization_eq_zero_of_not_dvd h4, Nat.factorization_eq_zero_of_not_dvd h5]; omega
            simp only [blockDeficit, lowDeficitT, lowDeficitF, ite_true, Bool.false_eq_true, ite_false] at hb2 hb3 hb6 ⊢
            rw [hb2, hb3, hb6, Nat.factorization_eq_zero_of_not_dvd (hp.not_dvd_mul h1 h3),
              Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_pow]
            simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
            rw [hv2]
            simp only [show lowDeficitTQ 0 = 0 from rfl, show lowDeficitFQ 0 = 0 from rfl, Rat.cast_zero, mul_zero, zero_add, add_zero]
            have hle : (2 * lowDeficitTQ (2 * v) + lowDeficitTQ v + lowDeficitFQ v : ℚ) ≤ D_mod2Q v :=
              (le_max_left _ _).trans (le_max_right _ _)
            have hle' : ((2 * lowDeficitTQ (2 * v) + lowDeficitTQ v + lowDeficitFQ v : ℚ) : ℝ) ≤ (D_mod2Q v : ℝ) := by
              exact_mod_cast hle
            unfold D_mod2Q at hle'
            push_cast at hle' ⊢; linarith
          · by_cases h3 : p ∣ B₀ + 3
            · have h3' : p ∣ B₀ + 1 + 2 := by simpa [Nat.add_assoc] using h3
              have h4 : ¬ p ∣ B₀ + 4 := by simpa [Nat.add_assoc] using hd 2 (by omega) h3' 3 (by omega) (by omega)
              have h5 : ¬ p ∣ B₀ + 5 := by simpa [Nat.add_assoc] using hd 2 (by omega) h3' 4 (by omega) (by omega)
              have hb2 := hzero_block (B₀ + 4) (B₀ + 5) false h4 h5
              have hb3 := hzero_block (B₀ + 4) (B₀ + 5) true h4 h5
              have hb4 := hzero_block (B₀ + 1) (B₀ + 2) false h1 h2
              have hb5 := hzero_block (B₀ + 1) (B₀ + 2) true h1 h2
              have hv3 : (B₀ + 3).factorization p = v := by
                rw [hv_fac, Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2,
                  Nat.factorization_eq_zero_of_not_dvd h4, Nat.factorization_eq_zero_of_not_dvd h5]; omega
              simp only [blockDeficit, lowDeficitT, lowDeficitF, ite_true] at hb2 hb3 hb4 hb5 ⊢
              rw [hb2, hb3, hb4, hb5,
                Nat.factorization_eq_zero_of_not_dvd (fun h => h2 (hp.dvd_of_dvd_pow h)),
                Nat.factorization_eq_zero_of_not_dvd (fun h => h4 (hp.dvd_of_dvd_pow h)),
                Nat.factorization_mul (by positivity) (by positivity),
                Nat.factorization_mul (by positivity) (by positivity)]
              simp only [Finsupp.coe_add, Pi.add_apply]
              rw [Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h5, hv3]
              simp only [zero_add, add_zero, show lowDeficitTQ 0 = 0 from rfl, Rat.cast_zero, mul_zero]
              have hle : (4 * lowDeficitFQ v : ℚ) ≤ D_mod2Q v :=
                (le_max_right _ _).trans (le_max_right _ _)
              have hle' : ((4 * lowDeficitFQ v : ℚ) : ℝ) ≤ (D_mod2Q v : ℝ) := by exact_mod_cast hle
              unfold D_mod2Q at hle'
              push_cast at hle' ⊢; linarith
            · by_cases h4 : p ∣ B₀ + 4
              · have h4' : p ∣ B₀ + 1 + 3 := by simpa [Nat.add_assoc] using h4
                have h5 : ¬ p ∣ B₀ + 5 := by simpa [Nat.add_assoc] using hd 3 (by omega) h4' 4 (by omega) (by omega)
                have hb1 := hzero_block ((B₀ + 1) * (B₀ + 3)) ((B₀ + 2) ^ 2) true (hp.not_dvd_mul h1 h3) (fun h => h2 (hp.dvd_of_dvd_pow h))
                have hb4 := hzero_block (B₀ + 1) (B₀ + 2) false h1 h2
                have hb5 := hzero_block (B₀ + 1) (B₀ + 2) true h1 h2
                have hv4 : (B₀ + 4).factorization p = v := by
                  rw [hv_fac, Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2,
                    Nat.factorization_eq_zero_of_not_dvd h3, Nat.factorization_eq_zero_of_not_dvd h5]; omega
                simp only [blockDeficit, lowDeficitT, lowDeficitF, ite_true, Bool.false_eq_true, ite_false] at hb1 hb4 hb5 ⊢
                rw [hb1, hb4, hb5, Nat.factorization_eq_zero_of_not_dvd h5,
                  Nat.factorization_eq_zero_of_not_dvd (hp.not_dvd_mul h3 h5),
                  Nat.factorization_pow]
                simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
                rw [hv4]
                simp only [show lowDeficitTQ 0 = 0 from rfl, show lowDeficitFQ 0 = 0 from rfl, Rat.cast_zero, mul_zero, zero_add, add_zero]
                have hle : (2 * lowDeficitTQ (2 * v) + lowDeficitTQ v + lowDeficitFQ v : ℚ) ≤ D_mod2Q v :=
                  (le_max_left _ _).trans (le_max_right _ _)
                have hle' : ((2 * lowDeficitTQ (2 * v) + lowDeficitTQ v + lowDeficitFQ v : ℚ) : ℝ) ≤ (D_mod2Q v : ℝ) := by
                  exact_mod_cast hle
                unfold D_mod2Q at hle'
                push_cast at hle' ⊢; linarith
              · by_cases h5 : p ∣ B₀ + 5
                · have hb1 := hzero_block ((B₀ + 1) * (B₀ + 3)) ((B₀ + 2) ^ 2) true (hp.not_dvd_mul h1 h3) (fun h => h2 (hp.dvd_of_dvd_pow h))
                  have hb4 := hzero_block (B₀ + 1) (B₀ + 2) false h1 h2
                  have hb5 := hzero_block (B₀ + 1) (B₀ + 2) true h1 h2
                  have hv5 : (B₀ + 5).factorization p = v := by
                    rw [hv_fac, Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2,
                      Nat.factorization_eq_zero_of_not_dvd h3, Nat.factorization_eq_zero_of_not_dvd h4]; omega
                  simp only [blockDeficit, lowDeficitT, lowDeficitF, ite_true, Bool.false_eq_true, ite_false] at hb1 hb4 hb5 ⊢
                  rw [hb1, hb4, hb5, Nat.factorization_eq_zero_of_not_dvd h4,
                    Nat.factorization_eq_zero_of_not_dvd (fun h => h4 (hp.dvd_of_dvd_pow h)),
                    Nat.factorization_mul (by positivity) (by positivity)]
                  simp only [Finsupp.coe_add, Pi.add_apply]
                  rw [Nat.factorization_eq_zero_of_not_dvd h3, hv5]
                  simp only [zero_add, show lowDeficitTQ 0 = 0 from rfl, show lowDeficitFQ 0 = 0 from rfl, Rat.cast_zero, mul_zero, add_zero]
                  have hle : (3 * lowDeficitFQ v + lowDeficitTQ v : ℚ) ≤ D_mod2Q v :=
                    (le_max_right _ _).trans (le_max_left _ _)
                  have hle' : ((3 * lowDeficitFQ v + lowDeficitTQ v : ℚ) : ℝ) ≤ (D_mod2Q v : ℝ) := by exact_mod_cast hle
                  unfold D_mod2Q at hle'
                  push_cast at hle' ⊢; linarith
                · have hb1 := hzero_block ((B₀ + 1) * (B₀ + 3)) ((B₀ + 2) ^ 2) true (hp.not_dvd_mul h1 h3) (fun h => h2 (hp.dvd_of_dvd_pow h))
                  have hb2 := hzero_block (B₀ + 4) (B₀ + 5) false h4 h5
                  have hb3 := hzero_block (B₀ + 4) (B₀ + 5) true h4 h5
                  have hb4 := hzero_block (B₀ + 1) (B₀ + 2) false h1 h2
                  have hb5 := hzero_block (B₀ + 1) (B₀ + 2) true h1 h2
                  have hb6 := hzero_block ((B₀ + 3) * (B₀ + 5)) ((B₀ + 4) ^ 2) true (hp.not_dvd_mul h3 h5) (fun h => h4 (hp.dvd_of_dvd_pow h))
                  rw [hb1, hb2, hb3, hb4, hb5, hb6]
                  unfold D_mod2Q at hd_max_nn
                  linarith
      | k' + 6 =>
        simp only [blocks, List.foldl_cons, zero_add]
        rw [foldl_add_const]
        have hsplit : ∏ i ∈ Finset.range (k' + 6), (B₀ + 1 + i) =
            (∏ i ∈ Finset.range 3, (B₀ + 1 + i)) * (∏ i ∈ Finset.range (k' + 3), (B₀ + 3 + 1 + i)) := by
          rw [show k' + 6 = 3 + (k' + 3) by omega, Finset.prod_range_add]
          congr 1; refine Finset.prod_congr rfl fun i _ => by omega
        rw [hsplit]
        by_cases hhead : p ∣ (B₀ + 1) * (B₀ + 3) * (B₀ + 2) ^ 2
        · have htail_ndvd : ∀ i ∈ Finset.range (k' + 3), ¬ p ∣ (B₀ + 3 + 1 + i) := by
            intro i hi hpi
            have hi' : i < k' + 3 := Finset.mem_range.mp hi
            have hpi' : p ∣ B₀ + 1 + (i + 3) := by convert hpi using 1; omega
            rcases hp.dvd_mul.mp hhead with h13 | h2sq
            · rcases hp.dvd_mul.mp h13 with h1 | h3
              · exact absurd (prod_consec_prime_unique hp hk₀p (by omega : 0 < k' + 6) (by omega : i + 3 < k' + 6) h1 hpi') (by omega)
              · exact absurd (prod_consec_prime_unique hp hk₀p (by omega : 2 < k' + 6) (by omega : i + 3 < k' + 6) h3 hpi') (by omega)
            · exact absurd (prod_consec_prime_unique hp hk₀p (by omega : 1 < k' + 6) (by omega : i + 3 < k' + 6) (hp.dvd_of_dvd_pow h2sq) hpi') (by omega)
          have htail_zero : ∀ e ∈ blocks (B₀ + 3) (k' + 3), (e.Q * e.L).factorization p = 0 := by
            intro e he
            have hdvd := blocks_dvd_prod_sq (B₀ + 3) (k' + 3) e he
            apply Nat.factorization_eq_zero_of_not_dvd
            intro hep
            have hprod_dvd : p ∣ ∏ i ∈ Finset.range (k' + 3), (B₀ + 3 + 1 + i) :=
              hp.dvd_of_dvd_pow (dvd_trans hep hdvd)
            obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hprod_dvd
            exact htail_ndvd i hi hpi
          have htail_zero : ∀ e ∈ blocks (B₀ + 3) (k' + 3), ¬ p ∣ e.Q * e.L := by
            intro e he hep
            have hdvd := blocks_dvd_prod_sq (B₀ + 3) (k' + 3) e he
            have hprod_dvd : p ∣ ∏ i ∈ Finset.range (k' + 3), (B₀ + 3 + 1 + i) :=
              hp.dvd_of_dvd_pow (dvd_trans hep hdvd)
            obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hprod_dvd
            exact htail_ndvd i hi hpi
          have hfold_zero : (blocks (B₀ + 3) (k' + 3)).foldl
              (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 = 0 := by
            have : ∀ l : List BlockEntry, (∀ e ∈ l, ¬ p ∣ e.Q * e.L) →
                l.foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 = 0 := by
              intro l hl
              induction l with
              | nil => rfl
              | cons x xs ihl =>
                simp only [List.foldl_cons, zero_add]
                rw [foldl_add_const, ihl (fun q hq => hl q (by simp [hq]))]
                have hnd := hl x (by simp)
                have hQ : x.Q.factorization p = 0 :=
                  Nat.factorization_eq_zero_of_not_dvd (fun h => hnd (dvd_mul_of_dvd_left h _))
                have hL : x.L.factorization p = 0 :=
                  Nat.factorization_eq_zero_of_not_dvd (fun h => hnd (dvd_mul_of_dvd_right h _))
                rw [blockDeficit_zero x.swap hQ hL, mul_zero, add_zero]
            exact this _ htail_zero
          rw [hfold_zero, add_zero]
          have hprod_tail_ndvd : ¬ p ∣ ∏ i ∈ Finset.range (k' + 3), (B₀ + 3 + 1 + i) := by
            intro h
            obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
            exact htail_ndvd i hi hpi
          rw [Nat.factorization_mul (Finset.prod_ne_zero_iff.mpr fun i _ => by omega)
            (Finset.prod_ne_zero_iff.mpr fun i _ => by omega)]
          simp only [Finsupp.coe_add, Pi.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hprod_tail_ndvd, add_zero]
          have hprod3 : (∏ i ∈ Finset.range 3, (B₀ + 1 + i)) = (B₀ + 1) * (B₀ + 2) * (B₀ + 3) := by
            simp [Finset.prod_range_succ, Nat.add_assoc]
          rw [hprod3]
          have h3p : 3 < p := lt_of_le_of_lt (by omega : 3 ≤ k' + 6) hk₀p
          have hb3 := prod3_swap_bound (B := B₀) hp h3p
          dsimp only at hb3
          simp only [regimeDeficitQ, show k' + 6 ≠ 2 by omega, show k' + 6 ≠ 4 by omega, ite_false]
          split_ifs with hmod
          · push_cast
            have hle : (4 * max (lowDeficitFQ (((B₀ + 1) * (B₀ + 2) * (B₀ + 3)).factorization p))
                (lowDeficitTQ (2 * ((B₀ + 1) * (B₀ + 2) * (B₀ + 3)).factorization p)) : ℚ) ≤
                D_mod2Q (((B₀ + 1) * (B₀ + 2) * (B₀ + 3)).factorization p) :=
              (le_max_left _ _).trans (le_max_left _ _)
            have hle' : ((4 * max (lowDeficitFQ (((B₀ + 1) * (B₀ + 2) * (B₀ + 3)).factorization p))
                (lowDeficitTQ (2 * ((B₀ + 1) * (B₀ + 2) * (B₀ + 3)).factorization p)) : ℚ) : ℝ) ≤
                (D_mod2Q (((B₀ + 1) * (B₀ + 2) * (B₀ + 3)).factorization p) : ℝ) := by exact_mod_cast hle
            push_cast at hle'
            linarith
          · unfold D_mod01Q; push_cast; linarith
        · have hQ : ¬ p ∣ (B₀ + 1) * (B₀ + 3) := fun h => hhead (dvd_mul_of_dvd_left h _)
          have hL : ¬ p ∣ (B₀ + 2) ^ 2 := fun h => hhead (dvd_mul_of_dvd_right h _)
          rw [blockDeficit_zero true (Nat.factorization_eq_zero_of_not_dvd hQ)
            (Nat.factorization_eq_zero_of_not_dvd hL), mul_zero, zero_add]
          have hhead_prod_ndvd : ¬ p ∣ ∏ i ∈ Finset.range 3, (B₀ + 1 + i) := by
            intro h
            simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
            apply hhead
            rcases hp.dvd_mul.mp h with h12 | h3
            · rcases hp.dvd_mul.mp h12 with h1 | h2
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _
              · exact dvd_mul_of_dvd_right (dvd_pow h2 (by norm_num)) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _
          rw [Nat.factorization_mul (Finset.prod_ne_zero_iff.mpr fun i _ => by omega)
            (Finset.prod_ne_zero_iff.mpr fun i _ => by omega)]
          simp only [Finsupp.coe_add, Pi.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hhead_prod_ndvd, zero_add]
          have ih' := ih (k' + 3) (by omega) (B₀ + 3) (by omega) (by omega)
          refine ih'.trans ?_
          by_cases h4 : k' + 3 = 4
          · have h7 : k' + 6 = 7 := by omega
            simp only [regimeDeficitQ, h4, h7, show (4 : ℕ) ≠ 2 by omega, show (7 : ℕ) ≠ 2 by omega,
              show (7 : ℕ) ≠ 4 by omega, show (7 : ℕ) % 3 ≠ 2 by omega, ite_false, ite_true]
            exact_mod_cast D_ov4_le_mod01 ((∏ i ∈ Finset.range 4, (B₀ + 3 + 1 + i)).factorization p)
          · have hmod_eq : (k' + 6) % 3 = (k' + 3) % 3 := by omega
            simp only [regimeDeficitQ, show k' + 3 ≠ 2 by omega, show k' + 6 ≠ 2 by omega,
              show k' + 6 ≠ 4 by omega, h4, ite_false, hmod_eq, le_rfl]
  rcases lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · simp only [blocks, List.foldl_nil, regimeDeficitQ, show (0 : ℕ) ≠ 2 by omega,
        show (0 : ℕ) ≠ 4 by omega, show (0 : ℕ) % 3 ≠ 2 by omega, ite_false, D_mod01Q]
      exact_mod_cast mul_nonneg (by norm_num) (le_trans (lowDeficitFQ_nonneg _) (le_max_left _ _))
    · simp only [blocks, List.foldl_nil, regimeDeficitQ, show (1 : ℕ) ≠ 2 by omega,
        show (1 : ℕ) ≠ 4 by omega, show (1 : ℕ) % 3 ≠ 2 by omega, ite_false, D_mod01Q]
      exact_mod_cast mul_nonneg (by norm_num) (le_trans (lowDeficitFQ_nonneg _) (le_max_left _ _))
  · exact haux B k le_rfl hk2

lemma sum_lowDeficit_blocks_le {A B k : ℕ} (hk : 2 ≤ k) (_hA : 1 ≤ A)
    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i)) :
    blockPrimeSum B k ≤
      (∑ q ∈ A.factorial.primeFactors, (regimeDeficitQ k (A.factorial.factorization q) : ℝ) * Real.log q) +
        0.81718 * (sumW k : ℝ) * (Real.log 4 * k) := by
  let P := A.factorial.primeFactors
  have hsub_pf : ∀ e ∈ blocks B k, (e.Q * e.L).primeFactors ⊆ P := by
    intro e he p hp
    have hdvd := blocks_dvd_prod_sq B k e he
    rw [← hEq] at hdvd
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ A.factorial ^ 2 := (Nat.dvd_of_mem_primeFactors hp).trans hdvd
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp_prime.dvd_of_dvd_pow hp_dvd, (Nat.factorial_pos A).ne'⟩
  have hterm : ∀ e ∈ blocks B k,
      (e.w : ℝ) * ∑ p ∈ (e.Q * e.L).primeFactors, blockDeficit e.Q e.L e.swap p * Real.log p ≤
      (e.w : ℝ) * ∑ p ∈ P, blockDeficit e.Q e.L e.swap p * Real.log p := by
    intro e he
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (hsub_pf e he) ?_) (by positivity)
    intro p hp _
    exact mul_nonneg (blockDeficit_nonneg _ _ _ _)
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
  have hfold_le : ∀ (l : List BlockEntry), (∀ e ∈ l, e ∈ blocks B k) →
      l.foldl (fun acc e => acc + (e.w : ℝ) * ∑ p ∈ ((e.Q * e.L).primeFactors : Finset ℕ),
        blockDeficit e.Q e.L e.swap p * Real.log (p : ℝ)) 0 ≤
      ∑ p ∈ P, l.foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 * Real.log (p : ℝ) := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, zero_add]
      rw [foldl_add_const]
      have hx := hterm x (hl x (by simp))
      have hxs := ih (fun q hq => hl q (by simp [hq]))
      have hmul_eq : (x.w : ℝ) * ∑ p ∈ P, blockDeficit x.Q x.L x.swap p * Real.log (p : ℝ) =
          ∑ p ∈ P, ((x.w : ℝ) * blockDeficit x.Q x.L x.swap p) * Real.log (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      have hswap : ∑ p ∈ P, ((x.w : ℝ) * blockDeficit x.Q x.L x.swap p) * Real.log (p : ℝ) +
          ∑ p ∈ P, xs.foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 * Real.log (p : ℝ) =
          ∑ p ∈ P, xs.foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p)
            ((x.w : ℝ) * blockDeficit x.Q x.L x.swap p) * Real.log (p : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [foldl_add_const (init := (x.w : ℝ) * blockDeficit x.Q x.L x.swap p)]; ring
      linarith
  have h1 := hfold_le (blocks B k) (fun _ h => h)
  change blockPrimeSum B k ≤ _ at h1
  refine h1.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ k)]
  have hD_nn : ∀ v, (0 : ℝ) ≤ (regimeDeficitQ k v : ℝ) := by
    intro v
    unfold regimeDeficitQ D_avg2Q D_ov4Q D_mod01Q D_mod2Q
    split_ifs
    · exact_mod_cast add_nonneg (lowDeficitTQ_nonneg v) (lowDeficitFQ_nonneg v)
    · exact_mod_cast add_nonneg (lowDeficitFQ_nonneg v) (lowDeficitTQ_nonneg (2 * v))
    · have : 0 ≤ 4 * lowDeficitFQ v := mul_nonneg (by norm_num) (lowDeficitFQ_nonneg v)
      exact_mod_cast this.trans (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact_mod_cast mul_nonneg (by norm_num) ((lowDeficitFQ_nonneg v).trans (le_max_left _ _))
  have hhi : ∑ p ∈ P.filter (fun p => ¬ p ≤ k),
      (blocks B k).foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 * Real.log p ≤
      ∑ p ∈ P, (regimeDeficitQ k (A.factorial.factorization p) : ℝ) * Real.log p := by
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun p hp _ =>
        mul_nonneg (hD_nn _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)))
    have hp_mem : p ∈ P := (Finset.mem_filter.mp hp).1
    have hp_gt : k < p := Nat.lt_of_not_le (Finset.mem_filter.mp hp).2
    have hp_pr := Nat.prime_of_mem_primeFactors hp_mem
    have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
    rw [hEq]
    exact mul_le_mul_of_nonneg_right (blocks_prime_sum_le B k p hp_pr hp_gt) hlog_nn
  have hlo : ∑ p ∈ P.filter (fun p => p ≤ k),
      (blocks B k).foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 * Real.log p ≤
      0.81718 * (sumW k : ℝ) * (Real.log 4 * k) := by
    have hvalid := blocks_valid B k
    have hfold_bound : ∀ (l : List BlockEntry), (∀ e ∈ l, 1 + e.Q = e.L) → ∀ (p : ℕ), Nat.Prime p →
        l.foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 ≤
        0.81718 * l.foldl (fun acc e => acc + (e.w : ℝ)) 0 := by
      intro l hl p hp
      induction l with
      | nil => simp
      | cons x xs ih =>
        have hadd_w : xs.foldl (fun acc e => acc + (e.w : ℝ)) (x.w : ℝ) =
            (x.w : ℝ) + xs.foldl (fun acc e => acc + (e.w : ℝ)) 0 :=
          foldl_add_const xs (fun e => (e.w : ℝ)) (x.w : ℝ)
        simp only [List.foldl_cons, zero_add]
        rw [foldl_add_const, hadd_w]
        have hcop : Nat.Coprime x.Q x.L := by
          have := hl x (by simp)
          simpa [← this] using (Nat.coprime_add_self_right (n := x.Q) (m := 1)).mpr (by simp)
        have hx_le := mul_le_mul_of_nonneg_left (blockDeficit_le_max hcop x.swap hp) (by positivity : (0 : ℝ) ≤ x.w)
        have hxs := ih (fun e he => hl e (by simp [he]))
        linarith
    calc ∑ p ∈ P.filter (fun p => p ≤ k),
          (blocks B k).foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 * Real.log p
        ≤ ∑ p ∈ P.filter (fun p => p ≤ k), (0.81718 * (sumW k : ℝ)) * Real.log p := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
          have hfb := hfold_bound (blocks B k) (fun e he => (hvalid e he).1) p hp_pr
          rw [sumW_eq_foldl_real] at hfb
          exact mul_le_mul_of_nonneg_right hfb hlog_nn
      _ = 0.81718 * (sumW k : ℝ) * ∑ p ∈ P.filter (fun p => p ≤ k), Real.log p := by
          rw [← Finset.mul_sum]
      _ ≤ 0.81718 * (sumW k : ℝ) * Chebyshev.theta k := by
          gcongr
          rw [Chebyshev.theta_eq_sum_primesLE_log]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ =>
            Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
          intro p hp
          simp only [Finset.mem_filter] at hp
          exact Nat.mem_primesLE.mpr ⟨hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
      _ ≤ 0.81718 * (sumW k : ℝ) * (Real.log 4 * k) := by
          gcongr
          exact Chebyshev.theta_le_log4_mul_x (by positivity)
  linarith

private lemma factorial_factorization_of_lt_sq {p : ℕ} (hp : Nat.Prime p) (A : ℕ) (hA : A < p ^ 2) :
    A.factorial.factorization p = A / p := by
  induction A with
  | zero => simp
  | succ n ih =>
    have hns : n < p ^ 2 := lt_of_le_of_lt (Nat.le_succ n) hA
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_pos n).ne']
    simp only [Finsupp.coe_add, Pi.add_apply]
    rw [ih hns]
    by_cases hdvd : p ∣ n + 1
    · have hlt : ¬ p ^ 2 ∣ n + 1 := fun h => by
        have := Nat.le_of_dvd (Nat.succ_pos n) h; omega
      have hval1 : (n + 1).factorization p = 1 := by
        have hp_le : 0 < (n + 1).factorization p :=
          Nat.Prime.factorization_pos_of_dvd hp (Nat.succ_ne_zero n) hdvd
        have hp_lt : (n + 1).factorization p < 2 := by
          by_contra hge; push Not at hge
          exact hlt (dvd_trans (Nat.pow_dvd_pow p hge) (Nat.ordProj_dvd (n + 1) p))
        omega
      rw [hval1]
      obtain ⟨q, hq⟩ := hdvd
      have hdiv : (n + 1) / p = n / p + 1 := by
        rw [hq]
        have hq0 : 0 < q := by rcases Nat.eq_zero_or_pos q with rfl | hqpos; simp at hq; exact hqpos
        have hn_eq : n = p * (q - 1) + (p - 1) := by have := hp.pos; zify [hq0, this] at hq ⊢; linarith
        have hdiv_lhs : (p * q) / p = q := Nat.mul_div_cancel_left q hp.pos
        have hlt_p : p - 1 < p := Nat.sub_lt hp.pos Nat.zero_lt_one
        have hdiv_rhs : n / p = q - 1 := by rw [hn_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt_p, add_zero]
        rw [hdiv_lhs, hdiv_rhs]; exact (Nat.sub_add_cancel hq0).symm
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hdvd, zero_add]
      symm; exact Nat.succ_div_of_not_dvd hdvd

private lemma theta_sub_theta_eq {a b : ℕ} (hab : b ≤ a) :
    Chebyshev.theta a - Chebyshev.theta b =
      ∑ p ∈ a.primesLE.filter (fun p => b < p), Real.log p := by
  have hsplit : a.primesLE = a.primesLE.filter (fun p => p ≤ b) ∪ a.primesLE.filter (fun p => b < p) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_primesLE]
    exact ⟨fun h => if hpb : p ≤ b then Or.inl ⟨h, hpb⟩ else Or.inr ⟨h, by omega⟩, fun h => h.elim And.left And.left⟩
  have hdisj : Disjoint (a.primesLE.filter (fun p => p ≤ b)) (a.primesLE.filter (fun p => b < p)) := by
    rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  have heq_b : a.primesLE.filter (fun p => p ≤ b) = b.primesLE := by
    ext p; simp only [Finset.mem_filter, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_, hp⟩, hpb⟩ => ⟨hpb, hp⟩, fun ⟨hpb, hp⟩ => ⟨⟨hpb.trans hab, hp⟩, hpb⟩⟩
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
  nth_rw 1 [hsplit]
  rw [Finset.sum_union hdisj, heq_b]; ring

private lemma theta_le_div {A m : ℕ} (hA : 729 ≤ A) (hm1 : 1 ≤ m) (hm2 : m ≤ 27) :
    Chebyshev.theta (A / m : ℕ) ≤
      1.1056 * ((A : ℝ) / m) + 2 * (Real.log A) ^ 2 + 10 * Real.log A + 35 := by
  have hdiv_ge : 2 ≤ A / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hx2 : (2 : ℝ) ≤ ((A / m : ℕ) : ℝ) := by exact_mod_cast hdiv_ge
  have h1 := ChebyshevBound.theta_le_chebyshev ((A / m : ℕ) : ℝ) hx2
  have hfl : Nat.floor ((A / m : ℕ) : ℝ) = A / m := Nat.floor_natCast (A / m)
  rw [show (Chebyshev.theta (A / m : ℕ)) = Chebyshev.theta ((A / m : ℕ) : ℝ) from rfl]
  have h1' : Chebyshev.theta (A / m : ℕ) ≤ 1.1056 * ((A / m : ℕ) : ℝ) +
      2 * (Real.log ((A / m : ℕ) : ℝ)) ^ 2 + 10 * Real.log ((A / m : ℕ) : ℝ) + 35 := by
    simpa [Chebyshev.theta, hfl] using h1
  have hle_real : ((A / m : ℕ) : ℝ) ≤ (A : ℝ) / m := by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self A m
  have hle_A : ((A / m : ℕ) : ℝ) ≤ A := hle_real.trans (div_le_self (by positivity) (by exact_mod_cast hm1))
  have hlog : Real.log ((A / m : ℕ) : ℝ) ≤ Real.log A := Real.log_le_log (by linarith) hle_A
  have hlog_nn : 0 ≤ Real.log ((A / m : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hlog_sq : (Real.log ((A / m : ℕ) : ℝ)) ^ 2 ≤ (Real.log A) ^ 2 := by nlinarith
  linarith

private lemma theta_ge_div {A m : ℕ} (hA : 729 ≤ A) (hm1 : 2 ≤ m) (hm2 : m ≤ 27) :
    0.9212 * ((A : ℝ) / m) - 0.785 * Real.sqrt A - 1.769 * ((A : ℝ) ^ ((1 : ℝ) / 3)) -
      0.81 * (Real.log A) ^ 2 - 14.4 * Real.log A - 116 ≤ Chebyshev.theta (A / m : ℕ) := by
  have hdiv_ge : 2 ≤ A / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hx2 : (2 : ℝ) ≤ ((A / m : ℕ) : ℝ) := by exact_mod_cast hdiv_ge
  have hfl : Nat.floor ((A / m : ℕ) : ℝ) = A / m := Nat.floor_natCast (A / m)
  have h1 := ChebyshevBound.theta_ge_chebyshev ((A / m : ℕ) : ℝ) hx2
  have h1' : 0.9212 * ((A / m : ℕ) : ℝ) - 1.1056 * Real.sqrt ((A / m : ℕ) : ℝ) -
      2.2112 * (((A / m : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) -
      0.81 * (Real.log ((A / m : ℕ) : ℝ)) ^ 2 - 14.4 * Real.log ((A / m : ℕ) : ℝ) - 115 ≤
      Chebyshev.theta (A / m : ℕ) := by
    simpa [Chebyshev.theta, hfl] using h1
  have hle_real : ((A / m : ℕ) : ℝ) ≤ (A : ℝ) / m := by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self A m
  have hge_real : (A : ℝ) / m - 1 ≤ ((A / m : ℕ) : ℝ) := by
    have hlt : A < (A / m + 1) * m := by linarith [@Nat.lt_div_mul_add A m (by omega : 0 < m)]
    have hlt' : (A : ℝ) < ((A / m : ℕ) + 1 : ℝ) * m := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
  have hle_half : ((A / m : ℕ) : ℝ) ≤ (A : ℝ) / 2 :=
    hle_real.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hm1))
  have hsqrt_le : Real.sqrt ((A / m : ℕ) : ℝ) ≤ 0.71 * Real.sqrt A := by
    calc Real.sqrt ((A / m : ℕ) : ℝ)
        ≤ Real.sqrt ((0.71 : ℝ) ^ 2 * A) := Real.sqrt_le_sqrt (by linarith)
      _ = 0.71 * Real.sqrt A := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hcbrt_le : ((A / m : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ 0.80 * ((A : ℝ) ^ ((1 : ℝ) / 3)) := by
    have hpow08 : (0.80 : ℝ) ^ (3 : ℕ) = 0.512 := by norm_num
    have hbase : ((A / m : ℕ) : ℝ) ≤ (0.80 : ℝ) ^ (3 : ℕ) * A := by rw [hpow08]; linarith
    calc ((A / m : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
        ≤ ((0.80 : ℝ) ^ (3 : ℕ) * A) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      _ = ((0.80 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) * ((A : ℝ) ^ ((1 : ℝ) / 3)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = 0.80 * ((A : ℝ) ^ ((1 : ℝ) / 3)) := by
          rw [← Real.rpow_natCast (0.80 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
  have hle_A : ((A / m : ℕ) : ℝ) ≤ A := hle_real.trans (div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ m)))
  have hlog : Real.log ((A / m : ℕ) : ℝ) ≤ Real.log A := Real.log_le_log (by linarith) hle_A
  have hlog_nn : 0 ≤ Real.log ((A / m : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hlog_sq : (Real.log ((A / m : ℕ) : ℝ)) ^ 2 ≤ (Real.log A) ^ 2 := by nlinarith
  have h092 : 0.9212 * ((A : ℝ) / m) - 0.9212 ≤ 0.9212 * ((A / m : ℕ) : ℝ) := by linarith only [hge_real]
  have hsq_nn : 0 ≤ Real.sqrt A := Real.sqrt_nonneg _
  have hcb_nn : 0 ≤ (A : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hsq : 1.1056 * Real.sqrt ((A / m : ℕ) : ℝ) ≤ 0.785 * Real.sqrt A := by
    linarith only [hsqrt_le, hsq_nn]
  have hcb : 2.2112 * (((A / m : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) ≤ 1.769 * ((A : ℝ) ^ ((1 : ℝ) / 3)) := by
    linarith only [hcbrt_le, hcb_nn]
  linarith only [h1', h092, hsq, hcb, hlog, hlog_sq]

def abelPosSumAux (D : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => D 1
  | m + 2 => abelPosSumAux D (m + 1) + max 0 (D (m + 2) - D (m + 1)) / (m + 2 : ℚ)

def abelNegSumAux (D : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | m + 2 => abelNegSumAux D (m + 1) + min 0 (D (m + 2) - D (m + 1)) / (m + 2 : ℚ)

def abelPosErrAux (D : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => D 1
  | m + 2 => abelPosErrAux D (m + 1) + max 0 (D (m + 2) - D (m + 1))

def abelNegErrAux (D : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | m + 2 => abelNegErrAux D (m + 1) + max 0 (D (m + 1) - D (m + 2))

private lemma abel_telescope (D : ℕ → ℚ) (A : ℕ) (h0 : D 27 = 0) :
    ∑ m ∈ Finset.Icc 1 26, (D m : ℝ) * (Chebyshev.theta (A / m : ℕ) - Chebyshev.theta (A / (m + 1) : ℕ)) =
      (D 1 : ℝ) * Chebyshev.theta A +
      ∑ m ∈ Finset.Icc 2 27, ((D m - D (m - 1) : ℚ) : ℝ) * Chebyshev.theta (A / m : ℕ) := by
  have hsplit : ∑ m ∈ Finset.Icc 1 26, (D m : ℝ) * (Chebyshev.theta (A / m : ℕ) - Chebyshev.theta (A / (m + 1) : ℕ)) =
      ∑ m ∈ Finset.Icc 1 26, (D m : ℝ) * Chebyshev.theta (A / m : ℕ) -
      ∑ m ∈ Finset.Icc 1 26, (D m : ℝ) * Chebyshev.theta (A / (m + 1) : ℕ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have h1 : Finset.Icc 1 26 = insert 1 (Finset.Icc 2 26) := by decide
  have h2 : Finset.Icc 2 27 = insert 27 (Finset.Icc 2 26) := by decide
  have hshift : ∑ m ∈ Finset.Icc 1 26, (D m : ℝ) * Chebyshev.theta (A / (m + 1) : ℕ) =
      ∑ m ∈ Finset.Icc 2 27, (D (m - 1) : ℝ) * Chebyshev.theta (A / m : ℕ) := by
    refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro m₁ _ m₂ _ h; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m _; simp
  rw [hsplit, hshift]
  nth_rw 1 [h1]
  rw [Finset.sum_insert (by decide), Nat.div_one, h2]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide)]
  have hre : ∀ a b c d : ℝ, a + b - (c + d) = a + (-c + (b - d)) := fun _ _ _ _ => by ring
  rw [hre, ← Finset.sum_sub_distrib]
  simp only [Rat.cast_sub, Rat.cast_neg, h0, zero_sub]
  rw [show ∑ x ∈ Finset.Icc 2 26, ((D x : ℝ) * Chebyshev.theta (A / x : ℕ) - (D (x - 1) : ℝ) * Chebyshev.theta (A / x : ℕ)) =
      ∑ x ∈ Finset.Icc 2 26, ((D x : ℝ) - D (x - 1)) * Chebyshev.theta (A / x : ℕ) from
    Finset.sum_congr rfl fun m _ => by ring]
  ring

private lemma abel_Icc2_sum_le (D : ℕ → ℚ) (A : ℕ) (hA : 729 ≤ A) :
    ∑ m ∈ Finset.Icc 2 27, ((D m - D (m - 1) : ℚ) : ℝ) * Chebyshev.theta (A / m : ℕ) ≤
      (1.1056 * ((abelPosSumAux D 27 - D 1 : ℚ) : ℝ) + 0.9212 * ((abelNegSumAux D 27 : ℚ) : ℝ)) * (A : ℝ) +
      0.785 * ((abelNegErrAux D 27 : ℚ) : ℝ) * Real.sqrt A +
      1.769 * ((abelNegErrAux D 27 : ℚ) : ℝ) * ((A : ℝ) ^ ((1 : ℝ) / 3)) +
      (2 * ((abelPosErrAux D 27 - D 1 : ℚ) : ℝ) + 0.81 * ((abelNegErrAux D 27 : ℚ) : ℝ)) * (Real.log A) ^ 2 +
      (10 * ((abelPosErrAux D 27 - D 1 : ℚ) : ℝ) + 14.4 * ((abelNegErrAux D 27 : ℚ) : ℝ)) * Real.log A +
      (35 * ((abelPosErrAux D 27 - D 1 : ℚ) : ℝ) + 116 * ((abelNegErrAux D 27 : ℚ) : ℝ)) := by
  have haux : ∀ n : ℕ, 1 ≤ n → n ≤ 27 →
      ∑ m ∈ Finset.Icc 2 n, ((D m - D (m - 1) : ℚ) : ℝ) * Chebyshev.theta (A / m : ℕ) ≤
        (1.1056 * ((abelPosSumAux D n - D 1 : ℚ) : ℝ) + 0.9212 * ((abelNegSumAux D n : ℚ) : ℝ)) * (A : ℝ) +
        0.785 * ((abelNegErrAux D n : ℚ) : ℝ) * Real.sqrt A +
        1.769 * ((abelNegErrAux D n : ℚ) : ℝ) * ((A : ℝ) ^ ((1 : ℝ) / 3)) +
        (2 * ((abelPosErrAux D n - D 1 : ℚ) : ℝ) + 0.81 * ((abelNegErrAux D n : ℚ) : ℝ)) * (Real.log A) ^ 2 +
        (10 * ((abelPosErrAux D n - D 1 : ℚ) : ℝ) + 14.4 * ((abelNegErrAux D n : ℚ) : ℝ)) * Real.log A +
        (35 * ((abelPosErrAux D n - D 1 : ℚ) : ℝ) + 116 * ((abelNegErrAux D n : ℚ) : ℝ)) := by
    intro n hn1 hn27
    induction n with
    | zero => omega
    | succ k ih =>
      rcases k with _ | m
      · have hIcc : Finset.Icc 2 1 = ∅ := by decide
        rw [hIcc, Finset.sum_empty]
        simp [abelPosSumAux, abelNegSumAux, abelPosErrAux, abelNegErrAux]
      · have hm2 : 2 ≤ m + 2 := by omega
        have hsplit : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : m + 2 ∉ Finset.Icc 2 (m + 1) := by simp
        rw [hsplit, Finset.sum_insert hnotmem]
        have ih' := ih (by omega) (by omega)
        have hup := theta_le_div hA (by omega : 1 ≤ m + 2) (by omega : m + 2 ≤ 27)
        have hlo := theta_ge_div hA hm2 (by omega : m + 2 ≤ 27)
        set d : ℚ := D (m + 2) - D (m + 1)
        have hterm : ((d : ℚ) : ℝ) * Chebyshev.theta (A / (m + 2) : ℕ) ≤
            ((max 0 d : ℚ) : ℝ) * (1.1056 * ((A : ℝ) / ((m + 2 : ℕ) : ℝ)) + 2 * (Real.log A) ^ 2 + 10 * Real.log A + 35) +
            ((min 0 d : ℚ) : ℝ) * (0.9212 * ((A : ℝ) / ((m + 2 : ℕ) : ℝ)) - 0.785 * Real.sqrt A - 1.769 * ((A : ℝ) ^ ((1 : ℝ) / 3)) -
              0.81 * (Real.log A) ^ 2 - 14.4 * Real.log A - 116) := by
          by_cases hd : 0 ≤ d
          · have hd0 : (0 : ℝ) ≤ (d : ℝ) := Rat.cast_nonneg.mpr hd
            have hmax : max 0 d = d := max_eq_right hd
            have hmin : min 0 d = 0 := min_eq_left hd
            rw [hmax, hmin, Rat.cast_zero, zero_mul, add_zero]
            exact mul_le_mul_of_nonneg_left hup hd0
          · push Not at hd
            have hd0 : (d : ℝ) ≤ 0 := Rat.cast_nonpos.mpr hd.le
            have hmax : max 0 d = 0 := max_eq_left hd.le
            have hmin : min 0 d = d := min_eq_right hd.le
            rw [hmax, hmin, Rat.cast_zero, zero_mul, zero_add]
            exact mul_le_mul_of_nonpos_left hlo hd0
        have hmin_eq : -min 0 d = max 0 (D (m + 1) - D (m + 2)) := by
          dsimp [d]; by_cases hd : 0 ≤ D (m + 2) - D (m + 1)
          · rw [min_eq_left hd, neg_zero, max_eq_left (by linarith)]
          · rw [min_eq_right (le_of_not_ge hd), max_eq_right (by linarith)]; ring
        have hmin_r : ((max 0 (D (m + 1) - D (m + 2)) : ℚ) : ℝ) = -((min 0 d : ℚ) : ℝ) := by
          exact_mod_cast hmin_eq.symm
        simp only [abelPosSumAux, abelNegSumAux, abelPosErrAux, abelNegErrAux] at ih' ⊢
        dsimp only [d] at hterm
        push_cast at ih' hterm ⊢
        rw [show max (0 : ℝ) ((D (m + 1) : ℝ) - D (m + 2)) = -min (0 : ℝ) ((D (m + 2) : ℝ) - D (m + 1)) from by
          exact_mod_cast hmin_eq.symm]
        exact (add_le_add hterm ih').trans_eq (by ring)
  exact haux 27 (by omega) le_rfl

lemma sum_abel_factorial_le (D : ℕ → ℚ) (hnn : ∀ v, 0 ≤ D v)
    (hzero : ∀ v, 27 ≤ v → D v = 0) (Dmax : ℚ) (hmax : ∀ v, D v ≤ Dmax)
    {A : ℕ} (hA : 729 ≤ A) :
    (∑ p ∈ A.factorial.primeFactors, (D (A.factorial.factorization p) : ℝ) * Real.log p) ≤
      (1.1056 * (abelPosSumAux D 27 : ℝ) + 0.9212 * (abelNegSumAux D 27 : ℝ)) * (A : ℝ) +
      (1.387 * (Dmax : ℝ) + 0.785 * (abelNegErrAux D 27 : ℝ)) * Real.sqrt A +
      (1.769 * (abelNegErrAux D 27 : ℚ) : ℝ) * ((A : ℝ) ^ ((1 : ℝ) / 3)) +
      (2 * (abelPosErrAux D 27 : ℝ) + 0.81 * (abelNegErrAux D 27 : ℝ)) * (Real.log A) ^ 2 +
      (10 * (abelPosErrAux D 27 : ℝ) + 14.4 * (abelNegErrAux D 27 : ℝ)) * Real.log A +
      (35 * (abelPosErrAux D 27 : ℝ) + 116 * (abelNegErrAux D 27 : ℝ)) := by
  let P := A.factorial.primeFactors
  have hP_le : ∀ p ∈ P, p ≤ A := fun p hp =>
    (Nat.Prime.dvd_factorial (Nat.prime_of_mem_primeFactors hp)).mp (Nat.dvd_of_mem_primeFactors hp)
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ Nat.sqrt A)]
  have hsqrt_part : ∑ p ∈ P.filter (fun p => p ≤ Nat.sqrt A),
      (D (A.factorial.factorization p) : ℝ) * Real.log p ≤
      (Dmax : ℝ) * (1.387 * Real.sqrt A) := by
    have hDmax_nn : (0 : ℝ) ≤ Dmax := by exact_mod_cast (hnn 0).trans (hmax 0)
    have h1 : ∑ p ∈ P.filter (fun p => p ≤ Nat.sqrt A),
        (D (A.factorial.factorization p) : ℝ) * Real.log p ≤
        ∑ p ∈ P.filter (fun p => p ≤ Nat.sqrt A), (Dmax : ℝ) * Real.log p := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmax _) hlog_nn
    rw [← Finset.mul_sum] at h1
    have h2 : ∑ p ∈ P.filter (fun p => p ≤ Nat.sqrt A), Real.log p ≤ Chebyshev.theta (Nat.sqrt A) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
    have h3 : Chebyshev.theta (Nat.sqrt A) ≤ Real.log 4 * (Nat.sqrt A : ℝ) :=
      Chebyshev.theta_le_log4_mul_x (by positivity)
    have hsqrt_le : (Nat.sqrt A : ℝ) ≤ Real.sqrt A := by
      rw [Real.le_sqrt' (by positivity)]
      exact_mod_cast (by rw [sq]; exact Nat.sqrt_le A : (Nat.sqrt A) ^ 2 ≤ A)
    have hlog4 : Real.log 4 < 1.387 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]; linarith [Real.log_two_lt_d9]
    have h4 : Real.log 4 * (Nat.sqrt A : ℝ) ≤ 1.387 * Real.sqrt A :=
      mul_le_mul hlog4.le hsqrt_le (by positivity) (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (h3.trans h4)) hDmax_nn)
  have hgt_part : ∑ p ∈ P.filter (fun p => ¬ p ≤ Nat.sqrt A),
      (D (A.factorial.factorization p) : ℝ) * Real.log p ≤
      ∑ m ∈ Finset.Icc 1 26, (D m : ℝ) * (Chebyshev.theta (A / m : ℕ) - Chebyshev.theta (A / (m + 1) : ℕ)) := by
    have hgt_eq : ∑ p ∈ P.filter (fun p => ¬ p ≤ Nat.sqrt A),
        (D (A.factorial.factorization p) : ℝ) * Real.log p =
        ∑ p ∈ (P.filter (fun p => ¬ p ≤ Nat.sqrt A)).filter (fun p => A / p ∈ Finset.Icc 1 26),
          (D (A / p) : ℝ) * Real.log p := by
      rw [← Finset.sum_filter_add_sum_filter_not (P.filter (fun p => ¬ p ≤ Nat.sqrt A)) (fun p => A / p ∈ Finset.Icc 1 26)]
      have hzero_sum : ∑ p ∈ (P.filter (fun p => ¬ p ≤ Nat.sqrt A)).filter (fun p => ¬ A / p ∈ Finset.Icc 1 26),
          (D (A.factorial.factorization p) : ℝ) * Real.log p = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hp
        have hp_lt_sq : A < p ^ 2 := (Nat.sqrt_lt').mp (by omega : Nat.sqrt A < p)
        have hp_pr := Nat.prime_of_mem_primeFactors hp.1.1
        have hp_le := hP_le p hp.1.1
        have hdiv1 : 1 ≤ A / p := Nat.div_pos hp_le hp_pr.pos
        have hdiv27 : 27 ≤ A / p := by omega
        rw [factorial_factorization_of_lt_sq hp_pr A hp_lt_sq, hzero _ hdiv27, Rat.cast_zero, zero_mul]
      rw [hzero_sum, add_zero]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter] at hp
      have hp_lt_sq : A < p ^ 2 := (Nat.sqrt_lt').mp (by omega : Nat.sqrt A < p)
      rw [factorial_factorization_of_lt_sq (Nat.prime_of_mem_primeFactors hp.1.1) A hp_lt_sq]
    rw [hgt_eq, ← Finset.sum_fiberwise_of_maps_to (g := fun p => A / p) (t := Finset.Icc 1 26)
      (fun p hp => (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hcongr : ∑ x ∈ ((P.filter (fun p => ¬ p ≤ Nat.sqrt A)).filter (fun p => A / p ∈ Finset.Icc 1 26)).filter
        (fun p => A / p = m), (D (A / x) : ℝ) * Real.log x =
        (D m : ℝ) * ∑ x ∈ ((P.filter (fun p => ¬ p ≤ Nat.sqrt A)).filter (fun p => A / p ∈ Finset.Icc 1 26)).filter
        (fun p => A / p = m), Real.log x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => ?_; rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr]
    refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast hnn m)
    rw [theta_sub_theta_eq (Nat.div_le_div_left (by omega) (by omega))]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.one_lt.le)
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primesLE] at hp ⊢
    have hp_pr := Nat.prime_of_mem_primeFactors hp.1.1.1
    have hdiv_eq : A / p = m := hp.2
    have hm_le : p ≤ A / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, ← hdiv_eq]; exact Nat.div_mul_le_self A p)
    have hm_gt : A / (m + 1) < p := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have hlt : A < (A / p + 1) * p := by linarith [@Nat.lt_div_mul_add A p hp_pr.pos]
      rw [hdiv_eq] at hlt; linarith
    exact ⟨⟨hm_le, hp_pr⟩, hm_gt⟩
  have htel := abel_telescope D A (hzero 27 le_rfl)
  have hIcc := abel_Icc2_sum_le D A hA
  have hθA := theta_le_div hA le_rfl (by norm_num : 1 ≤ 27)
  rw [Nat.div_one] at hθA
  have hθA_mul := mul_le_mul_of_nonneg_left hθA (by exact_mod_cast hnn 1 : (0 : ℝ) ≤ (D 1 : ℝ))
  simp only [Nat.cast_one, div_one] at hθA_mul
  push_cast at htel hIcc hθA_mul ⊢
  linarith

private lemma blocks_ineq_sum (l : List BlockEntry)
    (hvalid : ∀ e ∈ l, 1 + e.Q = e.L ∧ 0 < e.Q ∧ 0 < e.L)
    (hblocks : ∀ e ∈ l,
      (if e.swap then (0.14899 : ℝ) else 0.31718) * Real.log e.Q
        + (if e.swap then (0.31718 : ℝ) else 0.14899) * Real.log e.L
        - ∑ p ∈ ((e.Q * e.L).primeFactors : Finset ℕ), blockDeficit e.Q e.L e.swap p * Real.log (p : ℝ)
        ≤ max (Real.log e.L / 3) 8.8 + 7) :
    0.13283 * l.foldl (fun acc e => acc + (e.w : ℝ) * Real.log e.Q) 0 ≤
      l.foldl (fun acc e => acc + (e.w : ℝ) * ∑ p ∈ ((e.Q * e.L).primeFactors : Finset ℕ),
        blockDeficit e.Q e.L e.swap p * Real.log (p : ℝ)) 0 +
      16.0 * l.foldl (fun acc e => acc + (e.w : ℝ)) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx_v := hvalid x (by simp)
    have hx_b := hblocks x (by simp)
    have hxs := ih (fun q hq => hvalid q (by simp [hq])) (fun q hq => hblocks q (by simp [hq]))
    have fold_add_log (init : ℝ) :
        xs.foldl (fun acc e => acc + (e.w : ℝ) * Real.log e.Q) init =
          init + xs.foldl (fun acc e => acc + (e.w : ℝ) * Real.log e.Q) 0 :=
      foldl_add_const xs (fun e => (e.w : ℝ) * Real.log e.Q) init
    have fold_add_ps (init : ℝ) :
        xs.foldl (fun acc e => acc + (e.w : ℝ) * ∑ p ∈ ((e.Q * e.L).primeFactors : Finset ℕ),
          blockDeficit e.Q e.L e.swap p * Real.log (p : ℝ)) init =
          init + xs.foldl (fun acc e => acc + (e.w : ℝ) * ∑ p ∈ ((e.Q * e.L).primeFactors : Finset ℕ),
            blockDeficit e.Q e.L e.swap p * Real.log (p : ℝ)) 0 :=
      foldl_add_const xs _ init
    have fold_add_w (init : ℝ) :
        xs.foldl (fun acc e => acc + (e.w : ℝ)) init =
          init + xs.foldl (fun acc e => acc + (e.w : ℝ)) 0 :=
      foldl_add_const xs (fun e => (e.w : ℝ)) init
    simp only [List.foldl_cons, zero_add]
    rw [fold_add_log, fold_add_ps, fold_add_w]
    have hx1_pos : (0 : ℝ) < x.Q := by exact_mod_cast hx_v.2.1
    have hx1_ge1 : (1 : ℝ) ≤ x.Q := by exact_mod_cast hx_v.2.1
    have hx2_pos : (0 : ℝ) < x.L := by exact_mod_cast hx_v.2.2
    have hx2_ge1 : (1 : ℝ) ≤ x.L := by exact_mod_cast hx_v.2.2
    have hlog_x2_nn : 0 ≤ Real.log x.L := Real.log_nonneg hx2_ge1
    have hlog_diff : Real.log x.L - Real.log x.Q ≤ 1 := by
      have hdiv_pos : (0 : ℝ) < (x.L : ℝ) / x.Q := div_pos hx2_pos hx1_pos
      rw [← Real.log_div hx2_pos.ne' hx1_pos.ne']
      have hle : (x.L : ℝ) / x.Q ≤ 2 := by
        rw [div_le_iff₀ hx1_pos]
        have hx2_eq : (x.L : ℝ) = (x.Q : ℝ) + 1 := by exact_mod_cast (by omega : x.L = x.Q + 1)
        linarith only [hx1_ge1, hx2_eq]
      linarith [Real.log_le_sub_one_of_pos hdiv_pos]
    have hmax : max (Real.log x.L / 3) 8.8 ≤ Real.log x.L / 3 + 8.8 := by
      apply max_le <;> linarith
    have hx_single : 0.13283 * Real.log x.Q ≤
        (∑ p ∈ ((x.Q * x.L).primeFactors : Finset ℕ), blockDeficit x.Q x.L x.swap p * Real.log (p : ℝ)) + 16.0 := by
      cases hs : x.swap <;> simp only [hs, Bool.false_eq_true, ite_false, ite_true] at hx_b ⊢ <;> linarith
    have hx_mul := mul_le_mul_of_nonneg_left hx_single (by positivity : (0 : ℝ) ≤ x.w)
    push_cast
    linarith

private lemma cbrt_le_sqrt_div_four {A : ℕ} (hA : 4096 ≤ A) :
    (A : ℝ) ^ ((1 : ℝ) / 3) ≤ Real.sqrt A / 4 := by
  have hA4096 : (4096 : ℝ) ≤ A := by exact_mod_cast hA
  have hApos : (0 : ℝ) < A := by linarith
  have hA6 : (4 : ℝ) ^ (6 : ℕ) ≤ A := by
    calc (4 : ℝ) ^ (6 : ℕ) = (4096 : ℝ) := by norm_num
      _ ≤ A := hA4096
  have hpow : (4 : ℝ) ≤ (A : ℝ) ^ ((1 : ℝ) / 6) := by
    calc (4 : ℝ) = ((4 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) := by
          rw [← Real.rpow_natCast (4 : ℝ) 6, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (A : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) hA6 (by norm_num)
  have hmul : 4 * ((A : ℝ) ^ ((1 : ℝ) / 3)) ≤ (A : ℝ) ^ ((1 : ℝ) / 6) * ((A : ℝ) ^ ((1 : ℝ) / 3)) :=
    mul_le_mul_of_nonneg_right hpow (by positivity)
  have hrhs : (A : ℝ) ^ ((1 : ℝ) / 6) * ((A : ℝ) ^ ((1 : ℝ) / 3)) = Real.sqrt A := by
    rw [← Real.rpow_add hApos, Real.sqrt_eq_rpow]; norm_num
  linarith

private lemma log_le_sqrt_quarter (A : ℕ) (hA : 1 ≤ A) :
    Real.log A ≤ 4 * Real.sqrt (Real.sqrt A) / 15 + 7.1 := by
  set y := Real.sqrt (Real.sqrt A)
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hlogA : Real.log A = 4 * Real.log y := by
    have hs1 : 0 < Real.sqrt A := Real.sqrt_pos.mpr (by linarith)
    calc Real.log A = Real.log (Real.sqrt A * Real.sqrt A) := by rw [Real.mul_self_sqrt (by linarith)]
      _ = 2 * Real.log (Real.sqrt A) := by rw [Real.log_mul hs1.ne' hs1.ne']; ring
      _ = 2 * Real.log (y * y) := by rw [Real.mul_self_sqrt (by positivity)]
      _ = 4 * Real.log y := by rw [Real.log_mul hy_pos.ne' hy_pos.ne']; ring
  have hy15 : Real.log (y / 15) ≤ y / 15 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hy_pos.ne' (by norm_num)] at hy15
  have hlog15 : Real.log 15 < 4 * Real.log 2 := by
    have hlt : (15 : ℝ) < 2 ^ (4 : ℕ) := by norm_num
    have := Real.log_lt_log (by norm_num) hlt
    simpa [Real.log_pow] using this
  have hlog2 : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
  linarith

private lemma abelNegErrAux_nonneg (D : ℕ → ℚ) : ∀ n, 0 ≤ abelNegErrAux D n
  | 0 => le_rfl
  | 1 => le_rfl
  | m + 2 => add_nonneg (abelNegErrAux_nonneg D (m + 1)) (le_max_left _ _)

private lemma lowDeficitFQ_le_of_ge2 {v : ℕ} (hv : 2 ≤ v) : lowDeficitFQ v ≤ 0.4033 := by
  unfold lowDeficitFQ; split <;> first | omega | norm_num

private lemma lowDeficitTQ_le_of_ge4 {v : ℕ} (hv : 4 ≤ v) : lowDeficitTQ v ≤ 0.3687 := by
  unfold lowDeficitTQ; split <;> first | omega | norm_num

private lemma abel_avg2_eval :
    abelPosSumAux D_avg2Q 27 ≤ 1.46676 ∧ abelNegSumAux D_avg2Q 27 ≤ -0.42112 ∧
    abelPosErrAux D_avg2Q 27 ≤ 1.4680 ∧ abelNegErrAux D_avg2Q 27 ≤ 1.4680 ∧
    ∀ v, D_avg2Q v ≤ 1.4662 := by
  refine ⟨?_, ?_, ?_, ?_, fun v => ?_⟩
  · norm_num [abelPosSumAux, D_avg2Q, lowDeficitTQ, lowDeficitFQ]
  · norm_num [abelNegSumAux, D_avg2Q, lowDeficitTQ, lowDeficitFQ]
  · norm_num [abelPosErrAux, D_avg2Q, lowDeficitTQ, lowDeficitFQ]
  · norm_num [abelNegErrAux, D_avg2Q, lowDeficitTQ, lowDeficitFQ]
  · unfold D_avg2Q; linarith [lowDeficitTQ_le v, lowDeficitFQ_le v]

private lemma abel_ov4_eval :
    abelPosSumAux D_ov4Q 27 ≤ 1.28336 ∧ abelNegSumAux D_ov4Q 27 ≤ -0.42593 ∧
    abelPosErrAux D_ov4Q 27 ≤ 1.2834 ∧ abelNegErrAux D_ov4Q 27 ≤ 1.2834 ∧
    ∀ v, D_ov4Q v ≤ 1.2834 := by
  refine ⟨?_, ?_, ?_, ?_, fun v => ?_⟩
  · norm_num [abelPosSumAux, D_ov4Q, lowDeficitTQ, lowDeficitFQ]
  · norm_num [abelNegSumAux, D_ov4Q, lowDeficitTQ, lowDeficitFQ]
  · norm_num [abelPosErrAux, D_ov4Q, lowDeficitTQ, lowDeficitFQ]
  · norm_num [abelNegErrAux, D_ov4Q, lowDeficitTQ, lowDeficitFQ]
  · rcases v with _ | _ | v
    · norm_num [D_ov4Q, lowDeficitFQ, lowDeficitTQ]
    · norm_num [D_ov4Q, lowDeficitFQ, lowDeficitTQ]
    · unfold D_ov4Q; linarith [lowDeficitFQ_le_of_ge2 (by omega : 2 ≤ v + 2), lowDeficitTQ_le_of_ge4 (by omega : 4 ≤ 2 * (v + 2))]

private lemma abel_mod01_eval :
    abelPosSumAux D_mod01Q 27 ≤ 1.32105 ∧ abelNegSumAux D_mod01Q 27 ≤ -0.41344 ∧
    abelPosErrAux D_mod01Q 27 ≤ 1.3672 ∧ abelNegErrAux D_mod01Q 27 ≤ 1.3672 ∧
    ∀ v, D_mod01Q v ≤ 1.2980 := by
  refine ⟨?_, ?_, ?_, ?_, fun v => ?_⟩
  · norm_num [abelPosSumAux, D_mod01Q, lowDeficitTQ, lowDeficitFQ]
  · norm_num [abelNegSumAux, D_mod01Q, lowDeficitTQ, lowDeficitFQ]
  · norm_num [abelPosErrAux, D_mod01Q, lowDeficitTQ, lowDeficitFQ]
  · norm_num [abelNegErrAux, D_mod01Q, lowDeficitTQ, lowDeficitFQ]
  · rcases v with _ | _ | v
    · norm_num [D_mod01Q, lowDeficitFQ, lowDeficitTQ]
    · norm_num [D_mod01Q, lowDeficitFQ, lowDeficitTQ]
    · unfold D_mod01Q
      have h1 := (lowDeficitFQ_le_of_ge2 (by omega : 2 ≤ v + 2)).trans (by norm_num : (0.4033 : ℚ) ≤ 0.649)
      have h2 := (lowDeficitTQ_le_of_ge4 (by omega : 4 ≤ 2 * (v + 2))).trans (by norm_num : (0.3687 : ℚ) ≤ 0.649)
      linarith [max_le h1 h2]

def D_mod2_tbl : ℕ → ℚ
  | 1 => 55283 / 20000
  | 2 => 83487 / 50000
  | 3 => 17407 / 10000
  | 4 => 12093 / 10000
  | 5 => 9301 / 10000
  | 6 => 7527 / 10000
  | 7 => 157 / 250
  | 8 => 5347 / 10000
  | 9 => 4617 / 10000
  | 10 => 2011 / 5000
  | 11 => 353 / 1000
  | 12 => 777 / 2500
  | 13 => 343 / 1250
  | 14 => 97 / 400
  | 15 => 267 / 1250
  | 16 => 1881 / 10000
  | 17 => 411 / 2500
  | 18 => 1431 / 10000
  | 19 => 123 / 1000
  | 20 => 261 / 2500
  | 21 => 871 / 10000
  | 22 => 707 / 10000
  | 23 => 69 / 1250
  | 24 => 81 / 2000
  | 25 => 133 / 5000
  | 26 => 129 / 10000
  | _ => 0

private lemma D_mod2Q_eq_tbl (v : ℕ) : D_mod2Q v = D_mod2_tbl v := by
  by_cases hv : v < 27
  · interval_cases v <;> norm_num [D_mod2Q, D_mod2_tbl, lowDeficitTQ, lowDeficitFQ]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 27 ≤ v)
    unfold D_mod2Q
    rw [lowDeficitFQ_of_ge (by omega), lowDeficitTQ_of_ge (by omega), lowDeficitTQ_of_ge (by omega)]
    norm_num
    rfl

private lemma abel_mod2_eval :
    abelPosSumAux D_mod2_tbl 27 ≤ 2.78781 ∧ abelNegSumAux D_mod2_tbl 27 ≤ -0.83456 ∧
    abelPosErrAux D_mod2_tbl 27 ≤ 2.8352 ∧ abelNegErrAux D_mod2_tbl 27 ≤ 2.8352 ∧
    ∀ v, D_mod2_tbl v ≤ 2.7642 := by
  refine ⟨?_, ?_, ?_, ?_, fun v => ?_⟩
  · norm_num [abelPosSumAux, D_mod2_tbl]
  · norm_num [abelNegSumAux, D_mod2_tbl]
  · norm_num [abelPosErrAux, D_mod2_tbl]
  · norm_num [abelNegErrAux, D_mod2_tbl]
  · by_cases hv : v < 27
    · interval_cases v <;> norm_num [D_mod2_tbl]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 27 ≤ v)
      have h0 : D_mod2_tbl (k + 27) = 0 := rfl
      rw [h0]; norm_num

private lemma abel_close_helper (S A s cbrt lA : ℝ)
    (PS NS PE NE Dmax PS_b NS_b PE_b NE_b Dmax_b cA cSq cL2 cL cC : ℝ)
    (hA : 0 ≤ A) (hs : 0 ≤ s) (hl : 0 ≤ lA) (hcbrt : cbrt ≤ s / 4)
    (hS : S ≤ (1.1056 * PS + 0.9212 * NS) * A + (1.387 * Dmax + 0.785 * NE) * s +
      1.769 * NE * cbrt + (2 * PE + 0.81 * NE) * lA ^ 2 + (10 * PE + 14.4 * NE) * lA + (35 * PE + 116 * NE))
    (hPS : PS ≤ PS_b) (hNS : NS ≤ NS_b) (hPE : PE ≤ PE_b) (hNE : NE ≤ NE_b) (hDmax : Dmax ≤ Dmax_b)
    (hNE0 : 0 ≤ NE)
    (hcA : 1.1056 * PS_b + 0.9212 * NS_b ≤ cA)
    (hcSq : 1.387 * Dmax_b + 0.785 * NE_b + 1.769 * NE_b / 4 ≤ cSq)
    (hcL2 : 2 * PE_b + 0.81 * NE_b ≤ cL2)
    (hcL : 10 * PE_b + 14.4 * NE_b ≤ cL)
    (hcC : 35 * PE_b + 116 * NE_b ≤ cC) :
    S ≤ cA * A + cSq * s + cL2 * lA ^ 2 + cL * lA + cC := by
  have h1 : (1.1056 * PS + 0.9212 * NS) * A ≤ cA * A :=
    mul_le_mul_of_nonneg_right (by linarith) hA
  have h2 : (1.387 * Dmax + 0.785 * NE) * s + 1.769 * NE * cbrt ≤ cSq * s := by
    have hcb : 1.769 * NE * cbrt ≤ (1.769 * NE_b / 4) * s := by
      have hdiv_le : 1.769 * NE / 4 ≤ 1.769 * NE_b / 4 := by linarith
      calc 1.769 * NE * cbrt ≤ 1.769 * NE * (s / 4) := mul_le_mul_of_nonneg_left hcbrt (by positivity)
        _ = (1.769 * NE / 4) * s := by ring
        _ ≤ (1.769 * NE_b / 4) * s := mul_le_mul_of_nonneg_right hdiv_le hs
    have hsq : (1.387 * Dmax + 0.785 * NE) * s ≤ (1.387 * Dmax_b + 0.785 * NE_b) * s :=
      mul_le_mul_of_nonneg_right (by linarith) hs
    have hcSq_s : (1.387 * Dmax_b + 0.785 * NE_b + 1.769 * NE_b / 4) * s ≤ cSq * s :=
      mul_le_mul_of_nonneg_right hcSq hs
    linarith
  have h3 : (2 * PE + 0.81 * NE) * lA ^ 2 ≤ cL2 * lA ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h4 : (10 * PE + 14.4 * NE) * lA ≤ cL * lA :=
    mul_le_mul_of_nonneg_right (by linarith) hl
  linarith

private lemma regime_abel_le {k A : ℕ} (hk2 : 2 ≤ k) (hA : 4096 ≤ A) :
    (∑ p ∈ A.factorial.primeFactors, (regimeDeficitQ k (A.factorial.factorization p) : ℝ) * Real.log p) ≤
      if k = 2 then 1.23372 * A + 3.84 * Real.sqrt A + 4.13 * (Real.log A) ^ 2 + 35.82 * Real.log A + 222
      else if k = 4 then 1.02652 * A + 3.36 * Real.sqrt A + 3.61 * (Real.log A) ^ 2 + 31.32 * Real.log A + 194
      else if k % 3 = 2 then 2.31341 * A + 7.32 * Real.sqrt A + 7.97 * (Real.log A) ^ 2 + 69.18 * Real.log A + 429
      else 1.07970 * A + 3.48 * Real.sqrt A + 3.85 * (Real.log A) ^ 2 + 33.36 * Real.log A + 207 := by
  have hApos : (0 : ℝ) ≤ A := by positivity
  have hsq_nn : 0 ≤ Real.sqrt A := Real.sqrt_nonneg _
  have hlog_nn : 0 ≤ Real.log A := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ A))
  have hcbrt := cbrt_le_sqrt_div_four hA
  have hA729 : 729 ≤ A := by omega
  unfold regimeDeficitQ
  split_ifs with hk2_eq hk4_eq hmod2
  · have hnn : ∀ v, 0 ≤ D_avg2Q v := fun v => add_nonneg (lowDeficitTQ_nonneg v) (lowDeficitFQ_nonneg v)
    have h0 : ∀ v, 27 ≤ v → D_avg2Q v = 0 := fun v hv => by
      unfold D_avg2Q; rw [lowDeficitTQ_of_ge hv, lowDeficitFQ_of_ge hv, add_zero]
    have ⟨hPS, hNS, hPE, hNE, hMax⟩ := abel_avg2_eval
    have hsum := sum_abel_factorial_le D_avg2Q hnn h0 1.4662 hMax hA729
    have hPSr : (abelPosSumAux D_avg2Q 27 : ℝ) ≤ 1.46676 := by
      have : (abelPosSumAux D_avg2Q 27 : ℝ) ≤ ((1.46676 : ℚ) : ℝ) := by exact_mod_cast hPS
      linarith [show ((1.46676 : ℚ) : ℝ) = 1.46676 by norm_num]
    have hNSr : (abelNegSumAux D_avg2Q 27 : ℝ) ≤ -0.42112 := by
      have : (abelNegSumAux D_avg2Q 27 : ℝ) ≤ ((-0.42112 : ℚ) : ℝ) := by exact_mod_cast hNS
      linarith [show ((-0.42112 : ℚ) : ℝ) = -0.42112 by norm_num]
    have hPEr : (abelPosErrAux D_avg2Q 27 : ℝ) ≤ 1.4680 := by
      have : (abelPosErrAux D_avg2Q 27 : ℝ) ≤ ((1.4680 : ℚ) : ℝ) := by exact_mod_cast hPE
      linarith [show ((1.4680 : ℚ) : ℝ) = 1.4680 by norm_num]
    have hNEr : (abelNegErrAux D_avg2Q 27 : ℝ) ≤ 1.4680 := by
      have : (abelNegErrAux D_avg2Q 27 : ℝ) ≤ ((1.4680 : ℚ) : ℝ) := by exact_mod_cast hNE
      linarith [show ((1.4680 : ℚ) : ℝ) = 1.4680 by norm_num]
    have hDmaxr : ((1.4662 : ℚ) : ℝ) ≤ 1.4662 := by norm_num
    have hNE0 : (0 : ℝ) ≤ (abelNegErrAux D_avg2Q 27 : ℝ) := by exact_mod_cast abelNegErrAux_nonneg D_avg2Q 27
    exact abel_close_helper _ A (Real.sqrt A) (A ^ ((1 : ℝ) / 3)) (Real.log A)
      _ _ _ _ _ 1.46676 (-0.42112) 1.4680 1.4680 1.4662 1.23372 3.84 4.13 35.82 222
      hApos hsq_nn hlog_nn hcbrt hsum hPSr hNSr hPEr hNEr hDmaxr hNE0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hnn : ∀ v, 0 ≤ D_ov4Q v := fun v => add_nonneg (lowDeficitFQ_nonneg v) (lowDeficitTQ_nonneg (2 * v))
    have h0 : ∀ v, 27 ≤ v → D_ov4Q v = 0 := fun v hv => by
      unfold D_ov4Q; rw [lowDeficitFQ_of_ge hv, lowDeficitTQ_of_ge (by omega), add_zero]
    have ⟨hPS, hNS, hPE, hNE, hMax⟩ := abel_ov4_eval
    have hsum := sum_abel_factorial_le D_ov4Q hnn h0 1.2834 hMax hA729
    have hPSr : (abelPosSumAux D_ov4Q 27 : ℝ) ≤ 1.28336 := by
      have : (abelPosSumAux D_ov4Q 27 : ℝ) ≤ ((1.28336 : ℚ) : ℝ) := by exact_mod_cast hPS
      linarith [show ((1.28336 : ℚ) : ℝ) = 1.28336 by norm_num]
    have hNSr : (abelNegSumAux D_ov4Q 27 : ℝ) ≤ -0.42593 := by
      have : (abelNegSumAux D_ov4Q 27 : ℝ) ≤ ((-0.42593 : ℚ) : ℝ) := by exact_mod_cast hNS
      linarith [show ((-0.42593 : ℚ) : ℝ) = -0.42593 by norm_num]
    have hPEr : (abelPosErrAux D_ov4Q 27 : ℝ) ≤ 1.2834 := by
      have : (abelPosErrAux D_ov4Q 27 : ℝ) ≤ ((1.2834 : ℚ) : ℝ) := by exact_mod_cast hPE
      linarith [show ((1.2834 : ℚ) : ℝ) = 1.2834 by norm_num]
    have hNEr : (abelNegErrAux D_ov4Q 27 : ℝ) ≤ 1.2834 := by
      have : (abelNegErrAux D_ov4Q 27 : ℝ) ≤ ((1.2834 : ℚ) : ℝ) := by exact_mod_cast hNE
      linarith [show ((1.2834 : ℚ) : ℝ) = 1.2834 by norm_num]
    have hDmaxr : ((1.2834 : ℚ) : ℝ) ≤ 1.2834 := by norm_num
    have hNE0 : (0 : ℝ) ≤ (abelNegErrAux D_ov4Q 27 : ℝ) := by exact_mod_cast abelNegErrAux_nonneg D_ov4Q 27
    exact abel_close_helper _ A (Real.sqrt A) (A ^ ((1 : ℝ) / 3)) (Real.log A)
      _ _ _ _ _ 1.28336 (-0.42593) 1.2834 1.2834 1.2834 1.02652 3.36 3.61 31.32 194
      hApos hsq_nn hlog_nn hcbrt hsum hPSr hNSr hPEr hNEr hDmaxr hNE0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simp only [D_mod2Q_eq_tbl]
    have hnn : ∀ v, 0 ≤ D_mod2_tbl v := fun v => by
      rw [← D_mod2Q_eq_tbl]; unfold D_mod2Q
      exact (mul_nonneg (by norm_num) (lowDeficitFQ_nonneg v)).trans (le_trans (le_max_right _ _) (le_max_right _ _))
    have h0 : ∀ v, 27 ≤ v → D_mod2_tbl v = 0 := fun v hv => by
      rw [← D_mod2Q_eq_tbl]; unfold D_mod2Q
      rw [lowDeficitFQ_of_ge hv, lowDeficitTQ_of_ge hv, lowDeficitTQ_of_ge (by omega)]
      norm_num
    have ⟨hPS, hNS, hPE, hNE, hMax⟩ := abel_mod2_eval
    have hsum := sum_abel_factorial_le D_mod2_tbl hnn h0 2.7642 hMax hA729
    have hPSr : (abelPosSumAux D_mod2_tbl 27 : ℝ) ≤ 2.78781 := by
      have : (abelPosSumAux D_mod2_tbl 27 : ℝ) ≤ ((2.78781 : ℚ) : ℝ) := by exact_mod_cast hPS
      linarith [show ((2.78781 : ℚ) : ℝ) = 2.78781 by norm_num]
    have hNSr : (abelNegSumAux D_mod2_tbl 27 : ℝ) ≤ -0.83456 := by
      have : (abelNegSumAux D_mod2_tbl 27 : ℝ) ≤ ((-0.83456 : ℚ) : ℝ) := by exact_mod_cast hNS
      linarith [show ((-0.83456 : ℚ) : ℝ) = -0.83456 by norm_num]
    have hPEr : (abelPosErrAux D_mod2_tbl 27 : ℝ) ≤ 2.8352 := by
      have : (abelPosErrAux D_mod2_tbl 27 : ℝ) ≤ ((2.8352 : ℚ) : ℝ) := by exact_mod_cast hPE
      linarith [show ((2.8352 : ℚ) : ℝ) = 2.8352 by norm_num]
    have hNEr : (abelNegErrAux D_mod2_tbl 27 : ℝ) ≤ 2.8352 := by
      have : (abelNegErrAux D_mod2_tbl 27 : ℝ) ≤ ((2.8352 : ℚ) : ℝ) := by exact_mod_cast hNE
      linarith [show ((2.8352 : ℚ) : ℝ) = 2.8352 by norm_num]
    have hDmaxr : ((2.7642 : ℚ) : ℝ) ≤ 2.7642 := by norm_num
    have hNE0 : (0 : ℝ) ≤ (abelNegErrAux D_mod2_tbl 27 : ℝ) := by exact_mod_cast abelNegErrAux_nonneg D_mod2_tbl 27
    exact abel_close_helper _ A (Real.sqrt A) (A ^ ((1 : ℝ) / 3)) (Real.log A)
      _ _ _ _ _ 2.78781 (-0.83456) 2.8352 2.8352 2.7642 2.31341 7.32 7.97 69.18 429
      hApos hsq_nn hlog_nn hcbrt hsum hPSr hNSr hPEr hNEr hDmaxr hNE0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hnn : ∀ v, 0 ≤ D_mod01Q v := fun v =>
      mul_nonneg (by norm_num) ((lowDeficitFQ_nonneg v).trans (le_max_left _ _))
    have h0 : ∀ v, 27 ≤ v → D_mod01Q v = 0 := fun v hv => by
      unfold D_mod01Q; rw [lowDeficitFQ_of_ge hv, lowDeficitTQ_of_ge (by omega)]; norm_num
    have ⟨hPS, hNS, hPE, hNE, hMax⟩ := abel_mod01_eval
    have hsum := sum_abel_factorial_le D_mod01Q hnn h0 1.2980 hMax hA729
    have hPSr : (abelPosSumAux D_mod01Q 27 : ℝ) ≤ 1.32105 := by
      have : (abelPosSumAux D_mod01Q 27 : ℝ) ≤ ((1.32105 : ℚ) : ℝ) := by exact_mod_cast hPS
      linarith [show ((1.32105 : ℚ) : ℝ) = 1.32105 by norm_num]
    have hNSr : (abelNegSumAux D_mod01Q 27 : ℝ) ≤ -0.41344 := by
      have : (abelNegSumAux D_mod01Q 27 : ℝ) ≤ ((-0.41344 : ℚ) : ℝ) := by exact_mod_cast hNS
      linarith [show ((-0.41344 : ℚ) : ℝ) = -0.41344 by norm_num]
    have hPEr : (abelPosErrAux D_mod01Q 27 : ℝ) ≤ 1.3672 := by
      have : (abelPosErrAux D_mod01Q 27 : ℝ) ≤ ((1.3672 : ℚ) : ℝ) := by exact_mod_cast hPE
      linarith [show ((1.3672 : ℚ) : ℝ) = 1.3672 by norm_num]
    have hNEr : (abelNegErrAux D_mod01Q 27 : ℝ) ≤ 1.3672 := by
      have : (abelNegErrAux D_mod01Q 27 : ℝ) ≤ ((1.3672 : ℚ) : ℝ) := by exact_mod_cast hNE
      linarith [show ((1.3672 : ℚ) : ℝ) = 1.3672 by norm_num]
    have hDmaxr : ((1.2980 : ℚ) : ℝ) ≤ 1.2980 := by norm_num
    have hNE0 : (0 : ℝ) ≤ (abelNegErrAux D_mod01Q 27 : ℝ) := by exact_mod_cast abelNegErrAux_nonneg D_mod01Q 27
    exact abel_close_helper _ A (Real.sqrt A) (A ^ ((1 : ℝ) / 3)) (Real.log A)
      _ _ _ _ _ 1.32105 (-0.41344) 1.3672 1.3672 1.2980 1.07970 3.48 3.85 33.36 207
      hApos hsq_nn hlog_nn hcbrt hsum hPSr hNSr hPEr hNEr hDmaxr hNE0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 400000 in
theorem suranyi_gt_cutoff {A B k : ℕ}
    (hA : 4000 < A) (hAB : A ≤ B) (hk2 : 2 ≤ k) (hk_lt_A : k ≤ A)
    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i))
    (hk_regime :
      (k = 2 ∧ 45000 < A) ∨
      (k = 4 ∧ 15000 < A) ∨
      (3 ≤ k ∧ k ≤ 15 ∧ k % 3 = 0 ∧ 6000 < A) ∨
      (5 ≤ k ∧ k ≤ 14 ∧ k % 3 = 2 ∧ 11000 < A) ∨
      (7 ≤ k ∧ k ≤ 13 ∧ k % 3 = 1 ∧ 10000 < A) ∨
      (16 ≤ k ∧ 100000 < A ∧ (k : ℝ) < 1.004 * (Real.log A / Real.log 2)))
    (hblocks : ∀ e ∈ blocks B k,
      (if e.swap then (0.14899 : ℝ) else 0.31718) * Real.log e.Q
        + (if e.swap then (0.31718 : ℝ) else 0.14899) * Real.log e.L
        - ∑ p ∈ (e.Q * e.L).primeFactors, blockDeficit e.Q e.L e.swap p * Real.log (p : ℝ)
        ≤ max (Real.log e.L / 3) 8.8 + 7) :
    False := by
  have hB1 : 1 ≤ B := by omega
  have hA4096 : 4096 ≤ A := by
    rcases hk_regime with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h, _⟩ <;> omega
  have hsum_b := blocks_ineq_sum (blocks B k) (blocks_valid B k) hblocks
  rw [sumW_eq_foldl_real] at hsum_b
  change 0.13283 * (blocks B k).foldl (fun acc e => acc + (e.w : ℝ) * Real.log e.Q) 0 ≤
    blockPrimeSum B k + 16.0 * (sumW k : ℝ) at hsum_b
  have hlog_sum := blocks_log_sum_ge B k hB1
  have hfac_prod : A.factorial ≤ (B + k) ^ k := by
    rw [hEq]
    calc ∏ i ∈ Finset.range k, (B + 1 + i)
        ≤ ∏ _i ∈ Finset.range k, (B + k) := Finset.prod_le_prod' fun i hi => by
          have := Finset.mem_range.mp hi; omega
      _ = (B + k) ^ k := by simp
  have hlog_fac : Real.log (A.factorial) ≤ (k : ℝ) * Real.log (B + 1) + k := by
    have hfac_r : (A.factorial : ℝ) ≤ ((B + k : ℕ) : ℝ) ^ k := by exact_mod_cast hfac_prod
    have h1 : Real.log (A.factorial) ≤ Real.log (((B + k : ℕ) : ℝ) ^ k) :=
      Real.log_le_log (by exact_mod_cast Nat.factorial_pos A) hfac_r
    rw [Real.log_pow] at h1
    have hB1_pos : (0 : ℝ) < B + 1 := by positivity
    have hBk_pos : (0 : ℝ) < ((B + k : ℕ) : ℝ) := by positivity
    have hratio : ((B + k : ℕ) : ℝ) / (B + 1 : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hB1_pos]; exact_mod_cast (by omega : B + k ≤ 2 * (B + 1))
    have hdiff : Real.log ((B + k : ℕ) : ℝ) - Real.log (B + 1 : ℝ) ≤ 1 := by
      rw [← Real.log_div hBk_pos.ne' hB1_pos.ne']
      linarith [Real.log_le_sub_one_of_pos (div_pos hBk_pos hB1_pos)]
    nlinarith
  have hfac_lo := log_factorial_ge A
  have hk_pos : (0 : ℝ) < k := by positivity
  have h_lhs_main : 0.13283 * ((logWeight k : ℝ) / k) * ((A : ℝ) * Real.log A - A) ≤
      blockPrimeSum B k + 16.0 * (sumW k : ℝ) + 0.13283 * (logWeight k : ℝ) := by
    have hw_nn : (0 : ℝ) ≤ logWeight k := by positivity
    have hmul : (logWeight k : ℝ) / k * ((A : ℝ) * Real.log A - A) ≤
        (logWeight k : ℝ) * Real.log (B + 1) + (logWeight k : ℝ) := by
      have hdiv : ((A : ℝ) * Real.log A - A) / k ≤ Real.log (B + 1) + 1 := by
        rw [div_le_iff₀ hk_pos]; linarith
      calc (logWeight k : ℝ) / k * ((A : ℝ) * Real.log A - A)
          = (logWeight k : ℝ) * (((A : ℝ) * Real.log A - A) / k) := by ring
        _ ≤ (logWeight k : ℝ) * (Real.log (B + 1) + 1) := mul_le_mul_of_nonneg_left hdiv hw_nn
        _ = (logWeight k : ℝ) * Real.log (B + 1) + (logWeight k : ℝ) := by ring
    nlinarith
  have hps_le := sum_lowDeficit_blocks_le hk2 (by omega) hEq
  have habel := regime_abel_le (k := k) hk2 hA4096
  have hlog4 : Real.log 4 < 1.387 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; linarith [Real.log_two_lt_d9]
  have hsw_k_nn : (0 : ℝ) ≤ (sumW k : ℝ) * (k : ℝ) := by positivity
  have h0817 : 0.81718 * (sumW k : ℝ) * (Real.log 4 * k) ≤ 1.134 * (sumW k : ℝ) * (k : ℝ) := by
    calc 0.81718 * (sumW k : ℝ) * (Real.log 4 * k)
        = (0.81718 * Real.log 4) * ((sumW k : ℝ) * (k : ℝ)) := by ring
      _ ≤ 1.134 * ((sumW k : ℝ) * (k : ℝ)) := by gcongr; linarith
      _ = 1.134 * (sumW k : ℝ) * (k : ℝ) := by ring
  have hA_pos : (0 : ℝ) < A := by positivity
  have hlogA_bound := log_le_sqrt_quarter A (by omega)
  set s := Real.sqrt A
  set q := Real.sqrt s
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  have hq_sq : q * q = s := Real.mul_self_sqrt hs_nn
  have hs_sq : s * s = A := Real.mul_self_sqrt (by positivity)
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ A))
  have hlog_sq_le : (Real.log A) ^ 2 ≤ 0.072 * s + 3.8 * q + 51 := by
    have h1 : (Real.log A) ^ 2 ≤ (4 * q / 15 + 7.1) ^ 2 := by nlinarith
    have h2 : (4 * q / 15 + 7.1) ^ 2 = (16 / 225) * (q * q) + (56.8 / 15) * q + 50.41 := by ring
    rw [hq_sq] at h2; linarith
  have hlog2_lo : 0.69314 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_pow_mul : ∀ (p : ℕ) (r : ℝ), 0 < r → (2 : ℝ) ^ p * r ≤ A →
      (p : ℝ) * Real.log 2 + (1 - 1 / r) ≤ Real.log A := by
    intro p r hr hpr
    have h1 : Real.log ((2 : ℝ) ^ p * r) ≤ Real.log A := Real.log_le_log (by positivity) hpr
    rw [Real.log_mul (by positivity) hr.ne', Real.log_pow] at h1
    have h2 : Real.log (1 / r) ≤ 1 / r - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by norm_num) hr.ne', Real.log_one, zero_sub] at h2
    linarith
  have hs_le_div : ∀ s₀ : ℝ, 0 < s₀ → s₀ ≤ s →
      s ≤ (A : ℝ) / s₀ ∧ s * Real.log A ≤ (A : ℝ) * Real.log A / s₀ := by
    intro s₀ hs₀ hss₀
    have h1 : s * s₀ ≤ s * s := mul_le_mul_of_nonneg_left hss₀ hs_nn
    rw [hs_sq] at h1
    have hdiv : s ≤ (A : ℝ) / s₀ := (le_div_iff₀ hs₀).mpr h1
    refine ⟨hdiv, ?_⟩
    calc s * Real.log A ≤ ((A : ℝ) / s₀) * Real.log A := mul_le_mul_of_nonneg_right hdiv hlogA_nn
      _ = (A : ℝ) * Real.log A / s₀ := by ring
  have h1_lt : (1 : ℝ) < Real.log A := by
    have h4A : (2 : ℝ) ^ (2 : ℕ) ≤ A := by exact_mod_cast (by omega : 4 ≤ A)
    have hle := Real.log_le_log (by positivity) h4A
    rw [Real.log_pow] at hle
    push_cast at hle
    linarith only [hle, hlog2_lo]
  have hAlogA_nn : 0 ≤ (A : ℝ) * Real.log A - A := by nlinarith only [h1_lt, hA_pos]
  rcases hk_regime with ⟨rfl, hA45⟩ | ⟨rfl, hA15⟩ | ⟨h3, h15, hm, hA6⟩ | ⟨h5, h14, hm, hA11⟩ |
      ⟨h7, h13, hm, hA10⟩ | ⟨h16, hA100, hk_log⟩
  · -- k = 2, A > 45000
    simp only [ite_true] at habel
    have hlw : (logWeight 2 : ℝ) = 2 := by norm_num [logWeight]
    have hsw : (sumW 2 : ℝ) = 2 := by norm_num [sumW]
    rw [hlw] at h_lhs_main
    rw [hsw] at h_lhs_main h0817 hps_le
    have hs_ge : 212 ≤ s := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 212 ^ 2 ≤ A)
    have hq_ge : 14 ≤ q := by rw [Real.le_sqrt' (by norm_num)]; linarith only [hs_ge]
    have ⟨hs_A, _⟩ := hs_le_div 212 (by norm_num) hs_ge
    have hq_s : q ≤ s / 14 := (le_div_iff₀ (by norm_num)).mpr (by rw [← hq_sq]; exact mul_le_mul_of_nonneg_left hq_ge hq_nn)
    have hlog_gt : 10.66 < Real.log A := by
      have hpr : (2 : ℝ) ^ (15 : ℕ) * (137 / 100 : ℝ) ≤ A := by
        calc (2 : ℝ) ^ (15 : ℕ) * (137 / 100 : ℝ) ≤ ((44893 : ℕ) : ℝ) := by norm_num
          _ ≤ A := by exact_mod_cast (by omega : 44893 ≤ A)
      linarith only [hlog_pow_mul 15 (137 / 100 : ℝ) (by norm_num) hpr, hlog2_lo]
    have hA_gt : (45000 : ℝ) < A := by exact_mod_cast hA45
    have h3 : 4.13 * (Real.log A) ^ 2 + 35.82 * Real.log A ≤
        4.13 * (0.072 * s + 3.8 * q + 51) + 35.82 * (4 * q / 15 + 7.1) := by
      nlinarith only [hlog_sq_le, hlogA_bound]
    have h5 : q ≤ (A : ℝ) / (14 * 212) := by linarith only [hs_A, hq_s]
    have hnet : 0.13283 * ((A : ℝ) * Real.log A) ≤ 1.395 * (A : ℝ) + 730 := by
      linarith only [h_lhs_main, hps_le, habel, h0817, hs_A, h3, h5]
    have hmul : 0.13283 * 10.66 * (A : ℝ) < 0.13283 * ((A : ℝ) * Real.log A) := by
      nlinarith only [hlog_gt, hA_pos]
    linarith only [hmul, hnet, hA_gt]
  · -- k = 4, A > 15000
    simp only [show (4 : ℕ) ≠ 2 by omega, ite_false, ite_true] at habel
    have hlw : (logWeight 4 : ℝ) = 4 := by norm_num [logWeight]
    have hsw : (sumW 4 : ℝ) = 2 := by norm_num [sumW]
    rw [hlw] at h_lhs_main
    rw [hsw] at h_lhs_main h0817 hps_le
    have hs_ge : 122 ≤ s := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 122 ^ 2 ≤ A)
    have hq_ge : 11 ≤ q := by rw [Real.le_sqrt' (by norm_num)]; linarith only [hs_ge]
    have ⟨hs_A, _⟩ := hs_le_div 122 (by norm_num) hs_ge
    have hq_s : q ≤ s / 11 := (le_div_iff₀ (by norm_num)).mpr (by rw [← hq_sq]; exact mul_le_mul_of_nonneg_left hq_ge hq_nn)
    have hlog_gt : 9.60 < Real.log A := by
      have hpr : (2 : ℝ) ^ (14 : ℕ) * (91 / 100 : ℝ) ≤ A := by
        calc (2 : ℝ) ^ (14 : ℕ) * (91 / 100 : ℝ) ≤ ((14910 : ℕ) : ℝ) := by norm_num
          _ ≤ A := by exact_mod_cast (by omega : 14910 ≤ A)
      linarith only [hlog_pow_mul 14 (91 / 100 : ℝ) (by norm_num) hpr, hlog2_lo]
    have hA_gt : (15000 : ℝ) < A := by exact_mod_cast hA15
    have h3 : 3.61 * (Real.log A) ^ 2 + 31.32 * Real.log A ≤
        3.61 * (0.072 * s + 3.8 * q + 51) + 31.32 * (4 * q / 15 + 7.1) := by
      nlinarith only [hlog_sq_le, hlogA_bound]
    have h5 : q ≤ (A : ℝ) / (11 * 122) := by linarith only [hs_A, hq_s]
    have hnet : 0.13283 * ((A : ℝ) * Real.log A) ≤ 1.206 * (A : ℝ) + 650 := by
      linarith only [h_lhs_main, hps_le, habel, h0817, hs_A, h3, h5]
    have hmul : 0.13283 * 9.60 * (A : ℝ) < 0.13283 * ((A : ℝ) * Real.log A) := by
      nlinarith only [hlog_gt, hA_pos]
    linarith only [hmul, hnet, hA_gt]
  · -- k % 3 = 0, 3 ≤ k ≤ 15, A > 6000
    simp only [show k ≠ 2 by omega, show k ≠ 4 by omega, show k % 3 ≠ 2 by omega, ite_false] at habel
    have hlw_eq := (logWeight_eq_mod k).2.1 hm h3
    have hlw_r : (logWeight k : ℝ) / k = 4 / 3 := by
      have : 3 * (logWeight k : ℝ) = 4 * k := by exact_mod_cast hlw_eq
      rw [div_eq_iff hk_pos.ne']; linarith only [this]
    have hlw_le : (logWeight k : ℝ) ≤ 20 := by
      have : 3 * logWeight k = 4 * k := hlw_eq
      exact_mod_cast (by omega : logWeight k ≤ 20)
    have hsw_eq := (sumW_bounds k).1 hm h3
    have hsw_le : (sumW k : ℝ) ≤ 10 := by exact_mod_cast (by omega : sumW k ≤ 10)
    have hk_r : (k : ℝ) ≤ 15 := by exact_mod_cast h15
    have hsw_k : (sumW k : ℝ) * k ≤ 150 := by nlinarith
    have hs_ge : 77 ≤ s := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 77 ^ 2 ≤ A)
    have hq_ge : 8 ≤ q := by rw [Real.le_sqrt' (by norm_num)]; linarith only [hs_ge]
    have ⟨hs_A, _⟩ := hs_le_div 77 (by norm_num) hs_ge
    have hq_s : q ≤ s / 8 := (le_div_iff₀ (by norm_num)).mpr (by rw [← hq_sq]; exact mul_le_mul_of_nonneg_left hq_ge hq_nn)
    have hlog_gt : 8.64 < Real.log A := by
      have hpr : (2 : ℝ) ^ (13 : ℕ) * (73 / 100 : ℝ) ≤ A := by
        calc (2 : ℝ) ^ (13 : ℕ) * (73 / 100 : ℝ) ≤ ((5981 : ℕ) : ℝ) := by norm_num
          _ ≤ A := by exact_mod_cast (by omega : 5981 ≤ A)
      linarith only [hlog_pow_mul 13 (73 / 100 : ℝ) (by norm_num) hpr, hlog2_lo]
    have hA_gt : (6000 : ℝ) < A := by exact_mod_cast hA6
    have h_lhs_eq : 0.13283 * ((logWeight k : ℝ) / k) * ((A : ℝ) * Real.log A - A) =
        (0.13283 * (4 / 3)) * ((A : ℝ) * Real.log A - A) := by rw [hlw_r]
    have h3' : 3.85 * (Real.log A) ^ 2 + 33.36 * Real.log A ≤
        3.85 * (0.072 * s + 3.8 * q + 51) + 33.36 * (4 * q / 15 + 7.1) := by
      nlinarith only [hlog_sq_le, hlogA_bound]
    have h5 : q ≤ (A : ℝ) / (8 * 77) := by linarith only [hs_A, hq_s]
    have hnet : 0.17710 * ((A : ℝ) * Real.log A) ≤ 1.345 * (A : ℝ) + 980 := by
      linarith only [h_lhs_main, h_lhs_eq, hps_le, habel, h0817, hlw_le, hsw_le, hsw_k, hs_A, h3', h5, hAlogA_nn]
    have hmul : 0.17710 * 8.64 * (A : ℝ) < 0.17710 * ((A : ℝ) * Real.log A) := by
      nlinarith only [hlog_gt, hA_pos]
    linarith only [hmul, hnet, hA_gt]
  · -- k % 3 = 2, 5 ≤ k ≤ 14, A > 11000
    simp only [show k ≠ 2 by omega, show k ≠ 4 by omega, hm, ite_false, ite_true] at habel
    have hlw_eq := (logWeight_eq_mod k).2.2.2 hm h5
    have hlw_r : (logWeight k : ℝ) / k ≥ 12 / 5 := by
      rw [ge_iff_le, le_div_iff₀ hk_pos]
      have h_eq : 3 * logWeight k + 4 = 8 * k := by omega
      have h_eq_r : 3 * (logWeight k : ℝ) + 4 = 8 * k := by exact_mod_cast h_eq
      have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast h5
      linarith only [h_eq_r, hk5]
    have h_lhs_ge : 0.31879 * ((A : ℝ) * Real.log A - A) ≤
        0.13283 * ((logWeight k : ℝ) / k) * ((A : ℝ) * Real.log A - A) := by
      nlinarith only [hlw_r, hAlogA_nn]
    have hlw_le : (logWeight k : ℝ) ≤ 36 := by
      have : 3 * logWeight k = 8 * k - 4 := hlw_eq
      exact_mod_cast (by omega : logWeight k ≤ 36)
    have hsw_eq := (sumW_bounds k).2.2 hm h5
    have hsw_le : (sumW k : ℝ) ≤ 20 := by exact_mod_cast (by omega : sumW k ≤ 20)
    have hk_r : (k : ℝ) ≤ 14 := by exact_mod_cast h14
    have hsw_k : (sumW k : ℝ) * k ≤ 280 := by nlinarith
    have hs_ge : 104 ≤ s := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 104 ^ 2 ≤ A)
    have hq_ge : 10 ≤ q := by rw [Real.le_sqrt' (by norm_num)]; linarith only [hs_ge]
    have ⟨hs_A, _⟩ := hs_le_div 104 (by norm_num) hs_ge
    have hq_s : q ≤ s / 10 := (le_div_iff₀ (by norm_num)).mpr (by rw [← hq_sq]; exact mul_le_mul_of_nonneg_left hq_ge hq_nn)
    have hlog_gt : 9.26 < Real.log A := by
      have hpr : (2 : ℝ) ^ (13 : ℕ) * (134 / 100 : ℝ) ≤ A := by
        calc (2 : ℝ) ^ (13 : ℕ) * (134 / 100 : ℝ) ≤ ((10978 : ℕ) : ℝ) := by norm_num
          _ ≤ A := by exact_mod_cast (by omega : 10978 ≤ A)
      linarith only [hlog_pow_mul 13 (134 / 100 : ℝ) (by norm_num) hpr, hlog2_lo]
    have hA_gt : (11000 : ℝ) < A := by exact_mod_cast hA11
    have h3' : 7.97 * (Real.log A) ^ 2 + 69.18 * Real.log A ≤
        7.97 * (0.072 * s + 3.8 * q + 51) + 69.18 * (4 * q / 15 + 7.1) := by
      nlinarith only [hlog_sq_le, hlogA_bound]
    have h5' : q ≤ (A : ℝ) / (10 * 104) := by linarith only [hs_A, hq_s]
    have hnet : 0.31879 * ((A : ℝ) * Real.log A) ≤ 2.755 * (A : ℝ) + 1985 := by
      linarith only [h_lhs_main, h_lhs_ge, hps_le, habel, h0817, hlw_le, hsw_le, hsw_k, hs_A, h3', h5']
    have hmul : 0.31879 * 9.26 * (A : ℝ) < 0.31879 * ((A : ℝ) * Real.log A) := by
      nlinarith only [hlog_gt, hA_pos]
    linarith only [hmul, hnet, hA_gt]
  · -- k % 3 = 1, 7 ≤ k ≤ 13, A > 10000
    simp only [show k ≠ 2 by omega, show k ≠ 4 by omega, show k % 3 ≠ 2 by omega, ite_false] at habel
    have hlw_eq := (logWeight_eq_mod k).2.2.1 hm (by omega)
    have hlw_r : (logWeight k : ℝ) / k ≥ 8 / 7 := by
      rw [ge_iff_le, le_div_iff₀ hk_pos]
      have h_eq : 3 * logWeight k + 4 = 4 * k := by omega
      have : 3 * (logWeight k : ℝ) + 4 = 4 * k := by exact_mod_cast h_eq
      have hk7 : (7 : ℝ) ≤ k := by exact_mod_cast h7
      linarith only [this, hk7]
    have h_lhs_ge : 0.15180 * ((A : ℝ) * Real.log A - A) ≤
        0.13283 * ((logWeight k : ℝ) / k) * ((A : ℝ) * Real.log A - A) := by
      nlinarith only [hlw_r, hAlogA_nn]
    have hlw_le : (logWeight k : ℝ) ≤ 16 := by
      have : 3 * logWeight k = 4 * k - 4 := hlw_eq
      exact_mod_cast (by omega : logWeight k ≤ 16)
    have hsw_eq := (sumW_bounds k).2.1 hm (by omega)
    have hsw_le : (sumW k : ℝ) ≤ 8 := by exact_mod_cast (by omega : sumW k ≤ 8)
    have hk_r : (k : ℝ) ≤ 13 := by exact_mod_cast h13
    have hsw_k : (sumW k : ℝ) * k ≤ 104 := by nlinarith
    have hs_ge : 100 ≤ s := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 100 ^ 2 ≤ A)
    have hq_ge : 10 ≤ q := by rw [Real.le_sqrt' (by norm_num)]; linarith only [hs_ge]
    have ⟨hs_A, _⟩ := hs_le_div 100 (by norm_num) hs_ge
    have hq_s : q ≤ s / 10 := (le_div_iff₀ (by norm_num)).mpr (by rw [← hq_sq]; exact mul_le_mul_of_nonneg_left hq_ge hq_nn)
    have hlog_gt : 9.19 < Real.log A := by
      have hpr : (2 : ℝ) ^ (13 : ℕ) * (122 / 100 : ℝ) ≤ A := by
        calc (2 : ℝ) ^ (13 : ℕ) * (122 / 100 : ℝ) ≤ ((9995 : ℕ) : ℝ) := by norm_num
          _ ≤ A := by exact_mod_cast (by omega : 9995 ≤ A)
      linarith only [hlog_pow_mul 13 (122 / 100 : ℝ) (by norm_num) hpr, hlog2_lo]
    have hA_gt : (10000 : ℝ) < A := by exact_mod_cast hA10
    have h3' : 3.85 * (Real.log A) ^ 2 + 33.36 * Real.log A ≤
        3.85 * (0.072 * s + 3.8 * q + 51) + 33.36 * (4 * q / 15 + 7.1) := by
      nlinarith only [hlog_sq_le, hlogA_bound]
    have h5' : q ≤ (A : ℝ) / (10 * 100) := by linarith only [hs_A, hq_s]
    have hnet : 0.15180 * ((A : ℝ) * Real.log A) ≤ 1.293 * (A : ℝ) + 895 := by
      linarith only [h_lhs_main, h_lhs_ge, hps_le, habel, h0817, hlw_le, hsw_le, hsw_k, hs_A, h3', h5']
    have hmul : 0.15180 * 9.19 * (A : ℝ) < 0.15180 * ((A : ℝ) * Real.log A) := by
      nlinarith only [hlog_gt, hA_pos]
    linarith only [hmul, hnet, hA_gt]
  · -- k ≥ 16, A > 100000, k < 1.004 * log A / log 2
    have hk_le_145 : (k : ℝ) ≤ 1.45 * Real.log A := by
      have h1004 : 1.004 / Real.log 2 ≤ 1.45 := by rw [div_le_iff₀ (by linarith only [hlog2_lo])]; linarith only [hlog2_lo]
      calc (k : ℝ) ≤ 1.004 * (Real.log A / Real.log 2) := hk_log.le
        _ = (1.004 / Real.log 2) * Real.log A := by ring
        _ ≤ 1.45 * Real.log A := mul_le_mul_of_nonneg_right h1004 hlogA_nn
    have hs_ge : 316 ≤ s := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 316 ^ 2 ≤ A)
    have hq_ge : 17 ≤ q := by rw [Real.le_sqrt' (by norm_num)]; linarith only [hs_ge]
    have ⟨hs_A, _⟩ := hs_le_div 316 (by norm_num) hs_ge
    have hq_s : q ≤ s / 17 := (le_div_iff₀ (by norm_num)).mpr (by rw [← hq_sq]; exact mul_le_mul_of_nonneg_left hq_ge hq_nn)
    have hlog_gt : 11.42 < Real.log A := by
      have hpr : (2 : ℝ) ^ (16 : ℕ) * (3 / 2 : ℝ) ≤ A := by
        calc (2 : ℝ) ^ (16 : ℕ) * (3 / 2 : ℝ) ≤ ((98304 : ℕ) : ℝ) := by norm_num
          _ ≤ A := by exact_mod_cast (by omega : 98304 ≤ A)
      linarith only [hlog_pow_mul 16 (3 / 2 : ℝ) (by norm_num) hpr, hlog2_lo]
    have hA_gt : (100000 : ℝ) < A := by exact_mod_cast hA100
    have h5' : q ≤ (A : ℝ) / (17 * 316) := by linarith only [hs_A, hq_s]
    have hk_r16 : (16 : ℝ) ≤ k := by exact_mod_cast h16
    have hmod_cases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod_cases with hm | hm | hm
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at habel
      have hlw_eq := (logWeight_eq_mod k).2.1 hm (by omega)
      have hlw_r : (logWeight k : ℝ) / k ≥ 5 / 4 := by
        rw [ge_iff_le, le_div_iff₀ hk_pos]
        have : 3 * (logWeight k : ℝ) = 4 * k := by exact_mod_cast hlw_eq
        linarith only [this, hk_r16]
      have h_lhs_ge : 0.16603 * ((A : ℝ) * Real.log A - A) ≤
          0.13283 * ((logWeight k : ℝ) / k) * ((A : ℝ) * Real.log A - A) := by nlinarith only [hlw_r, hAlogA_nn]
      have hlw_le : (logWeight k : ℝ) ≤ 1.94 * Real.log A := by
        have : 3 * (logWeight k : ℝ) = 4 * k := by exact_mod_cast hlw_eq
        linarith only [this, hk_le_145]
      have hsw_le : (sumW k : ℝ) ≤ 0.97 * Real.log A := by
        have := (sumW_bounds k).1 hm (by omega)
        have h_sw_r : 3 * (sumW k : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : 3 * sumW k ≤ 2 * k)
        linarith only [h_sw_r, hk_le_145]
      have hsw_k : (sumW k : ℝ) * k ≤ 1.41 * (Real.log A) ^ 2 := by nlinarith only [hsw_le, hk_le_145, hlogA_nn, hk_pos]
      have h3' : 5.45 * (Real.log A) ^ 2 + 49.2 * Real.log A ≤
          5.45 * (0.072 * s + 3.8 * q + 51) + 49.2 * (4 * q / 15 + 7.1) := by
        nlinarith only [hlog_sq_le, hlogA_bound]
      have hnet : 0.16603 * ((A : ℝ) * Real.log A) ≤ 1.275 * (A : ℝ) + 950 := by
        linarith only [h_lhs_main, h_lhs_ge, hps_le, habel, h0817, hlw_le, hsw_le, hsw_k, hs_A, h3', h5']
      have hmul : 0.16603 * 11.42 * (A : ℝ) < 0.16603 * ((A : ℝ) * Real.log A) := by nlinarith only [hlog_gt, hA_pos]
      linarith only [hmul, hnet, hA_gt]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at habel
      have hlw_eq := (logWeight_eq_mod k).2.2.1 hm (by omega)
      have hlw_r : (logWeight k : ℝ) / k ≥ 5 / 4 := by
        rw [ge_iff_le, le_div_iff₀ hk_pos]
        have h_eq : 3 * logWeight k + 4 = 4 * k := by omega
        have : 3 * (logWeight k : ℝ) + 4 = 4 * k := by exact_mod_cast h_eq
        linarith only [this, hk_r16]
      have h_lhs_ge : 0.16603 * ((A : ℝ) * Real.log A - A) ≤
          0.13283 * ((logWeight k : ℝ) / k) * ((A : ℝ) * Real.log A - A) := by nlinarith only [hlw_r, hAlogA_nn]
      have hlw_le : (logWeight k : ℝ) ≤ 1.94 * Real.log A := by
        have : 3 * (logWeight k : ℝ) ≤ 4 * k := by exact_mod_cast (by omega : 3 * logWeight k ≤ 4 * k)
        linarith only [this, hk_le_145]
      have hsw_le : (sumW k : ℝ) ≤ 0.97 * Real.log A := by
        have := (sumW_bounds k).2.1 hm (by omega)
        have h_sw_r : 3 * (sumW k : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : 3 * sumW k ≤ 2 * k)
        linarith only [h_sw_r, hk_le_145]
      have hsw_k : (sumW k : ℝ) * k ≤ 1.41 * (Real.log A) ^ 2 := by nlinarith only [hsw_le, hk_le_145, hlogA_nn, hk_pos]
      have h3' : 5.45 * (Real.log A) ^ 2 + 49.2 * Real.log A ≤
          5.45 * (0.072 * s + 3.8 * q + 51) + 49.2 * (4 * q / 15 + 7.1) := by
        nlinarith only [hlog_sq_le, hlogA_bound]
      have hnet : 0.16603 * ((A : ℝ) * Real.log A) ≤ 1.275 * (A : ℝ) + 950 := by
        linarith only [h_lhs_main, h_lhs_ge, hps_le, habel, h0817, hlw_le, hsw_le, hsw_k, hs_A, h3', h5']
      have hmul : 0.16603 * 11.42 * (A : ℝ) < 0.16603 * ((A : ℝ) * Real.log A) := by nlinarith only [hlog_gt, hA_pos]
      linarith only [hmul, hnet, hA_gt]
    · rw [if_neg (by omega), if_neg (by omega), if_pos hm] at habel
      have hlw_eq := (logWeight_eq_mod k).2.2.2 hm (by omega)
      have hlw_r : (logWeight k : ℝ) / k ≥ 5 / 2 := by
        rw [ge_iff_le, le_div_iff₀ hk_pos]
        have h_eq : 3 * logWeight k + 4 = 8 * k := by omega
        have : 3 * (logWeight k : ℝ) + 4 = 8 * k := by exact_mod_cast h_eq
        linarith only [this, hk_r16]
      have h_lhs_ge : 0.33207 * ((A : ℝ) * Real.log A - A) ≤
          0.13283 * ((logWeight k : ℝ) / k) * ((A : ℝ) * Real.log A - A) := by nlinarith only [hlw_r, hAlogA_nn]
      have hlw_le : (logWeight k : ℝ) ≤ 3.87 * Real.log A := by
        have : 3 * (logWeight k : ℝ) ≤ 8 * k := by exact_mod_cast (by omega : 3 * logWeight k ≤ 8 * k)
        linarith only [this, hk_le_145]
      have hsw_le : (sumW k : ℝ) ≤ 1.94 * Real.log A + 2 := by
        have := (sumW_bounds k).2.2 hm (by omega)
        have h_sw_r : 3 * (sumW k : ℝ) ≤ 4 * k + 4 := by exact_mod_cast (by omega : 3 * sumW k ≤ 4 * k + 4)
        linarith only [h_sw_r, hk_le_145]
      have hsw_k : (sumW k : ℝ) * k ≤ 2.82 * (Real.log A) ^ 2 + 2.9 * Real.log A := by
        nlinarith only [hsw_le, hk_le_145, hlogA_nn, hk_pos]
      have h3' : 11.2 * (Real.log A) ^ 2 + 105 * Real.log A ≤
          11.2 * (0.072 * s + 3.8 * q + 51) + 105 * (4 * q / 15 + 7.1) := by
        nlinarith only [hlog_sq_le, hlogA_bound]
      have hnet : 0.33207 * ((A : ℝ) * Real.log A) ≤ 2.700 * (A : ℝ) + 1900 := by
        linarith only [h_lhs_main, h_lhs_ge, hps_le, habel, h0817, hlw_le, hsw_le, hsw_k, hs_A, h3', h5']
      have hmul : 0.33207 * 11.42 * (A : ℝ) < 0.33207 * ((A : ℝ) * Real.log A) := by nlinarith only [hlog_gt, hA_pos]
      linarith only [hmul, hnet, hA_gt]

end SuranyiAsymptotic

namespace Suranyi

open Real

private lemma two_pow_mul_factorial_le (n : ℕ) : 2 ^ n * n.factorial ≤ (n + 1) ^ n := by
  have hsq : (2 ^ n * n.factorial) ^ 2 ≤ ((n + 1) ^ n) ^ 2 := by
    calc (2 ^ n * n.factorial) ^ 2
        = 4 ^ n * (n.factorial * n.factorial) := by
          rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul 2 2 n, show 2 ^ 2 = 4 by norm_num, sq]
      _ = ∏ i ∈ Finset.range n, 4 * ((i + 1) * (n - i)) := by
          have h1 : n.factorial = ∏ i ∈ Finset.range n, (i + 1) := by
            induction n with
            | zero => simp
            | succ m ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ih]; ring
          have h2 : n.factorial = ∏ i ∈ Finset.range n, (n - i) := by
            rw [h1, ← Finset.prod_range_reflect (fun i => i + 1) n]
            refine Finset.prod_congr rfl fun i hi => ?_
            have hi' : i < n := Finset.mem_range.mp hi
            omega
          conv_lhs => rhs; arg 1; rw [h1]
          conv_lhs => rhs; arg 2; rw [h2]
          have h4 : 4 ^ n = ∏ _i ∈ Finset.range n, 4 := by simp
          rw [h4, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      _ ≤ ∏ _i ∈ Finset.range n, (n + 1) ^ 2 := by
          refine Finset.prod_le_prod' fun i hi => ?_
          have hi' : i < n := Finset.mem_range.mp hi
          have : (i + 1) + (n - i) = n + 1 := by omega
          nlinarith [sq_nonneg ((i + 1 : ℤ) - (n - i : ℤ))]
      _ = ((n + 1) ^ n) ^ 2 := by
          rw [Finset.prod_const, Finset.card_range, ← pow_mul, ← pow_mul, mul_comm 2 n]
  exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq

private lemma v2_suranyi_ineq {A B C : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) (hBC : B + 2 ≤ C)
    (hEq : A.factorial * B.factorial = C.factorial) :
    A ≤ (C - B) + Nat.log 2 B + (Nat.digits 2 A).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : padicValNat 2 A.factorial + padicValNat 2 B.factorial = padicValNat 2 C.factorial := by
    rw [← padicValNat.mul (Nat.factorial_ne_zero A) (Nat.factorial_ne_zero B), hEq]
  have hleg : ∀ m : ℕ, padicValNat 2 m.factorial = m - (Nat.digits 2 m).sum := fun m => by
    have h := sub_one_mul_padicValNat_factorial (p := 2) m
    simpa only [Nat.reduceSub, one_mul] using h
  rw [hleg A, hleg B, hleg C] at hval
  have hC0 : C ≠ 0 := by omega
  have hnil : (Nat.digits 2 C) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hC0
  have hsC : 1 ≤ (Nat.digits 2 C).sum := by
    exact List.sum_pos_iff_exists_pos_nat.mpr
      ⟨_, List.getLast_mem hnil, Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hC0)⟩
  have hsB : (Nat.digits 2 B).sum ≤ Nat.log 2 B + 1 := by
    have hle : ∀ d ∈ Nat.digits 2 B, d ≤ 1 := fun d hd =>
      Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hd)
    have hsum : (Nat.digits 2 B).sum ≤ (Nat.digits 2 B).length := by
      simpa using List.sum_le_sum (fun d hd => hle d hd)
    by_cases hB0 : B = 0
    · subst hB0; simp
    · rw [Nat.length_digits 2 B (by norm_num) hB0] at hsum; exact hsum
  have hsA : (Nat.digits 2 A).sum ≤ A := Nat.digit_sum_le 2 A
  have hsB_le : (Nat.digits 2 B).sum ≤ B := Nat.digit_sum_le 2 B
  have hsC_le : (Nat.digits 2 C).sum ≤ C := Nat.digit_sum_le 2 C
  omega

private lemma factorial_add (B k : ℕ) :
    (B + k).factorial = B.factorial * ∏ i ∈ Finset.range k, (B + 1 + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ, Finset.prod_range_succ, ih]
    ring

private lemma succ_pow_le_factorial_of_mul {A B C : ℕ} (hBC : B ≤ C)
    (hEq : A.factorial * B.factorial = C.factorial) :
    (B + 1) ^ (C - B) ≤ A.factorial := by
  have hprod : C.factorial = B.factorial * ∏ i ∈ Finset.range (C - B), (B + 1 + i) := by
    nth_rw 1 [← Nat.add_sub_of_le hBC]
    exact factorial_add B (C - B)
  have hB0 : 0 < B.factorial := Nat.factorial_pos B
  have hAeq : A.factorial = ∏ i ∈ Finset.range (C - B), (B + 1 + i) := by
    rw [hprod, mul_comm A.factorial B.factorial] at hEq
    exact Nat.eq_of_mul_eq_mul_left hB0 hEq
  rw [hAeq]
  calc (B + 1) ^ (C - B)
      = ∏ _i ∈ Finset.range (C - B), (B + 1) := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range (C - B), (B + 1 + i) := by
      refine Finset.prod_le_prod' fun i _ => Nat.le_add_right _ _

lemma k_bound_of_v2_le_100000 {A B C : ℕ} (hA : 700 ≤ A) (hA_le : A ≤ 100000)
    (hAB : A ≤ B) (hBC : B + 2 ≤ C) (hEq : A.factorial * B.factorial = C.factorial) :
    C - B ≤ 15 := by
  by_contra hk16
  push Not at hk16
  set k := C - B
  have hk_ge : 16 ≤ k := hk16
  have hv2 := v2_suranyi_ineq (by omega) hAB hBC hEq
  have hsA : (Nat.digits 2 A).sum ≤ 17 := by
    have hle : ∀ d ∈ Nat.digits 2 A, d ≤ 1 := fun d hd =>
      Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hd)
    have hsum : (Nat.digits 2 A).sum ≤ (Nat.digits 2 A).length := by
      simpa using List.sum_le_sum (fun d hd => hle d hd)
    rw [Nat.length_digits 2 A (by norm_num) (by omega)] at hsum
    have hlogA : Nat.log 2 A < 17 := by
      rw [Nat.log_lt_iff_lt_pow (by norm_num) (by omega)]
      omega
    omega
  have hlogB_lo : A ≤ k + Nat.log 2 B + 17 := by omega
  have hpow : (B + 1) ^ k ≤ A.factorial := succ_pow_le_factorial_of_mul (by omega) hEq
  have h2pow : 2 ^ A * (B + 1) ^ k ≤ (A + 1) ^ A :=
    (Nat.mul_le_mul_left (2 ^ A) hpow).trans (two_pow_mul_factorial_le A)
  -- Upper bound `(A + 1)^8 < 2^133` (since `A ≤ 100000`)
  have hA8 : (A + 1) ^ 8 < 2 ^ 133 := by
    have : A + 1 ≤ 100001 := by omega
    calc (A + 1) ^ 8 ≤ 100001 ^ 8 := Nat.pow_le_pow_left this 8
      _ < 2 ^ 133 := by norm_num
  -- First bound `k` from above: `2^A * (A + 1)^k ≤ (A + 1)^A` => `8*A < 133*(A - k)` => `133*k < 125*A`
  have hk_lt_A : k < A := by
    by_contra hkA
    push Not at hkA
    have h1 : (A + 1) ^ A ≤ (A + 1) ^ k := Nat.pow_le_pow_right (by omega) hkA
    have h2 : (A + 1) ^ k ≤ (B + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    have h3 : 2 ^ A * (A + 1) ^ A ≤ 1 * (A + 1) ^ A := by
      rw [one_mul]
      exact (Nat.mul_le_mul_left (2 ^ A) (h1.trans h2)).trans h2pow
    have h2A : 2 ^ A ≤ 1 := Nat.le_of_mul_le_mul_right h3 (by positivity)
    have : 2 ≤ 2 ^ A := Nat.le_self_pow (by omega) 2
    omega
  have hk_hi : 133 * k < 125 * A := by
    have h1 : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ A :=
      (Nat.mul_le_mul_left (2 ^ A) (Nat.pow_le_pow_left (by omega) k)).trans h2pow
    have h2 : 2 ^ A ≤ (A + 1) ^ (A - k) := by
      have hmul : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ (A - k) * (A + 1) ^ k := by
        rwa [← pow_add, Nat.sub_add_cancel hk_lt_A.le]
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
    have h3 : (2 ^ 8) ^ A < (2 ^ 133) ^ (A - k) := by
      calc (2 ^ 8) ^ A = (2 ^ A) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ((A + 1) ^ (A - k)) ^ 8 := Nat.pow_le_pow_left h2 8
        _ = ((A + 1) ^ 8) ^ (A - k) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ 133) ^ (A - k) := Nat.pow_lt_pow_left hA8 (by omega)
    rw [← pow_mul, ← pow_mul] at h3
    have hlt : 8 * A < 133 * (A - k) := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
    omega
  have hk0 : k ≠ 0 := by omega
  have hmain : 8 * k * (A - k - 17) < 125 * A := by
    have h2B : 2 ^ (Nat.log 2 B) ≤ B := Nat.pow_log_le_self 2 (by omega)
    have h1 : 2 ^ (A + k * Nat.log 2 B) < 2 ^ A * (B + 1) ^ k := by
      rw [pow_add, mul_comm k (Nat.log 2 B), pow_mul]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (Nat.lt_succ_of_le h2B) hk0) (by positivity)
    have h2 : (2 ^ 8) ^ (A + k * Nat.log 2 B) < (2 ^ 133) ^ A := by
      calc (2 ^ 8) ^ (A + k * Nat.log 2 B)
          = (2 ^ (A + k * Nat.log 2 B)) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ A * (B + 1) ^ k) ^ 8 := Nat.pow_lt_pow_left h1 (by norm_num)
        _ ≤ ((A + 1) ^ A) ^ 8 := Nat.pow_le_pow_left h2pow 8
        _ = ((A + 1) ^ 8) ^ A := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ 133) ^ A := Nat.pow_lt_pow_left hA8 (by omega)
    rw [← pow_mul, ← pow_mul] at h2
    have hlt : 8 * (A + k * Nat.log 2 B) < 133 * A :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    have hlogB_ge : A - k - 17 ≤ Nat.log 2 B := by omega
    have hmul : 8 * k * (A - k - 17) ≤ 8 * (k * Nat.log 2 B) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left k hlogB_ge)
    linarith
  by_cases hA_small : A < 1410
  · have hA_lt11 : (A + 1) ^ 8 < 2 ^ 84 :=
      (Nat.pow_le_pow_left (by omega : A + 1 ≤ 1410) 8).trans_lt (by norm_num)
    have h2B : 2 ^ (Nat.log 2 B) ≤ B := Nat.pow_log_le_self 2 (by omega)
    have h1 : 2 ^ (A + k * Nat.log 2 B) < 2 ^ A * (B + 1) ^ k := by
      rw [pow_add, mul_comm k (Nat.log 2 B), pow_mul]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (Nat.lt_succ_of_le h2B) hk0) (by positivity)
    have h2 : (2 ^ 8) ^ (A + k * Nat.log 2 B) < (2 ^ 84) ^ A := by
      calc (2 ^ 8) ^ (A + k * Nat.log 2 B)
          = (2 ^ (A + k * Nat.log 2 B)) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ A * (B + 1) ^ k) ^ 8 := Nat.pow_lt_pow_left h1 (by norm_num)
        _ ≤ ((A + 1) ^ A) ^ 8 := Nat.pow_le_pow_left h2pow 8
        _ = ((A + 1) ^ 8) ^ A := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ 84) ^ A := Nat.pow_lt_pow_left hA_lt11 (by omega)
    rw [← pow_mul, ← pow_mul] at h2
    have hlt : 8 * (A + k * Nat.log 2 B) < 84 * A :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    have hlogB_ge : A - k - 17 ≤ Nat.log 2 B := by omega
    have hmul : 8 * k * (A - k - 17) ≤ 8 * (k * Nat.log 2 B) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left k hlogB_ge)
    have hmain2 : 8 * k * (A - k - 17) < 76 * A := by linarith
    have hk_hi2 : 84 * k < 76 * A := by
      have h1' : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ A :=
        (Nat.mul_le_mul_left (2 ^ A) (Nat.pow_le_pow_left (by omega) k)).trans h2pow
      have h2' : 2 ^ A ≤ (A + 1) ^ (A - k) := by
        have hmul' : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ (A - k) * (A + 1) ^ k := by
          rwa [← pow_add, Nat.sub_add_cancel hk_lt_A.le]
        exact Nat.le_of_mul_le_mul_right hmul' (by positivity)
      have h3' : (2 ^ 8) ^ A < (2 ^ 84) ^ (A - k) := by
        calc (2 ^ 8) ^ A = (2 ^ A) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ ((A + 1) ^ (A - k)) ^ 8 := Nat.pow_le_pow_left h2' 8
          _ = ((A + 1) ^ 8) ^ (A - k) := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < (2 ^ 84) ^ (A - k) := Nat.pow_lt_pow_left hA_lt11 (by omega)
      rw [← pow_mul, ← pow_mul] at h3'
      have hlt' : 8 * A < 84 * (A - k) := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3'
      omega
    have hk_bound1 : k ≤ A := hk_lt_A.le
    have hk_bound2 : 17 ≤ A - k := by omega
    zify at hk_ge hA hk_hi2 hmain2
    rw [Nat.cast_sub hk_bound2, Nat.cast_sub hk_bound1] at hmain2
    have hconv : (0 : ℤ) ≤ ((k : ℤ) - 16) * (76 * (A : ℤ) - 84 * (k : ℤ)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hconv]
  · have hk_bound1 : k ≤ A := hk_lt_A.le
    have hk_bound2 : 17 ≤ A - k := by omega
    zify at hk_ge hA_small hk_hi hmain
    rw [Nat.cast_sub hk_bound2, Nat.cast_sub hk_bound1] at hmain
    have hconv : (0 : ℤ) ≤ ((k : ℤ) - 16) * (125 * (A : ℤ) - 133 * (k : ℤ)) :=
      mul_nonneg (by linarith) (by linarith)
    have hlin : (0 : ℤ) ≤ (64 * (A : ℤ) - 35112) * ((k : ℤ) - 16) :=
      mul_nonneg (by linarith) (by linarith)
    ring_nf at hconv hlin hmain
    linarith [hconv, hlin]

private lemma pow_four_lt_two_pow {m : ℕ} (hm : 17 ≤ m) : m ^ 4 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 4 < 2 * k ^ 4 := by
      have : (k : ℤ) ≥ 17 := by omega
      zify
      nlinarith [sq_nonneg ((k : ℤ) - 17)]
    calc (k + 1) ^ 4 < 2 * k ^ 4 := h1
      _ < 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by rw [pow_succ']

lemma k_bound_of_v2_gt_100000 {A B C : ℕ} (hA : 100000 < A)
    (hAB : A ≤ B) (hBC : B + 2 ≤ C) (hEq : A.factorial * B.factorial = C.factorial) :
    ((C - B : ℕ) : ℝ) < 1.004 * (Real.log A / Real.log 2) := by
  by_contra hk_ge
  push Not at hk_ge
  set k := C - B
  have hk_pos : 0 < k := by omega
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set L₀ : ℝ := Real.log A / Real.log 2
  set L : ℝ := Real.log ((A : ℝ) + 1) / Real.log 2
  have hL₀_gt : 16.6 < L₀ := by
    have h2 : (2 : ℝ) ^ (16.6 : ℝ) < A := by
      have h1 : (2 : ℝ) ^ (16.6 : ℝ) < (2 : ℝ) ^ (16.61 : ℝ) := by
        apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      have h2' : (2 : ℝ) ^ (16.6 : ℝ) < 100000 := by
        have h10 : ((2 : ℝ) ^ (16.6 : ℝ)) ^ (5 : ℕ) = (2 : ℝ) ^ (83 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hlt : ((2 : ℝ) ^ (16.6 : ℝ)) ^ (5 : ℕ) < (100000 : ℝ) ^ (5 : ℕ) := by
          rw [h10]; norm_num
        exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hlt
      exact h2'.trans (by exact_mod_cast hA)
    rw [lt_div_iff₀ hlog2_pos]
    have hlog := Real.log_lt_log (by positivity) h2
    rwa [Real.log_rpow (by norm_num)] at hlog
  have hL_lt : L < L₀ + 0.00002 := by
    have h1 : Real.log ((A : ℝ) + 1) - Real.log A = Real.log (1 + 1 / (A : ℝ)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp
    have h2 : Real.log (1 + 1 / (A : ℝ)) ≤ 1 / (A : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (A : ℝ) by positivity)]
    have h3 : 1 / (A : ℝ) < 0.00001 := by
      rw [div_lt_iff₀ (by positivity)]
      have : (100000 : ℝ) < A := by exact_mod_cast hA
      linarith
    have h4 : 0.00001 < 0.00002 * Real.log 2 := by
      have : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      linarith
    have hsub : L - L₀ = Real.log (1 + 1 / (A : ℝ)) / Real.log 2 := by
      dsimp [L, L₀]; rw [← sub_div, h1]
    rw [← sub_lt_iff_lt_add', hsub, div_lt_iff₀ hlog2_pos]
    linarith
  have hL_gt : 16.6 < L := by
    have : L₀ < L := by
      dsimp [L, L₀]
      gcongr; linarith
    linarith
  have hpow : (B + 1) ^ k ≤ A.factorial := succ_pow_le_factorial_of_mul (by omega) hEq
  have h2pow : 2 ^ A * (B + 1) ^ k ≤ (A + 1) ^ A :=
    (Nat.mul_le_mul_left (2 ^ A) hpow).trans (two_pow_mul_factorial_le A)
  have hk_lt_A : k < A := by
    by_contra hkA
    push Not at hkA
    have h1 : (A + 1) ^ A ≤ (A + 1) ^ k := Nat.pow_le_pow_right (by omega) hkA
    have h2 : (A + 1) ^ k ≤ (B + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    have h3 : 2 ^ A * (A + 1) ^ A ≤ 1 * (A + 1) ^ A := by
      rw [one_mul]
      exact (Nat.mul_le_mul_left (2 ^ A) (h1.trans h2)).trans h2pow
    have h2A : 2 ^ A ≤ 1 := Nat.le_of_mul_le_mul_right h3 (by positivity)
    have : 2 ≤ 2 ^ A := Nat.le_self_pow (by omega) 2
    omega
  -- `k ≤ A - A / L`
  have hk_upper : (k : ℝ) ≤ (A : ℝ) - (A : ℝ) / L := by
    have h1 : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ A :=
      (Nat.mul_le_mul_left (2 ^ A) (Nat.pow_le_pow_left (by omega) k)).trans h2pow
    have h1r : ((2 : ℝ) ^ A) * ((A : ℝ) + 1) ^ k ≤ ((A : ℝ) + 1) ^ A := by exact_mod_cast h1
    have hlog := Real.log_le_log (by positivity) h1r
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    have hdiv : (A : ℝ) + (k : ℝ) * L ≤ (A : ℝ) * L := by
      have h' := div_le_div_of_nonneg_right hlog hlog2_pos.le
      simp only [L, add_div, mul_div_assoc, div_self hlog2_pos.ne', mul_one] at h' ⊢
      exact h'
    have hdiv2 : (A : ℝ) / L ≤ (A : ℝ) - (k : ℝ) := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  -- `k * (A - k - L₀ - 1) < A * (L - 1)`
  have hmain : (k : ℝ) * ((A : ℝ) - (k : ℝ) - L₀ - 1) < (A : ℝ) * (L - 1) := by
    have hv2 := v2_suranyi_ineq (by omega) hAB hBC hEq
    have hsA : ((Nat.digits 2 A).sum : ℝ) ≤ L₀ + 1 := by
      have hle : ∀ d ∈ Nat.digits 2 A, d ≤ 1 := fun d hd =>
        Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hd)
      have hsum : (Nat.digits 2 A).sum ≤ (Nat.digits 2 A).length := by
        simpa using List.sum_le_sum (fun d hd => hle d hd)
      rw [Nat.length_digits 2 A (by norm_num) (by omega)] at hsum
      have h2m : (2 : ℝ) ^ (Nat.log 2 A) ≤ A := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog_le : (Nat.log 2 A : ℝ) ≤ L₀ := by
        rw [le_div_iff₀ hlog2_pos]
        have := Real.log_le_log (by positivity) h2m
        rwa [Real.log_pow] at this
      have hsumr : ((Nat.digits 2 A).sum : ℝ) ≤ (Nat.log 2 A : ℝ) + 1 := by exact_mod_cast hsum
      linarith
    have h2B : 2 ^ (Nat.log 2 B) ≤ B := Nat.pow_log_le_self 2 (by omega)
    have h1 : 2 ^ (A + k * Nat.log 2 B) < 2 ^ A * (B + 1) ^ k := by
      rw [pow_add, mul_comm k (Nat.log 2 B), pow_mul]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (Nat.lt_succ_of_le h2B) hk_pos.ne') (by positivity)
    have hlt_nat : 2 ^ (A + k * Nat.log 2 B) < (A + 1) ^ A := h1.trans_le h2pow
    have hlt_r : ((2 : ℝ) ^ (A + k * Nat.log 2 B)) < ((A : ℝ) + 1) ^ A := by exact_mod_cast hlt_nat
    have hlog := Real.log_lt_log (by positivity) hlt_r
    rw [Real.log_pow, Real.log_pow] at hlog
    have hdiv : (A : ℝ) + (k : ℝ) * (Nat.log 2 B : ℝ) < (A : ℝ) * L := by
      have h' := div_lt_div_of_pos_right hlog hlog2_pos
      simp only [mul_div_assoc, div_self hlog2_pos.ne', mul_one] at h'
      push_cast at h'
      exact h'
    have hv2r : (A : ℝ) ≤ (k : ℝ) + (Nat.log 2 B : ℝ) + ((Nat.digits 2 A).sum : ℝ) := by
      exact_mod_cast hv2
    have hlogB_ge : (A : ℝ) - (k : ℝ) - L₀ - 1 ≤ (Nat.log 2 B : ℝ) := by linarith
    have hmul : (k : ℝ) * ((A : ℝ) - (k : ℝ) - L₀ - 1) ≤ (k : ℝ) * (Nat.log 2 B : ℝ) :=
      mul_le_mul_of_nonneg_left hlogB_ge (by positivity)
    linarith
  -- Bound `L₀^2 < 0.007 * A`
  have hL₀_sq : L₀ ^ 2 < 0.007 * (A : ℝ) := by
    by_cases hm : Nat.log 2 A < 26
    · have hL₀_lt : L₀ < 26 := by
        have hlt : A < 2 ^ 26 := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mp hm
        have hltr : (A : ℝ) < (2 : ℝ) ^ (26 : ℕ) := by exact_mod_cast hlt
        rw [div_lt_iff₀ hlog2_pos]
        have := Real.log_lt_log (by positivity) hltr
        rwa [Real.log_pow] at this
      have hAr : (100000 : ℝ) < A := by exact_mod_cast hA
      nlinarith
    · push Not at hm
      set m := Nat.log 2 A
      have hm4 : (m + 1) ^ 4 < 2 ^ (m + 1) := pow_four_lt_two_pow (by omega)
      have h2m : 2 ^ m ≤ A := Nat.pow_log_le_self 2 (by omega)
      have hm4A : ((m + 1 : ℝ)) ^ 4 < 2 * (A : ℝ) := by
        have : (m + 1) ^ 4 < 2 * A := hm4.trans_le (by rw [pow_succ']; omega)
        exact_mod_cast this
      have hL₀_lt : L₀ < (m : ℝ) + 1 := by
        have hlt : A < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) A
        have hltr : (A : ℝ) < (2 : ℝ) ^ (m + 1) := by exact_mod_cast hlt
        rw [div_lt_iff₀ hlog2_pos]
        have := Real.log_lt_log (by positivity) hltr
        simpa [Real.log_pow] using this
      have hpow4 : L₀ ^ 4 < 2 * (A : ℝ) := by
        calc L₀ ^ 4 < ((m : ℝ) + 1) ^ 4 := by gcongr
          _ < 2 * (A : ℝ) := hm4A
      have hL₀_ge26 : (26 : ℝ) ≤ L₀ := by
        have h2m' : (2 : ℝ) ^ (26 : ℕ) ≤ A := by
          exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0 < 2) hm).trans h2m
        rw [le_div_iff₀ hlog2_pos]
        have := Real.log_le_log (by positivity) h2m'
        rwa [Real.log_pow] at this
      nlinarith [sq_nonneg L₀, show (26 : ℝ) ^ 2 ≤ L₀ ^ 2 by nlinarith]
  -- Combine `hconv : 0 ≤ (k - 1.004 * L₀) * (A - A / L - k)` with `hmain`!
  have hL_pos : 0 < L := by linarith
  have hconv : (0 : ℝ) ≤ ((k : ℝ) - 1.004 * L₀) * ((A : ℝ) - (A : ℝ) / L - (k : ℝ)) :=
    mul_nonneg (by linarith) (by linarith)
  have hA_gt : (100000 : ℝ) < A := by exact_mod_cast hA
  have hdiff1 : (0 : ℝ) ≤ ((A : ℝ) / L - 2.004 * L₀ - 1) * ((k : ℝ) - 1.004 * L₀) := by
    refine mul_nonneg ?_ (by linarith)
    have hdiv_lt : (2.004 * L₀ + 1) * L < (A : ℝ) := by
      have : 16.6 * L₀ < 0.007 * (A : ℝ) := by nlinarith
      nlinarith [hL_lt, hL₀_sq]
    have : 2.004 * L₀ + 1 ≤ (A : ℝ) / L := (le_div_iff₀ hL_pos).mpr hdiv_lt.le
    linarith
  have hmul_L := mul_nonneg hL_pos.le hconv
  have hmain_L := mul_lt_mul_of_pos_left hmain hL_pos
  have hdiff_L := mul_nonneg hL_pos.le hdiff1
  field_simp [hL_pos.ne'] at hmul_L hdiff_L
  ring_nf at hmul_L hmain_L hdiff_L
  nlinarith [hL_lt, hL₀_gt, hL₀_sq]

end Suranyi

namespace SuranyiSieve

def popcount7 (n : Nat) : Nat :=
  (n % 2) + ((n / 2) % 2) + ((n / 4) % 2) + ((n / 8) % 2) +
  ((n / 16) % 2) + ((n / 32) % 2) + ((n / 64) % 2)

def log2_128 (n : Nat) : Nat :=
  if n < 2 then 0
  else if n < 4 then 1
  else if n < 8 then 2
  else if n < 16 then 3
  else if n < 32 then 4
  else if n < 64 then 5
  else 6

def prodConsecTR (B : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => prodConsecTR (B + 1) k (acc * (B + 1))

def factTR : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => factTR n (acc * (n + 1))

def smallALCheckRange (a_lo count maxL : Nat) (checkB : Bool) : Bool :=
  (List.range count).all fun i =>
    let A := i + a_lo
    let s2 := popcount7 A
    let lmin := log2_128 A
    let fact := factTR A 1
    (List.range (A + 1)).all fun k =>
      if k < 16 then true
      else if fact < (A + 1) ^ k then true
      else
        (List.range (maxL + 1)).all fun L =>
          if L < lmin then true
          else if !(A ≤ k + L + s2) then true
          else if !(2 ^ (k * L) < fact) then true
          else
            checkB && (L ≤ 5) && (List.range 64).all fun B =>
              if B < A then true
              else fact != prodConsecTR B k 1

theorem smallALCheck_lo_ok : smallALCheckRange 2 30 7 true = true := by decide +kernel
theorem smallALCheck_mid_ok : smallALCheckRange 32 48 13 false = true := by decide +kernel
theorem smallALCheck_hi_ok : smallALCheckRange 80 48 13 false = true := by decide +kernel

end SuranyiSieve

namespace Suranyi
open Real
private lemma factTR_eq (n acc : ℕ) :
    SuranyiSieve.factTR n acc = acc * n.factorial := by
  induction n generalizing acc with
  | zero => simp [SuranyiSieve.factTR]
  | succ n ih =>
    rw [SuranyiSieve.factTR, ih, Nat.factorial_succ]
    ring

private lemma prodConsecTR_eq (B k acc : ℕ) :
    SuranyiSieve.prodConsecTR B k acc = acc * ∏ j ∈ Finset.range k, (B + 1 + j) := by
  induction k generalizing B acc with
  | zero => simp [SuranyiSieve.prodConsecTR]
  | succ k ih =>
    rw [SuranyiSieve.prodConsecTR, ih, Finset.prod_range_succ']
    have hprod : (∏ x ∈ Finset.range k, (B + 1 + 1 + x)) = ∏ x ∈ Finset.range k, (B + 1 + (x + 1)) :=
      Finset.prod_congr rfl fun x _ => by omega
    rw [hprod]
    ring

private lemma sum_digits_two_eq_popcount7 : ∀ n : ℕ, n < 128 →
    (Nat.digits 2 n).sum = SuranyiSieve.popcount7 n := by
  have hstep : ∀ m, (Nat.digits 2 m).sum = m % 2 + (Nat.digits 2 (m / 2)).sum := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm), List.sum_cons]
  intro n hn
  have h1 : (Nat.digits 2 n).sum = n % 2 + (Nat.digits 2 (n / 2)).sum := hstep n
  have h2 : (Nat.digits 2 (n / 2)).sum = (n / 2) % 2 + (Nat.digits 2 (n / 4)).sum := by
    rw [hstep (n / 2), show n / 2 / 2 = n / 4 by omega]
  have h3 : (Nat.digits 2 (n / 4)).sum = (n / 4) % 2 + (Nat.digits 2 (n / 8)).sum := by
    rw [hstep (n / 4), show n / 4 / 2 = n / 8 by omega]
  have h4 : (Nat.digits 2 (n / 8)).sum = (n / 8) % 2 + (Nat.digits 2 (n / 16)).sum := by
    rw [hstep (n / 8), show n / 8 / 2 = n / 16 by omega]
  have h5 : (Nat.digits 2 (n / 16)).sum = (n / 16) % 2 + (Nat.digits 2 (n / 32)).sum := by
    rw [hstep (n / 16), show n / 16 / 2 = n / 32 by omega]
  have h6 : (Nat.digits 2 (n / 32)).sum = (n / 32) % 2 + (Nat.digits 2 (n / 64)).sum := by
    rw [hstep (n / 32), show n / 32 / 2 = n / 64 by omega]
  have h7 : (Nat.digits 2 (n / 64)).sum = (n / 64) % 2 := by
    rw [hstep (n / 64), show n / 64 / 2 = 0 by omega, Nat.digits_zero, List.sum_nil, add_zero]
  rw [h1, h2, h3, h4, h5, h6, h7, SuranyiSieve.popcount7]
  ring

private lemma log2_128_eq {n : ℕ} (hn : 2 ≤ n) (hn128 : n < 128) :
    SuranyiSieve.log2_128 n = Nat.log 2 n := by
  symm
  rw [Nat.log_eq_iff (by omega)]
  unfold SuranyiSieve.log2_128
  split_ifs <;> omega

private lemma k_bound_lt_128 {A B C : ℕ} (hA : 2 ≤ A) (hA_lt : A < 128)
    (hAB : A ≤ B) (hBC : B + 2 ≤ C) (hEq : A.factorial * B.factorial = C.factorial) :
    C - B ≤ 15 := by
  by_contra hk16
  push Not at hk16
  set k := C - B
  have hk_ge : 16 ≤ k := hk16
  have hv2 := v2_suranyi_ineq (by omega) hAB hBC hEq
  have hpow : (B + 1) ^ k ≤ A.factorial := succ_pow_le_factorial_of_mul (by omega) hEq
  have hk_le_A : k ≤ A := by
    by_contra hkA
    push Not at hkA
    have h1 : (A + 1) ^ (A + 1) ≤ (A + 1) ^ k := Nat.pow_le_pow_right (by omega) hkA
    have h2 : (A + 1) ^ k ≤ (B + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    have h3 : A.factorial ≤ A ^ A := Nat.factorial_le_pow A
    have h4 : A ^ A < (A + 1) ^ (A + 1) := by
      calc A ^ A < (A + 1) ^ A := Nat.pow_lt_pow_left (by omega) (by omega)
        _ ≤ (A + 1) ^ (A + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hApow : (A + 1) ^ k ≤ A.factorial :=
    (Nat.pow_le_pow_left (by omega) k).trans hpow
  set L := Nat.log 2 B
  have hL_lo : Nat.log 2 A ≤ L := Nat.log_mono_right hAB
  have hL_pow : 2 ^ (k * L) < A.factorial := by
    have h2B : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by omega)
    calc 2 ^ (k * L) = (2 ^ L) ^ k := by rw [mul_comm, pow_mul]
      _ < (B + 1) ^ k := Nat.pow_lt_pow_left (Nat.lt_succ_of_le h2B) (by omega)
      _ ≤ A.factorial := hpow
  have hprod : A.factorial = ∏ j ∈ Finset.range k, (B + 1 + j) := by
    have h1 : C.factorial = B.factorial * ∏ j ∈ Finset.range k, (B + 1 + j) := by
      nth_rw 1 [← Nat.add_sub_of_le (by omega : B ≤ C)]
      exact factorial_add B k
    rw [h1, mul_comm A.factorial B.factorial] at hEq
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos B) hEq
  have hs2 : (Nat.digits 2 A).sum = SuranyiSieve.popcount7 A := sum_digits_two_eq_popcount7 A hA_lt
  have hlmin : Nat.log 2 A = SuranyiSieve.log2_128 A := (log2_128_eq hA hA_lt).symm
  have hfact : SuranyiSieve.factTR A 1 = A.factorial := by simp [factTR_eq]
  by_cases hA32 : A < 32
  · have hL_hi : L ≤ 7 := by
      by_contra hL8
      push Not at hL8
      have h1 : 2 ^ (16 * 8) ≤ 2 ^ (k * L) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hk_ge (by omega))
      have h2 : A.factorial ≤ (31 : ℕ).factorial := Nat.factorial_le (by omega)
      have h3 : (31 : ℕ).factorial < 2 ^ (16 * 8) := by decide
      exact absurd (h1.trans_lt (hL_pow.trans (h2.trans_lt h3))) (lt_irrefl _)
    have hchk := SuranyiSieve.smallALCheck_lo_ok
    simp only [SuranyiSieve.smallALCheckRange, List.all_eq_true, List.mem_range] at hchk
    have hA_chk := hchk (A - 2) (by omega)
    simp only [show A - 2 + 2 = A by omega, hfact] at hA_chk
    have hk_chk := hA_chk k (by omega)
    rw [if_neg (by omega), if_neg (by omega)] at hk_chk
    have hL_chk := (List.all_eq_true.mp hk_chk) L (List.mem_range.mpr (by omega))
    rw [if_neg (by rw [← hlmin]; omega),
        if_neg (by simp only [← hs2, Bool.not_eq_true', decide_eq_false_iff_not, not_not]; omega),
        if_neg (by simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]; exact hL_pow)] at hL_chk
    simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hL_chk
    have hB_lt : B < 64 := by
      have : B < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) B
      have : 2 ^ (L + 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hB_chk := (List.all_eq_true.mp hL_chk.2) B (List.mem_range.mpr hB_lt)
    rw [if_neg (by omega)] at hB_chk
    simp only [bne_iff_ne, ne_eq, prodConsecTR_eq, one_mul] at hB_chk
    exact hB_chk hprod
  · push Not at hA32
    have hL_hi : L ≤ 13 := by
      have h2pow : 2 ^ A * (B + 1) ^ k ≤ (A + 1) ^ A :=
        (Nat.mul_le_mul_left (2 ^ A) hpow).trans (two_pow_mul_factorial_le A)
      have h2B : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by omega)
      have h1 : 2 ^ (A + k * L) < (2 ^ 7) ^ A := by
        calc 2 ^ (A + k * L) = 2 ^ A * (2 ^ L) ^ k := by rw [pow_add, mul_comm k L, pow_mul]
          _ < 2 ^ A * (B + 1) ^ k := Nat.mul_lt_mul_of_pos_left
              (Nat.pow_lt_pow_left (Nat.lt_succ_of_le h2B) (by omega)) (by positivity)
          _ ≤ (A + 1) ^ A := h2pow
          _ ≤ (2 ^ 7) ^ A := Nat.pow_le_pow_left (by omega) A
      rw [← pow_mul] at h1
      have hLk : A + k * L < 7 * A := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
      have hsA7 : (Nat.digits 2 A).sum ≤ 7 := by
        have hpop : SuranyiSieve.popcount7 A ≤ 7 := by
          unfold SuranyiSieve.popcount7
          omega
        omega
      by_contra hL14
      push Not at hL14
      have h1z : (k : ℤ) * (L : ℤ) < 6 * (A : ℤ) := by exact_mod_cast (by omega : k * L < 6 * A)
      have h2z : (A : ℤ) ≤ (k : ℤ) + (L : ℤ) + 7 := by exact_mod_cast (by omega : A ≤ k + L + 7)
      have hLz : (14 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL14
      have hkz : (16 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk_ge
      nlinarith only [h1z, h2z, hLz, hkz]
    by_cases hA80 : A < 80
    · have hchk := SuranyiSieve.smallALCheck_mid_ok
      simp only [SuranyiSieve.smallALCheckRange, List.all_eq_true, List.mem_range] at hchk
      have hA_chk := hchk (A - 32) (by omega)
      simp only [show A - 32 + 32 = A by omega, hfact] at hA_chk
      have hk_chk := hA_chk k (by omega)
      rw [if_neg (by omega), if_neg (by omega)] at hk_chk
      have hL_chk := (List.all_eq_true.mp hk_chk) L (List.mem_range.mpr (by omega))
      rw [if_neg (by rw [← hlmin]; omega),
          if_neg (by simp only [← hs2, Bool.not_eq_true', decide_eq_false_iff_not, not_not]; omega),
          if_neg (by simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]; exact hL_pow)] at hL_chk
      simp only [Bool.false_and] at hL_chk
      exact Bool.false_ne_true hL_chk
    · push Not at hA80
      have hchk := SuranyiSieve.smallALCheck_hi_ok
      simp only [SuranyiSieve.smallALCheckRange, List.all_eq_true, List.mem_range] at hchk
      have hA_chk := hchk (A - 80) (by omega)
      simp only [show A - 80 + 80 = A by omega, hfact] at hA_chk
      have hk_chk := hA_chk k (by omega)
      rw [if_neg (by omega), if_neg (by omega)] at hk_chk
      have hL_chk := (List.all_eq_true.mp hk_chk) L (List.mem_range.mpr (by omega))
      rw [if_neg (by rw [← hlmin]; omega),
          if_neg (by simp only [← hs2, Bool.not_eq_true', decide_eq_false_iff_not, not_not]; omega),
          if_neg (by simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]; exact hL_pow)] at hL_chk
      simp only [Bool.false_and] at hL_chk
      exact Bool.false_ne_true hL_chk

private lemma k_bound_of_v2_lt_700 {A B C : ℕ} (hA : 2 ≤ A) (hA_lt : A < 700)
    (hAB : A ≤ B) (hBC : B + 2 ≤ C) (hEq : A.factorial * B.factorial = C.factorial) :
    C - B ≤ 15 := by
  by_cases h128 : A < 128
  · exact k_bound_lt_128 hA h128 hAB hBC hEq
  · push Not at h128
    by_contra hk16
    push Not at hk16
    set k := C - B
    have hk_ge : 16 ≤ k := hk16
    have hv2 := v2_suranyi_ineq (by omega) hAB hBC hEq
    have hpow : (B + 1) ^ k ≤ A.factorial := succ_pow_le_factorial_of_mul (by omega) hEq
    have h2pow : 2 ^ A * (B + 1) ^ k ≤ (A + 1) ^ A :=
      (Nat.mul_le_mul_left (2 ^ A) hpow).trans (two_pow_mul_factorial_le A)
    have hk_lt_A : k < A := by
      by_contra hkA
      push Not at hkA
      have h1 : (A + 1) ^ A ≤ (A + 1) ^ k := Nat.pow_le_pow_right (by omega) hkA
      have h2 : (A + 1) ^ k ≤ (B + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      have h3 : 2 ^ A * (A + 1) ^ A ≤ 1 * (A + 1) ^ A := by
        rw [one_mul]; exact (Nat.mul_le_mul_left (2 ^ A) (h1.trans h2)).trans h2pow
      have h2A : 2 ^ A ≤ 1 := Nat.le_of_mul_le_mul_right h3 (by positivity)
      have : 2 ≤ 2 ^ A := Nat.le_self_pow (by omega) 2
      omega
    set L := Nat.log 2 B
    have h2B : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by omega)
    have h1 : 2 ^ (A + k * L) < 2 ^ A * (B + 1) ^ k := by
      rw [pow_add, mul_comm k L, pow_mul]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (Nat.lt_succ_of_le h2B) (by omega)) (by positivity)
    have hsA : (Nat.digits 2 A).sum ≤ 10 := by
      have hle : ∀ x ∈ Nat.digits 2 A, x ≤ 1 := fun x hx =>
        Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hx)
      have hsum : (Nat.digits 2 A).sum ≤ (Nat.digits 2 A).length := by
        simpa using List.sum_le_sum (fun x hx => hle x hx)
      rw [Nat.length_digits 2 A (by norm_num) (by omega)] at hsum
      have hlogA : Nat.log 2 A < 10 := by
        rw [Nat.log_lt_iff_lt_pow (by norm_num) (by omega)]; omega
      omega
    have hA8 : (A + 1) ^ 8 < 2 ^ 76 :=
      (Nat.pow_le_pow_left (by omega : A + 1 ≤ 700) 8).trans_lt (by norm_num)
    have h2_76 : (2 ^ 8) ^ (A + k * L) < (2 ^ 76) ^ A := by
      calc (2 ^ 8) ^ (A + k * L)
          = (2 ^ (A + k * L)) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ A * (B + 1) ^ k) ^ 8 := Nat.pow_lt_pow_left h1 (by norm_num)
        _ ≤ ((A + 1) ^ A) ^ 8 := Nat.pow_le_pow_left h2pow 8
        _ = ((A + 1) ^ 8) ^ A := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ 76) ^ A := Nat.pow_lt_pow_left hA8 (by omega)
    rw [← pow_mul, ← pow_mul] at h2_76
    have hLk76 : 8 * (A + k * L) < 76 * A :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2_76
    have hL_ge7 : 7 ≤ L := by
      have hlog128 : Nat.log 2 (2 ^ 7) = 7 := Nat.log_pow (by norm_num) 7
      have : Nat.log 2 (2 ^ 7) ≤ L := Nat.log_mono_right (by omega)
      omega
    have hLk_bound : 2 * (k * L) < 17 * A := by omega
    by_cases h512 : 512 ≤ A
    · have hL_ge9 : 9 ≤ L := by
        have hlog512 : Nat.log 2 (2 ^ 9) = 9 := Nat.log_pow (by norm_num) 9
        have : Nat.log 2 (2 ^ 9) ≤ L := Nat.log_mono_right (by omega)
        omega
      have h1z : 2 * ((k : ℤ) * (L : ℤ)) < 17 * (A : ℤ) := by exact_mod_cast hLk_bound
      have h2z : (A : ℤ) ≤ (k : ℤ) + (L : ℤ) + 10 := by exact_mod_cast (by omega : A ≤ k + L + 10)
      have hLz : 9 ≤ (L : ℤ) := by exact_mod_cast hL_ge9
      have hkz : 16 ≤ (k : ℤ) := by exact_mod_cast hk_ge
      have hAz : 512 ≤ (A : ℤ) := by exact_mod_cast h512
      nlinarith only [h1z, h2z, hLz, hkz, hAz]
    · push Not at h512
      -- 128 ≤ A < 512: `(A + 1) ≤ 512 = 2^9`, so `A + k * L < 9 * A`, i.e., `k * L < 8 * A`!
      have h2_9 : 2 ^ (A + k * L) < (2 ^ 9) ^ A := by
        calc 2 ^ (A + k * L) < 2 ^ A * (B + 1) ^ k := h1
          _ ≤ (A + 1) ^ A := h2pow
          _ ≤ (2 ^ 9) ^ A := Nat.pow_le_pow_left (by omega) A
      rw [← pow_mul] at h2_9
      have hLk9 : A + k * L < 9 * A :=
        (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2_9
      by_cases h256 : 256 ≤ A
      · have hL_ge8 : 8 ≤ L := by
          have hlog256 : Nat.log 2 (2 ^ 8) = 8 := Nat.log_pow (by norm_num) 8
          have : Nat.log 2 (2 ^ 8) ≤ L := Nat.log_mono_right (by omega)
          omega
        have hk_hi : 9 * k ≤ 8 * A := by
          have h1' : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ A :=
            (Nat.mul_le_mul_left (2 ^ A) (Nat.pow_le_pow_left (by omega) k)).trans h2pow
          have h2' : 2 ^ A ≤ (A + 1) ^ (A - k) := by
            have hmul' : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ (A - k) * (A + 1) ^ k := by
              rwa [← pow_add, Nat.sub_add_cancel hk_lt_A.le]
            exact Nat.le_of_mul_le_mul_right hmul' (by positivity)
          have h3' : 2 ^ A ≤ (2 ^ 9) ^ (A - k) := h2'.trans (Nat.pow_le_pow_left (by omega) (A - k))
          rw [← pow_mul] at h3'
          have hle := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h3'
          omega
        have h1z : (k : ℤ) * (L : ℤ) < 8 * (A : ℤ) := by exact_mod_cast (by omega : k * L < 8 * A)
        have h2z : (A : ℤ) ≤ (k : ℤ) + (L : ℤ) + 10 := by exact_mod_cast (by omega : A ≤ k + L + 10)
        have hLz : 8 ≤ (L : ℤ) := by exact_mod_cast hL_ge8
        have hkz : 16 ≤ (k : ℤ) := by exact_mod_cast hk_ge
        have hAz : 256 ≤ (A : ℤ) := by exact_mod_cast h256
        have hkhiz : 9 * (k : ℤ) ≤ 8 * (A : ℤ) := by exact_mod_cast hk_hi
        nlinarith only [h1z, h2z, hLz, hkz, hAz, hkhiz]
      · -- 128 ≤ A < 256: `A + 1 ≤ 256 = 2^8`, so `k * L < 7 * A` and `8 * k ≤ 7 * A`
        push Not at h256
        have h2_8 : 2 ^ (A + k * L) < (2 ^ 8) ^ A := by
          calc 2 ^ (A + k * L) < 2 ^ A * (B + 1) ^ k := h1
            _ ≤ (A + 1) ^ A := h2pow
            _ ≤ (2 ^ 8) ^ A := Nat.pow_le_pow_left (by omega) A
        rw [← pow_mul] at h2_8
        have hLk8 : A + k * L < 8 * A :=
          (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2_8
        have hk_hi : 8 * k ≤ 7 * A := by
          have h1' : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ A :=
            (Nat.mul_le_mul_left (2 ^ A) (Nat.pow_le_pow_left (by omega) k)).trans h2pow
          have h2' : 2 ^ A ≤ (A + 1) ^ (A - k) := by
            have hmul' : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ (A - k) * (A + 1) ^ k := by
              rwa [← pow_add, Nat.sub_add_cancel hk_lt_A.le]
            exact Nat.le_of_mul_le_mul_right hmul' (by positivity)
          have h3' : 2 ^ A ≤ (2 ^ 8) ^ (A - k) := h2'.trans (Nat.pow_le_pow_left (by omega) (A - k))
          rw [← pow_mul] at h3'
          have hle := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h3'
          omega
        have hsA8 : (Nat.digits 2 A).sum ≤ 8 := by
          have hle : ∀ x ∈ Nat.digits 2 A, x ≤ 1 := fun x hx =>
            Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hx)
          have hsum : (Nat.digits 2 A).sum ≤ (Nat.digits 2 A).length := by
            simpa using List.sum_le_sum (fun x hx => hle x hx)
          rw [Nat.length_digits 2 A (by norm_num) (by omega)] at hsum
          have hlogA : Nat.log 2 A < 8 := by
            rw [Nat.log_lt_iff_lt_pow (by norm_num) (by omega)]; omega
          omega
        have h1z : (k : ℤ) * (L : ℤ) < 7 * (A : ℤ) := by exact_mod_cast (by omega : k * L < 7 * A)
        have h2z : (A : ℤ) ≤ (k : ℤ) + (L : ℤ) + 8 := by exact_mod_cast (by omega : A ≤ k + L + 8)
        have hLz : 7 ≤ (L : ℤ) := by exact_mod_cast hL_ge7
        have hkz : 16 ≤ (k : ℤ) := by exact_mod_cast hk_ge
        have hAz : 128 ≤ (A : ℤ) := by exact_mod_cast h128
        have hkhiz : 8 * (k : ℤ) ≤ 7 * (A : ℤ) := by exact_mod_cast hk_hi
        nlinarith only [h1z, h2z, hLz, hkz, hAz, hkhiz]

private lemma suranyi_prod_of_eq {A B C : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) (hBC : B + 2 ≤ C)
    (hEq : A.factorial * B.factorial = C.factorial) :
    A.factorial = ∏ i ∈ Finset.range (C - B), (B + 1 + i) ∧ C - B ≤ A := by
  have h1 : C.factorial = B.factorial * ∏ i ∈ Finset.range (C - B), (B + 1 + i) := by
    nth_rw 1 [← Nat.add_sub_of_le (by omega : B ≤ C)]
    exact factorial_add B (C - B)
  rw [h1, mul_comm A.factorial B.factorial] at hEq
  have hprod := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos B) hEq
  have hk_le_A : C - B ≤ A := by
    by_contra hkA
    push Not at hkA
    have hpow : (B + 1) ^ (C - B) ≤ A.factorial := by
      rw [hprod]
      calc (B + 1) ^ (C - B) = ∏ _i ∈ Finset.range (C - B), (B + 1) := by
            rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range (C - B), (B + 1 + i) :=
            Finset.prod_le_prod' fun i _ => by omega
    have h2 : (A + 1) ^ (C - B) ≤ (B + 1) ^ (C - B) := Nat.pow_le_pow_left (by omega) _
    have h3 : A.factorial ≤ A ^ A := Nat.factorial_le_pow A
    have h4 : A ^ A < (A + 1) ^ (A + 1) := by
      calc A ^ A < (A + 1) ^ A := Nat.pow_lt_pow_left (by omega) (by omega)
        _ ≤ (A + 1) ^ (A + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : (A + 1) ^ (A + 1) ≤ (A + 1) ^ (C - B) := Nat.pow_le_pow_right (by omega) hkA
    omega
  exact ⟨hprod, hk_le_A⟩

end Suranyi

open Suranyi

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mse_2148523_R3.H4 := by
  intro hs A B C hA hAB hBC he
  have hg := OAI.NumberTheory.Beal.Cyclic.global_of_spectral
    (OMA.R_mse_2148523_R3.to_spectral hs) OAI.NumberTheory.Beal.Cyclic.localBridge
  obtain ⟨hp, hk⟩ := suranyi_prod_of_eq hA hAB hBC he
  refine ⟨hp, ?_⟩
  set k := C - B
  have hk2 : 2 ≤ k := by omega
  have hb : ∀ e ∈ SuranyiAsymptotic.blocks B k,
      (if e.swap then (0.14899 : ℝ) else 0.31718) * Real.log e.Q
        + (if e.swap then (0.31718 : ℝ) else 0.14899) * Real.log e.L
        - ∑ p ∈ (e.Q * e.L).primeFactors,
            SuranyiAsymptotic.blockDeficit e.Q e.L e.swap p * Real.log (p : ℝ)
        ≤ max (Real.log e.L / 3) 8.8 + 7 := by
    intro e he'
    have hv := SuranyiAsymptotic.blocks_valid B k e he'
    exact Suranyi.degreeSix_piecewise e.swap hg hv.1 hv.2.1
  by_cases hk16 : 16 ≤ k
  · have ha : 100000 < A := by
      by_contra! hle
      have h15 : k ≤ 15 := by
        by_cases h700 : 700 ≤ A
        · exact k_bound_of_v2_le_100000 h700 hle hAB hBC he
        · exact k_bound_of_v2_lt_700 hA (by omega) hAB hBC he
      omega
    have hl := k_bound_of_v2_gt_100000 ha hAB hBC he
    exact (SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk hp
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hk16, ha, hl⟩))))) hb).elim
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  by_contra hsmall
  apply SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk hp _ hb
  interval_cases k <;> first
    | exact Or.inl ⟨rfl, by omega⟩
    | exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by decide, by decide, by decide, by omega⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide, by decide, by omega⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide, by decide, by omega⟩))))
