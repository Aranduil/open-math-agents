import OMAReductions.R_oeis_a359945_R3_H1_R1_H2_R1_H2_R1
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
namespace OMA.R_oeis_a359945_R3_H1_R1_H2_R1_H2_R1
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
end OMA.R_oeis_a359945_R3_H1_R1_H2_R1_H2_R1
/- Adapted from Siddhartha Mahajan, suranyi-lean (4bed305b), Apache-2.0.
   https://github.com/Siddhartha-Mahajan/suranyi-lean
   Modified for Mathlib on Lean 4.33.1 and the A359945 statement. -/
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

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem OMA.block_of_spectral (hs : Spectral.SpectralInequality) : OMA.R_oeis_a359945_R3.H1 := by
  intro B C s hBC hB
  exact Suranyi.degreeSix_piecewise s (global_of_spectral hs localBridge) hBC hB


open OMA.R_oeis_a359945_R3_H1_R1_H2_R1 Real
open scoped Classical
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_oeis_a359945_R3_H1_R1_H2_R1_H2_R1.H2 := by
  intro hh a b ha hb hab
  have h := OMA.block_of_spectral (OMA.R_oeis_a359945_R3_H1_R1_H2_R1_H2_R1.to_spectral hh)
  dsimp only
  rcases hab with hab | hab
  · have h' := h a b false (by omega) ha
    rw [max_eq_right (show (a:ℝ) ≤ b by exact_mod_cast (show a ≤ b by omega))]
    simp only [digit0, digit1, ← mul_add, mul_assoc, ← Finset.mul_sum]
    dsimp at h'
    linarith! only [h']
  · have h' := h b a true (by omega) hb
    rw [max_eq_left (show (b:ℝ) ≤ a by exact_mod_cast (show b ≤ a by omega)), Nat.mul_comm a b]
    simp only [digit0, digit1]
    simp_rw [show ∀ x y : ℝ, 100000*x+100000*y=100000*(y+x) by intros; ring,
      mul_assoc (100000:ℝ), ← Finset.mul_sum]
    dsimp at h'
    linarith! only [h']


