import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1
import Mathlib

/-!
利用 Minkowski 界平衡分式理想，保留子集的坐标界，最后逆向传递盒子。
据 Liam Price 的形式化改编，Apache-2.0。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
-/
section
noncomputable section
open Filter Finset Asymptotics
open scoped Classical
namespace Erdos89
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
-- Basic
theorem mem_distanceSet {P : Finset X} {r : ℝ} :
    r ∈ distanceSet P ↔ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ dist x y = r := by
  constructor
  · intro hr
    obtain ⟨⟨x,y⟩, hp, e⟩ := mem_image.mp hr
    obtain ⟨hx,hy,h⟩ := mem_offDiag.mp hp
    exact ⟨x,hx,y,hy,h,e⟩
  · rintro ⟨x,hx,y,hy,h,rfl⟩
    exact mem_image.mpr ⟨(x,y), mem_offDiag.mpr ⟨hx,hy,h⟩, rfl⟩
theorem distanceSet_mono {P Q : Finset X} (h : Q ⊆ P) :
    distanceSet Q ⊆ distanceSet P := by
  intro d hd
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_distanceSet.mp hd
  exact mem_distanceSet.mpr ⟨x,h hx,y,h hy,hne,rfl⟩
theorem distinctDistances_mono {P Q : Finset X} (h : Q ⊆ P) :
    distinctDistances Q ≤ distinctDistances P :=
  card_le_card (distanceSet_mono h)
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
variable {α β : Type*} [DecidableEq β]
-- Comparisons
def comparisons (S : Finset α) (f : α → β) : Finset (α × α) :=
  (S ×ˢ S).filter fun z => f z.1 = f z.2
theorem mem_comparisons {S : Finset α} {f : α → β} {z : α × α} :
    z ∈ comparisons S f ↔ z.1 ∈ S ∧ z.2 ∈ S ∧ f z.1 = f z.2 := by
  simp only [comparisons, mem_filter, mem_product, and_assoc]
section Distances
variable {X : Type*} [MetricSpace X]
def lengthOf (p : X × X) : ℝ := dist p.1 p.2
end Distances
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89
-- Motions
abbrev Segment := ℂ × ℂ
abbrev Comparison := Segment × Segment
structure Motion where
  u : ℂ
  v : ℂ
  deriving DecidableEq
end Erdos89
end
end
section
noncomputable section
open Filter Finset Real NumberField
open scoped Classical ComplexConjugate nonZeroDivisors
namespace Erdos89
-- Boxes
def L (n : ℕ) : ℝ := Real.log (2 * (n : ℝ))
def W (n : ℕ) : ℝ := Real.log (L n)
def ratio (P : Finset ℂ) : ℝ :=
  (distinctDistances P : ℝ) * Real.sqrt (L P.card) / P.card
structure StableField where
  K : Subfield ℂ
  [nf : NumberField K]
  stable : ∀ z ∈ K, conj z ∈ K
instance (F : StableField) : NumberField F.K := F.nf
def StableField.degree (F : StableField) : ℕ := Module.finrank ℚ F.K
structure Realization (P : Finset ℂ) (F : StableField) where
  u : ℂ
  v : ℂ
  hu : u ≠ 0
  image : ∀ z ∈ P, u * z + v ∈ F.K
structure BoxData (P : Finset ℂ) (F : StableField) (T : ℝ) extends Realization P F where
  lattice : FractionalIdeal (𝓞 F.K)⁰ F.K
  nonzero : lattice ≠ 0
  R : (F.K →+* ℂ) → ℝ
  pos : ∀ σ, 0 < R σ
  paired : ∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ
  discr : Real.log |(NumberField.discr F.K : ℝ)| ≤ T
  volume : (∏ σ, R σ) ≤ (P.card : ℝ) * Real.exp T * (FractionalIdeal.absNorm lattice : ℝ)
  bounded : ∀ z (hz : z ∈ P) (σ : F.K →+* ℂ), ‖σ ⟨u*z+v, image z hz⟩‖ ≤ R σ
  clears : ∀ z (hz : z ∈ P), ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp T ∧
    (m : F.K) * (⟨u*z+v, image z hz⟩ : F.K) ∈ lattice
def InBox (P : Finset ℂ) (T d : ℝ) : Prop :=
  ∃ F : StableField, (F.degree : ℝ) ≤ d ∧ Nonempty (BoxData P F T)
def Admissible (P : Finset ℂ) (δ₀ t : ℝ) : Prop :=
  2 ≤ P.card ∧ t ≤ δ₀ * W P.card ∧ InBox P (Real.exp t) (t ^ 3)
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
-- MotionCosts
abbrev all (P : Finset ℂ) := comparisons P.offDiag lengthOf
variable {P : Finset ℂ} {S : Finset Comparison} {G : Finset Motion} {C H : ℝ}
end Erdos89.Motion
end
end
section
noncomputable section
open Filter Finset Asymptotics
open scoped Topology Classical
namespace Erdos89
-- Asymptotics
theorem log_le_L {n : ℕ} (hn : 1 ≤ n) : Real.log (n : ℝ) ≤ L n := by
  exact Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
theorem L_pos {n : ℕ} (hn : 1 ≤ n) : 0 < L n := by
  apply Real.log_pos
  have : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  linarith
theorem L_mono {n m : ℕ} (hn : 1 ≤ n) (h : n ≤ m) : L n ≤ L m := by
  unfold L
  apply Real.log_le_log (by positivity)
  gcongr
theorem tendsto_L : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
theorem ratio_le_iff {P : Finset ℂ} (hp : 1 ≤ P.card) (b : ℝ) :
    ratio P ≤ b ↔ (distinctDistances P : ℝ) ≤ b * P.card / Real.sqrt (L P.card) := by
  unfold ratio
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (Real.sqrt_pos.2 (L_pos hp))]
theorem ratio_subset {P Q : Finset ℂ} (hs : Q ⊆ P) (hQ : 1 ≤ Q.card) :
    ratio Q * (Q.card : ℝ) ≤ ratio P * P.card := by
  have hc := card_le_card hs
  have hp := hQ.trans hc
  unfold ratio
  rw [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul (by exact_mod_cast distinctDistances_mono hs)
    (Real.sqrt_le_sqrt (L_mono hQ hc)) (Real.sqrt_nonneg _) (by positivity)
end Erdos89
end
end
section
noncomputable section
open Finset NumberField NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors ComplexConjugate NNReal ENNReal
namespace Erdos89
-- Balancing
theorem StableField.degree_pos (F : StableField) : 0 < F.degree := Module.finrank_pos
def scale (d n : ℕ) : ℝ := (n : ℝ) ^ ((d : ℝ)⁻¹)
theorem scale_pow {d : ℕ} (hd : 0 < d) (n : ℕ) : scale d n ^ d = (n : ℝ) :=
  Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hd.ne'
theorem scale_pos (d : ℕ) {n : ℕ} (hn : 0 < n) : 0 < scale d n :=
  Real.rpow_pos_of_pos (by positivity) _
def geomFactor (K : Type) [Field K] [NumberField K] : ℝ :=
  (minkowskiBound K 1).toReal
theorem geomFactor_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ geomFactor K :=
  ENNReal.toReal_nonneg
section
variable {K : Type} [Field K] [NumberField K]
theorem bound_toReal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (minkowskiBound K I).toReal =
      (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) * geomFactor K := by
  have h : 0 ≤ (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
    exact_mod_cast FractionalIdeal.absNorm_nonneg _
  unfold geomFactor minkowskiBound
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one, map_one,
    Rat.cast_one, ENNReal.ofReal_one,one_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h, ENNReal.toReal_mul, mul_assoc]
theorem radius_product (R : (K →+* ℂ) → ℝ)
    (paired : ∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ) :
    ∏ w : InfinitePlace K, R w.embedding ^ w.mult = ∏ σ, R σ := by
  have he (σ : K →+* ℂ) : R (InfinitePlace.mk σ).embedding = R σ := by
    rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk σ))
        with h|h
    · rw [h]
    · exact paired _ _ fun z => congrArg (fun f => f z) h.symm
  have hm : ∀ σ ∈ (univ : Finset (K →+* ℂ)), InfinitePlace.mk σ ∈ univ :=
    fun _ _ => mem_univ _
  simpa only [prod_const,InfinitePlace.card_filter_mk_eq,he] using
    prod_fiberwise_of_maps_to' hm (fun w => R w.embedding)
theorem body_lower (f : InfinitePlace K → ℝ≥0) :
    (∏ w, (f w : ℝ) ^ w.mult) ≤
      (MeasureTheory.volume (convexBodyLT K f)).toReal := by
  rw [convexBodyLT_volume, ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.coe_toReal,
    NNReal.coe_prod]
  simp only [NNReal.coe_pow]
  exact le_mul_of_one_le_left (by positivity) (NNReal.coe_le_coe.mpr
    (one_le_convexBodyLTFactor K))
set_option maxHeartbeats 1600000 in
theorem exists_small_multiplier (I : FractionalIdeal (𝓞 K)⁰ K) (hi : I ≠ 0)
    (R : (K →+* ℂ) → ℝ) (pos : ∀ σ, 0 < R σ)
    (paired : ∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ)
    {B : ℝ} (hb : 0 < B)
    (vol : geomFactor K * (∏ σ, R σ) <
      B ^ Module.finrank ℚ K * (FractionalIdeal.absNorm I : ℝ)) :
    ∃ a ∈ I⁻¹, a ≠ 0 ∧ ∀ σ : K →+* ℂ, ‖σ a‖ * R σ < B := by
  let J := Units.mk0 I⁻¹ (inv_ne_zero hi)
  let f : InfinitePlace K → ℝ≥0 :=
    fun w => ⟨B / R w.embedding, (div_pos hb (pos _)).le⟩
  have eq : (∏ w, (f w : ℝ) ^ w.mult) =
      B ^ Module.finrank ℚ K / (∏ σ, R σ) := by
    change (∏ w : InfinitePlace K, (B / R w.embedding) ^ w.mult) = _
    simp_rw [div_pow]
    rw [prod_div_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, radius_product R paired]
  have hn : 0 < (FractionalIdeal.absNorm I : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I)
      (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp hi))
  have lt : (minkowskiBound K J).toReal < (∏ w, (f w : ℝ) ^ w.mult) := by
    rw [eq, bound_toReal, show (↑J : FractionalIdeal (𝓞 K)⁰ K) = I⁻¹ from rfl, map_inv₀,
      Rat.cast_inv, inv_mul_eq_div]
    exact (div_lt_div_iff₀ hn (prod_pos fun σ _ => pos σ)).mpr vol
  have htop : MeasureTheory.volume (convexBodyLT K f) ≠ ⊤ := by
    rw [convexBodyLT_volume]
    finiteness
  have hm := (ENNReal.toReal_lt_toReal (minkowskiBound_lt_top K J).ne htop).mp
    (lt.trans_le (body_lower f))
  obtain ⟨a,ha,h0,h⟩ := exists_ne_zero_mem_ideal_lt K J hm
  refine ⟨a,ha,h0,fun σ => ?_⟩
  have hR : R (InfinitePlace.mk σ).embedding = R σ := by
    rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk σ))
        with e|e
    · rw [e]
    · exact paired _ _ fun z => congrArg (fun g => g z) e.symm
  have ha' := h (InfinitePlace.mk σ)
  change ‖σ a‖ < B / R (InfinitePlace.mk σ).embedding at ha'
  rw [hR] at ha'
  exact (lt_div_iff₀ (pos _)).mp ha'
end
end Erdos89
end
end
section
noncomputable section
open Finset Filter NumberField
open scoped Classical nonZeroDivisors
namespace Erdos89
-- Integral
def StableField.evalC (F : StableField) : 𝓞 F.K →+* ℂ :=
  F.K.subtype.comp (algebraMap (𝓞 F.K) F.K)
section
variable {F : StableField} {P : Finset ℂ} {T : ℝ}
def balancingCost (F : StableField) (T : ℝ) := geomFactor F.K * Real.exp T + 1
theorem balancingCost_one_le (F : StableField) (T : ℝ) : 1 ≤ balancingCost F T :=
  le_add_of_nonneg_left (mul_nonneg (geomFactor_nonneg _) (Real.exp_pos _).le)
set_option maxHeartbeats 1600000 in
theorem BoxData.multiplier (b : BoxData P F T) (hp : 0 < P.card) :
    ∃ a ∈ b.lattice⁻¹, a ≠ 0 ∧ ∀ σ : F.K →+* ℂ,
      ‖σ a‖ * b.R σ < balancingCost F T * scale F.degree P.card := by
  have hC := balancingCost_one_le F T
  have hn : 0 < (FractionalIdeal.absNorm b.lattice : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg b.lattice)
      (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp b.nonzero))
  have hscale := scale_pos F.degree hp
  have hC' : 0 < balancingCost F T := zero_lt_one.trans_le hC
  refine exists_small_multiplier b.lattice b.nonzero b.R b.pos b.paired
    (mul_pos hC' hscale) ?_
  change _ < _ ^ F.degree * _
  rw [mul_pow,scale_pow F.degree_pos]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left b.volume (geomFactor_nonneg F.K))
  calc
    _ = geomFactor F.K * Real.exp T * P.card * (FractionalIdeal.absNorm b.lattice : ℝ) := by ring
    _ < _ := by
      apply mul_lt_mul_of_pos_right _ hn
      apply mul_lt_mul_of_pos_right _ (Nat.cast_pos.mpr hp)
      exact lt_of_lt_of_le (lt_add_one _) (le_self_pow₀ hC F.degree_pos.ne')
end
end Erdos89
end
end
section
noncomputable section
open Finset NumberField
open scoped Classical
namespace Erdos89.StableField
variable (F : StableField)
-- Conjugation
def conjHom : F.K →+* F.K := (starRingEnd ℂ |>.comp F.K.subtype).codRestrict F.K
  (fun z => F.stable z z.property)
theorem conjHom_inv : Function.Involutive F.conjHom := by
  intro z
  exact Subtype.ext (Complex.conj_conj (z : ℂ))
end Erdos89.StableField
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g : ℝ → ℝ} {a b c d : ℝ}
-- UniformPlaces
def Rate (f : ℝ → ℝ) (a : ℝ) :=
  ∀ b : ℝ, a < b → ∀ᶠ x in atTop, |f x| ≤ exp (b*x)
theorem grows (ha : 0 < a) (t : ℝ) :
    ∀ᶠ x in atTop, t ≤ exp (a*x) :=
  (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop t)
set_option maxHeartbeats 1600000 in
theorem Rate.lt (h : Rate f a) (hb : a < b) :
    ∀ᶠ x in atTop, f x < exp (b*x) := by
  obtain ⟨c,ha,hc⟩ := exists_between hb
  filter_upwards [h c ha, eventually_gt_atTop 0] with x hx hx'
  exact ((le_abs_self _).trans hx).trans_lt (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hc hx'))
set_option maxHeartbeats 1600000 in
theorem Rate.le (h : Rate f a) (hb : a < b) :
    ∀ᶠ x in atTop, f x ≤ exp (b*x) := (h.lt hb).mono fun _ h => h.le
set_option maxHeartbeats 1600000 in
theorem Rate.const (t : ℝ) : Rate (fun _ => t) 0 := fun _ h => grows h |t|
set_option maxHeartbeats 1600000 in
theorem Rate.self : Rate (fun x => x) 0 := by
  intro b hb
  filter_upwards [grows (half_pos hb) (2/b),eventually_ge_atTop 0] with x hx hx'
  rw [abs_of_nonneg hx', show b*x = b/2*x + b/2*x by ring,exp_add]
  have ht : b/2*x ≤ exp (b/2*x) := by linarith [add_one_le_exp (b/2*x)]
  exact le_trans (le_of_eq (show x = 2/b*(b/2*x) by field_simp))
    (mul_le_mul hx ht (by positivity) (exp_pos _).le)
set_option maxHeartbeats 1600000 in
theorem Rate.power (a : ℝ) : Rate (fun x => exp (a*x)) a := by
  intro b hb
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le hx)
set_option maxHeartbeats 1600000 in
theorem Rate.mul (h : Rate f a) (k : Rate g b) : Rate (fun x => f x * g x) (a+b) := by
  intro c hc
  obtain ⟨u,hu,hv⟩ := exists_between (show a < c-b by linarith)
  filter_upwards [h u hu,k (c-u) (by linarith)] with x hx hy
  rw [abs_mul,show c*x = u*x+(c-u)*x by ring,exp_add]
  exact mul_le_mul hx hy (abs_nonneg _) (exp_pos _).le
set_option maxHeartbeats 1600000 in
theorem Rate.div (h : Rate f a) (b : ℝ) : Rate (fun x => f x / exp (b*x)) (a-b) := by
  simpa only [neg_mul,exp_neg,sub_eq_add_neg,div_eq_mul_inv] using h.mul (Rate.power (-b))
set_option maxHeartbeats 1600000 in
theorem Rate.pow (h : Rate f a) (n : ℕ) : Rate (fun x => f x ^ n) (n*a) := by
  induction n with
  | zero => simpa using Rate.const 1
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ,add_mul,one_mul] using ih.mul h
set_option maxHeartbeats 1600000 in
theorem Rate.add (h : Rate f a) (k : Rate g b) : Rate (fun x => f x + g x) (max a b) := by
  intro c hc
  obtain ⟨u,hu,hv⟩ := exists_between hc
  filter_upwards [h u ((le_max_left _ _).trans_lt hu),k u ((le_max_right _ _).trans_lt hu),
    grows (sub_pos.mpr hv) 2] with x hx hy hz
  calc
    _ ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ exp (u*x) + exp (u*x) := add_le_add hx hy
    _ ≤ exp (c*x) := by
      rw [← two_mul,show c*x = (c-u)*x+u*x by ring,exp_add]
      exact mul_le_mul_of_nonneg_right hz (exp_pos _).le
set_option maxHeartbeats 1600000 in
theorem Rate.mono (h : Rate f a) (hb : a ≤ b) : Rate f b :=
  fun c hc => h c (hb.trans_lt hc)
set_option maxHeartbeats 1600000 in
theorem Rate.ceil (h : Rate f 0) : Rate (fun x => (⌈f x⌉₊ : ℝ)) 0 := by
  intro c hc
  filter_upwards [h c hc, (Rate.const 2 |>.mul h).le (b := c) (by simpa),
    grows hc 2] with x hx hy hz
  rw [abs_of_nonneg (by positivity)]
  by_cases hf : f x ≤ 0
  · simp [Nat.ceil_eq_zero.mpr hf,(exp_pos _).le]
  · linarith [Nat.ceil_lt_add_one (not_le.mp hf).le]
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g : ℝ → ℝ} {a b c d : ℝ}
set_option maxHeartbeats 1600000 in
theorem Rate.small (h : Rate f a) (ha : a < 0) (ht : 0 < b) :
    ∀ᶠ x in atTop, f x ≤ b := by
  obtain ⟨c,ha,hc⟩ := exists_between ha
  filter_upwards [h.le ha,grows (neg_pos.mpr hc) b⁻¹] with x hx hy
  rw [neg_mul,exp_neg, inv_le_inv₀ ht (exp_pos _)] at hy
  exact hx.trans hy
set_option maxHeartbeats 1600000 in
theorem Rate.subpower (h : Rate f a) (hb : 0 < b) :
    ∀ᶠ x in atTop, f x ≤ exp (exp (b*x)) := by
  filter_upwards [h.le (lt_add_one a),((Rate.const (a+1)).mul Rate.self).le (b := b) (by simpa)]
    with x hx hy
  exact hx.trans (exp_le_exp.mpr hy)
end Erdos89.Growth
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open scoped Topology
namespace Model
variable {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}
-- LocalCountable
def Preserves (Q : Finset ℂ) (f : ℂ → ℂ) :=
  ∀ c ∈ Motion.all Q, dist (f c.1.1) (f c.1.2) = dist (f c.2.1) (f c.2.2)
set_option maxHeartbeats 1600000 in
theorem not_more (he : Preserves Q y₀) :
    distinctDistances (Q.image y₀) ≤ distinctDistances Q := by
  let f := fun s : Segment => dist (y₀ s.1) (y₀ s.2)
  have h : distanceSet (Q.image y₀) ⊆ Q.offDiag.image f := by
    intro t ht
    obtain ⟨⟨z,w⟩,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨hz,hw,hne⟩ := mem_offDiag.mp hs
    obtain ⟨x,hx,hz⟩ := mem_image.mp hz
    obtain ⟨y,hy,hw⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,fun h => hne
      (hz.symm.trans ((congrArg _ h).trans hw))⟩,by simp [f,hz,hw]⟩
  apply le_trans (card_le_card h)
  have hs (s) (hs : s ∈ Q.offDiag.image f) : ∃ p ∈ Q.offDiag, f p = s := mem_image.mp hs
  choose! g hg hf using hs
  apply card_le_card_of_injOn (fun s => lengthOf (g s))
  · exact fun s h => mem_image.mpr ⟨_,hg s h,rfl⟩
  · intro x hx y hy he'
    have e : (g x,g y) ∈ Motion.all Q := mem_comparisons.mpr ⟨hg _ hx,hg _ hy,he'⟩
    exact (hf x hx).symm.trans ((he _ e).trans (hf y hy))
end Model
end Erdos89.Progress
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Polynomial
variable {a : ℝ} {P₀ : ℤ[X]}
-- ScaleTuple
def Capped (F : StableField) (x : ℂ) (H : ℝ) :=
  ∃ z : F.K, (z:ℂ) = x ∧ ∀ σ : F.K →+* ℂ, ‖σ z‖ ≤ H
theorem Capped.mem (h : Capped F x H) : x ∈ F.K := by
  obtain ⟨z,rfl,_⟩ := h
  exact z.property
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Polynomial
variable {a : ℝ} {P₀ : ℤ[X]}
theorem Capped.mono (h : Capped F x H) (he : H ≤ J) : Capped F x J := by
  obtain ⟨z,rfl,hz⟩ := h
  exact ⟨_,rfl,fun σ => (hz σ).trans he⟩
end Erdos89.Progress
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
-- IntegralImage
theorem affine_dist (u v x y : ℂ) : dist (u*x+v) (u*y+v) = ‖u‖ * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_right_eq_sub,← mul_sub,norm_mul]
theorem affine_preserves (u v : ℂ) : Model.Preserves P (fun x => u*x + v) := by
  intro c hc
  rw [affine_dist,affine_dist,show dist c.1.1 c.1.2 = dist c.2.1 c.2.2 from
    (mem_comparisons.mp hc).2.2]
theorem affine_inj (h : x ≠ 0) (v : ℂ) : Function.Injective (fun p => x*p+v) := by
  exact fun _ _ he => mul_left_cancel₀ h (add_right_cancel he)
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
theorem scaled_ratio (P : Finset ℂ) {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    ratio (P.image fun x => u*x + v) ≤ ratio P := by
  rw [ratio,ratio,card_image_of_injective _ (affine_inj hu v)]
  gcongr
  exact Model.not_more (affine_preserves _ _)
end Erdos89.Progress
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}
-- HeightPass
theorem ratio_half (h : Q ⊆ P) (hn : 0 < P.card) (hs : P.card ≤ 2*Q.card)
    (hp : ratio P ≤ X) (hx : 0 ≤ X) : ratio Q ≤ 2*X := by
  have hq : 0 < Q.card := by omega
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Q.card by positivity)
  have ht : (P.card:ℝ) ≤ 2*Q.card := by exact_mod_cast hs
  nlinarith [ratio_subset h hq]
end Erdos89.Progress
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}
-- WideField
def copy (P : Finset ℂ) (u v : ℂ) := P.image fun x => u*x+v
theorem copy_card (P : Finset ℂ) (hu : x ≠ 0) (y : ℂ) : (copy P x y).card = P.card :=
  card_image_of_injective _ (affine_inj hu y)
end Erdos89.Progress
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}
open NumberField
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}
namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}
variable (F)
-- InvariantIdeal
def bar : F.K ≃ₐ[ℚ] F.K :=
  (RingEquiv.ofBijective F.conjHom F.conjHom_inv.bijective).toRatAlgEquiv
def Nonreal := bar F ≠ 1
variable {F}
end Descent
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}
open NumberField
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}
namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}
theorem norm_nonzero {I : Ideal (𝓞 L₀)} (h : I ≠ 0) : Ideal.absNorm I ≠ 0 :=
  mt Ideal.absNorm_eq_zero_iff.mp h
end Descent
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}
open NumberField
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}
namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}
open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {I J' : Ideal (𝓞 L₀)} {v₁ w₁ : 𝓞 L₀}
-- ScaleWeight
def logN (I : Ideal (𝓞 L₀)) := log (Ideal.absNorm I)
def delta (K : Type) [Field K] [NumberField K] := log |(NumberField.discr K:ℝ)|
def deg (K : Type) [Field K] [NumberField K] : ℝ := Module.finrank ℚ K
theorem exp_logN (hi : I ≠ 0) : exp (logN I) = Ideal.absNorm I :=
  exp_log (by exact_mod_cast Nat.pos_of_ne_zero (norm_nonzero hi))
theorem exp_delta (K : Type) [Field K] [NumberField K] : exp (delta K) = |(NumberField.discr K:ℝ)| :=
  exp_log (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero _)))
theorem deg_pos (K : Type) [Field K] [NumberField K] : 0 < deg K := by
  unfold deg
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
def frac (hi : I ≠ 0) : (FractionalIdeal (𝓞 L₀)⁰ L₀)ˣ :=
  Units.mk0 I (FractionalIdeal.coeIdeal_ne_zero.mpr hi)
set_option maxHeartbeats 1600000 in
theorem minkowski_log (hi : I ≠ 0) :
    (minkowskiBound L₀ (frac hi)).toReal < exp (logN I + delta L₀ / 2 + 2*deg L₀) := by
  have hv := covolume_idealLattice L₀ (frac hi)
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice _ _),
    MeasureTheory.measureReal_def] at hv
  have hf : FractionalIdeal.absNorm (frac hi).val = (Ideal.absNorm I:ℚ) :=
    FractionalIdeal.coeIdeal_absNorm _
  rw [hf,Rat.cast_natCast] at hv
  rw [minkowskiBound, ENNReal.toReal_mul, ENNReal.toReal_pow, mixedEmbedding.finrank,
    ENNReal.toReal_ofNat,hv,exp_add,exp_add,exp_logN hi,exp_half,exp_delta]
  have h1 := Nat.pos_of_ne_zero (norm_nonzero hi)
  have h2 := abs_pos.mpr (Int.cast_ne_zero (α := ℝ) |>.mpr (discr_ne_zero L₀))
  refine mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ?_ ?_ (by positivity) (by positivity)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hp := deg_pos L₀
  have he : (2:ℝ)^Module.finrank ℚ L₀ ≤ exp (deg L₀) := by
    refine (pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1] :
      (2:ℝ) ≤ exp 1) _).trans_eq ?_
    rw [← exp_nat_mul,mul_one]; rfl
  exact he.trans_lt (exp_lt_exp.mpr (by linarith))
end Descent
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}
open NumberField
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}
namespace Signal
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}
open Descent
open Growth Signal Descent
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
-- FirstBox
theorem conj_fixed (hr : bar F = 1) (hx : x ∈ F.K) : conj x = x :=
  congrArg (fun z : F.K => (z:ℂ)) (DFunLike.congr_fun hr (⟨x,hx⟩ : F.K))
theorem real_distances (hr : bar F = 1) (hu : ∀ x ∈ P, x ∈ F.K) (hp : P.Nonempty) :
    P.card ≤ distinctDistances P + 1 := by
  obtain ⟨x,hx,hm⟩ := exists_min_image P Complex.re hp
  have hs : P ⊆ insert x ((distanceSet P).image fun d : ℝ => x+(d:ℂ)) := by
    intro y hy
    by_cases h : y = x
    · exact mem_insert.mpr (.inl h)
    refine mem_insert.mpr (.inr (mem_image.mpr ⟨dist y x,
      mem_image.mpr ⟨(y,x),mem_offDiag.mpr ⟨hy,hx,h⟩,rfl⟩,?_⟩))
    have hh := conj_fixed hr (F.K.sub_mem (hu _ hy) (hu _ hx))
    obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp hh
    have ht : 0 ≤ r := by
      rw [← Complex.ofReal_re r,← hr,Complex.sub_re]
      exact sub_nonneg.mpr (hm _ hy)
    rw [dist_eq_norm,hr,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,← hr,add_sub_cancel]
  exact (card_le_card hs).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le _))
theorem nonreal_of_few :
    ∀ᶠ n in atTop, ∀ (P : Finset ℂ), P.card = n → ratio P ≤ 1 →
      ∀ F : StableField, (∀ x ∈ P, x ∈ F.K) → Nonreal F := by
  filter_upwards [tendsto_L.eventually (eventually_ge_atTop 16),eventually_ge_atTop 4]
    with n hx hn P he hp F hf
  subst n
  have h₁ : (4:ℝ) ≤ P.card := by exact_mod_cast hn
  have h₂ : 4 ≤ √(L P.card) := le_sqrt_of_sq_le (by norm_num;exact hx)
  have h₃ := (ratio_le_iff (by omega : 1 ≤ P.card) 1).mp hp
  rw [one_mul,le_div_iff₀ (by linarith : 0 < √(L P.card))] at h₃
  intro hr
  have h₄ := Nat.cast_le (α := ℝ) |>.mpr (real_distances hr hf (card_pos.mp (by omega)))
  rw [Nat.cast_add,Nat.cast_one] at h₄
  linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (distinctDistances P)),
    h₁,h₃,h₄]
end Initial
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}
open NumberField
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}
namespace Signal
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}
open Descent
open Growth Signal Descent
namespace Initial
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
theorem pull_box (hu : u ≠ 0) (h : InBox (Progress.copy P u v) T d) : InBox P T d := by
  obtain ⟨F,hf,⟨A⟩⟩ := h
  have hm : ∀ x ∈ P, u*x+v ∈ Progress.copy P u v := fun _ hx => mem_image_of_mem _ hx
  have he (x : ℂ) : (A.u*u)*x + (A.u*v + A.v) = A.u * (u*x+v) + A.v := by ring
  let r : Realization P F :=
    ⟨A.u*u,A.u*v + A.v,mul_ne_zero A.hu hu,fun x hx => by rw [he];exact A.image _ (hm _ hx)⟩
  have hr (x : ℂ) (hx : x ∈ P) : (⟨r.u*x+r.v,r.image x hx⟩ : F.K) =
      (⟨A.u*(u*x+v)+A.v,A.image _ (hm _ hx)⟩ : F.K) := Subtype.ext (he _)
  refine ⟨F,hf,⟨⟨r,A.lattice,A.nonzero,A.R,A.pos,A.paired,A.discr,?_,?_,?_⟩⟩⟩
  · have hv := A.volume
    rw [copy_card P hu] at hv
    exact hv
  · intro x hx σ
    rw [hr x hx]
    exact A.bounded _ (hm _ hx) σ
  intro x hx
  rw [hr x hx]
  exact A.clears _ (hm _ hx)
theorem lift_box (hu : u ≠ 0) (hs : Q ⊆ Progress.copy P u v) (h : InBox Q T d) :
    ∃ V ⊆ P, V.card = Q.card ∧ InBox V T d := by
  have hh : Set.SurjOn (fun x => u*x+v) (P:Set ℂ) (Q:Set ℂ) := by
    rw [Set.SurjOn,← coe_image]
    exact hs
  obtain ⟨V,hv,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hh
  change Progress.copy V u v = Q at he
  refine ⟨V,hv,(copy_card V hu v).symm.trans (congrArg Finset.card he),pull_box (v := v) hu ?_⟩
  rwa [he]
end Initial
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}
open NumberField
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}
namespace Signal
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}
open Descent
namespace Wide
open Growth Initial
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}
-- BoxSpectrum
def stretch (F : StableField) (Λ : ℝ) := Λ / F.degree
def radius (F : StableField) (M₀ Λ : ℝ) := exp (M₀ + stretch F Λ)
theorem dim_one (F : StableField) : 1 ≤ (F.degree:ℝ) := by
  exact_mod_cast (show 1 ≤ F.degree from F.degree_pos)
end Wide
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}
open NumberField
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}
namespace Signal
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}
open Descent
namespace Wide
open Growth Initial
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}
-- SheetSieve
structure Room (P : Finset ℂ) (F : StableField) (H : ℝ) where
  min : 100 ≤ H
  dim : (F.degree:ℝ) ≤ H
  disc : delta F.K ≤ H
  den : ℂ → ℕ
  pos : ∀ x ∈ P, 0 < den x
  den_le : ∀ x ∈ P, (den x:ℝ) ≤ exp H
  ok : ∀ x ∈ P, IsIntegral ℤ ((den x:ℂ)*x)
  cap : ∀ x ∈ P, Capped F x (radius F H (L P.card))
namespace Room
variable (rm : Room P F H)
include rm
theorem field (hx : x ∈ P) : x ∈ F.K := (rm.cap x hx).mem
end Room
end Wide
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}
open NumberField
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}
namespace Signal
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}
open Descent
namespace Wide
open Growth Initial
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}
variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}
namespace Terminal
variable {θ θ' ξ η : ℝ}
-- PrimeAbundance
structure Conditions (P : Finset ℂ) (F : StableField) (θ : ℝ) where
  room : Room P F (exp (3*θ))
  many : 2 ≤ P.card
  space : exp (1000000000000*θ) ≤ L P.card
  few : ratio P ≤ 1
  deg : (F.degree:ℝ) ≤ θ^3
  nonreal : Nonreal F
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter NumberField
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors
namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox
open Erdos89.Progress Growth Descent Initial
variable {P V : Finset ℂ} {t H T : ℝ} {F : StableField} {m n : ℕ}
-- NormalizeBox
theorem geom_bound (F : StableField) :
    geomFactor F.K ≤ exp (delta F.K / 2 + 2*(F.degree:ℝ)) := by
  have hi : (1 : Ideal (𝓞 F.K)) ≠ 0 := one_ne_zero
  have h := minkowski_log hi
  have he : FractionalIdeal.absNorm (frac hi).val =
      (Ideal.absNorm (1 : Ideal (𝓞 F.K)):ℚ) := FractionalIdeal.coeIdeal_absNorm _
  rw [bound_toReal,he,logN,map_one,Nat.cast_one,Rat.cast_one,one_mul,
    Nat.cast_one,log_one,zero_add] at h
  exact h.le
set_option maxHeartbeats 1600000 in
theorem balancing_rate :
    ∀ᶠ t : ℝ in atTop, ∀ (F : StableField), (F.degree:ℝ) ≤ t^3 →
      delta F.K ≤ exp t → balancingCost F (exp t) ≤ exp (exp (2*t)) := by
  have hh : ∀ᶠ t : ℝ in atTop, 1 + 2*exp (1*t) + 2*t^3 ≤ exp (2*t) := by ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hh,eventually_ge_atTop 0] with t h ht F hd hδ
  rw [one_mul] at h
  let s := exp t/2 + 2*t^3 + exp t
  have hs : 1 ≤ exp s := one_le_exp_iff.mpr (by unfold s; positivity)
  have ha : geomFactor F.K * exp (exp t) ≤ exp s := by
    unfold s
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right ((geom_bound F).trans (exp_le_exp.mpr (by linarith only [hd,hδ])))
      (exp_pos _).le
  calc
    _ ≤ exp 1 * exp s := by
      unfold balancingCost
      linarith only [ha,hs,mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos s).le]
    _ ≤ _ := by rw [← exp_add,exp_le_exp]; unfold s; linarith [exp_pos t]
theorem balanced_cap (hn : 0 < n) (hc : balancingCost F T ≤ exp H) :
    balancingCost F T * Erdos89.scale F.degree n ≤ radius F H (L n) := by
  rw [radius,exp_add,Erdos89.scale,rpow_def_of_pos (Nat.cast_pos.mpr hn)]
  apply mul_le_mul hc _ (exp_pos _).le (exp_pos _).le
  rw [exp_le_exp,stretch,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (log_le_L hn) (by positivity)
theorem clears_one (b : BoxData P F T) {a : F.K} (ha : a ∈ b.lattice⁻¹)
    (x : ℂ) (hx : x ∈ P) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp T ∧
      IsIntegral ℤ ((m:ℂ) * ((a:ℂ)*(b.u*x+b.v))) := by
  obtain ⟨m,hm,hmt,hmem⟩ := b.clears x hx
  have h := FractionalIdeal.mul_mem_mul ha hmem
  rw [inv_mul_cancel₀ b.nonzero] at h
  obtain ⟨z,hz⟩ := (FractionalIdeal.mem_one_iff (𝓞 F.K)⁰).mp h
  refine ⟨m,hm,hmt,?_⟩
  have hc : IsIntegral ℤ (F.evalC z) :=
    (RingOfIntegers.isIntegral_coe z).map (RingHom.toIntAlgHom F.K.subtype)
  have he : F.evalC z = (m:ℂ) * ((a:ℂ)*(b.u*x+b.v)) := by
    change F.K.subtype (algebraMap (𝓞 F.K) F.K z) = _
    rw [hz,map_mul,map_mul,map_natCast,mul_left_comm]
    rfl
  rwa [← he]
set_option maxHeartbeats 1600000 in
theorem normalize (b : BoxData P F T) (hp : 0 < P.card)
    (hh : 100 ≤ H) (hd : (F.degree:ℝ) ≤ H) (ht : T ≤ H)
    (hc : balancingCost F T ≤ exp H) :
    ∃ u v : ℂ, u ≠ 0 ∧ Nonempty (Room (Progress.copy P u v) F H) := by
  obtain ⟨a,ha,hne,hsmall⟩ := b.multiplier hp
  let u := (a:ℂ)*b.u
  let v := (a:ℂ)*b.v
  have hu : u ≠ 0 := mul_ne_zero (F.K.subtype.injective.ne hne) b.hu
  let A := Progress.copy P u v
  have he (x : ℂ) : u*x+v = (a:ℂ)*(b.u*x+b.v) := by unfold u v; ring
  have hclear : ∀ y ∈ A, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp H ∧ IsIntegral ℤ ((m:ℂ)*y) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [he]
    obtain ⟨m,hm,hm',hi⟩ := clears_one b ha x hx
    exact ⟨m,hm,hm'.trans (exp_le_exp.mpr ht),hi⟩
  choose! m hm hle hi using hclear
  refine ⟨u,v,hu,⟨hh,hd,b.discr.trans ht,m,hm,hle,hi,?_⟩⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [he,copy_card P hu]
  refine ⟨a * (⟨b.u*x+b.v,b.image x hx⟩:F.K),rfl,fun σ => ?_⟩
  rw [map_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_left (b.bounded _ hx σ) (norm_nonneg _)).trans
    ((hsmall σ).le.trans (balanced_cap hp hc))
def exponent : ℝ := 1/100000000000000
structure Start (P : Finset ℂ) (F : StableField) (t : ℝ) where
  room : Room P F (exp (2*t))
  many : 4 ≤ P.card
  space : exp (100000000000000*t) ≤ L P.card
  deg : (F.degree:ℝ) ≤ t^3
  nonreal : Nonreal F
  large : 100 ≤ t
theorem admissible_space (ha : Admissible P exponent t) :
    exp (100000000000000*t) ≤ L P.card := by
  rw [← le_log_iff_exp_le (L_pos (by have := ha.1; omega))]
  have h := ha.2.1
  unfold exponent W at h
  linarith only [h]
set_option maxHeartbeats 1600000 in
theorem normalize_admissible :
    ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, Admissible P exponent t → ratio P ≤ 1 →
      ∃ (u v : ℂ) (F : StableField), u ≠ 0 ∧ Nonempty (Start (Progress.copy P u v) F t) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp nonreal_of_few
  have h₁ : ∀ᶠ t : ℝ in atTop, t^3 ≤ exp (2*t) := by ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [balancing_rate,h₁,eventually_ge_atTop 100,eventually_ge_atTop (N:ℝ)]
    with t hc h₁ ht hN' P ha hp
  have hs := admissible_space ha
  obtain ⟨hn,_,F,hd,⟨b⟩⟩ := ha
  have hz : 0 < P.card := by omega
  have h₂ : 100000000000000*t + 1 ≤ 2*(P.card:ℝ) - 1 :=
    ((add_one_le_exp _).trans hs).trans (log_le_sub_one_of_pos (by positivity))
  have hn' : N ≤ P.card := by exact_mod_cast (show (N:ℝ) ≤ P.card by linarith)
  have h₄ : 4 ≤ P.card := by exact_mod_cast (show (4:ℝ) ≤ P.card by linarith)
  obtain ⟨u,v,hu,⟨rm⟩⟩ := normalize b hz (by linarith [add_one_le_exp (2*t)])
    (hd.trans h₁) (exp_le_exp.mpr (by linarith)) (hc _ hd b.discr)
  have he := copy_card P hu v
  have hq := hN P.card hn' _ he ((scaled_ratio P hu v).trans hp) F (fun _ h => rm.field h)
  exact ⟨u,v,F,hu,⟨rm,he.symm ▸ h₄,by rwa [he],hd,hq,ht⟩⟩
theorem half_log (hn : 1 ≤ n) (hm : 1 ≤ m) (h : n ≤ 2*m) : L n ≤ L m + 1 := by
  apply (L_mono hn h).trans
  rw [L,L,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity),add_comm]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
theorem half_stretch (F : StableField) (h : L n ≤ L m + 1) :
    stretch F (L n) ≤ stretch F (L m) + 1 := by
  rw [stretch,stretch]
  have hd := dim_one F
  have hd' : 0 < (F.degree:ℝ) := by linarith
  rw [div_le_iff₀ hd',add_mul,div_mul_cancel₀ _ hd'.ne']
  linarith
theorem grow_exp {x y : ℝ} (hx : 0 ≤ x) (hy : 1+x ≤ y) : 1 + exp x ≤ exp y := by
  apply le_trans _ (exp_le_exp.mpr hy)
  rw [exp_add]
  have := mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos x).le
  linarith [one_le_exp_iff.mpr hx]
set_option maxHeartbeats 1600000 in
theorem Start.conditions (s : Start P F t) (hs : V ⊆ P) (hv : P.card ≤ 2*V.card)
    (hr : ratio V ≤ 1) : Nonempty (Conditions V F t) := by
  have hn := s.many
  have ht := s.large
  have hl := half_log (by omega : 1 ≤ P.card) (by omega : 1 ≤ V.card) hv
  have hh : 1 + exp (2*t) ≤ exp (3*t) :=
    grow_exp (by linarith) (by linarith)
  have he : exp (2*t) ≤ exp (3*t) := by linarith
  let r := s.room
  have rm : Room V F (exp (3*t)) := {
    min := r.min.trans he
    dim := r.dim.trans he
    disc := r.disc.trans he
    den := r.den
    pos := fun _ h => r.pos _ (hs h)
    den_le := fun _ h => (r.den_le _ (hs h)).trans (exp_le_exp.mpr he)
    ok := fun _ h => r.ok _ (hs h)
    cap := fun _ h => (r.cap _ (hs h)).mono (by
      rw [radius,radius,exp_le_exp]
      linarith only [hh,half_stretch F hl]) }
  refine ⟨rm,by omega,?_,hr,s.deg,s.nonreal⟩
  have hw : 1 + exp (1000000000000*t) ≤ exp (100000000000000*t) :=
    grow_exp (by linarith) (by linarith)
  linarith only [hw,s.space,hl]
end Erdos89.Rotation.Signal.Wide.Terminal.Rebox
open Erdos89.Rotation.Signal.Wide.Terminal.Rebox
end
end

open Erdos89 Erdos89.Progress Filter
open Erdos89.Rotation.Signal.Wide.Terminal.Rebox
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1.H1 := by
  filter_upwards [normalize_admissible] with t hn P hp ht hb hr
  obtain ⟨K,nf,hst,hdeg,u,v,hu,h,I,R,hI,hR,hPair,hd,hvol,hb,hc⟩ := hb
  let F : StableField := {K:=K, nf:=nf, stable:=hst}
  have ha : Admissible P exponent t :=
    ⟨hp,ht,F,hdeg,⟨⟨⟨u,v,hu,h⟩,I,hI,R,hR,hPair,hd,hvol,hb,hc⟩⟩⟩
  obtain ⟨a,b,G,hne,⟨s⟩⟩ := hn P ha (hr.trans (by norm_num))
  refine ⟨Progress.copy P a b,G.K,G.nf,copy_card P hne b,?_,?_⟩
  · intro V hv hsize
    have hr' : ratio (Progress.copy P a b) ≤ 1/2 := (scaled_ratio P hne b).trans hr
    have hr'' := ratio_half hv (by have := s.many; omega) hsize hr' (by norm_num)
    obtain ⟨ctx⟩ := s.conditions hv hsize (hr''.trans (by norm_num))
    refine ⟨G.stable,?_,ctx.deg,ctx.many,ctx.space,ctx.few,ctx.room.disc,?_,ctx.room.cap⟩
    · by_contra! hf
      apply ctx.nonreal
      apply AlgEquiv.ext
      intro z
      exact Subtype.ext (hf z z.property)
    intro x hx
    exact ⟨ctx.room.den x,ctx.room.pos x hx,ctx.room.den_le x hx,ctx.room.ok x hx⟩
  rintro Q hQ ⟨E,ne,st,hE,x,y,hx,hxy,J,S,hJ,hS,hp',hd',hv',hb',hc'⟩
  let D : StableField := {K:=E, nf:=ne, stable:=st}
  have hbox : InBox Q (Real.exp (t/2)) ((t/2)^3) :=
    ⟨D,hE,⟨⟨⟨x,y,hx,hxy⟩,J,hJ,S,hS,hp',hd',hv',hb',hc'⟩⟩⟩
  obtain ⟨V,hV,he,U,hU,⟨r⟩⟩ := Rotation.Signal.Initial.lift_box hne hQ hbox
  exact ⟨V,hV,he,U.K,U.nf,U.stable,hU,r.u,r.v,r.hu,r.image,r.lattice,r.R,
    r.nonzero,r.pos,r.paired,r.discr,r.volume,r.bounded,r.clears⟩
