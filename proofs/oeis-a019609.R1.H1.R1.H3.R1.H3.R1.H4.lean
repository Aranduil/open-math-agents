-- Credit: @GusEllerm
-- Ported from openai/math (Apache-2.0 License, commit 25d68c071b4859f800ddbe07a3d51f37830104d2):
--   https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Exponential

import OMAReductions.R_oeis_a019609_R1_H1_R1_H3_R1_H3_R1
import Mathlib

noncomputable section

-- === OAI.NumberTheory.Transcendence.Shared.ExpScale ===
section


/-
# Growth at an exponential scale

We handle sequences with at-most-exponential growth, or faster-than-exponential
decay, relative to an ultrafilter and a real scale sequence tending to infinity
along that ultrafilter. This is useful in Diophantine variants of exact transcendence
statements, including paper 1 thm:D.
-/


open Asymptotics Filter Real

namespace OAI.NumberTheory.Transcendence

/-- A sequence tending to infinity along an ultrafilter. -/
structure ExpScale (ι : Type*) where
  U : Ultrafilter ι
  B : ι → ℝ
  tendsto : Tendsto B U atTop

namespace ExpScale

variable {ι : Type*} (s : ExpScale ι) {E F : Type*}

section Norm
variable [Norm E] [Norm F]

/-- Grows at most exponentially. -/
def Mild (f : ι → E) : Prop :=
  ∃ c : ℝ, f =O[↑s.U] fun i => exp (c * s.B i)

/-- Decays faster than any exponential. -/
def Tiny (f : ι → E) : Prop :=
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

-- === OAI.NumberTheory.Transcendence.Arith.Scale.Basic ===
section


/-
# Sequence field basics

API expressing equalities among sequences in terms of growth.
-/


namespace OAI.NumberTheory.Transcendence

open Real Filter

namespace ExpScale

variable {ι : Type*} (s : ExpScale ι)

/-- The subring of moderate sequences. -/
def mildRing : Subalgebra qbar (ι → ℂ) where
  carrier := {x | s.Mild x}
  algebraMap_mem' a := s.mild_const (a : ℂ)
  add_mem' := Mild.add
  mul_mem' := Mild.mul

lemma mem_mildRing (x : ι → ℂ) : x ∈ s.mildRing ↔ s.Mild x := Iff.rfl

/-- Components of moderate sequences. -/
def mildSpec (i : ι) : s.mildRing →ₐ[qbar] ℂ :=
  (Pi.evalAlgHom _ _ i).comp s.mildRing.val

/-- Constant sequences. -/
def mildConst : ℂ →ₐ[qbar] s.mildRing :=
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

/-- Pointwise inverses map to inverses whenever both are moderate. -/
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

/-- Exponential scale with real parameter the sequence of naturals. -/
def natScale (_t : Tendsto h u atTop) : ExpScale ℕ :=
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

/-- The same scale in exponential growth notation. -/
def s : ExpScale ℕ :=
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

/-- Quotient map. -/
def residue : σ.s.mildRing →ₐ[qbar] ℂ where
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

-- === OAI.NumberTheory.Transcendence.Shared.HeightScale ===
section


/-
# Arithmetic growth at an exponential scale

Bookkeeping for sequences of height at most linear in a scale. We use all-index
field membership in `OfLight`.
-/


open Filter Asymptotics Real

namespace OAI.NumberTheory.Transcendence.ExpScale
open Arith

variable {ι K L F : Type*} (s : ExpScale ι)
variable [Field K] [CharZero K] [Field L] [CharZero L]
variable [FunLike F K L] [RingHomClass F K L]

/-- At most linear height growth. Use for sequences with algebraic values. -/
def HeightO (x : ι → K) : Prop :=
  (fun i => height (x i)) =O[↑s.U] s.B

/-- Values in a fixed subfield (typically a number field), at most linear height growth. -/
structure OfLight (E : IntermediateField ℚ K) (x : ι → K) : Prop where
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

-- === OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots ===
section


/-
# Degree and height bounds for roots

Also local bounds in arbitrary normed fields.
-/


namespace OAI.NumberTheory.Transcendence.Arith

open Real Polynomial

/- ## Local bounds -/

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
    rw [eval_eq_sum_range, ← P.coeff_natDegree]
    refine hv.apply_sum_eq_of_lt (fun a => (v.map_neg a).symm) (by simp) ?_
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

/- ## Height -/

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

/- ## Degree -/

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

/- ## Height of a polynomial in terms of its roots -/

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

/- ## Combining fields -/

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

-- === OAI.NumberTheory.Transcendence.Arith.Scale.Portable ===
section


/-
# Light sequences with bounded algebraic degree

Uniformly bounded degree and O(scale) height. These sequences form a ring and
are closed under taking roots of monic polynomials in the sequence ring.
-/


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

/-- Algebraic sequences of uniformly bounded degree with O(scale) height. -/
structure Portable (x : ι → qbar) : Prop where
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

/-- Ring of light sequences, with algebraic values at every index. -/
def portableAlg : Subalgebra qbar (ι → qbar) where
  carrier := {x | s.Portable x}
  algebraMap_mem' := s.portable_const
  add_mem' := Portable.add
  mul_mem' := Portable.mul

lemma mem_portableAlg {x : ι → qbar} : x ∈ s.portableAlg ↔ s.Portable x := Iff.rfl

/-- Specialize an algebraic sequence. -/
def portableSpec (i : ι) : s.portableAlg →ₐ[qbar] qbar :=
  (Pi.evalAlgHom _ _ i).comp s.portableAlg.val

lemma portableSpec_portable (x : s.portableAlg) :
    s.Portable (fun i ↦ s.portableSpec i x) := x.2

lemma portableSpec_ext {x y : s.portableAlg}
    (h : ∀ i, s.portableSpec i x = s.portableSpec i y) : x = y :=
  Subtype.ext (funext h)

/-- Any such algebraic sequence gives a moderate complex sequence. -/
def portableToMild : s.portableAlg →ₐ[qbar] s.mildRing where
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
    (Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) (fun j _ ↦ hd j i))⟩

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

/-- Any pointwise root of a monic polynomial with portable coefficients
is portable. -/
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

/- ## Eventual predicates for use with complex sequences -/

/-- Light allowing fields to vary (bounded degree), large-set version. -/
def Floating (x : ι → ℂ) : Prop :=
  s.HeightO x ∧ ∃ d, ∀ᶠ i in s.U, IsAlgebraic ℚ (x i) ∧ (minpoly ℚ (x i)).natDegree ≤ d

/-- Light with fixed field, large-set version. -/
def Moored (x : ι → ℂ) : Prop :=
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

-- === OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int ===
section


/-
# Affine height of integer entries
-/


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

-- === OAI.NumberTheory.Transcendence.Arith.Scale.Light ===
section


/-
# Light sequences on a scale

These are always moderate and specialize exactly for equality.
We also define parameter fields with the sequence values constrained to
a given field. They too are uncountable.
-/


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

/-- Portable sequences reduce to small parameters. -/
def portableResidue : σ.s.portableAlg →ₐ[qbar] σ.S' :=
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

/-- Small parameters representable over `K`. -/
def Sover : IntermediateField ℚ ℂ where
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

instance : Uncountable (σ.Sover K) := by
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

instance : Uncountable σ.S :=
  Function.Injective.uncountable (f := fun x : σ.Sover ⊥ ↦
    (⟨x, Sover_subset x.2⟩ : σ.S)) fun _ _ h ↦ Subtype.ext (congrArg (fun y : σ.S ↦ y.1) h)

instance : Uncountable σ.S' :=
  (IntermediateField.inclusion σ.S_le).injective.uncountable

end OAI.NumberTheory.Transcendence.Arith.Scale
end

-- === OAI.NumberTheory.Transcendence.Shared.ModCyc ===
section


/-!
# Finite cyclotomic characters

We package standard roots of unity `tateRoot n` and additive characters `tateChar n` in
the field `qbar`, and the finite cyclotomic character `modCyc n` of `GQ`.
At n=0 the definitions give the trivial roots and characters.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Complex
open scoped Real

/-- The standard additive character modulo n in the field of algebraic numbers. -/
def tateChar (n : ℕ) : AddChar (ZMod n) qbar :=
  if h : n = 0 then 1 else
    have : NeZero n := ⟨h⟩
    { toFun := fun a => ⟨ZMod.stdAddChar a, by
        change IsIntegral ℚ _
        apply IsIntegral.of_pow (NeZero.pos n)
        rw [← AddChar.map_nsmul_eq_pow]
        simp [isIntegral_one]⟩
      map_zero_eq_one' := Subtype.ext ZMod.stdAddChar.map_zero_eq_one
      map_add_eq_mul' := fun a b => Subtype.ext (ZMod.stdAddChar.map_add_eq_mul a b) }

/-- Our primitive root of unity. -/
def tateRoot (n : ℕ) : qbar := tateChar n 1

@[simp] theorem tateChar_one (n : ℕ) : tateChar n 1 = tateRoot n := rfl

theorem coe_tateChar {n : ℕ} [NeZero n] (a : ZMod n) :
    (tateChar n a : ℂ) = ZMod.stdAddChar a := by
  rw [tateChar, dif_neg (NeZero.ne n)]
  rfl

theorem coe_tateChar_intCast (n : ℕ) (a : ℤ) :
    (tateChar n (a : ZMod n) : ℂ) = exp (2 * π * I * a / n) := by
  by_cases h : n = 0
  · subst n
    simp [tateChar]
  · have : NeZero n := ⟨h⟩
    rw [coe_tateChar, ZMod.stdAddChar_coe]

theorem coe_tateRoot (n : ℕ) :
    (tateRoot n : ℂ) = exp (2 * π * I / n) := by
  simpa using coe_tateChar_intCast n 1

theorem isPrimitiveRoot_tateRoot (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (tateRoot n) n := by
  refine IsPrimitiveRoot.of_map_of_injective ?_ qbar.val.injective
  change IsPrimitiveRoot (tateRoot n : ℂ) n
  rw [coe_tateRoot]
  exact Complex.isPrimitiveRoot_exp n (NeZero.ne _)

theorem injective_tateChar (n : ℕ) [NeZero n] : Function.Injective (tateChar n) := by
  intro x y h
  apply ZMod.injective_stdAddChar
  rw [← coe_tateChar, ← coe_tateChar, h]

theorem tateChar_natCast (n a : ℕ) :
    tateChar n (a : ZMod n) = tateRoot n ^ a := by
  simpa using (tateChar n).map_nsmul_eq_pow a 1

theorem tateChar_intCast (n : ℕ) (a : ℤ) :
    tateChar n (a : ZMod n) = tateRoot n ^ a := by
  simpa using (tateChar n).map_zsmul_eq_zpow a 1

@[simp] theorem tateChar_ne_zero {n : ℕ} (a : ZMod n) : tateChar n a ≠ 0 := by
  intro h
  simpa [h] using (tateChar n).map_add_eq_mul a (-a)

@[simp] theorem tateRoot_ne_zero (n : ℕ) : tateRoot n ≠ 0 := tateChar_ne_zero _

@[simp] theorem tateChar_pow {n : ℕ} (a : ZMod n) : tateChar n a ^ n = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  simp

@[simp] theorem tateRoot_pow (n : ℕ) : tateRoot n ^ n = 1 := tateChar_pow _

theorem exists_tateChar {n : ℕ} [NeZero n] {z : qbar} (hz : z ^ n = 1) :
    ∃ a : ZMod n, tateChar n a = z := by
  obtain ⟨i, _, rfl⟩ := (isPrimitiveRoot_tateRoot n).eq_pow_of_pow_eq_one hz
  exact ⟨_, tateChar_natCast n i⟩

theorem tateRoot_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) :
    tateRoot n ^ (n / m) = tateRoot m := by
  apply Subtype.ext
  change (tateRoot n : ℂ) ^ (n / m) = _
  rw [coe_tateRoot, coe_tateRoot, ← Complex.exp_nat_mul, Nat.cast_div h]
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  congr 1
  field_simp
  exact_mod_cast (ne_zero_of_dvd_ne_zero (NeZero.ne n) h)

theorem tateChar_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) (a : ZMod n) :
    tateChar n a ^ (n / m) = tateChar m (a.cast : ZMod m) := by
  rw [← ZMod.natCast_zmod_val a, ZMod.cast_natCast h,
    tateChar_natCast, pow_right_comm, tateRoot_pow_div h, tateChar_natCast]

/-- The cyclotomic character of the absolute Galois group, finite level. -/
def modCyc (n : ℕ) : GQ →* (ZMod n)ˣ :=
  if h : n = 0 then 1 else
    have : NeZero n := ⟨h⟩
    (modularCyclotomicCharacter qbar (isPrimitiveRoot_tateRoot n).card_rootsOfUnity).comp
      (MulSemiringAction.toRingAut GQ qbar)

theorem modCyc_apply (n : ℕ) [NeZero n] (σ : GQ) :
    modCyc n σ =
      modularCyclotomicCharacter qbar (isPrimitiveRoot_tateRoot n).card_rootsOfUnity
        σ.toRingEquiv := by
  rw [modCyc, dif_neg (NeZero.ne n)]
  rfl

theorem modCyc_spec (σ : GQ) {n : ℕ} [NeZero n] {z : qbar} (hz : z ^ n = 1) :
    σ z = z ^ (modCyc n σ).val.val := by
  rw [modCyc_apply]
  exact modularCyclotomicCharacter.spec qbar
    (isPrimitiveRoot_tateRoot n).card_rootsOfUnity σ.toRingEquiv
    (rootsOfUnity.mkOfPowEq z hz).property

theorem gal_tateChar (σ : GQ) {n : ℕ} (a : ZMod n) :
    σ (tateChar n a) = tateChar n ((modCyc n σ).val * a) := by
  by_cases h : n = 0
  · subst n
    simp [tateChar]
  · have : NeZero n := ⟨h⟩
    rw [modCyc_spec _ (tateChar_pow _), ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      ZMod.natCast_zmod_val]

theorem gal_tateRoot (σ : GQ) (n : ℕ) :
    σ (tateRoot n) = tateChar n (modCyc n σ).val := by
  simpa using gal_tateChar σ (1 : ZMod n)

theorem cast_modCyc {n m : ℕ} [NeZero n] (h : m ∣ n) (σ : GQ) :
    ((modCyc n σ).val.cast : ZMod m) = (modCyc m σ).val := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) h⟩
  apply injective_tateChar
  rw [← tateChar_pow_div h, ← gal_tateRoot, ← gal_tateRoot, ← map_pow, tateRoot_pow_div h]

theorem isLocallyConstant_modCyc (n : ℕ) : IsLocallyConstant (modCyc n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  by_cases h : n = 0
  · subst n
    simp [modCyc]
  have : NeZero n := ⟨h⟩
  filter_upwards [eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic (tateRoot n)) σ] with τ hτ
  exact Units.ext (injective_tateChar _ (by rwa [← gal_tateRoot, ← gal_tateRoot]))

end OAI.NumberTheory.Transcendence
end

-- === OAI.NumberTheory.Transcendence.MatrixApprox.RankErr ===
section


/-!
# Relative rank distance

Convenience API where most operations preserve the same width on both sides.
`RankErr r A B` means rank(A − B) is at most r * width(A).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix Fintype
open scoped Kronecker

variable {m n p q K ι : Type*} [Fintype n]

def RankErr [Field K] (e : ℝ) (A B : Matrix m n K) : Prop :=
  LowRank (e * card n) (A - B)

namespace RankErr

section
variable [Field K] {e f : ℝ} {A B B' : Matrix m n K}

theorem low (h : RankErr e A B) : LowRank (e * card n) (A - B) := h

theorem mono (h : RankErr e A B) (hle : e ≤ f) : RankErr f A B :=
  h.low.mono (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))

theorem trans (h : RankErr e A B) (h' : RankErr f B B') : RankErr (e + f) A B' := by
  rw [RankErr, add_mul]
  simpa only [sub_add_sub_cancel] using h.low.add h'.low

theorem symm (h : RankErr e A B) : RankErr e B A := by
  rw [RankErr, ← neg_sub]
  exact h.low.neg

theorem refl (A : Matrix m n K) : RankErr 0 A A := by
  rw [RankErr, sub_self, zero_mul]
  exact LowRank.zero

theorem one (A B : Matrix m n K) : RankErr 1 A B := by
  rw [RankErr, one_mul]
  exact LowRank.width _

theorem of_cols (P : n → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P j → A i j = B i j)
    (hle : card {j // P j} ≤ e * (card n : ℝ)) : RankErr e A B :=
  (LowRank.of_cols P fun i j hj => sub_eq_zero.mpr (h i j hj)).mono hle

theorem of_rows [Fintype m] (P : m → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P i → A i j = B i j)
    (hle : card {i // P i} ≤ e * (card n : ℝ)) : RankErr e A B :=
  (LowRank.of_rows P fun i j hi => sub_eq_zero.mpr (h i j hi)).mono hle

theorem mul_left [Fintype m] (h : RankErr e A B) (C : Matrix p m K) :
    RankErr e (C * A) (C * B) := by
  rw [RankErr, ← Matrix.mul_sub]
  exact h.low.mul_left C

theorem mul_right_of_card [Fintype p] (h : RankErr e A B) (C : Matrix n p K)
    (hc : card p = card n) :
    RankErr e (A * C) (B * C) := by
  rw [RankErr, ← Matrix.sub_mul, hc]
  exact h.low.mul_right C

theorem mul_right (h : RankErr e A B) (C : Matrix n n K) :
    RankErr e (A * C) (B * C) := h.mul_right_of_card C rfl

theorem mul (h : RankErr e A B) {C D : Matrix n n K} (h' : RankErr f C D) :
    RankErr (e + f) (A * C) (B * D) :=
  (h.mul_right C).trans (h'.mul_left B)

theorem smul (h : RankErr e A B) (c : K) : RankErr e (c • A) (c • B) := by
  rw [RankErr, ← smul_sub]
  exact h.low.smul c

theorem list_prod [DecidableEq n] {l : List ι} {r : ι → ℝ} {A B : ι → Matrix n n K}
    (h : ∀ i ∈ l, RankErr (r i) (A i) (B i)) :
    RankErr (l.map r).sum (l.map A).prod (l.map B).prod := by
  induction l with
  | nil => exact RankErr.refl 1
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    exact (h i (by simp)).mul (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem reindex [Fintype q] (h : RankErr e A B) (u : m ≃ p) (v : n ≃ q) :
    RankErr e (Matrix.reindex u v A) (Matrix.reindex u v B) := by
  rw [RankErr, ← card_congr v]
  exact h.low.reindex u v

theorem change [Fintype m] [Fintype p] [Fintype q] (h : RankErr e A B)
    (G : Coord p m K) (H : Coord q n K) :
    RankErr e (G.change H A) (G.change H B) := by
  rw [RankErr, H.card, ← Coord.change_sub]
  exact h.low.change _ _

theorem change_iff [Fintype m] [Fintype p] [Fintype q] (G : Coord p m K) (H : Coord q n K) :
    RankErr e (G.change H A) (G.change H B) ↔ RankErr e A B :=
  ⟨fun h => by simpa using h.change G.symm H.symm, fun h => h.change G H⟩

section
variable [Fintype m] [Fintype p] [Fintype q] {C D : Matrix p q K}

theorem kronecker (h : RankErr e A B) (h' : RankErr f C D) :
    RankErr (e + f) (A ⊗ₖ C) (B ⊗ₖ D) := by
  rw [RankErr, card_prod, Nat.cast_mul,
    show (e+f) * ((card n : ℝ) * card q) =
      e * card n * card q + card n * (f * card q) from by ring]
  exact h.low.kronecker_sub_kronecker h'.low

theorem kronecker_left (h : RankErr e A B) (C : Matrix p q K) :
    RankErr e (C ⊗ₖ A) (C ⊗ₖ B) := by simpa using (refl C).kronecker h

theorem kronecker_right (h : RankErr e A B) (C : Matrix p q K) :
    RankErr e (A ⊗ₖ C) (B ⊗ₖ C) := by simpa using h.kronecker (refl C)

end

theorem piKronecker [Fintype ι] [DecidableEq ι] {μ ν : ι → Type*}
    [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    {A B : ∀ i, Matrix (μ i) (ν i) K} {r : ι → ℝ}
    (h : ∀ i, RankErr (r i) (A i) (B i)) :
    RankErr (∑ i, r i) (piKronecker A) (piKronecker B) :=
  piKronecker_lowRank_rel h

theorem blockDiagonal_avg [Fintype m] [Fintype ι] [DecidableEq ι]
    {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, RankErr (r i) (A i) (B i)) (hle : ∑ i, r i ≤ e * card ι) :
    RankErr e (blockDiagonal A) (blockDiagonal B) := by
  rw [RankErr, card_prod, Nat.cast_mul, ← Matrix.blockDiagonal_sub]
  apply (LowRank.blockDiagonal (fun i => (h i).low)).mono
  rw [← Finset.sum_mul, mul_comm (card n : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)

theorem blockDiagonal [Fintype m] [Fintype ι] [DecidableEq ι]
    {A B : ι → Matrix m n K} (h : ∀ i, RankErr e (A i) (B i)) :
    RankErr e (blockDiagonal A) (blockDiagonal B) :=
  blockDiagonal_avg h (by simp [mul_comm])

end

theorem near [NormedField K] {e : ℝ} {A B : Matrix m n K} (h : RankErr e A B) (a : ℝ) :
    Near (e * card n) a A B :=
  h.low.near a

end RankErr

end OAI.NumberTheory.Transcendence.MatrixApprox
end

-- === OAI.NumberTheory.Transcendence.MatrixApprox.Route ===
section


/-!
# Matrices routing blocks

`route f A` applies `A i` to block `i` and sends the result into
block `f i`. This generalizes `blockDiagonal`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker

variable {m n p q ι κ τ R S : Type*}

def blockAt (A : Matrix (m × κ) (n × ι) R) (j : κ) (i : ι) : Matrix m n R :=
  A.submatrix (fun x => (x, j)) fun y => (y, i)

@[simp] theorem blockAt_apply (A : Matrix (m × κ) (n × ι) R) (j i x y) :
    blockAt A j i x y = A (x,j) (y,i) := rfl

theorem block_ext {A B : Matrix (m × κ) (n × ι) R}
    (h : ∀ j i, blockAt A j i = blockAt B j i) : A = B := by
  ext ⟨x, j⟩ ⟨y, i⟩
  exact congrFun (congrFun (h j i) x) y

theorem blockAt_mul [Fintype n] [Fintype ι] [NonUnitalNonAssocSemiring R]
    (A : Matrix (m × κ) (n × ι) R) (B : Matrix (n × ι) (p × τ) R) (j l) :
    blockAt (A * B) j l = ∑ i, blockAt A j i * blockAt B i l := by
  ext x y
  simp [mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right]

section Def

variable [Zero R] [DecidableEq κ] (f : ι → κ) (A : ι → Matrix m n R)

def route : Matrix (m × κ) (n × ι) R :=
  .of fun a b => if a.2 = f b.2 then A b.2 a.1 b.1 else 0

theorem route_apply (a b) :
    route f A a b = if a.2 = f b.2 then A b.2 a.1 b.1 else 0 := rfl

theorem blockAt_route (j i) :
    blockAt (route f A) j i = if j = f i then A i else 0 := by
  ext
  rw [blockAt_apply, route_apply]
  split_ifs <;> rfl

theorem route_id (B : κ → Matrix m n R) : route id B = blockDiagonal B := by
  ext ⟨x,j⟩ ⟨y,i⟩
  simp [route_apply, blockDiagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl

theorem blockAt_blockDiagonal (B : κ → Matrix m n R) (j i) :
    blockAt (blockDiagonal B) j i = if j = i then B i else 0 := by
  rw [← route_id]
  exact blockAt_route ..

theorem route_one [One R] [DecidableEq m] :
    route id (fun _ : κ => (1 : Matrix m m R)) = 1 := by
  rw [route_id]
  exact blockDiagonal_one

theorem map_route [Zero S] {F : Type*} [FunLike F R S] [ZeroHomClass F R S] (φ : F) :
    (route f A).map φ = route f (fun i => (A i).map φ) := by
  ext
  simp [route_apply, apply_ite ⇑φ]

end Def

section Mul

variable [NonUnitalNonAssocSemiring R] [Fintype κ] [Fintype m] [DecidableEq κ]
variable (f : ι → κ) (A : ι → Matrix m n R)

theorem blockAt_mul_route (B : Matrix (p × τ) (m × κ) R) (l i) :
    blockAt (B * route f A) l i = blockAt B l (f i) * A i := by
  rw [blockAt_mul, Finset.sum_eq_single (f i)]
  · rw [blockAt_route, if_pos rfl]
  · intro j _ hj
    rw [blockAt_route, if_neg hj, Matrix.mul_zero]
  · simp

theorem route_mul [DecidableEq τ] (g : κ → τ) (B : κ → Matrix p m R) :
    route g B * route f A = route (g ∘ f) (fun i => B (f i) * A i) := by
  refine block_ext fun l i => ?_
  rw [blockAt_mul_route, blockAt_route, blockAt_route, Function.comp_apply]
  split_ifs
  · rfl
  · exact Matrix.zero_mul _

theorem blockAt_mul_blockDiagonal (B : Matrix (p × τ) (m × κ) R) (A : κ → Matrix m n R) (l j) :
    blockAt (B * blockDiagonal A) l j = blockAt B l j * A j := by
  rw [← route_id]
  exact blockAt_mul_route ..

theorem blockAt_blockDiagonal_mul (A : κ → Matrix p m R) (B : Matrix (m × κ) (n × ι) R) (j i) :
    blockAt (blockDiagonal A * B) j i = A j * blockAt B j i := by
  rw [blockAt_mul, Finset.sum_eq_single j]
  · rw [blockAt_blockDiagonal, if_pos rfl]
  · intro k _ hk
    rw [blockAt_blockDiagonal, if_neg (Ne.symm hk), Matrix.zero_mul]
  · simp

theorem blockDiagonal_mul_route (B : κ → Matrix p m R) :
    blockDiagonal B * route f A = route f (fun i => B (f i) * A i) := by
  rw [← route_id, route_mul, Function.id_comp]

theorem route_mul_blockDiagonal [DecidableEq τ] (g : κ → τ) (B : κ → Matrix p m R)
    (A : κ → Matrix m n R) :
    route g B * blockDiagonal A = route g (fun j => B j * A j) := by
  rw [← route_id, route_mul, Function.comp_id]
  rfl

end Mul

section BlockCoord

variable [Semiring R] [DecidableEq κ] [DecidableEq ι]
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype κ] [Fintype ι]
  (G : κ → Coord p m R) (H : ι → Coord q n R)

theorem blockAt_blockDiagonal_change (A : Matrix (m × κ) (n × ι) R) (j i) :
    blockAt ((Coord.blockDiagonal G).change (Coord.blockDiagonal H) A) j i =
      (G j).change (H i) (blockAt A j i) := by
  rw [Coord.change, Coord.blockDiagonal_mat, Coord.blockDiagonal_inv]
  rw [blockAt_mul_blockDiagonal, blockAt_blockDiagonal_mul]
  rfl

theorem blockDiagonal_change_route (f : ι → κ) (A : ι → Matrix m n R) :
    (Coord.blockDiagonal G).change (Coord.blockDiagonal H) (route f A) =
      route f (fun i => (G (f i)).change (H i) (A i)) := by
  rw [Coord.change, Coord.blockDiagonal_mat, Coord.blockDiagonal_inv,
    blockDiagonal_mul_route, route_mul_blockDiagonal]
  rfl

theorem blockDiagonal_symm :
    (Coord.blockDiagonal G).symm = Coord.blockDiagonal (fun j => (G j).symm) := rfl

end BlockCoord

section Error

variable [Field R] [Fintype m] [Fintype n] [Fintype ι] [DecidableEq κ]
    {A B : ι → Matrix m n R} {e : ℝ}

theorem RankErr.route_avg (f : ι → κ) {r : ι → ℝ}
    (h : ∀ i, RankErr (r i) (A i) (B i)) (hle : ∑ i, r i ≤ e * Fintype.card ι) :
    RankErr e (route f A) (route f B) := by
  classical
  have hm := (RankErr.blockDiagonal_avg h hle).mul_left
    (route f (fun _ => (1 : Matrix m m R)))
  simpa only [route_mul_blockDiagonal, Matrix.one_mul] using hm

theorem RankErr.route (f : ι → κ) (h : ∀ i, RankErr e (A i) (B i)) :
    RankErr e (route f A) (route f B) :=
  RankErr.route_avg f h (by simp [mul_comm])

theorem route_good (f : ι → κ) {d : ℝ}
    (good : ι → Prop) [DecidablePred good]
    (hle : Fintype.card {i // ¬ good i} ≤ d * (Fintype.card ι : ℝ))
    (he : 0 ≤ e) (h : ∀ i, good i → RankErr e (A i) (B i)) :
    RankErr (d + e) (route f A) (route f B) := by
  refine RankErr.route_avg f (r := fun i => (if ¬ good i then (1 : ℝ) else 0) + e) ?_ ?_
  · intro i
    by_cases hi : good i
    · simpa [hi] using h i hi
    · rw [if_pos hi]
      exact (RankErr.one _ _).mono (le_add_of_nonneg_right he)
  · rw [Finset.sum_add_distrib, ← Finset.sum_filter, add_mul]
    apply add_le_add _ (by simp [mul_comm])
    simpa [Fintype.card_subtype] using hle

end Error

theorem MatSmall.route [NormedAddCommGroup R] [DecidableEq κ]
    {a : ℝ} {A : ι → Matrix m n R}
    (h : ∀ i, MatSmall a (A i)) (f : ι → κ) :
    MatSmall a (route f A) := by
  intro x y
  rw [route_apply]
  split_ifs
  · exact h _ _ _
  · simpa using Real.exp_nonneg a

end OAI.NumberTheory.Transcendence.MatrixApprox
end

-- === OAI.NumberTheory.Transcendence.Shared.TaylorSeries ===
section


/-!
# Taylor series (formal) of a holomorphic function

`OAI.NumberTheory.Transcendence.taylorSeries x f` is a `PowerSeries ℂ`, the series whose
evaluation at `z - x` is supposed to give `f z`. This is the same
convention as `HasFPowerSeriesAt`, in the case of scalar-valued functions
of one variable. This file establishes the connection with that Mathlib
API, and the basic algebra, differentiation, order, Cauchy bounds etc.
We provide e.g. `taylorSeries_mul` for multiplicativity on `AnalyticAt`
functions and also a bundled algebra morphism `taylorSeriesHom`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Filter PowerSeries Metric
open scoped Topology

/-- Taylor series at a point. Canonical interpretation for analytic functions. -/
def taylorSeries (x : ℂ) (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f x / n.factorial

variable {x : ℂ} {f g : ℂ → ℂ} {ι : Type*}

lemma coeff_taylorSeries (x f) (n : ℕ) :
    coeff n (taylorSeries x f) = iteratedDeriv n f x / n.factorial :=
  coeff_mk ..

@[simp] lemma constantCoeff_taylorSeries (x f) :
    constantCoeff (taylorSeries x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff, coeff_taylorSeries]
  simp

@[simp] lemma coeff_one_taylorSeries (x f) :
    coeff 1 (taylorSeries x f) = deriv f x := by
  simp [coeff_taylorSeries]

lemma iteratedDeriv_eq_factorial_mul_coeff_taylorSeries (n : ℕ) (f) (x) :
    iteratedDeriv n f x = n.factorial * coeff n (taylorSeries x f) := by
  rw [coeff_taylorSeries]
  field_simp [Nat.factorial_ne_zero]

lemma taylorSeries_congr (h : f =ᶠ[𝓝 x] g) : taylorSeries x f = taylorSeries x g := by
  ext
  rw [coeff_taylorSeries, coeff_taylorSeries, h.iteratedDeriv_eq]

@[simp] lemma taylorSeries_const (x c) :
    taylorSeries x (fun _ => c) = C c := by
  ext n
  cases n <;> simp [coeff_taylorSeries, coeff_C, iteratedDeriv_const]

@[simp] lemma taylorSeries_zero (x) : taylorSeries x 0 = 0 :=
  (taylorSeries_const x 0).trans (map_zero _)
@[simp] lemma taylorSeries_one (x) : taylorSeries x 1 = 1 :=
  (taylorSeries_const x 1).trans (map_one _)

@[simp] lemma taylorSeries_id (x) :
    taylorSeries x id = X + C x := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_id, map_add, coeff_X, coeff_C]
  match n with
  | 0 | 1 | _ + 2 => simp

@[simp] lemma taylorSeries_fun_id (x) :
    taylorSeries x (fun z => z) = X + C x := taylorSeries_id x

lemma taylorSeries_smul (x) (c : ℂ) (f) :
    taylorSeries x (c • f) = c • taylorSeries x f := by
  ext
  simp [coeff_taylorSeries, iteratedDeriv_const_smul_field, mul_div_assoc]

lemma taylorSeries_const_mul (x c f) :
    taylorSeries x (fun z => c * f z) = C c * taylorSeries x f := by
  rw [← smul_eq_C_mul]
  exact taylorSeries_smul ..

@[simp] lemma taylorSeries_neg (x f) :
    taylorSeries x (-f) = -taylorSeries x f := by simpa using taylorSeries_smul x (-1) f

lemma taylorSeries_add (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f + g) = taylorSeries x f + taylorSeries x g := by
  ext
  simp only [coeff_taylorSeries, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, map_add, add_div]

lemma taylorSeries_sub (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f - g) = taylorSeries x f - taylorSeries x g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, taylorSeries_add hf hg.neg, taylorSeries_neg]

@[simp] lemma taylorSeries_fun_sub_center (x) :
    taylorSeries x (fun z => z - x) = X := by
  change taylorSeries x (id - fun _ => x) = X
  rw [taylorSeries_sub analyticAt_id analyticAt_const, taylorSeries_id,
    taylorSeries_const, add_sub_cancel_right]

lemma taylorSeries_mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f * g) = taylorSeries x f * taylorSeries x g := by
  -- As in UpperHalfPlane.qExpansion_mul
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_taylorSeries, coeff_taylorSeries, Nat.cast_choose _
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  field_simp [Nat.factorial_ne_zero]

lemma taylorSeries_pow (hf : AnalyticAt ℂ f x) (n : ℕ) :
    taylorSeries x (f ^ n) = taylorSeries x f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, taylorSeries_mul (hf.pow n) hf, ih, pow_succ]

lemma taylorSeries_deriv (x f) :
    taylorSeries x (deriv f) = PowerSeries.derivative ℂ (taylorSeries x f) := by
  ext n
  rw [coeff_taylorSeries, coeff_derivative, coeff_taylorSeries, iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, ← Nat.cast_succ]
  field_simp

lemma taylorSeries_inv (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) :
    taylorSeries x f⁻¹ = (taylorSeries x f)⁻¹ := by
  apply left_inv_eq_right_inv _ (PowerSeries.mul_inv_cancel _ (by simpa))
  rw [← taylorSeries_mul (hf.inv hn) hf, ← taylorSeries_one x]
  refine taylorSeries_congr ?_
  filter_upwards [hf.continuousAt.eventually_ne hn] with _ h using inv_mul_cancel₀ h

lemma taylorSeries_div (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) :
    taylorSeries x (f / g) = taylorSeries x f * (taylorSeries x g)⁻¹ := by
  rw [div_eq_mul_inv, taylorSeries_mul hf (hg.inv hn), taylorSeries_inv hg hn]

lemma taylorSeries_prod {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∏ i ∈ s, f i) = ∏ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      taylorSeries_mul h.1 (s.analyticAt_prod h.2), ih h.2]

lemma taylorSeries_sum {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∑ i ∈ s, f i) = ∑ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      taylorSeries_add h.1 (s.analyticAt_sum h.2), ih h.2]


lemma taylorSeries_fun_add (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z + g z) = taylorSeries x f + taylorSeries x g :=
  taylorSeries_add hf hg

lemma taylorSeries_fun_mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z * g z) = taylorSeries x f * taylorSeries x g :=
  taylorSeries_mul hf hg

lemma taylorSeries_fun_pow (hf : AnalyticAt ℂ f x) (n : ℕ) :
    taylorSeries x (fun z => f z ^ n) = taylorSeries x f ^ n :=
  taylorSeries_pow hf n

lemma taylorSeries_fun_sub (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z - g z) = taylorSeries x f - taylorSeries x g :=
  taylorSeries_sub hf hg

lemma taylorSeries_fun_sum {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, taylorSeries x (f i) := by
  have hfun : (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := by
    funext z; simp [Finset.sum_apply]
  rw [hfun]
  exact taylorSeries_sum h

/-- Functions analytic at a point, as a subalgebra of the function space. -/
def analyticAtSubalgebra (x : ℂ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  add_mem' := AnalyticAt.add
  mul_mem' := AnalyticAt.mul
  algebraMap_mem' _ := analyticAt_const

@[simp] lemma mem_analyticAtSubalgebra : f ∈ analyticAtSubalgebra x ↔ AnalyticAt ℂ f x := .rfl

/-- Taylor series of a function analytic at a point. -/
def taylorSeriesHom (x : ℂ) : analyticAtSubalgebra x →ₐ[ℂ] PowerSeries ℂ where
  toFun f := taylorSeries x f
  map_one' := taylorSeries_one x
  map_zero' := taylorSeries_zero x
  map_mul' f g := taylorSeries_mul f.2 g.2
  map_add' f g := taylorSeries_add f.2 g.2
  commutes' r := taylorSeries_const x r

lemma taylorSeriesHom_apply (x f) : taylorSeriesHom x f = taylorSeries x f := rfl

lemma natCast_le_analyticOrderAt_iff_coeff_taylorSeries (hf : AnalyticAt ℂ f x) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f x ↔ ∀ i < n, coeff i (taylorSeries x f) = 0 := by
  simp [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf, coeff_taylorSeries,
    div_eq_zero_iff, Nat.factorial_ne_zero]

lemma order_taylorSeries (hf : AnalyticAt ℂ f x) :
    (taylorSeries x f).order = analyticOrderAt f x := by
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rw [natCast_le_analyticOrderAt_iff_coeff_taylorSeries hf]
  exact ⟨fun h i hi => coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le h), nat_le_order _ _⟩

lemma taylorSeries_eq_zero_iff (hf : AnalyticAt ℂ f x) :
    taylorSeries x f = 0 ↔ f =ᶠ[𝓝 x] 0 := by
  rw [← order_eq_top, order_taylorSeries hf, analyticOrderAt_eq_top]
  rfl

lemma taylorSeries_eq_iff (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x f = taylorSeries x g ↔ f =ᶠ[𝓝 x] g := by
  rw [← sub_eq_zero, ← taylorSeries_sub hf hg, taylorSeries_eq_zero_iff (hf.sub hg)]
  simp [EventuallyEq, sub_eq_zero]

variable {r C₀ : ℝ}

lemma norm_coeff_taylorSeries_le (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball x r))
    (hC : ∀ z ∈ sphere x r, ‖f z‖ ≤ C₀) (n : ℕ) :
    ‖coeff n (taylorSeries x f)‖ ≤ C₀ / r ^ n := by
  rw [coeff_taylorSeries, norm_div, Complex.norm_natCast, div_le_iff₀' (by positivity),
    ← mul_div_assoc]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hC

lemma hasSum_taylorSeries (hf : DifferentiableOn ℂ f (ball x r)) {z : ℂ} (hz : z ∈ ball x r) :
    HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  simpa [coeff_taylorSeries, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    using Complex.hasSum_taylorSeries_on_ball hf hz

open scoped NNReal ENNReal

variable {a : ℕ → ℂ}

/-- Holomorphy from a convergent scalar series on an open disk of positive radius. -/
lemma hasFPowerSeriesOnBall_of_hasSum {r : ℝ≥0} (hr : 0 < r)
    (h : ∀ z ∈ ball x (r : ℝ), HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) x r := by
  constructor
  · refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
    apply FormalMultilinearSeries.le_radius_of_summable
    have hs' : x + s ∈ ball x (r : ℝ) := by simpa [mem_ball, dist_eq_norm] using hs
    simpa [FormalMultilinearSeries.ofScalars_norm] using (h _ hs').summable.norm
  · positivity
  · intro y hy
    have hy' : x + y ∈ ball x (r : ℝ) := by
      simpa [eball_coe, mem_ball, dist_eq_norm] using hy
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, add_sub_cancel_left]
      using h _ hy'

lemma analyticOnNhd_ball_of_hasSum
    (h : ∀ z ∈ ball x r, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    AnalyticOnNhd ℂ f (ball x r) := by
  intro z hz
  have hr := pos_of_mem_ball hz
  lift r to ℝ≥0 using hr.le
  exact (hasFPowerSeriesOnBall_of_hasSum hr h).analyticOnNhd z (by rwa [eball_coe])

lemma eventually_hasSum_taylorSeries (hf : AnalyticAt ℂ f x) :
    ∀ᶠ z in 𝓝 x, HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  obtain ⟨r, hr, ha⟩ := nhds_basis_ball.eventually_iff.mp hf.eventually_analyticAt
  exact mem_of_superset (ball_mem_nhds _ hr) fun z hz =>
    hasSum_taylorSeries (AnalyticOnNhd.differentiableOn ha) hz

lemma hasFPowerSeriesAt_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) x := by
  obtain ⟨r, hr, h⟩ := nhds_basis_ball.eventually_iff.mp h
  lift r to ℝ≥0 using hr.le
  exact (hasFPowerSeriesOnBall_of_hasSum hr (fun _ hz => h hz)).hasFPowerSeriesAt

lemma hasFPowerSeriesAt_taylorSeries (hf : AnalyticAt ℂ f x) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ
      (fun n => coeff n (taylorSeries x f))) x :=
  hasFPowerSeriesAt_of_eventually_hasSum (eventually_hasSum_taylorSeries hf)

lemma coeff_taylorSeries_of_hasFPowerSeriesAt {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (h : HasFPowerSeriesAt f p x) (n : ℕ) :
    coeff n (taylorSeries x f) = p.coeff n := by
  rw [h.eq_formalMultilinearSeries (hasFPowerSeriesAt_taylorSeries h.analyticAt),
    FormalMultilinearSeries.coeff_ofScalars]

lemma analyticAt_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    AnalyticAt ℂ f x := (hasFPowerSeriesAt_of_eventually_hasSum h).analyticAt

lemma coeff_taylorSeries_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) (n : ℕ) :
    coeff n (taylorSeries x f) = a n := by
  rw [coeff_taylorSeries_of_hasFPowerSeriesAt (hasFPowerSeriesAt_of_eventually_hasSum h),
    FormalMultilinearSeries.coeff_ofScalars]

lemma eventually_hasSum_iff {p : PowerSeries ℂ} :
    (∀ᶠ z in 𝓝 x, HasSum (fun n => coeff n p * (z - x) ^ n) (f z)) ↔
      AnalyticAt ℂ f x ∧ taylorSeries x f = p := by
  constructor
  · exact fun h => ⟨analyticAt_of_eventually_hasSum h,
      PowerSeries.ext (coeff_taylorSeries_of_eventually_hasSum h)⟩
  · rintro ⟨hf, rfl⟩
    exact eventually_hasSum_taylorSeries hf

lemma taylorSeries_comp_const_add (x c f) :
    taylorSeries x (fun z => f (c + z)) = taylorSeries (c + x) f := by
  ext; rw [coeff_taylorSeries, coeff_taylorSeries, iteratedDeriv_comp_const_add]

lemma taylorSeries_comp_add_const (x c f) :
    taylorSeries x (fun z => f (z + c)) = taylorSeries (x + c) f := by
  ext; rw [coeff_taylorSeries, coeff_taylorSeries, iteratedDeriv_comp_add_const]

lemma taylorSeries_zero_polynomial (p : Polynomial ℂ) :
    taylorSeries 0 (fun z => p.eval z) = p := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp only [Polynomial.eval_add, Polynomial.coe_add]
    rw [taylorSeries_fun_add (AnalyticOnNhd.eval_polynomial p 0 trivial)
      (AnalyticOnNhd.eval_polynomial q 0 trivial), ip, iq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    rw [taylorSeries_const_mul, taylorSeries_fun_pow (f := fun z => z) analyticAt_id]
    simp

lemma taylorSeries_polynomial (x) (p : Polynomial ℂ) :
    taylorSeries x (fun z => p.eval z) = Polynomial.taylor x p := by
  rw [← taylorSeries_zero_polynomial]
  simp_rw [Polynomial.taylor_eval]
  simpa using (taylorSeries_comp_add_const 0 x (fun z => p.eval z)).symm

/-! ## Composition -/

private lemma split_center (hf : AnalyticAt ℂ f x) :
    ∃ h, AnalyticAt ℂ h x ∧ f =ᶠ[𝓝 x] (fun z => f x + (z - x) * h z) := by
  have ha : AnalyticAt ℂ (fun z => f z - f x) x := hf.sub analyticAt_const
  have ho : (1 : ℕ) ≤ analyticOrderAt (fun z => f z - f x) x := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
    simp
  obtain ⟨h, hh, eq⟩ := (natCast_le_analyticOrderAt ha).mp ho
  refine ⟨h, hh, ?_⟩
  simpa [EventuallyEq, sub_eq_iff_eq_add'] using eq

lemma taylorSeries_comp (hf : AnalyticAt ℂ f (g x)) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f ∘ g) =
      (taylorSeries (g x) f).subst (taylorSeries x g - C (g x)) := by
  let b := taylorSeries x g - C (g x)
  have b0 : constantCoeff b = 0 := by simp [b]
  have hb : HasSubst b := HasSubst.of_constantCoeff_zero b0
  change taylorSeries x (f ∘ g) = (taylorSeries (g x) f).subst b
  ext n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    obtain ⟨h, hh, he⟩ := split_center hf
    have e1 : taylorSeries (g x) f =
        C (f (g x)) + X * taylorSeries (g x) h := by
      have ha : AnalyticAt ℂ (fun z => z - g x) (g x) := analyticAt_id.sub analyticAt_const
      rw [taylorSeries_congr he, taylorSeries_fun_add analyticAt_const (ha.fun_mul hh),
        taylorSeries_const, taylorSeries_fun_mul ha hh, taylorSeries_fun_sub_center]
    have e2 : taylorSeries x (f ∘ g) =
        C (f (g x)) + b * taylorSeries x (h ∘ g) := by
      have ha : AnalyticAt ℂ (fun z => g z - g x) x := hg.sub analyticAt_const
      rw [taylorSeries_congr (he.comp_tendsto hg.continuousAt)]
      change taylorSeries x (fun z => _ + _ * (h ∘ g) z) = _
      rw [taylorSeries_fun_add analyticAt_const (ha.fun_mul (hh.comp hg)),
        taylorSeries_const, taylorSeries_fun_mul ha (hh.comp hg),
        taylorSeries_fun_sub hg analyticAt_const, taylorSeries_const]
    have e3 : ((taylorSeries (g x) f).subst b : PowerSeries ℂ) =
        C (f (g x)) + b * ((taylorSeries (g x) h).subst b : PowerSeries ℂ) := by
      rw [e1, subst_add hb, subst_mul hb, subst_C, subst_X hb]
      rfl
    rw [e2, e3, map_add, map_add, coeff_mul, coeff_mul]
    congr 1
    refine Finset.sum_congr rfl ?_
    rintro ⟨i, j⟩ hij
    have : i + j = n := by simpa using hij
    by_cases hi : i = 0
    · simp [hi, b0]
    · rw [ih j (by omega) hh]

lemma taylorSeries_comp_zero (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g x)
    (h : g x = 0) :
    taylorSeries x (f ∘ g) = (taylorSeries 0 f).subst (taylorSeries x g) := by
  rw [taylorSeries_comp (h.symm ▸ hf) hg, h, map_zero, sub_zero]

variable {R : Type*} [CommSemiring R] [Algebra R ℂ]

lemma taylorSeries_aeval_polynomial (hf : AnalyticAt ℂ f x) (p : Polynomial R) :
    taylorSeries x (fun z => Polynomial.aeval (f z) p) =
      Polynomial.aeval (taylorSeries x f) p := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (hf.aeval_polynomial p) (hf.aeval_polynomial q), ip, iq]
  | monomial n c =>
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X]
    rw [taylorSeries_const_mul, taylorSeries_fun_pow hf, PowerSeries.algebraMap_apply]

lemma taylorSeries_aeval_mvPolynomial {f : ℂ → ι → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (fun z => f z i) x) (p : MvPolynomial ι R) :
    taylorSeries x (fun z => MvPolynomial.aeval (f z) p) =
      MvPolynomial.aeval (fun i => taylorSeries x (fun z => f z i)) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [PowerSeries.algebraMap_apply]
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (.aeval_mvPolynomial hf p) (.aeval_mvPolynomial hf q), ip, iq]
  | mul_X p i ih =>
    simp_rw [map_mul, MvPolynomial.aeval_X]
    rw [taylorSeries_fun_mul (.aeval_mvPolynomial hf p) (hf i), ih]

end OAI.NumberTheory.Transcendence
end

-- === OAI.NumberTheory.Transcendence.Exponential.Probe.Numeric ===
section


/-
# Probe scales

Here `s` is arbitrarily large, `b` a budget parameter polynomial in `s` but
at least a huge power of `s`. We multiply `b^100` primes together for the
throughput radix, and add two much smaller batches for slack. The signal-label
vs payload calculation is close to an exact dimension match; we allow a
relative deficit of `s⁻³⁰`. In the saving encoding we allow only `s⁻³⁰` nats
of *total* padding, achieved since each per-prime overhead is exponentially
small in `s`.

All primes chosen at a given scale will be in `[exp(s), exp(2s)]`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Probe

open Filter
open Real (exp log)

/-- Prime input. -/
def Windows : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [NumberField E] (D : ℕ),
    ∃ᶠ s : ℕ in atTop, ∃ S : Finset Nat.Primes, s^D ≤ S.card ∧
      ∀ p ∈ S, log (p : ℕ) ∈ Set.Icc (s : ℝ) (2 * s) ∧ Nonempty (E →+* ℚ_[p])

namespace Board

def width (e : ℕ) : ℕ := 2 * e^2 + e + 1

theorem width_mono : Monotone width := fun _ _ h => by unfold width; gcongr

/-- Fixed thresholds on s. -/
structure Large (C s : ℕ) : Prop where
  abs : (10610 : ℝ) ≤ s
  coeff : 2*C ≤ s
  margin : (width C : ℝ) * 4 * C ≤ s * log 2
  room : ((s : ℝ)^C)^10610 ≤ exp s

theorem large (C : ℕ) : ∀ᶠ s in atTop, Large C s := by
  have t : Tendsto (fun s : ℕ => (s : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop 10610), eventually_ge_atTop (2*C),
    t.eventually (eventually_ge_atTop ((width C : ℝ) * 4 * C / log 2)),
    ((Real.tendsto_exp_div_pow_atTop (C*10610)).comp t).eventually (eventually_ge_atTop 1)]
    with s h1 h2 h3 h4
  change 10610 ≤ (s : ℝ) at h1
  have hs : 0 < (s : ℝ) := by linarith only [h1]
  refine ⟨h1,h2,(div_le_iff₀ (Real.log_pos (by norm_num))).mp h3,?_⟩
  rw [← pow_mul]
  exact (one_le_div (pow_pos hs _)).mp h4

/-- Internal numerical setup. Three prime batches: one of size b^100 for m,
two of size b^50 for the U and n increments. -/
structure Plan (B : Board) (C e d d' : ℕ) : Prop extends Model B C e d d', Large C B.s where
  row : B.r = 2 * B.b^10000
  col : B.c = B.b^500
  dvd : B.m ∣ B.n
  pay : log B.m ∈ Set.Icc ((B.b : ℝ)^100 * B.s) ((B.b : ℝ)^100 * (2 * B.s))
  rail : log B.U - log B.m ∈ Set.Icc ((B.b : ℝ)^50 * B.s) ((B.b : ℝ)^50 * (2 * B.s))
  last : log B.n - log B.U ∈ Set.Icc ((B.b : ℝ)^50 * B.s) ((B.b : ℝ)^50 * (2 * B.s))

abbrev Index (t : ℕ) :=
  (Fin (t^100) ⊕ Fin (t^50)) ⊕ Fin (t^50)

theorem card_index (t : ℕ) :
    (Nat.card (Index t) : ℝ) = (t : ℝ)^100 + (t : ℝ)^50 + (t : ℝ)^50 := by
  simp [Index, Nat.card_eq_fintype_card]

theorem card_index_le {t : ℕ} (ht : 3 ≤ (t : ℝ)) :
    (Nat.card (Index t) : ℝ) ≤ (t : ℝ)^101 := by
  have ht1 : 1 ≤ (t : ℝ) := by linarith
  rw [card_index, pow_succ (t : ℝ) 100]
  linarith [mul_le_mul_of_nonneg_left ht (pow_nonneg (Nat.cast_nonneg t) 100),
    pow_le_pow_right₀ ht1 (show 50 ≤ 100 by decide)]

namespace Plan

variable {B : Board} {C e d d' : ℕ} (P : B.Plan C e d d')
include P


theorem s1 : 1 ≤ (B.s : ℝ) := by linarith only [P.abs]
theorem s0 : 0 < (B.s : ℝ) := zero_lt_one.trans_le P.s1

theorem sbPow {k : ℕ} (hk : k ≤ 100000000) : (B.s : ℝ)^k ≤ (B.b : ℝ) :=
  (pow_le_pow_right₀ P.s1 hk).trans (by exact_mod_cast P.b_low)

theorem sb : (B.s : ℝ) ≤ (B.b : ℝ) := (pow_one (B.s : ℝ)).symm.trans_le (P.sbPow (by decide))

theorem sb6 : 6 * (B.s : ℝ) ≤ (B.b : ℝ) := calc
  _ ≤ (B.s : ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [P.abs]) P.s0.le
  _ ≤ (B.b : ℝ) := P.sbPow (by decide)

theorem b1 : 1 ≤ (B.b : ℝ) := P.s1.trans P.sb
theorem b2 : 2 ≤ (B.b : ℝ) := by linarith only [P.abs, P.sb]
theorem b0 : 0 < (B.b : ℝ) := zero_lt_one.trans_le P.b1

theorem bmono {i j : ℕ} (h : i ≤ j) : (B.b : ℝ)^i ≤ (B.b : ℝ)^j := pow_le_pow_right₀ P.b1 h

theorem bExp : (B.b : ℝ)^10610 ≤ exp (B.s : ℝ) :=
  (pow_le_pow_left₀ P.b0.le (show (B.b : ℝ) ≤ (B.s : ℝ)^C by exact_mod_cast P.b_high) 10610).trans P.room

/- ### Modulus sizes -/

theorem pay_low : (B.b : ℝ)^100 ≤ log B.m :=
  (le_mul_of_one_le_right (by positivity) P.s1).trans P.pay.1

theorem pay_pos : 0 < log B.m := (pow_pos P.b0 _).trans_le P.pay_low

theorem rail_low : (B.b : ℝ)^50 ≤ log B.U - log B.m :=
  (le_mul_of_one_le_right (by positivity) P.s1).trans P.rail.1

theorem last_low : (B.b : ℝ)^50 ≤ log B.n - log B.U :=
  (le_mul_of_one_le_right (by positivity) P.s1).trans P.last.1

theorem mu : log B.m < log B.U := sub_pos.mp ((pow_pos P.b0 _).trans_le P.rail_low)

theorem un : log B.U < log B.n := sub_pos.mp ((pow_pos P.b0 _).trans_le P.last_low)

theorem n_low : (B.b : ℝ)^100 ≤ log B.n := P.pay_low.trans (P.mu.trans P.un).le

theorem n_pos : 0 < log B.n := P.pay_pos.trans (P.mu.trans P.un)

theorem nHigh : log B.n ≤ (B.b : ℝ)^101 := calc
  _ ≤ (B.b : ℝ)^100 * (6 * (B.s : ℝ)) := by
    have h : (B.b : ℝ)^50 * (2 * (B.s : ℝ)) ≤ (B.b : ℝ)^100 * (2 * (B.s : ℝ)) :=
      mul_le_mul_of_nonneg_right (P.bmono (by decide)) (by positivity)
    linarith only [P.pay.2, P.rail.2, P.last.2, h]
  _ ≤ _ := by rw [pow_succ (B.b : ℝ) 100]; gcongr; exact P.sb6

theorem gap : log B.n - log B.m ≤ (B.b : ℝ)^60 := calc
  _ ≤ (B.b : ℝ)^50 * (4 * (B.s : ℝ)) := by linarith only [P.rail.2, P.last.2]
  _ ≤ (B.b : ℝ)^51 := by rw [pow_succ (B.b : ℝ) 50]; gcongr; linarith only [P.s1, P.sb6]
  _ ≤ _ := P.bmono (by decide)

theorem double : log B.n ≤ 2 * log B.m := by
  linarith only [P.gap, P.bmono (show 60 ≤ 100 by decide), P.pay_low]

/-- Close fit: per enlarged dimension of multiplicity d'. -/
theorem scalar :
    d' * log B.n ≤ d * log B.m * (1 + ((B.s : ℝ)^30)⁻¹) := by
  have hd : (d : ℝ) ≤ d' := by exact_mod_cast P.d_le
  have hd1 : ((d' : ℝ)-d) * (B.s : ℝ)^100 ≤ d := by
    rw [← Nat.cast_sub P.d_le]; exact_mod_cast P.d_gap
  have hs : (B.s : ℝ)^30 * 4 ≤ (B.s : ℝ)^100 := calc
    _ ≤ (B.s : ℝ)^31 := by rw [pow_succ (B.s : ℝ) 30]; gcongr; linarith only [P.abs]
    _ ≤ _ := pow_le_pow_right₀ P.s1 (by decide)
  have a : ((d' : ℝ)-d) * ((B.s : ℝ)^30*4) * log B.n ≤ d * (2 * log B.m) :=
    mul_le_mul ((mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hd)).trans hd1)
      P.double P.n_pos.le (by positivity)
  have g : (log B.n - log B.m) * (B.s : ℝ)^30 * 2 ≤ log B.m := calc
    _ ≤ (B.b : ℝ)^60 * (B.b : ℝ) * (B.b : ℝ) := by
      exact mul_le_mul (mul_le_mul P.gap (P.sbPow (by decide)) (pow_nonneg P.s0.le _)
        (pow_nonneg P.b0.le _)) P.b2 (by norm_num)
        (mul_nonneg (pow_nonneg P.b0.le _) P.b0.le)
    _ = (B.b : ℝ)^62 := by ring
    _ ≤ _ := (P.bmono (by decide)).trans P.pay_low
  rw [mul_add, mul_one, ← div_eq_mul_inv, ← sub_le_iff_le_add']
  apply (le_div_iff₀ (pow_pos P.s0 _)).mpr
  linarith only [a, mul_le_mul_of_nonneg_left g (Nat.cast_nonneg d)]

/- ### Counting payload -/


theorem width_room : (e+1) * d' ≤ Nat.card B.W := by
  rw [P.card_W]
  have he : 1 ≤ e^2 := one_le_pow₀ P.e_pos
  exact Nat.mul_le_mul_right _ (by omega)

theorem d_room : d ≤ B.b := calc
  _ ≤ (e+1) * d' := P.d_le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos e))
  _ ≤ _ := P.width_room.trans P.width

theorem I_room (i : B.Island) : Nat.card (B.I i) ≤ B.b := by
  apply le_trans _ (P.width_room.trans P.width)
  cases i with
  | none => rw [P.card_A]; exact Nat.mul_le_mul_left _ P.d_le
  | some i => rw [P.card_B]; exact Nat.mul_le_mul (Nat.le_succ _) P.d_le

omit P in
theorem cells_eq : (Nat.card B.Cell : ℝ) = B.r * (B.c : ℝ) := by
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.cast_mul]

omit P in
theorem cells_ge : 1 ≤ (Nat.card B.Cell : ℝ) :=
  Nat.one_le_cast.mpr Nat.card_pos

theorem cells_le : (Nat.card B.Cell : ℝ) ≤ (B.b : ℝ)^10501 := by
  rw [cells_eq, P.row, P.col]
  push_cast
  rw [mul_assoc, ← pow_add, pow_succ' (B.b : ℝ) 10500]
  exact mul_le_mul_of_nonneg_right P.b2 (pow_nonneg P.b0.le _)

theorem card_args :
    (Nat.card B.Ia : ℝ) + Nat.card B.Ib =
      (Nat.card B.Cell : ℝ) * (width e * (d : ℝ)) := by
  rw [Nat.card_prod, Nat.card_sigma]
  simp_rw [Nat.card_prod, P.card_A, P.card_B]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, P.ib_eq, width]
  push_cast
  ring

omit P in
theorem args_ge :
    (Nat.card B.Cell : ℝ) ≤ (Nat.card B.Ia : ℝ) + Nat.card B.Ib := by
  apply le_trans _ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  conv_rhs => rw [Nat.card_prod, Nat.cast_mul]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr Nat.card_pos)

theorem args_le :
    (Nat.card B.Ia : ℝ) + Nat.card B.Ib ≤ (B.b : ℝ)^10503 := by
  have hw : width e * d ≤ B.b + B.b := by
    unfold width
    rw [add_mul, one_mul]
    refine Nat.add_le_add ?_ P.d_room
    apply le_trans _ P.width
    rw [P.card_W]
    exact Nat.mul_le_mul_left _ P.d_le
  have hw' : width e * (d : ℝ) ≤ (B.b : ℝ) + (B.b : ℝ) := by exact_mod_cast hw
  have hh : (B.b : ℝ) + (B.b : ℝ) ≤ (B.b : ℝ)^2 := by rw [← two_mul, sq]; exact mul_le_mul_of_nonneg_right P.b2 P.b0.le
  rw [P.card_args, show 10503 = 10501 + 2 from rfl, pow_add]
  exact mul_le_mul P.cells_le (hw'.trans hh) (by positivity) (pow_nonneg P.b0.le _)

omit P in
theorem pay_eq :
    B.N = ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * log B.m := by
  rw [N, payloadA, payloadB, logCard_fun, logCard_fun, logCard_fin, add_mul]

theorem total_ge : (Nat.card B.Cell : ℝ) * (B.b : ℝ)^100 ≤ B.N := by
  rw [pay_eq]
  exact mul_le_mul args_ge P.pay_low (pow_nonneg P.b0.le _) (by positivity)

theorem total_pos : 0 < B.N :=
  (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (pow_pos P.b0 _)).trans_le P.total_ge

theorem total_s : (B.s : ℝ)^100000000 ≤ B.N :=
  (P.sbPow le_rfl).trans (calc
    _ ≤ (B.b : ℝ)^100 := le_self_pow₀ P.b1 (by decide)
    _ ≤ _ := (le_mul_of_one_le_left (pow_nonneg P.b0.le _) cells_ge).trans P.total_ge)

theorem total_le : B.N ≤ (B.b : ℝ)^10610 := calc
  _ ≤ (B.b : ℝ)^10503 * (B.b : ℝ)^101 := by
    rw [pay_eq]
    exact mul_le_mul P.args_le ((P.mu.trans P.un).le.trans P.nHigh) P.pay_pos.le
      (pow_nonneg P.b0.le _)
  _ ≤ _ := by rw [← pow_add]; exact P.bmono (by decide)

theorem log_total : log B.N ≤ log B.n / (B.s : ℝ)^30 := by
  apply (le_div_iff₀ (pow_pos P.s0 _)).mpr
  calc
    _ ≤ 10610 * log (B.b : ℝ) * (B.s : ℝ)^30 := by
      have h := Real.log_le_log P.total_pos P.total_le
      rw [Real.log_pow, Nat.cast_ofNat] at h
      exact mul_le_mul_of_nonneg_right h (pow_nonneg P.s0.le _)
    _ ≤ (B.b : ℝ)*(B.b : ℝ)*(B.b : ℝ) :=
      mul_le_mul (mul_le_mul (P.abs.trans P.sb) (Real.log_le_self P.b0.le)
        (Real.log_nonneg P.b1) P.b0.le) (P.sbPow (by decide)) (pow_nonneg P.s0.le _)
        (mul_nonneg P.b0.le P.b0.le)
    _ = (B.b : ℝ)^3 := by ring
    _ ≤ _ := (P.bmono (by decide)).trans P.n_low

/- ### Tiny headroom costs -/

theorem tiny {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : (B.b : ℝ)^50 ≤ log y - log x) {k : ℕ} (hk : k ≤ 100000000) :
    ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * x / y ≤ ((B.s : ℝ)^k)⁻¹ := by
  rw [← one_div, div_le_div_iff₀ hy (pow_pos P.s0 _), one_mul, mul_right_comm]
  apply (le_div_iff₀ hx).mp
  calc
    _ ≤ (B.b : ℝ)^10503 * (B.b : ℝ) :=
      mul_le_mul P.args_le (P.sbPow hk) (pow_nonneg P.s0.le _) (pow_nonneg P.b0.le _)
    _ ≤ exp (B.s : ℝ) := by rw [← pow_succ]; exact (P.bmono (by decide)).trans P.bExp
    _ ≤ _ := by
      rw [← Real.le_log_iff_exp_le (div_pos hy hx), Real.log_div hy.ne' hx.ne']
      exact P.sb.trans ((le_self_pow₀ P.b1 (by decide)).trans h)

/-- Signal space pays for all reads, up to a small relative loss. -/
theorem sig_le : logCard B.Sig ≤ B.N * (1 + ((B.s : ℝ)^30)⁻¹) := by
  rw [logCard_fun, logCard_prod, logCard_fun, logCard_fun, logCard_zmod,
    ← add_mul, pay_eq, P.card_args]
  have h : Nat.card B.W + Nat.card B.M ≤ width e * d' := by
    rw [P.card_W, P.card_M, width, add_mul _ 1, one_mul]
    exact Nat.add_le_add_left P.d_le _
  calc
    _ ≤ (Nat.card B.Cell : ℝ) * (width e * (d' : ℝ) * log B.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast h) P.n_pos.le)
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [mul_assoc] using P.scalar

theorem follows :
    (Nat.card B.Cell : ℝ) * ((Nat.card B.M + ((e*d' : ℕ) : ℝ)) * log B.n) ≤
      B.payloadA + B.N / (B.s : ℝ)^30 := by
  have room : B.payloadA ≤ B.N :=
    le_add_of_nonneg_right (logCard_nonneg B.PayloadB)
  rw [P.card_M, Nat.cast_mul]
  calc
    _ ≤ (Nat.card B.Cell : ℝ) * (((e:ℝ)+1) * d' * log B.n) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ P.n_pos.le
      rw [add_mul, one_mul, add_comm]
      gcongr
      exact P.d_le
    _ ≤ B.payloadA * (1 + ((B.s : ℝ)^30)⁻¹) := by
      have ha : B.payloadA = (Nat.card B.Cell : ℝ) * (((e:ℝ)+1) * d) * log B.m := by
        rw [payloadA, logCard_fun, Nat.card_prod, P.card_A, logCard_fin]
        push_cast
        rfl
      rw [ha]
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [mul_assoc] using P.scalar
    _ ≤ _ := by
      rw [mul_add, mul_one, ← div_eq_mul_inv]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right room (pow_nonneg P.s0.le _))

theorem valid : B.Valid := by
  have hn : 0 < (B.n : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm : 0 < (B.m : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hu : 0 < (B.U : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm2 : 1 < (B.m : ℝ) :=
    (Real.log_lt_log_iff zero_lt_one hm).mp (Real.log_one.trans_lt P.pay_pos)
  exact {
    s_low := by exact_mod_cast (show 2 ≤ (B.s : ℝ) by linarith only [P.abs])
    b_low := P.b_low
    L_eq := P.L_eq
    r_eq := P.row
    c_eq := P.col
    stride_low := P.stride_low
    stride_high := P.stride_high
    ib_le := P.ib_eq.trans_le ((Nat.mul_le_mul_left _ P.e_le).trans P.coeff)
    n_low := P.n_low
    n_high := P.nHigh
    m_dvd := P.dvd
    m_low := by change 1 < B.m; exact_mod_cast hm2
    m_lt_U := Nat.cast_lt.mp ((Real.log_lt_log_iff hm hu).mp P.mu)
    U_lt_n := Nat.cast_lt.mp ((Real.log_lt_log_iff hu hn).mp P.un)
    m_gap := P.gap
    U_gap := P.last_low
    m_U_gap := P.rail_low
    card_W := P.width
    card_M := P.card_M.trans_le P.d_room
    card_I := P.I_room
    T_le := P.T_le
    N_pos := P.total_pos
    N_s := P.total_s
    N_low := by
      rw [← cells_eq]
      exact le_trans (mul_le_mul_of_nonneg_left (P.bmono (by decide)) (Nat.cast_nonneg _))
        P.total_ge
    N_high := P.total_le
    log_N := P.log_total
    logCard_sig := by rw [zpow_neg, zpow_ofNat]; exact P.sig_le
    U_tiny := by rw [zpow_neg, zpow_ofNat]; exact P.tiny hu hn P.last_low (by decide)
    m_tiny := by rw [zpow_neg, zpow_ofNat]; exact P.tiny hm hu P.rail_low (by decide)
    log_U := P.un.le.trans P.double
  }

/- ### Charging encoding costs -/

theorem Cpos : 0 < (C : ℝ) := Nat.cast_pos.mpr (P.e_pos.trans_le P.e_le)

theorem saving_rate :
    (width e : ℝ) * (2*(B.s : ℝ)) ≤ ((C : ℝ)⁻¹ / 2 * log 2) * (B.s : ℝ)^2 := by
  have ht : width e * 4 * (C : ℝ) ≤ (B.s : ℝ) * log 2 := by
    apply le_trans _ P.margin
    gcongr
    exact width_mono P.e_le
  apply le_of_mul_le_mul_right _ (show 0 < 2 * (C : ℝ) from mul_pos (by norm_num) P.Cpos)
  calc
    _ = (width e : ℝ) * 4 * C * (B.s : ℝ) := by ring
    _ ≤ (B.s : ℝ) * log 2 * (B.s : ℝ) := mul_le_mul_of_nonneg_right ht P.s0.le
    _ = 1 * log 2 * (B.s : ℝ)^2 := by ring
    _ = _ := by rw [← inv_mul_cancel₀ P.Cpos.ne']; ring

theorem saving :
    B.N / (B.s : ℝ)^2 ≤ (Nat.card B.Cell : ℝ) *
      ((Nat.card (Index B.b) * (Nat.card B.M : ℝ)) * ((C : ℝ)⁻¹ / 2) * log 2) := by
  have hc : (B.b : ℝ)^100 ≤ Nat.card (Index B.b) := by
    rw [card_index]
    exact (le_add_of_nonneg_right (pow_nonneg P.b0.le _)).trans
      (le_add_of_nonneg_right (pow_nonneg P.b0.le _))
  let r := (Nat.card (Index B.b) : ℝ)
  have hl : log B.m ≤ r * (2*(B.s : ℝ)) :=
    P.pay.2.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [pay_eq, P.card_args, P.card_M]
  apply (div_le_iff₀ (pow_pos P.s0 _)).mpr
  calc
    _ ≤ (Nat.card B.Cell : ℝ) * (width e * (d : ℝ)) * (r * (2*(B.s : ℝ))) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = (Nat.card B.Cell : ℝ) * (r*d) * (width e * (2*(B.s : ℝ))) := by ring
    _ ≤ (Nat.card B.Cell : ℝ) * (r*d) * (((C : ℝ)⁻¹ / 2 * log 2) * (B.s : ℝ)^2) :=
      mul_le_mul_of_nonneg_left P.saving_rate (by unfold r; positivity)
    _ = _ := by unfold r; ring

omit P in
theorem charge {a a' c c' u u' v v' z z' : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (ha' : a ≤ a') (hc' : c ≤ c') (hu' : u ≤ u') (hv' : v ≤ v') (hz' : z ≤ z') :
    a * (c * (u*v)) * z ≤ a' * (c' * (u'*v')) * z' := by
  have := ha.trans ha'
  have := hc.trans hc'
  have := hu.trans hu'
  have := hv.trans hv'
  gcongr

theorem pad_capacity :
    (Nat.card B.Cell : ℝ) * ((Nat.card (Index B.b) : ℝ) * (Nat.card B.M * 2)) * (B.s : ℝ)^30 ≤ exp (B.s : ℝ) := by
  have hc := card_index_le ((show 3 ≤ (B.s : ℝ) by linarith only [P.abs]).trans P.sb)
  calc
    _ ≤ (B.b : ℝ)^10501 * ((B.b : ℝ)^101 * ((B.b : ℝ)*(B.b : ℝ))) * (B.b : ℝ) := by
      have ht : (Nat.card B.M : ℝ) ≤ (B.b : ℝ) := by exact_mod_cast (P.card_M.trans_le P.d_room)
      exact charge (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (by norm_num) (pow_nonneg P.s0.le _) P.cells_le hc ht P.b2 (P.sbPow (by decide))
    _ = (B.b : ℝ)^10605 := by ring
    _ ≤ _ := (P.bmono (by decide)).trans P.bExp

theorem budget {p : Index B.b → Nat.Primes} (hp : ∀ i, (B.s : ℝ) ≤ log (p i : ℕ)) :
    B.Budget p C (e*d') := by
  have hlow i := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (p i).2.pos)).mp (hp i)
  refine {
    valid := P.valid
    even_cells := by
      rw [Nat.card_prod, Nat.card_fin, P.row, mul_assoc]
      exact even_two_mul _
    prime_low := fun i => by
      have hL : (B.L : ℝ) ≤ (B.b : ℝ) := by exact_mod_cast (P.L_eq.trans_le P.b_low)
      have hb : 1 < (B.b : ℝ) := (by norm_num : (1:ℝ)<2).trans_le P.b2
      have h : (B.b : ℝ) < (B.b : ℝ)^10610 := by
        simpa only [pow_one] using pow_lt_pow_right₀ hb (show 1 < 10610 by decide)
      exact_mod_cast (max_le P.b2 hL).trans_lt (h.trans_le (P.bExp.trans (hlow i)))
    width := by
      rw [P.card_M]
      apply le_trans _ P.width_room
      rw [add_mul, one_mul]
      exact Nat.add_le_add_left P.d_le _
    padding := ?_
    follower := P.follows
    saving := P.saving
    cover := by
      rw [div_eq_mul_inv, ← mul_inv_rev]
      exact (inv_le_inv₀ P.s0 (mul_pos (by norm_num) P.Cpos)).mpr (by exact_mod_cast P.coeff)
  }
  calc
    _ ≤ (Nat.card B.Cell : ℝ) * (∑ _ : Index B.b, Nat.card B.M * (2 / exp (B.s : ℝ))) := by
      gcongr with i
      exact hlow i
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      simp only [← mul_div_assoc]
      rw [zpow_neg, zpow_ofNat, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos P.s0 _), one_mul]
      exact P.pad_capacity

end Plan

/- ### Allocating from batches of primes -/

theorem batch {s : ℝ} {k : ℕ} (p : Fin k → Nat.Primes)
    (h : ∀ i, log (p i : ℕ) ∈ Set.Icc s (2*s)) :
    0 < ∏ i, (p i : ℕ) ∧ log (∏ i, (p i : ℕ) : ℕ) ∈ Set.Icc (k*s) (k*(2*s)) := by
  refine ⟨Finset.prod_pos (fun i _ => (p i).2.pos), ?_⟩
  rw [Nat.cast_prod, Real.log_prod (fun i _ => (Nat.cast_pos.mpr (p i).2.pos).ne')]
  constructor
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)

-- `B.expand` preserves large formal powers of symbolic bases definitionally;
-- raise the closed-eval threshold locally as base may be inspected second
-- (there is no large closed-power evaluation here).
theorem allocate {B : Board} {C e d d' : ℕ}
    (hL : Large C B.s) (h : B.Model C e d d') (p : Index B.b → Nat.Primes)
    (hp : ∀ i, log (p i : ℕ) ∈ Set.Icc (B.s : ℝ) (2*B.s)) :
    ∃ K : Kit, K.n = ∏ i, (p i : ℕ) ∧ (B.expand K).Budget p C (e*d') := by
  let m := ∏ i, (p (.inl (.inl i)) : ℕ)
  let x := ∏ i, (p (.inl (.inr i)) : ℕ)
  let y := ∏ i, (p (.inr i) : ℕ)
  obtain ⟨hm,hpm⟩ := batch (fun i => p (.inl (.inl i))) (fun _ => hp _)
  obtain ⟨hx,hpx⟩ := batch (fun i => p (.inl (.inr i))) (fun _ => hp _)
  obtain ⟨hy,hpy⟩ := batch (fun i => p (.inr i)) (fun _ => hp _)
  have hu : 0 < m*x := Nat.mul_pos hm hx
  rw [Nat.cast_pow] at hpm hpx hpy
  have hb := NeZero.pos B.b
  let K : Kit := {
    n := m*x*y
    m := m
    U := m*x
    r := 2 * B.b^10000
    c := B.b^500
    nz_n := ⟨(Nat.mul_pos hu hy).ne'⟩
    nz_m := ⟨hm.ne'⟩
    nz_U := ⟨hu.ne'⟩
    nz_r := ⟨(Nat.mul_pos (by decide) (pow_pos hb _)).ne'⟩
    nz_c := ⟨(pow_pos hb _).ne'⟩
  }
  have plan : (B.expand K).Plan C e d d' := {
    toModel := { h with }
    toLarge := hL
    row := rfl
    col := rfl
    dvd := dvd_mul_of_dvd_left (dvd_mul_right m x) y
    pay := hpm
    rail := by
      change log (m*x : ℕ) - log m ∈ _
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hm).ne' (Nat.cast_pos.mpr hx).ne',
        add_sub_cancel_left]
      exact hpx
    last := by
      change log (m*x*y : ℕ) - log (m*x : ℕ) ∈ _
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hu).ne' (Nat.cast_pos.mpr hy).ne',
        add_sub_cancel_left]
      exact hpy
  }
  refine ⟨K, ?_, plan.budget (p := p) (fun i => (hp i).1)⟩
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]

end Board

theorem Supply.assemblyStep (primes : Windows) : Supply := by
  intro E _ C
  refine ((primes E (C*101)).and_eventually (Board.large C)).mono ?_
  rintro s ⟨⟨S,hS,hp⟩,hL⟩ B hs e d d' hm
  subst s
  let I := Board.Index B.b
  have hb : 3 ≤ (B.b : ℝ) := by
    have hs3 : 3 ≤ B.s := by exact_mod_cast ((by norm_num : (3:ℝ) ≤ 10610).trans hL.abs)
    exact_mod_cast hs3.trans ((Nat.le_self_pow (by decide) _).trans hm.b_low)
  have hcard : Nat.card I ≤ B.b ^ 101 := by exact_mod_cast Board.card_index_le hb
  have hr : Fintype.card I ≤ Fintype.card S := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [pow_mul] at hS
    exact hcard.trans ((Nat.pow_le_pow_left hm.b_high _).trans hS)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hr
  let p i := (f i).1
  obtain ⟨K,hK⟩ := Board.allocate hL hm p (fun i => (hp _ (f i).2).1)
  exact ⟨I,inferInstance,p,K, Subtype.val_injective.comp f.injective, fun i => hp _ (f i).2, hK⟩

end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Probe.Primes ===
section


/-
# The sparse prime input

Unlike the divisor-prime sweep we don't need a dense set of split primes;
just infinitely many sufficiently populated windows. Here is an elementary
way using polynomial values. Take a monic minimal polynomial of
an integral primitive element.
Its large primes of support are all suitable, by Hensel. Its values on the
positive integers are eventually positive, injective and of polynomial
growth, forcing some divergence at the primes via Euler products.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Probe.PrimeArgument

open Polynomial Filter
open Real (exp log)

section PolynomialValues

/-- Supported values growing slower than some power. -/
theorem values (F : ℤ[X]) (hm : F.Monic) (hd : 0 < F.natDegree) :
    ∃ (d k : ℕ) (m : ℕ → ℕ), 0 < d ∧ Function.Injective m ∧ ∀ n,
      0 < m n ∧ m n ≤ (n+k)^d ∧ (m n : ℤ) = F.eval ↑(n+k) := by
  let P := F.map (Int.castRingHom ℝ)
  have hl : P.leadingCoeff = 1 := hm.map _
  have hpd : 0 < P.natDegree := by unfold P; rwa [hm.natDegree_map]
  have hder : 0 < (derivative P).leadingCoeff := by
    rw [leadingCoeff_derivative, hl, one_mul]
    exact Nat.cast_pos.mpr hpd
  have hp : ∀ᶠ x in atTop, 0 < P.eval x :=
    P.isEquivalent_atTop_lead.eventually_pos ((eventually_gt_atTop 0).mono fun x hx =>
      mul_pos (hl.symm ▸ zero_lt_one) (pow_pos hx _))
  have hdp : ∀ᶠ x in atTop, 0 < (derivative P).eval x :=
    (derivative P).isEquivalent_atTop_lead.eventually_pos ((eventually_gt_atTop 0).mono fun x hx =>
      mul_pos hder (pow_pos hx _))
  let d := P.natDegree + 1
  have hbound : ∀ᶠ x in atTop, P.eval x ≤ x^d := by
    have ht := P.div_tendsto_atTop_zero_of_degree_lt (X^d) (by
      rw [degree_X_pow]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)))
    filter_upwards [eventually_gt_atTop 0, ht.eventually (ge_mem_nhds zero_lt_one)] with x hx hu
    simpa [div_le_iff₀ (pow_pos hx d)] using hu
  obtain ⟨z,hz⟩ := eventually_atTop.mp (hp.and (hdp.and hbound))
  have hmono : StrictMonoOn (fun x => P.eval x) (Set.Ici z) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) P.continuous.continuousOn
    intro x hx
    rw [P.deriv]
    exact (hz x (interior_subset hx)).2.1
  obtain ⟨k,hk⟩ := exists_nat_gt z
  have hn (n : ℕ) : z ≤ ((n+k : ℕ) : ℝ) :=
    hk.le.trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  have ht (n : ℕ) :
      ((F.eval ↑(n+k : ℕ) : ℤ) : ℝ) = P.eval ↑(n+k : ℕ) :=
    (eval_natCast_map (Int.castRingHom ℝ) F _).symm
  let m n := (F.eval ↑(n+k : ℕ)).toNat
  have hme n : (m n : ℤ) = F.eval ↑(n+k : ℕ) :=
    Int.toNat_of_nonneg (Int.cast_nonneg_iff (R := ℝ) |>.mp (by rw [ht]; exact (hz _ (hn n)).1.le))
  have hmP n : (m n : ℝ) = P.eval ↑(n+k : ℕ) := by rw [← ht, ← hme, Int.cast_natCast]
  refine ⟨d,k,m,Nat.succ_pos _,?_,?_⟩
  · intro i j e
    have h : ((i+k : ℕ) : ℝ) = ((j+k : ℕ) : ℝ) :=
      hmono.injOn (hn i) (hn j) (by rw [← hmP, ← hmP, e])
    exact Nat.add_right_cancel (Nat.cast_injective h)
  · intro n
    rw [← Nat.cast_pos (α := ℝ), ← Nat.cast_le (α := ℝ), hmP, Nat.cast_pow]
    exact ⟨(hz _ (hn n)).1, (hz _ (hn n)).2.2, hme n⟩

end PolynomialValues

section Support

open IntermediateField

variable (E : Type*) [Field E] [NumberField E]

theorem generator : ∃ x : E, IsIntegral ℤ x ∧ ℚ⟮x⟯ = ⊤ := by
  obtain ⟨y,hy⟩ := Field.exists_primitive_element ℚ E
  have hai : IsAlgebraic ℤ y := (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr
    (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨a,ha,hx⟩ := hai.exists_integral_multiple
  refine ⟨a • y, hx, top_unique ?_⟩
  rw [← hy, adjoin_simple_le_iff]
  let K := ℚ⟮a • y⟯
  have h := K.div_mem (mem_adjoin_simple_self _ _) (K.intCast_mem a)
  rw [zsmul_eq_mul, mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr ha)] at h
  exact h

/-- All large prime divisors of values of one polynomial are good. -/
theorem support :
    ∃ (F : ℤ[X]) (B : ℕ), F.Monic ∧ 0 < F.natDegree ∧
      ∀ (p : ℕ) [Fact p.Prime], B < p → ∀ t, (p : ℤ) ∣ F.eval t → Nonempty (E →+* ℚ_[p]) := by
  obtain ⟨x,hx,hE⟩ := generator E
  let F := minpoly ℤ x
  let G := derivative F
  have hd : 0 < F.natDegree := minpoly.natDegree_pos hx
  have hmap : minpoly ℚ x = F.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  have hcop : IsCoprime (F.map (algebraMap ℤ ℚ)) (G.map (algebraMap ℤ ℚ)) := by
    rw [← derivative_map, ← hmap]
    exact Algebra.IsSeparable.isSeparable ℚ x
  have hnz : F.resultant G ≠ 0 := by
    intro h
    apply resultant_ne_zero _ _ hcop
    have hi : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
    rw [resultant_map_map, natDegree_map_eq_of_injective hi,
      natDegree_map_eq_of_injective hi, h, map_zero]
  refine ⟨F,(F.resultant G).natAbs, minpoly.monic hx, hd, ?_⟩
  intro p _ hp t ht
  have ht' : ¬ (p : ℤ) ∣ G.eval t := by
    obtain ⟨a,b,-,-,h⟩ := exists_mul_add_mul_eq_C_resultant F G le_rfl le_rfl (Or.inl hd.ne')
    intro hg
    have hh := congrArg (eval t) h
    rw [eval_add, eval_mul, eval_mul, eval_C] at hh
    have hr : (p : ℤ) ∣ F.resultant G := by
      rw [← hh]
      exact dvd_add (dvd_mul_of_dvd_left ht _) (dvd_mul_of_dvd_left hg _)
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hnz)
      (Int.natAbs_dvd_natAbs.mpr hr))
  let u := algebraMap ℤ ℤ_[p] t
  have hh : ‖aeval u F‖ < ‖aeval u (derivative F)‖ ^ 2 := by
    have hu (H : ℤ[X]) : aeval u H = ↑(H.eval t) := eval₂_at_apply (algebraMap ℤ ℤ_[p]) t
    rw [hu, hu]
    exact ((PadicInt.norm_int_lt_one_iff_dvd _).mpr ht).trans_le (one_le_pow₀
      (le_of_not_gt (mt (PadicInt.norm_int_lt_one_iff_dvd _).mp ht')))
  obtain ⟨z,hz,-⟩ := hensels_lemma hh
  have hz' : aeval (algebraMap ℤ_[p] ℚ_[p] z) (minpoly ℚ x) = 0 := by
    rw [hmap, aeval_map_algebraMap, aeval_algebraMap_apply, hz, map_zero]
  let ψ : AdjoinRoot (minpoly ℚ x) →+* ℚ_[p] :=
    AdjoinRoot.lift (algebraMap ℚ ℚ_[p]) _ hz'
  have hadj : Nonempty (ℚ⟮x⟯ →+* ℚ_[p]) :=
    ⟨ψ.comp (adjoinRootEquivAdjoin ℚ (Algebra.IsIntegral.isIntegral x)).symm.toRingEquiv.toRingHom⟩
  rw [hE] at hadj
  exact ⟨hadj.some.comp topEquiv.symm.toRingEquiv.toRingHom⟩

end Support

section Euler

def weight (d : ℕ) : ℕ →* ℝ where
  toFun n := (n : ℝ)^(-(d : ℝ)⁻¹)
  map_one' := by simp
  map_mul' m n := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]

theorem weight_nn (d n : ℕ) : 0 ≤ weight d n := Real.rpow_nonneg (Nat.cast_nonneg _) _

variable {d : ℕ}

theorem weight_anti (d : ℕ) {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    weight d y ≤ weight d x :=
  Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hxy)
    (neg_nonpos.mpr (by positivity))

theorem weight_lt (hd : 0 < d) {p : ℕ} (hp : 1 < p) : weight d p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp) (neg_lt_zero.mpr (by positivity))

theorem factor_le (hd : 0 < d) {p : ℕ} (hp : p.Prime) :
    (1 - weight d p)⁻¹ ≤ exp (weight d p / (1 - weight d 2)) := by
  have hpos := sub_pos.mpr (weight_lt hd hp.one_lt)
  calc
    _ = weight d p / (1 - weight d p) + 1 := by
      rw [← one_div, div_add_one hpos.ne', add_sub_cancel]
    _ ≤ weight d p / (1 - weight d 2) + 1 := by
      gcongr
      · exact weight_nn ..
      · exact sub_pos.mpr (weight_lt hd (by decide))
      · exact weight_anti _ (by decide) hp.two_le
    _ ≤ _ := Real.add_one_le_exp _

/-- A sequence of supported values forces unbounded prime subsums. -/
theorem mass (hd : 0 < d) (k : ℕ) (m : ℕ → ℕ) (hm : Function.Injective m)
    (hm' : ∀ n, 0 < m n ∧ m n ≤ (n+k)^d) (C : ℝ) :
    ∃ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ ∃ n, p ∣ m n) ∧ C < ∑ p ∈ T, weight d p := by
  by_contra! H
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff k).mp
  apply summable_of_sum_le (c := exp (C / (1 - weight d 2))) (fun _ => by positivity)
  intro U
  let T := U.biUnion (fun n => (m n).primeFactors)
  have ht : ∀ p ∈ T, p.Prime ∧ ∃ n, p ∣ m n := by
    intro p hp
    obtain ⟨n,-,hn⟩ := Finset.mem_biUnion.mp hp
    exact ⟨(Nat.mem_primeFactors.mp hn).1, n, (Nat.mem_primeFactors.mp hn).2.1⟩
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := weight d) (fun {p} hp => by
      rw [Real.norm_of_nonneg (weight_nn ..)]
      exact weight_lt hd hp.one_lt) T).2
  rw [Finset.filter_true_of_mem (fun p hp => (ht p hp).1)] at hs
  have hf (n : U) : m n ∈ Nat.factoredNumbers T := by
    refine Nat.mem_factoredNumbers.mpr ⟨(hm' n).1.ne', fun p hp => ?_⟩
    exact Finset.mem_biUnion.mpr ⟨n, n.2, List.mem_toFinset.mpr hp⟩
  let e : U ↪ Nat.factoredNumbers T :=
    ⟨fun n => ⟨m n, hf n⟩, fun _ _ h => Subtype.ext (hm (congrArg Subtype.val h))⟩
  calc
    _ ≤ ∑ n ∈ U, weight d (m n) := by
      refine Finset.sum_le_sum fun n _ => le_trans ?_ (weight_anti d (hm' n).1 (hm' n).2)
      change _ ≤ ((((n+k)^d : ℕ) : ℝ)) ^ (-(d : ℝ)⁻¹)
      rw [Real.rpow_neg (by positivity), Nat.cast_pow,
        Real.pow_rpow_inv_natCast (by positivity) hd.ne']
    _ ≤ ∏ p ∈ T, (1 - weight d p)⁻¹ := by
      have h := sum_le_hasSum (U.attach.map e) (fun _ _ => weight_nn ..) hs
      rw [Finset.sum_map] at h
      rwa [← Finset.sum_attach]
    _ ≤ ∏ p ∈ T, exp (weight d p / (1 - weight d 2)) :=
      Finset.prod_le_prod
        (fun p hp => inv_nonneg.mpr (sub_nonneg.mpr (weight_lt hd (ht p hp).1.one_lt).le))
        (fun p hp => factor_le hd (ht p hp).1)
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Finset.sum_div, Real.exp_le_exp]
      exact div_le_div_of_nonneg_right (H T ht)
        (sub_nonneg.mpr (weight_lt hd (by decide)).le)

end Euler

theorem windows : Windows := by
  intro E _ D
  obtain ⟨F,B,hm,hdF,hgood⟩ := support E
  obtain ⟨d,k,m,hd,hi,hvals⟩ := values F hm hdF
  apply frequently_atTop.mpr
  intro N
  let a (s : ℕ) := (s : ℝ)^D * exp (-(d : ℝ)⁻¹ * (s : ℝ))
  have ha : Summable a := Real.summable_pow_mul_exp_neg_nat_mul D (by positivity)
  obtain ⟨L,hL⟩ := exists_nat_gt (max (B : ℝ) (exp ((N+1 : ℕ) : ℝ)))
  obtain ⟨T,hT,hlarge⟩ := mass hd k m hi (fun n => ⟨(hvals n).1, (hvals n).2.1⟩)
    ((∑' s, a s) + ∑ p ∈ Finset.range L, weight d p)
  let U := T.filter (L ≤ ·)
  have hu : ∑' s, a s < ∑ p ∈ U, weight d p := by
    by_contra! h
    apply hlarge.not_ge
    rw [← Finset.sum_filter_add_sum_filter_not T (L ≤ ·)]
    refine add_le_add h (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => weight_nn ..))
    intro p hp
    exact Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hp).2)
  let bin (p : ℕ) := ⌊log p⌋₊
  have hwin : ∑ s ∈ U.image bin, a s <
      ∑ s ∈ U.image bin, ∑ p ∈ U with bin p = s, weight d p := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ hp => Finset.mem_image_of_mem bin hp)]
    exact (ha.sum_le_tsum _ (by intro s _; unfold a; positivity)).trans_lt hu
  obtain ⟨s,hs,hf⟩ := Finset.exists_lt_of_sum_lt hwin
  have hslo : N+1 ≤ s := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hp,hpL⟩ := Finset.mem_filter.mp hp
    apply Nat.le_floor
    rw [Real.le_log_iff_exp_le (Nat.cast_pos.mpr (hT p hp).1.pos)]
    exact (le_max_right ..).trans (hL.le.trans (Nat.cast_le.mpr hpL))
  have hs1 : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  let V := U.filter (fun p => bin p = s)
  have hVT {p} (hp : p ∈ V) : p ∈ T :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hlog {p} (hp : p ∈ V) : log p ∈ Set.Icc (s : ℝ) (2*s) := by
    have e : ⌊log p⌋₊ = s := (Finset.mem_filter.mp hp).2
    constructor
    · rw [← e]
      exact Nat.floor_le (Real.log_nonneg (by exact_mod_cast (hT p (hVT hp)).1.one_lt.le))
    · have h := Nat.lt_floor_add_one (log p)
      rw [e] at h
      linarith only [h,hs1]
  have hv : s^D ≤ V.card := by
    have hw : a s ≤ ∑ _p ∈ V, exp (-(d : ℝ)⁻¹ * s) := by
      apply hf.le.trans
      refine Finset.sum_le_sum fun p hp => ?_
      change (p : ℝ)^(-(d : ℝ)⁻¹) ≤ _
      rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (hT p (hVT hp)).1.pos), Real.exp_le_exp,
        mul_comm]
      exact mul_le_mul_of_nonpos_left (hlog hp).1 (neg_nonpos.mpr (by positivity))
    unfold a at hw
    rw [Finset.sum_const, nsmul_eq_mul, mul_le_mul_iff_left₀ (Real.exp_pos _)] at hw
    exact_mod_cast hw
  let e : V ↪ Nat.Primes := ⟨fun p => ⟨p,(hT p (hVT p.2)).1⟩, fun _ _ h =>
    Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)⟩
  refine ⟨s, by omega, V.attach.map e, by simpa using hv, ?_⟩
  rintro p hp
  obtain ⟨p,-,rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨-,n,hn⟩ := hT p (hVT p.2)
  have hBp : B < p :=
    (Nat.cast_lt.mp ((le_max_left ..).trans_lt hL)).trans_le
      (Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).2
  refine ⟨hlog p.2, hgood (e p) hBp ((n+k : ℕ) : ℤ) ?_⟩
  rw [← (hvals n).2.2]
  exact Int.natCast_dvd_natCast.mpr hn

end OAI.NumberTheory.Transcendence.Exponential.Probe.PrimeArgument

namespace OAI.NumberTheory.Transcendence.Exponential.Probe

theorem Windows.assemblyStep : Windows := PrimeArgument.windows

end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end
-- === OAI.NumberTheory.Transcendence.MatrixApprox.Taylor ===
section


/-
# Low rank movement of an analytic matrix

For a matrix analytic on a large disc with a rank `r` factorization of
its derivative (even given just on the germ), a Taylor truncation at order
`N` approximates its movement from 0 to 1 by a rank at most `r * N` matrix.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix PowerSeries Metric Filter
open scoped Topology
open Real (exp log)

variable {R a : ℝ}

theorem taylor_error_one (hR : 2 ≤ R) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball 0 R)) (hb : ∀ z ∈ sphere 0 R, ‖f z‖ ≤ exp a) (N : ℕ) :
    ‖f 1 - f 0 - ∑ k : Fin N, coeff (k.val + 1) (taylorSeries 0 f)‖ ≤
      exp (a - N * log R) := by
  have hR0 : 0 < R := by linarith
  have h : (1 : ℂ) ∈ ball 0 R := by simp; linarith
  have hs := hasSum_taylorSeries hf.differentiableOn h
  simp only [sub_zero, one_pow, mul_one] at hs
  have ht := (hasSum_nat_add_iff' (N + 1)).mpr hs
  rw [Finset.sum_range_succ', coeff_zero_eq_constantCoeff, constantCoeff_taylorSeries,
      ← Fin.sum_univ_eq_sum_range, add_comm _ (f 0), ← sub_sub] at ht
  have hg : HasSum (fun n => exp a / R^N / 2 * (1 / 2)^n) (exp (a - N * log R)) := by
    convert! (hasSum_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)).mul_left
      (exp a / R^N / 2) using 1
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hR0]
    ring
  refine ht.norm_le_of_bounded hg fun n =>
    (norm_coeff_taylorSeries_le hR0 hf hb _).trans ?_
  rw [pow_add, pow_succ, mul_comm (R^n), ← div_div, ← div_div, one_div, inv_pow,
      ← div_eq_mul_inv]
  gcongr

variable {m n q : Type*} [Fintype n] [Fintype q]

theorem lowRank_taylor {K : Type*} [Field K] [CharZero K]
    {F : Matrix m n K⟦X⟧}
    (G : Matrix m q K⟦X⟧) (H : Matrix q n K⟦X⟧)
    (h : ∀ i j, PowerSeries.derivative K (F i j) = (G * H) i j) (N : ℕ) :
    LowRank (Fintype.card q * (N : ℝ))
      (Matrix.of (fun i j => ∑ k : Fin N, coeff (k.val + 1) (F i j))) := by
  let A : Matrix m (q × Fin N) K := Matrix.of fun i l =>
    ∑ k : Fin N, coeff k.val (G i l.1 * X ^ l.2.val) / (k.val + 1 : K)
  let B : Matrix (q × Fin N) n K := Matrix.of fun l j => coeff l.2.val (H l.1 j)
  suffices A * B = Matrix.of (fun i j => ∑ k : Fin N, coeff (k.val + 1) (F i j)) by
    rw [← this]
    simpa using LowRank.mul A B
  ext i j
  simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rewrite [div_eq_iff (by exact_mod_cast Nat.succ_ne_zero k.val), ← coeff_derivative, h,
      Matrix.mul_apply, map_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (coeff_mul_jet N k (G i a) (H a j)).symm

theorem near_of_deriv {F : ℂ → Matrix m n ℂ}
    (hR : 2 ≤ R) (hf : ∀ i j, DiffContOnCl ℂ (fun z => F z i j) (ball 0 R))
    (hb : ∀ z ∈ sphere 0 R, MatSmall a (F z))
    {G : ℂ → Matrix m q ℂ} {H : ℂ → Matrix q n ℂ}
    (hG : ∀ i j, AnalyticAt ℂ (fun z => G z i j) 0)
    (hH : ∀ i j, AnalyticAt ℂ (fun z => H z i j) 0)
    (hd : ∀ i j, deriv (fun z => F z i j) =ᶠ[𝓝 0] fun z => (G z * H z) i j) (N : ℕ) :
    Near (Fintype.card q * (N : ℝ)) (a - N * log R) (F 1) (F 0) := by
  refine ⟨_, lowRank_taylor
    (F := Matrix.of fun i j => taylorSeries 0 (fun z => F z i j))
    (Matrix.of fun i j => taylorSeries 0 (fun z => G z i j))
    (Matrix.of fun i j => taylorSeries 0 (fun z => H z i j)) ?_ N,
    fun i j => taylor_error_one hR (hf i j) (fun z hz => hb z hz i j) N⟩
  intro i j
  rw [Matrix.of_apply, ← taylorSeries_deriv, taylorSeries_congr (hd i j)]
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [taylorSeries_fun_sum (f := fun k z => G z i k * H z k j)
    (fun k _ => (hG i k).mul (hH k j))]
  exact Finset.sum_congr rfl fun k _ => taylorSeries_fun_mul (hG i k) (hH k j)

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end
-- === OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse ===
section




/-
# Hasse derivatives of multivariate polynomials

General-purpose API for Taylor expansion in several variables over an
arbitrary commutative semiring. Includes the multi-index binomial coefficients
`Finsupp.choose`.

* `MvPolynomial.hasseSeries`: universal expansion `p ↦ p(X + Y)`.
* `MvPolynomial.hasse k`: the `Y^k` coefficient, as a linear map. Explicit
  formulas `hasse_monomial`, `coeff_hasse`, `hasse_mul`, `hasse_hasse`.
* `MvPolynomial.eval₂Hom_add_vars`: Taylor expansion at arbitrary values in
  a commutative semiring.
* `MvPolynomial.translate`: translation of variables by a constant vector;
  coefficients via Hasse derivatives.
-/

section
noncomputable section

variable {σ : Type*}

namespace Finsupp

/-- Induct on multi-indices one coordinate increment at a time. -/
theorem induction_add_single_one {motive : (σ →₀ ℕ) → Prop}
    (n : σ →₀ ℕ) (zero : motive 0)
    (add_single : ∀ n i, motive n → motive (n + single i 1)) : motive n := by
  induction n using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i m n _ hm ih =>
    clear hm
    induction m with
    | zero => simpa
    | succ m hm =>
      rw [single_add, ← add_assoc]
      exact add_single _ _ hm

/-- The product of the coordinatewise binomial coefficients.
In particular, zero unless `k ≤ n`. -/
def choose (n k : σ →₀ ℕ) : ℕ := k.prod fun i => (n i).choose

variable (n k : σ →₀ ℕ)

theorem choose_of_support_subset {s : Finset σ} (h : k.support ⊆ s) :
    n.choose k = ∏ i ∈ s, (n i).choose (k i) :=
  k.prod_of_support_subset h _ fun _ _ => Nat.choose_zero_right _

theorem choose_fintype [Fintype σ] : n.choose k = ∏ i, (n i).choose (k i) :=
  choose_of_support_subset _ _ (Finset.subset_univ _)

@[simp] theorem choose_zero_right : n.choose 0 = 1 := by simp [choose]
@[simp] theorem choose_self : n.choose n = 1 := by simp [choose, prod]

theorem choose_single (i : σ) (m : ℕ) : n.choose (single i m) = (n i).choose m := by
  rw [choose_of_support_subset _ _ support_single_subset]
  simp

variable {n k}

theorem choose_ne_zero_iff : n.choose k ≠ 0 ↔ k ≤ n := by
  simp only [choose, prod, Finset.prod_ne_zero_iff, mem_support_iff, Nat.choose_ne_zero_iff]
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases hi : k i = 0
  · simp [hi]
  exact h i hi

@[simp] theorem choose_eq_zero_iff : n.choose k = 0 ↔ ¬ k ≤ n :=
  not_ne_iff.symm.trans (not_congr choose_ne_zero_iff)

theorem choose_symm (h : k ≤ n) : n.choose (n - k) = n.choose k := by
  rw [choose_of_support_subset _ _ support_tsub, choose_of_support_subset _ _ (support_mono h)]
  exact Finset.prod_congr rfl fun i _ => (tsub_apply n k i) ▸ Nat.choose_symm (h i)

theorem choose_symm_add : (n + k).choose n = (n + k).choose k := by
  rw [← choose_symm (show k ≤ n + k from le_add_self), add_tsub_cancel_right]

theorem choose_mul {s : σ →₀ ℕ} (hs : s ≤ k) :
    n.choose k * k.choose s = n.choose s * (n - s).choose (k - s) := by
  rw [choose_of_support_subset _ _ (Finset.Subset.refl k.support),
    choose_of_support_subset k _ (support_mono hs), choose_of_support_subset n _ (support_mono hs),
    choose_of_support_subset _ _ support_tsub, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tsub_apply, tsub_apply, Nat.choose_mul (hs i)]

variable (n k)

theorem choose_le_two_pow : n.choose k ≤ 2 ^ n.degree := by
  by_cases h : k ≤ n
  · rw [degree_apply, ← Finset.prod_pow_eq_pow_sum, choose_of_support_subset _ _ (support_mono h)]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun _ _ => Nat.choose_le_two_pow _ _
  simp [choose_eq_zero_iff.mpr h]

theorem choose_add_single (i : σ) :
    (n + single i 1).choose k =
      n.choose k + (if k i = 0 then 0 else n.choose (k - single i 1)) := by
  classical
  let s := insert i k.support
  have hi : i ∈ s := Finset.mem_insert_self ..
  have hk : k.support ⊆ s := Finset.subset_insert ..
  rw [choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ (support_tsub.trans hk), ← s.mul_prod_erase _ hi]
  rw [show ∏ x ∈ s.erase i, ((n + single i 1 : σ →₀ ℕ) x).choose (k x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    show ∏ x ∈ s.erase i, (n x).choose ((k - single i 1 : σ →₀ ℕ) x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    add_apply, tsub_apply, single_eq_same]
  split_ifs with h
  · simp [h]
  rw [Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero h), add_mul, add_comm]

end Finsupp

namespace MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)

/-- `hasseSeries p` is `p(X + Y)` as a polynomial in `Y` with coefficients
polynomials in `X`. -/
def hasseSeries : MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
  aeval fun i => C (X i) + X i

@[simp] theorem hasseSeries_C (a : R) :
    hasseSeries (C a : MvPolynomial σ R) = C (C a) := aeval_C ..

@[simp] theorem hasseSeries_X (i : σ) :
    hasseSeries (X i : MvPolynomial σ R) = C (X i) + X i := aeval_X ..

/-- The multivariate Hasse derivative indexed by `k`. -/
def hasse (k : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ((lcoeff (MvPolynomial σ R) k).restrictScalars R).comp hasseSeries.toLinearMap

@[simp] theorem coeff_hasseSeries : coeff k (hasseSeries p) = hasse k p := rfl

@[simp] theorem mem_support_hasseSeries :
    k ∈ (hasseSeries p).support ↔ hasse k p ≠ 0 := mem_support_iff


theorem hasse_C [DecidableEq σ] (a : R) :
    hasse k (C a) = if k = 0 then C a else 0 := by
  simp only [← coeff_hasseSeries, hasseSeries_C, coeff_C, eq_comm]

theorem hasse_X_mul (i : σ) :
    hasse k (X i * p) =
      X i * hasse k p + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  classical
  rw [← coeff_hasseSeries, map_mul, hasseSeries_X, add_mul, coeff_add_apply, coeff_C_mul_apply, coeff_X_mul_apply]
  simp only [coeff_hasseSeries, Finsupp.mem_support_iff, Ne, ite_not]

theorem hasse_mul_X (i : σ) :
    hasse k (p * X i) =
      hasse k p * X i + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  rw [mul_comm, hasse_X_mul, mul_comm]

theorem hasse_monomial (a : R) :
    hasse k (monomial n a) = monomial (n - k) (n.choose k * a) := by
  classical
  induction n using Finsupp.induction_add_single_one generalizing k with
  | zero =>
    rw [← C_apply, hasse_C]
    split_ifs with h
    · simp [h]
    · rw [Finsupp.choose_eq_zero_iff.mpr (by simpa), Nat.cast_zero, zero_mul, map_zero]
  | add_single n i ih =>
    rw [monomial_add_single, pow_one, hasse_mul_X, ih, ih, Finsupp.choose_add_single,
      Nat.cast_add, add_mul, map_add]
    congr 1
    · by_cases h : k ≤ n
      · rw [← tsub_add_eq_add_tsub h, monomial_add_single, pow_one]
      · simp [Finsupp.choose_eq_zero_iff.mpr h]
    · split_ifs with h
      · simp
      rw [tsub_tsub_eq_add_tsub_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]

theorem hasse_monomial_eq_zero {k n : σ →₀ ℕ} (h : ¬ k ≤ n) (a : R) :
    hasse k (monomial n a) = 0 := by simp [hasse_monomial, Finsupp.choose_eq_zero_iff.mpr h]

theorem coeff_hasse :
    coeff n (hasse k p) = (n + k).choose k * coeff (n + k) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [coeff_monomial_apply]
    by_cases h : k ≤ m
    · rw [hasse_monomial, coeff_monomial_apply]
      simp only [tsub_eq_iff_eq_add_of_le h]
      split_ifs with hm
      · rw [hm]
      · rw [mul_zero]
    have hm : m ≠ n + k := by rintro rfl; exact h le_add_self
    rw [if_neg hm, hasse_monomial_eq_zero h, coeff_zero_apply, mul_zero]
  | add p q hp hq =>
    rw [map_add, coeff_add_apply, hp, hq, coeff_add_apply, mul_add]

@[simp] theorem constantCoeff_hasse : constantCoeff (hasse k p) = coeff k p := by
  simp [constantCoeff_eq, coeff_hasse]

@[simp] theorem hasse_zero_apply : hasse 0 p = p := by ext; simp [coeff_hasse]

theorem hasse_zero : hasse 0 = (LinearMap.id : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :=
  LinearMap.ext hasse_zero_apply

theorem hasse_hasse :
    hasse k (hasse n p) = (k + n).choose n • hasse (k + n) p := by
  ext i
  change coeff i (hasse k (hasse n p)) = coeff i ((k + n).choose n • hasse (k + n) p)
  rw [coeff_hasse, coeff_hasse, coeff_smul_apply, coeff_hasse, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
    ← Nat.cast_mul, ← Nat.cast_mul, add_assoc, mul_comm ((k + n).choose n),
    Finsupp.choose_mul le_add_self, ← add_assoc, add_tsub_cancel_right, add_tsub_cancel_right,
    mul_comm ((i + k).choose k)]

theorem hasse_comm : hasse k (hasse n p) = hasse n (hasse k p) := by
  rw [hasse_hasse, hasse_hasse, add_comm k n, Finsupp.choose_symm_add]

theorem hasse_map (f : R →+* S) :
    hasse k (map f p) = map f (hasse k p) := by
  ext; simp [coeff_hasse, coeff_map_apply]

theorem hasseSeries_map (f : R →+* S) :
    hasseSeries (map f p) = map (map f) (hasseSeries p) := by
  ext1 i
  change coeff i (hasseSeries (map f p)) = coeff i (map (map f) (hasseSeries p))
  rw [coeff_hasseSeries, hasse_map, coeff_map_apply, coeff_hasseSeries]

section Support
variable {k n p}

theorem mem_support_of_mem_support_hasse (h : n ∈ (hasse k p).support) :
    n + k ∈ p.support := by
  rw [mem_support_iff] at h
  change coeff n (hasse k p) ≠ 0 at h
  rw [coeff_hasse] at h
  exact mem_support_iff.mpr (right_ne_zero_of_mul h)

theorem exists_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : ∃ n ∈ p.support, k ≤ n := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  exact ⟨_, mem_support_of_mem_support_hasse hn, le_add_self⟩

theorem degree_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : k.degree ≤ p.totalDegree := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  calc
    k.degree ≤ (n + k).degree := by rw [map_add]; exact le_add_self
    _ ≤ _ := le_totalDegree (mem_support_of_mem_support_hasse hn)

theorem hasse_eq_zero_of_lt (h : p.totalDegree < k.degree) : hasse k p = 0 := by
  by_contra hp
  exact h.not_ge (degree_le_of_hasse_ne_zero hp)

variable (k p)

theorem totalDegree_hasse_le :
    (hasse k p).totalDegree ≤ p.totalDegree - k.degree := by
  refine Finset.sup_le fun n hn => Nat.le_sub_of_add_le ?_
  change n.degree + _ ≤ _
  rw [← map_add]
  exact le_totalDegree (mem_support_of_mem_support_hasse hn)

theorem degreeOf_hasse_le (i : σ) :
    degreeOf i (hasse k p) ≤ degreeOf i p - k i :=
  degreeOf_le_iff.mpr fun _ h => Nat.le_sub_of_add_le
    (degreeOf_le_iff.mp le_rfl _ (mem_support_of_mem_support_hasse h))

theorem support_subset_support_hasseSeries : p.support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k p ≠ 0 at hk
  rw [← constantCoeff_hasse] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])

@[simp] theorem totalDegree_hasseSeries : (hasseSeries p).totalDegree = p.totalDegree := by
  refine le_antisymm (Finset.sup_le fun k hk =>
    degree_le_of_hasse_ne_zero ((mem_support_hasseSeries k p).mp hk)) ?_
  exact Finset.sup_mono (support_subset_support_hasseSeries p)

end Support

section Taylor

theorem eval₂Hom_hasseSeries (f : R →+* S) (a b : σ → S) :
    eval₂Hom (eval₂Hom f a) b (hasseSeries p) = eval₂Hom f (a + b) p := by
  have : (eval₂Hom (eval₂Hom f a) b).comp hasseSeries.toRingHom =
      eval₂Hom f (a + b) := by ext : 2 <;> simp
  exact RingHom.congr_fun this p

/-- Multivariate Taylor formula. -/
theorem eval₂Hom_add_vars (f : R →+* S) (a b : σ → S) :
    eval₂Hom f (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval₂Hom f a (hasse k p) * k.prod fun i n => b i ^ n := by
  rw [← eval₂Hom_hasseSeries]
  conv_lhs => rw [(hasseSeries p).as_sum, map_sum]
  simp only [eval₂Hom_monomial, coeff_hasseSeries]

theorem eval_add_vars (a b : σ → R) :
    eval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (RingHom.id R) a b

theorem aeval_add_vars [Algebra R S] (a b : σ → S) :
    aeval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, aeval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (algebraMap R S) a b

theorem bind₁_add {τ : Type*} (a b : σ → MvPolynomial τ R) :
    bind₁ (a + b) p =
      ∑ k ∈ (hasseSeries p).support, bind₁ a (hasse k p) * k.prod fun i n => b i ^ n :=
  aeval_add_vars p a b

theorem bind₁_X_add (b : σ → MvPolynomial σ R) :
    bind₁ (X + b) p =
      ∑ k ∈ (hasseSeries p).support, hasse k p * k.prod fun i n => b i ^ n := by
  rw [bind₁_add, bind₁_X_left]; rfl

end Taylor

section Translate

/-- Translate the variables by a constant vector. -/
def translate (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i) + X i

variable (a b : σ → R)

@[simp] theorem translate_X (i : σ) : translate a (X i) = C (a i) + X i :=
  bind₁_X_right ..

@[simp] theorem translate_C (c : R) : translate a (C c) = C c := bind₁_C_right ..

@[simp] theorem translate_zero :
    translate (0 : σ → R) = AlgHom.id R _ := by ext; simp

theorem translate_add : translate (a + b) = (translate a).comp (translate b) := by
  ext; simp [add_left_comm, add_assoc]

theorem translate_translate : translate a (translate b p) = translate (a + b) p := by
  rw [translate_add]; rfl

theorem eval₂Hom_translate (f : R →+* S) (b : σ → S) :
    eval₂Hom f b (translate a p) = eval₂Hom f (f ∘ a + b) p := by
  rw [translate, eval₂Hom_bind₁]
  simp
  rfl

theorem eval_translate : eval b (translate a p) = eval (a + b) p :=
  eval₂Hom_translate p a (RingHom.id R) b

theorem map_translate (f : R →+* S) :
    map f (translate a p) = translate (f ∘ a) (map f p) := by
  simp [translate, map_bind₁, Function.comp]

theorem translate_eq_map_eval : translate a p = map (eval a) (hasseSeries p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem coeff_translate : coeff k (translate a p) = eval a (hasse k p) := by
  rw [translate_eq_map_eval, coeff_map_apply, coeff_hasseSeries]

@[simp] theorem constantCoeff_translate : constantCoeff (translate a p) = eval a p := by
  rw [constantCoeff_eq]
  change coeff 0 (translate a p) = eval a p
  rw [coeff_translate, hasse_zero_apply]

theorem hasse_translate : hasse k (translate a p) = translate a (hasse k p) := by
  ext n
  change coeff n (hasse k (translate a p)) = coeff n (translate a (hasse k p))
  rw [coeff_hasse, coeff_translate, coeff_translate, hasse_hasse, map_nsmul, nsmul_eq_mul]

theorem translate_eq_sum : translate a p =
    ∑ k ∈ (hasseSeries p).support, (k.prod fun i n => a i ^ n) • hasse k p := by
  rw [translate, show (fun i => C (a i) + X i) = ((C ∘ a) + X) by rfl]
  rw [add_comm, bind₁_X_add]
  exact Finset.sum_congr rfl fun k _ => by
    simp only [smul_eq_C_mul, Finsupp.prod, map_prod, map_pow, Function.comp_apply]
    exact mul_comm ..

theorem coeff_translate_monomial (c : R) :
    coeff k (translate a (monomial n c)) =
      (n.choose k * c) * (n - k).prod fun i j => a i ^ j := by
  rw [coeff_translate, hasse_monomial, eval_monomial]

theorem support_translate_subset : (translate a p).support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k (translate a p) ≠ 0 at hk
  rw [coeff_translate] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])

theorem totalDegree_translate_le : (translate a p).totalDegree ≤ p.totalDegree :=
  (Finset.sup_mono (support_translate_subset p a)).trans_eq (totalDegree_hasseSeries p)

end Translate

end MvPolynomial
end
end
end
-- === OAI.NumberTheory.Transcendence.Shared.PolyAction.Triangular ===
section


/-
# Translation and triangularity

Binomial formula for translation matrices on monomials; top-degree
block depends only on the linear part.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial

variable {σ τ R : Type*} [Fintype σ] [CommSemiring R] {d : ℕ}

section shift
variable [DecidableEq σ]

lemma bind₁_affine_shift (b : σ → R) : bind₁ (affine 1 b) = translate b := by
  ext i
  simp [affine, Matrix.one_apply, add_comm]

lemma coeff_monoEval_affine_shift (b : σ → R) (m n : σ →₀ ℕ) :
    coeff n (monoEval m (affine 1 b)) = (m.choose n : R) * monoEval (m - n) b := by
  rw [← bind₁_monomial_one, bind₁_affine_shift, coeff_translate, hasse_monomial,
    mul_one, eval_monomial]
  rfl

lemma coeff_monoEval_affine_shift_prod (b : σ → R) (m n : σ →₀ ℕ) :
    coeff n (monoEval m (affine 1 b)) =
      ∏ i, (((m i).choose (n i) : R) * b i ^ (m i - n i)) := by
  rw [coeff_monoEval_affine_shift, monoEval_prod, Finsupp.choose_fintype, Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  simp [Finsupp.tsub_apply]

lemma affMat_shift_apply (b : σ → R) (m n : Mon σ d) :
    affMat d 1 b m n = (m.val.choose n.val : R) * monoEval (m.val - n.val) b :=
  coeff_monoEval_affine_shift ..

@[simp] lemma affMat_shift_diag (b : σ → R) (m : Mon σ d) :
    affMat d 1 b m m = 1 := by
  simp [affMat_shift_apply]

lemma affMat_shift_eq_zero (b : σ → R) {m n : Mon σ d} (h : ¬ n.val ≤ m.val) :
    affMat d 1 b m n = 0 := by
  rw [affMat_shift_apply, Finsupp.choose_eq_zero_iff.mpr h, Nat.cast_zero, zero_mul]

lemma affMat_shift_of_degree_le (b : σ → R) {m n : Mon σ d}
    (h : m.val.degree ≤ n.val.degree) :
    affMat d 1 b m n = if m = n then 1 else 0 := by
  split_ifs with hmn
  · subst n; rw [affMat_shift_diag]
  apply affMat_shift_eq_zero
  intro hn
  obtain ⟨z, hz⟩ := exists_add_of_le hn
  rw [hz, map_add] at h
  have hz0 := (Finsupp.degree_eq_zero_iff z).mp (show z.degree = 0 by omega)
  rw [hz0, add_zero] at hz
  exact hmn (Mon.ext hz)

end shift

variable [Fintype τ]

lemma affMat_of_degree_le (M : Matrix τ σ R) (b : τ → R) {m : Mon τ d} {n : Mon σ d}
    (h : m.val.degree ≤ n.val.degree) :
    affMat d M b m n = affMat d M 0 m n := by
  classical
  have hmul := affMat_mul d 1 b M 0
  rw [Matrix.one_mul, Matrix.mulVec_zero, zero_add] at hmul
  rw [← hmul, Matrix.mul_apply, Finset.sum_eq_single m]
  · rw [affMat_shift_diag, one_mul]
  · intro k _ hkm
    by_cases hk : affMat d M 0 k n = 0
    · rw [hk, mul_zero]
    rw [affMat_shift_of_degree_le b (h.trans (degree_le_of_affMat hk)), if_neg (Ne.symm hkm),
      zero_mul]
  simp

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end
-- === OAI.NumberTheory.Transcendence.Shared.MvPolynomial.CoeffsSubring ===
section



/-
# Subring of polynomials with coefficients in a given subring

See also `MvPolynomial.coeffsIn` (submodule version).
-/

section
noncomputable section

namespace MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Subring of polynomials with coefficients in a given subring. -/
def coeffsSubring (σ : Type*) (s : Subring R) : Subring (MvPolynomial σ R) where
  carrier := {p | ∀ d, coeff d p ∈ s}
  zero_mem' d := by simp
  add_mem' hp hq d := by rw [coeff_add_apply]; exact s.add_mem (hp _) (hq _)
  neg_mem' hp d := by rw [coeff_neg_apply]; exact s.neg_mem (hp _)
  one_mem' d := by
    classical
    rw [coeff_one_apply]
    split <;> simp
  mul_mem' hp hq d := by
    classical
    rw [coeff_mul_apply]
    exact s.sum_mem fun _ _ => s.mul_mem (hp _) (hq _)

variable {σ τ : Type*} {s : Subring R} {t : Subring S} {p : MvPolynomial σ R}

lemma mem_coeffsSubring : p ∈ coeffsSubring σ s ↔ ∀ d, coeff d p ∈ s := Iff.rfl

@[simp]
lemma monomial_mem_coeffsSubring {d : σ →₀ ℕ} {a : R} :
    monomial d a ∈ coeffsSubring σ s ↔ a ∈ s := by
  classical
  rw [mem_coeffsSubring]
  constructor
  · intro h; simpa using h d
  · intro h e
    rw [coeff_monomial_apply]
    split <;> simp [h]

@[simp]
lemma C_mem_coeffsSubring {a : R} : C a ∈ coeffsSubring σ s ↔ a ∈ s :=
  monomial_mem_coeffsSubring (d := 0)

@[simp]
lemma X_mem_coeffsSubring (i : σ) : X i ∈ coeffsSubring σ s :=
  monomial_mem_coeffsSubring.mpr s.one_mem

lemma mem_coeffsSubring_iff_coeffs_subset :
    p ∈ coeffsSubring σ s ↔ (p.coeffs : Set R) ⊆ s :=
  mem_coeffsIn_iff_coeffs_subset (M := s.toAddSubgroup.toIntSubmodule)

lemma range_map_eq_coeffsSubring (φ : R →+* S) : (map (σ := σ) φ).range = coeffsSubring σ φ.range := by
  ext q
  rw [mem_coeffsSubring_iff_coeffs_subset]
  exact mem_range_map_iff_coeffs_subset

lemma range_map_subtype (s : Subring R) :
    (map (σ := σ) s.subtype).range = coeffsSubring σ s := by
  rw [range_map_eq_coeffsSubring, Subring.range_subtype]

lemma coeffsSubring_bot :
    coeffsSubring σ (⊥ : Subring R) = (map (Int.castRingHom R)).range :=
  (range_map_eq_coeffsSubring (Int.castRingHom R)).symm

lemma map_mem_coeffsSubring {φ : R →+* S} (hp : p ∈ coeffsSubring σ s)
    (hφ : ∀ a ∈ s, φ a ∈ t) : map φ p ∈ coeffsSubring σ t := by
  intro d
  rw [coeff_map_apply]
  exact hφ _ (hp d)

lemma eval₂Hom_mem_of_coeffsSubring {φ : R →+* S} {x : σ → S}
    (hp : p ∈ coeffsSubring σ s) (hφ : ∀ a ∈ s, φ a ∈ t) (hx : ∀ i, x i ∈ t) :
    eval₂Hom φ x p ∈ t := by
  change eval₂ φ x p ∈ t
  rw [← eval_map]
  exact eval_mem (fun d _ => map_mem_coeffsSubring hp hφ d) hx

lemma bind₁_mem_coeffsSubring {x : σ → MvPolynomial τ R}
    (hp : p ∈ coeffsSubring σ s) (hx : ∀ i, x i ∈ coeffsSubring τ s) :
    bind₁ x p ∈ coeffsSubring τ s :=
  eval₂Hom_mem_of_coeffsSubring (φ := C) hp (fun _ => C_mem_coeffsSubring.mpr) hx

end MvPolynomial
end
end
end
-- === OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm ===
section
section
noncomputable section
open scoped NNReal
namespace MvPolynomial
variable {σ R : Type*}
def radiusWeight (r : σ → ℝ≥0) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => (r i : ℝ) ^ n
section Radius
variable (r : σ → ℝ≥0)
lemma radiusWeight_nonneg (d : σ →₀ ℕ) : 0 ≤ radiusWeight r d := by
  unfold radiusWeight Finsupp.prod
  positivity
@[simp]
lemma radiusWeight_one (d : σ →₀ ℕ) : radiusWeight 1 d = 1 := by
  simp [radiusWeight]
@[simp]
lemma radiusWeight_zero : radiusWeight r 0 = 1 := by simp [radiusWeight]
lemma radiusWeight_add (d e : σ →₀ ℕ) :
    radiusWeight r (d + e) = radiusWeight r d * radiusWeight r e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
@[simp]
lemma radiusWeight_single (i : σ) (n : ℕ) :
    radiusWeight r (Finsupp.single i n) = (r i : ℝ) ^ n :=
  Finsupp.prod_single_index (pow_zero _)
lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..
end Radius
lemma map_sum_le_sum {A B F ι : Type*} [AddCommMonoid A] [AddCommMonoid B] [PartialOrder B]
    [IsOrderedAddMonoid B] [FunLike F A B] [ZeroHomClass F A B] [SubadditiveHomClass F A B]
    (v : F) (s : Finset ι) (f : ι → A) :
    v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) :=
  s.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) f
section Weighted
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)
namespace L1Aux
def addNorm : AddGroupSeminorm (MvPolynomial σ R) where
  toFun p := ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d
  map_zero' := by simp
  neg' p := by simp [map_neg_eq_map]
  add_le' p q := by
    classical
    let s := p.support ∪ q.support
    have extSum (f : MvPolynomial σ R) (h : f.support ⊆ s) :
        ∑ d ∈ f.support, v (coeff d f) * radiusWeight r d =
        ∑ d ∈ s, v (coeff d f) * radiusWeight r d := by
      refine Finset.sum_subset h fun d _ hd => ?_
      simp [not_not.mp (mt mem_support_iff.mpr hd)]
    rw [extSum _ support_add, extSum p Finset.subset_union_left,
      extSum q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [coeff_add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (map_add_le_add v _ _) (radiusWeight_nonneg ..)
lemma monomial_eq (d : σ →₀ ℕ) (a : R) :
    addNorm v r (monomial d a) = v a * radiusWeight r d := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  change ∑ e ∈ _, _ = _
  simp [support_monomial, ha]
lemma mul_le (p q : MvPolynomial σ R) :
    addNorm v r (p * q) ≤ addNorm v r p * addNorm v r q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  change _ ≤ (∑ d ∈ p.support, v (coeff d p) * radiusWeight r d) *
    (∑ e ∈ q.support, v (coeff e q) * radiusWeight r e)
  rw [Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [MvPolynomial.monomial_mul, monomial_eq, mul_mul_mul_comm (v _), ← radiusWeight_add]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul v _ _) (radiusWeight_nonneg ..)
end L1Aux
def l1 : RingSeminorm (MvPolynomial σ R) where
  __ := L1Aux.addNorm v r
  mul_le' := L1Aux.mul_le v r
lemma l1_apply (p : MvPolynomial σ R) :
    l1 v r p = ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d := rfl
lemma l1_apply_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) :
    l1 v r p = ∑ d ∈ s, v (coeff d p) * radiusWeight r d := by
  rw [l1_apply]
  refine Finset.sum_subset h fun d _ hd => ?_
  simp [not_not.mp (mt mem_support_iff.mpr hd)]
lemma l1_apply_one (p : MvPolynomial σ R) : l1 v 1 p = ∑ d ∈ p.support, v (coeff d p) := by
  simp [l1_apply]
lemma coeff_weight_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) * radiusWeight r d ≤ l1 v r p := by
  by_cases h : coeff d p = 0
  · simp [h]
  rw [l1_apply]
  exact Finset.single_le_sum
    (fun e _ => mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r e)) (mem_support_iff.mpr h)
lemma coeff_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) ≤ l1 v 1 p := by
  simpa using coeff_weight_le_l1 v 1 d p
@[simp]
lemma l1_monomial (d : σ →₀ ℕ) (a : R) :
    l1 v r (monomial d a) = v a * radiusWeight r d :=
  L1Aux.monomial_eq ..
@[simp]
lemma l1_C (a : R) : l1 v r (C a) = v a := by
  change l1 v r (monomial 0 a) = _
  simp only [l1_monomial, radiusWeight_zero, mul_one]
@[simp]
lemma l1_one : l1 v r 1 = v 1 := l1_C ..
@[simp]
lemma l1_X (i : σ) : l1 v r (X i) = v 1 * r i := by
  change l1 v r (monomial (Finsupp.single i 1) 1) = _
  rw [l1_monomial, radiusWeight_single, pow_one]
end Weighted
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [SeminormedCommRing R] : SeminormedCommRing (MvPolynomial σ R) where
  __ := (l1 (SeminormedRing.toRingSeminorm R) 1).toSeminormedRing
  __ := (inferInstance : CommRing (MvPolynomial σ R))
end OAI.NumberTheory.Transcendence.MvPolynomialNorm
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
namespace MvPolynomial
variable {σ R : Type*} [SeminormedCommRing R]
lemma norm_eq_l1 (p : MvPolynomial σ R) :
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p := rfl
lemma norm_eq_sum (p : MvPolynomial σ R) : ‖p‖ = ∑ d ∈ p.support, ‖coeff d p‖ :=
  l1_apply_one (SeminormedRing.toRingSeminorm R) p
lemma norm_eq_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : ‖p‖ = ∑ d ∈ s, ‖coeff d p‖ := by
  rw [norm_eq_l1, l1_apply_of_support_subset _ _ h]
  simp
lemma norm_coeff_le (d : σ →₀ ℕ) (p : MvPolynomial σ R) : ‖coeff d p‖ ≤ ‖p‖ :=
  coeff_le_l1 (SeminormedRing.toRingSeminorm R) d p
@[simp]
lemma norm_monomial (d : σ →₀ ℕ) (a : R) : ‖monomial d a‖ = ‖a‖ := by
  simp only [norm_eq_l1, l1_monomial, radiusWeight_one, mul_one,
    SeminormedRing.toRingSeminorm_apply]
@[simp]
lemma norm_C (a : R) : ‖(C a : MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a
@[simp]
lemma norm_X [NormOneClass R] (i : σ) : ‖(X i : MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1 : R)).trans norm_one
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [NormedCommRing R] : NormedCommRing (MvPolynomial σ R) where
  __ := (inferInstance : SeminormedCommRing (MvPolynomial σ R))
  eq_of_dist_eq_zero {p q} h := by
    rw [dist_eq_norm] at h
    apply sub_eq_zero.mp
    ext d
    rw [MvPolynomial.coeff_zero]
    exact norm_eq_zero.mp ((norm_coeff_le d (p - q)).trans_eq h |>.antisymm (norm_nonneg _))
variable [SeminormedCommRing R]
scoped instance [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one
scoped instance {S : Type*} [SeminormedRing S] [Module S R] [IsBoundedSMul S R] :
    IsBoundedSMul S (MvPolynomial σ R) := .of_norm_smul_le fun c p => by
  rw [norm_eq_sum_of_support_subset support_smul, MvPolynomial.norm_eq_sum p, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [coeff_smul_apply]
  exact norm_smul_le ..
scoped instance {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] :
    NormedAlgebra 𝕜 (MvPolynomial σ R) where
  norm_smul_le := norm_smul_le
end OAI.NumberTheory.Transcendence.MvPolynomialNorm
namespace MvPolynomial
variable {σ τ R S : Type*}
section Weighted
variable [CommRing R] [CommRing S]
  {F G : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  [FunLike G S ℝ] [RingSeminormClass G S ℝ]
  {v : F} {w : G}
lemma eval₂Hom_le_l1 {φ : R →+* S} {x : σ → S} {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hx : ∀ i, w (x i) ≤ r i)
    (p : MvPolynomial σ R) : w (eval₂Hom φ x p) ≤ l1 v r p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  suffices ∀ (d : σ →₀ ℕ) a, w (eval₂Hom φ x (monomial d a)) ≤ v a * radiusWeight r d from
    this d _
  intro e a
  induction e using Finsupp.induction₂ with
  | zero =>
    change w (eval₂Hom φ x (C a)) ≤ _
    rw [eval₂Hom_C, radiusWeight_zero, mul_one]
    exact hφ a
  | add_single i n e _ hn ih =>
    rw [monomial_add_single, map_mul, map_pow, eval₂Hom_X', radiusWeight_add,
      radiusWeight_single, ← mul_assoc]
    refine (map_mul_le_mul ..).trans (mul_le_mul ih ?_ (apply_nonneg w _) ?_)
    · exact (map_pow_le_pow w _ hn).trans (pow_le_pow_left₀ (apply_nonneg w _) (hx i) n)
    · exact mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..)
lemma eval_le_l1 {x : σ → R} {r : σ → ℝ≥0}
    (hx : ∀ i, v (x i) ≤ r i) (p : MvPolynomial σ R) :
    v (eval x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma l1_bind₁_le {x : σ → MvPolynomial τ R} {r : σ → ℝ≥0} {r' : τ → ℝ≥0}
    (hx : ∀ i, l1 v r' (x i) ≤ r i) (p : MvPolynomial σ R) :
    l1 v r' (bind₁ x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := C) (fun _ => (l1_C ..).le) hx p
lemma l1_le_of_radiusWeight_le (v : F) {r : σ → ℝ≥0} {A : ℝ} {p : MvPolynomial σ R}
    (h : ∀ d ∈ p.support, radiusWeight r d ≤ A) :
    l1 v r p ≤ l1 v 1 p * A := by
  rw [l1_apply, l1_apply_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd) (apply_nonneg v _)
lemma l1_const_le (v : F) {r : ℝ≥0} (hr : 1 ≤ r) (p : MvPolynomial σ R) :
    l1 v (fun _ => r) p ≤ l1 v 1 p * (r : ℝ) ^ p.totalDegree := by
  refine l1_le_of_radiusWeight_le v fun d hd => ?_
  rw [radiusWeight_const]
  exact pow_le_pow_right₀ (by exact_mod_cast hr) (le_totalDegree hd)
lemma l1_le_of_coeff_le (r : σ → ℝ≥0) {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, v (coeff d p) ≤ w (coeff d q)) :
    l1 v r p ≤ l1 w r q := by
  classical
  rw [l1_apply_of_support_subset _ _ (s := p.support ∪ q.support) Finset.subset_union_left,
      l1_apply_of_support_subset _ _ Finset.subset_union_right]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (h d) (radiusWeight_nonneg ..)
lemma l1_map_le (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) ≤ v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) ≤ l1 v r p :=
  l1_le_of_coeff_le r fun d => by rw [coeff_map_apply]; exact h _
lemma l1_map (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) = v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) = l1 v r p := by
  rw [l1_apply_of_support_subset _ _ (support_map_subset ..), l1_apply]
  simp_rw [coeff_map_apply, h]
lemma radiusWeight_mapDomain (r : τ → ℝ≥0) (f : σ → τ) (d : σ →₀ ℕ) :
    radiusWeight r (d.mapDomain f) = radiusWeight (r ∘ f) d :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)
lemma l1_rename_le (v : F) (r : τ → ℝ≥0) (f : σ → τ) (p : MvPolynomial σ R) :
    l1 v r (rename f p) ≤ l1 v (r ∘ f) p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply v (r ∘ f)]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial, l1_monomial, radiusWeight_mapDomain]
lemma l1_rename (v : F) (r : τ → ℝ≥0) {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ R) : l1 v r (rename f p) = l1 v (r ∘ f) p := by
  classical
  refine (l1_rename_le ..).antisymm ?_
  have hs : p.support.image (Finsupp.mapDomain f) ⊆ (rename f p).support := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rwa [mem_support_iff, coeff_rename_mapDomain f hf, ← mem_support_iff]
  rw [l1_apply, l1_apply]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
    mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..))
  rw [Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  simp_rw [coeff_rename_mapDomain f hf, radiusWeight_mapDomain]
  exact le_rfl
end Weighted
variable [SeminormedCommRing R] [SeminormedCommRing S]
lemma norm_le_of_coeff_le {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, ‖coeff d p‖ ≤ ‖coeff d q‖) : ‖p‖ ≤ ‖q‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_le_of_coeff_le _ h
lemma norm_map_le {φ : R →+* S} (h : ∀ a, ‖φ a‖ ≤ ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ ≤ ‖p‖ :=
  norm_le_of_coeff_le fun d => by rw [coeff_map_apply]; exact h _
lemma norm_map {φ : R →+* S} (h : ∀ a, ‖φ a‖ = ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ = ‖p‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_map _ h p
lemma norm_rename_le (f : σ → τ) (p : MvPolynomial σ R) : ‖rename f p‖ ≤ ‖p‖ :=
  l1_rename_le (SeminormedRing.toRingSeminorm R) 1 f p
lemma norm_rename {f : σ → τ} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    ‖rename f p‖ = ‖p‖ :=
  l1_rename (SeminormedRing.toRingSeminorm R) 1 hf p
variable {B : ℝ}
lemma norm_eval₂Hom_le {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ :=
  eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R) (w := SeminormedRing.toRingSeminorm S)
    (r := 1) hφ hx p
lemma norm_eval₂Hom_le_pow {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ * B ^ p.totalDegree := by
  let b : ℝ≥0 := ⟨B, zero_le_one.trans hB⟩
  apply (eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) (r := fun _ => b) hφ hx p).trans
  exact l1_const_le _ (r := b) hB p
lemma norm_eval_le {x : σ → R} (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma norm_eval_le_pow {x : σ → R} (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) : ‖eval x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hx p
lemma norm_bind₁_le {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := C) (fun _ => (norm_C _).le) hx p
lemma norm_bind₁_le_pow {x : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := C) (fun _ => (norm_C _).le) hB hx p
end MvPolynomial
end
end

-- === OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Sum ===
section


/-
# Splitting variables into two blocks

API for `MvPolynomial.sumAlgEquiv`: coefficient and degree formulas;
compatibility with change of coefficients, substitution and ℓ¹-(semi)norms.
-/

section
noncomputable section

open scoped NNReal OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ τ : Type*}

namespace Finsupp

lemma induction_sumElim {γ : Type*} [Zero γ] {motive : (σ ⊕ τ →₀ γ) → Prop}
    (d : σ ⊕ τ →₀ γ) (sumElim : ∀ a b, motive (sumElim a b)) : motive d := by
  rw [← comapDomain_sumElim_comapDomain d]
  exact sumElim ..

@[simp]
lemma degree_sumElim (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    (a.sumElim b).degree = a.degree + b.degree :=
  sum_sumElim a b (fun _ n => n)

end Finsupp

namespace MvPolynomial

variable {R S : Type*}

section

variable [CommSemiring R] [CommSemiring S]
  (a : σ →₀ ℕ) (b : τ →₀ ℕ)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))

lemma coeff_coeff_sumAlgEquiv :
    coeff b (coeff a (sumAlgEquiv R σ τ p)) = coeff (a.sumElim b) p := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) Finsupp.sumFinsuppAddEquivProdFinsupp p (a, b)

lemma coeff_sumAlgEquiv_symm :
    coeff (a.sumElim b) ((sumAlgEquiv R σ τ).symm q) = coeff b (coeff a q) := by
  rw [← coeff_coeff_sumAlgEquiv, AlgEquiv.apply_symm_apply]

lemma coeff_coeff_commAlgEquiv :
    coeff a (coeff b (commAlgEquiv R σ τ q)) = coeff b (coeff a q) := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) AddEquiv.prodComm
    ((AddMonoidAlgebra.curryAlgEquiv R).symm q) (b, a)

lemma sumAlgEquiv_monomial_sumElim (x : R) :
    sumAlgEquiv R σ τ (monomial (a.sumElim b) x) = monomial a (monomial b x) := by
  classical
  ext i j
  change coeff j (coeff i (sumAlgEquiv R σ τ (monomial (a.sumElim b) x))) =
    coeff j (coeff i (monomial a (monomial b x)))
  rw [coeff_coeff_sumAlgEquiv, coeff_monomial_apply, coeff_monomial_apply]
  have : a.sumElim b = i.sumElim j ↔ a = i ∧ b = j :=
    Finsupp.sumFinsuppEquivProdFinsupp.symm.injective.eq_iff.trans
      (iff_of_eq (Prod.mk.injEq a b i j))
  simp only [this]
  by_cases h : a = i <;> simp [h]

lemma sumAlgEquiv_symm_monomial_monomial (x : R) :
    (sumAlgEquiv R σ τ).symm (monomial a (monomial b x)) = monomial (a.sumElim b) x := by
  rw [← sumAlgEquiv_monomial_sumElim, AlgEquiv.symm_apply_apply]

lemma sumAlgEquiv_map (f : R →+* S) :
    sumAlgEquiv S σ τ (map f p) = map (map f) (sumAlgEquiv R σ τ p) := by
  ext i j
  change coeff j (coeff i (sumAlgEquiv S σ τ (map f p))) =
    coeff j (coeff i (map (map f) (sumAlgEquiv R σ τ p)))
  rw [coeff_coeff_sumAlgEquiv, coeff_map_apply, coeff_map_apply, coeff_map_apply, coeff_coeff_sumAlgEquiv]

lemma eval₂Hom_sumAlgEquiv (f : R →+* S) (x : σ → S) (y : τ → S) :
    eval₂Hom (eval₂Hom f y) x (sumAlgEquiv R σ τ p) = eval₂Hom f (Sum.elim x y) p := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => rw [map_add, map_add, map_add, h, g]
  | mul_X _ i h =>
    rw [map_mul, map_mul, map_mul, h]
    cases i <;> simp

lemma mem_support_sumAlgEquiv :
    a ∈ (sumAlgEquiv R σ τ p).support ↔ ∃ b, a.sumElim b ∈ p.support := by
  simp only [mem_support_iff, ← coeff_coeff_sumAlgEquiv]
  simp [Ne, MvPolynomial.ext_iff]

lemma mem_support_coeff_sumAlgEquiv :
    b ∈ (coeff a (sumAlgEquiv R σ τ p)).support ↔ a.sumElim b ∈ p.support := by
  rw [mem_support_iff, mem_support_iff]
  change coeff b (coeff a (sumAlgEquiv R σ τ p)) ≠ 0 ↔ coeff (a.sumElim b) p ≠ 0
  rw [coeff_coeff_sumAlgEquiv]

lemma mem_support_sumAlgEquiv_symm :
    a.sumElim b ∈ ((sumAlgEquiv R σ τ).symm q).support ↔ b ∈ (coeff a q).support := by
  rw [mem_support_iff, mem_support_iff]
  change coeff (a.sumElim b) ((sumAlgEquiv R σ τ).symm q) ≠ 0 ↔ coeff b (coeff a q) ≠ 0
  rw [coeff_sumAlgEquiv_symm]

lemma totalDegree_sumAlgEquiv_le :
    (sumAlgEquiv R σ τ p).totalDegree ≤ p.totalDegree := by
  rw [totalDegree_le_iff]
  intro a ha
  obtain ⟨b, hb⟩ := (mem_support_sumAlgEquiv ..).mp ha
  have h := degree_le_totalDegree hb
  rw [Finsupp.degree_sumElim] at h
  exact (Nat.le_add_right ..).trans h

lemma totalDegree_coeff_sumAlgEquiv_le_sub :
    (coeff a (sumAlgEquiv R σ τ p)).totalDegree ≤ p.totalDegree - a.degree := by
  rw [totalDegree_le_iff]
  intro b hb
  rw [mem_support_coeff_sumAlgEquiv] at hb
  have h := degree_le_totalDegree hb
  rw [Finsupp.degree_sumElim] at h
  omega

lemma totalDegree_coeff_sumAlgEquiv_le :
    (coeff a (sumAlgEquiv R σ τ p)).totalDegree ≤ p.totalDegree :=
  (totalDegree_coeff_sumAlgEquiv_le_sub ..).trans (Nat.sub_le ..)

lemma totalDegree_sumAlgEquiv_symm_le {d : ℕ}
    (h : ∀ a ∈ q.support, (coeff a q).totalDegree ≤ d) :
    ((sumAlgEquiv R σ τ).symm q).totalDegree ≤ q.totalDegree + d := by
  rw [totalDegree_le_iff]
  intro e
  induction e using Finsupp.induction_sumElim with
  | sumElim a b =>
    rw [mem_support_sumAlgEquiv_symm, Finsupp.degree_sumElim]
    intro hb
    have ha : a ∈ q.support := by
      apply mem_support_iff.mpr
      intro hz
      simp [hz] at hb
    exact Nat.add_le_add (degree_le_totalDegree ha) ((degree_le_totalDegree hb).trans (h _ ha))

lemma degreeOf_sumAlgEquiv (i : σ) :
    degreeOf i (sumAlgEquiv R σ τ p) = degreeOf (.inl i) p := by
  refine le_antisymm (degreeOf_le_iff.mpr ?_) (degreeOf_le_iff.mpr ?_)
  · intro a ha
    obtain ⟨b, hb⟩ := (mem_support_sumAlgEquiv ..).mp ha
    exact (degreeOf_le_iff (n := .inl i)).mp le_rfl _ hb
  · intro e
    induction e using Finsupp.induction_sumElim with
    | sumElim a b =>
      intro hb
      exact degreeOf_le_iff.mp le_rfl _ ((mem_support_sumAlgEquiv ..).mpr ⟨b, hb⟩)

lemma degreeOf_coeff_sumAlgEquiv_le (j : τ) :
    degreeOf j (coeff a (sumAlgEquiv R σ τ p)) ≤ degreeOf (.inr j) p := by
  rw [degreeOf_le_iff]
  intro b hb
  rw [mem_support_coeff_sumAlgEquiv] at hb
  exact (degreeOf_le_iff (n := .inr j)).mp le_rfl _ hb

lemma sumAlgEquiv_rename_inl (p : MvPolynomial σ R) :
    sumAlgEquiv R σ τ (rename Sum.inl p) = map C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl ..) p

lemma sumAlgEquiv_rename_inr (p : MvPolynomial τ R) :
    sumAlgEquiv R σ τ (rename Sum.inr p) = C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr ..) p

lemma commAlgEquiv_sumAlgEquiv :
    commAlgEquiv R σ τ (sumAlgEquiv R σ τ p) =
      sumAlgEquiv R τ σ (rename Sum.swap p) := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => simp only [map_add, h, g]
  | mul_X _ i h => cases i <;> simp [h]

end

section Subring

variable [CommRing R] (s : Subring R)

lemma sumAlgEquiv_mem_coeffsSubring (p : MvPolynomial (σ ⊕ τ) R) :
    sumAlgEquiv R σ τ p ∈ coeffsSubring σ (coeffsSubring τ s) ↔ p ∈ coeffsSubring _ s := by
  simp only [mem_coeffsSubring, coeff_coeff_sumAlgEquiv]
  exact ⟨fun h d => by
    have hd : d = (d.comapDomain Sum.inl Sum.inl_injective.injOn).sumElim (d.comapDomain Sum.inr Sum.inr_injective.injOn) := by
      ext x; cases x <;> simp
    rw [hd]
    exact h _ _, fun h _ _ => h _⟩

lemma sumAlgEquiv_symm_mem_coeffsSubring (q : MvPolynomial σ (MvPolynomial τ R)) :
    (sumAlgEquiv R σ τ).symm q ∈ coeffsSubring _ s ↔
      q ∈ coeffsSubring σ (coeffsSubring τ s) := by
  rw [← sumAlgEquiv_mem_coeffsSubring, AlgEquiv.apply_symm_apply]

lemma commAlgEquiv_mem_coeffsSubring (q : MvPolynomial σ (MvPolynomial τ R)) :
    commAlgEquiv R σ τ q ∈ coeffsSubring τ (coeffsSubring σ s) ↔
      q ∈ coeffsSubring σ (coeffsSubring τ s) := by
  simp only [mem_coeffsSubring, coeff_coeff_commAlgEquiv]
  exact forall_comm

end Subring

lemma sum_support_split [CommSemiring R] {M : Type*} [AddCommMonoid M]
    (p : MvPolynomial (σ ⊕ τ) R) (f : (σ ⊕ τ →₀ ℕ) → M) :
    ∑ d ∈ p.support, f d =
      ∑ a ∈ (sumAlgEquiv R σ τ p).support,
        ∑ b ∈ (coeff a (sumAlgEquiv R σ τ p)).support, f (a.sumElim b) := by
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun x _ => x.1.sumElim x.2)
  · intro x hx
    exact (mem_support_coeff_sumAlgEquiv ..).mp (Finset.mem_sigma.mp hx).2
  · rintro ⟨a, b⟩ _ ⟨i, j⟩ _ h
    have : (a, b) = (i, j) := Finsupp.sumFinsuppEquivProdFinsupp.symm.injective h
    cases this; rfl
  · intro d
    induction d using Finsupp.induction_sumElim with
    | sumElim a b =>
      intro hd
      refine ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
      · exact (mem_support_sumAlgEquiv ..).mpr ⟨b, hd⟩
      · exact (mem_support_coeff_sumAlgEquiv ..).mpr hd
  · intro; intros; rfl

section

lemma radiusWeight_sumElim (r : σ → ℝ≥0) (s : τ → ℝ≥0)
    (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    radiusWeight (Sum.elim r s) (a.sumElim b) = radiusWeight r a * radiusWeight s b := by
  unfold radiusWeight
  rw [Finsupp.prod_sumElim]
  rfl

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0) (s : τ → ℝ≥0)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))

lemma l1_sumAlgEquiv :
    l1 (l1 v s) r (sumAlgEquiv R σ τ p) = l1 v (Sum.elim r s) p := by
  simp only [l1_apply, Finset.sum_mul]
  rw [sum_support_split p]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_coeff_sumAlgEquiv, radiusWeight_sumElim, mul_assoc, mul_comm (radiusWeight s b)]

lemma l1_sumAlgEquiv_symm :
    l1 v (Sum.elim r s) ((sumAlgEquiv R σ τ).symm q) = l1 (l1 v s) r q := by
  rw [← l1_sumAlgEquiv, AlgEquiv.apply_symm_apply]

lemma l1_commAlgEquiv :
    l1 (l1 v r) s (commAlgEquiv R σ τ q) = l1 (l1 v s) r q := by
  obtain ⟨p, rfl⟩ := (sumAlgEquiv R σ τ).surjective q
  have : Sum.elim s r ∘ Sum.swap = Sum.elim r s := by ext (_ | _) <;> rfl
  have hi : Function.Injective (Sum.swap : σ ⊕ τ → _) := (Equiv.sumComm σ τ).injective
  rw [commAlgEquiv_sumAlgEquiv, l1_sumAlgEquiv, l1_sumAlgEquiv,
    l1_rename _ _ hi, this]

end

variable [SeminormedCommRing R]

@[simp]
lemma norm_sumAlgEquiv (p : MvPolynomial (σ ⊕ τ) R) :
    ‖sumAlgEquiv R σ τ p‖ = ‖p‖ := by
  have h := l1_sumAlgEquiv (SeminormedRing.toRingSeminorm R) 1 1 p
  have : Sum.elim (1 : σ → ℝ≥0) (1 : τ → ℝ≥0) = 1 := by ext (_ | _) <;> rfl
  rw [this] at h
  exact h

@[simp]
lemma norm_sumAlgEquiv_symm (q : MvPolynomial σ (MvPolynomial τ R)) :
    ‖(sumAlgEquiv R σ τ).symm q‖ = ‖q‖ := by
  rw [← norm_sumAlgEquiv, AlgEquiv.apply_symm_apply]

@[simp]
lemma norm_commAlgEquiv (q : MvPolynomial σ (MvPolynomial τ R)) :
    ‖commAlgEquiv R σ τ q‖ = ‖q‖ :=
  l1_commAlgEquiv (SeminormedRing.toRingSeminorm R) 1 1 q

end MvPolynomial
end
end
end
-- === OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds ===
section


/-!
# Bounds on substitution matrices

A general rule transports additive and (graded) multiplicative bounds. Consequences
include coefficient ring degree bounds and ultrametric bounds. We also give norm
bounds, via weighted ℓ¹ as well as the scoped norm instance; these bound even sums
of norms on a row.

For perturbation bounds, we include general Lipschitz estimates in `MvPolynomial`.
These compare evaluations with the variables perturbed, paying an extra factor of
the degree. In the matrix case this gives estimates for perturbing the affine
coefficients (or a general substitution).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial
open scoped MvPolynomialNorm

variable {σ τ υ I J : Type*} {R : Type*} {d : ℕ} {B : ℝ}

section Graded

variable [CommSemiring R]

lemma coeff_monoEval_graded (P : (τ →₀ ℕ) → R → Prop)
    (zero : ∀ m, P m 0) (one : P 0 1)
    (add : ∀ {m a b}, P m a → P m b → P m (a + b))
    (mul : ∀ {m n a b}, P m a → P n b → P (m + n) (a * b))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, P (Finsupp.single i 1) (coeff n (f i)))
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) : P m (coeff n (monoEval m f)) := by
  classical
  induction m using Finsupp.induction_single_one generalizing n with
  | zero =>
    rw [monoEval_zero, coeff_one_apply]
    split
    · exact one
    · exact zero _
  | step m i ih =>
    rw [monoEval_add, monoEval_single, pow_one, coeff_mul_apply]
    exact Finset.sum_induction _ _ (fun _ _ => add) (zero _) (fun _ _ => mul (ih _) (hf _ _))

lemma coeff_affine_prop [Fintype σ] (P : R → Prop) (zero : P 0)
    {M : Matrix τ σ R} {b : τ → R} {i : τ}
    (hM : ∀ j, P (M i j)) (hb : P (b i)) (n : σ →₀ ℕ) :
    P (coeff n (affine M b i)) := by
  by_cases h : coeff n (affine M b i) = 0
  · rwa [h]
  rcases (mem_support_affine ..).mp (mem_support_iff.mpr h) with ⟨j, rfl, -⟩|⟨rfl, -⟩
  · simpa using hM j
  · simpa using hb

lemma totalDegree_coeff_monoEval_le {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    (coeff n (monoEval m f)).totalDegree ≤ m.degree * d :=
  coeff_monoEval_graded (fun m a => totalDegree a ≤ m.degree * d)
    (by simp) (by simp)
    (fun ha hb => (totalDegree_add ..).trans (max_le ha hb))
    (fun ha hb => by rw [map_add, add_mul]; exact (totalDegree_mul ..).trans (add_le_add ha hb))
    (fun i n => by simpa using hf i n) m n

lemma totalDegree_subMat_le (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d) (i j) :
    (subMat out inp f i j).totalDegree ≤ (out i).degree * d :=
  totalDegree_coeff_monoEval_le hf _ _

lemma totalDegree_affMat_le [Fintype σ] {k : ℕ}
    {M : Matrix τ σ (MvPolynomial υ R)} {b : τ → MvPolynomial υ R}
    (hM : ∀ i j, (M i j).totalDegree ≤ k)
    (hb : ∀ i, (b i).totalDegree ≤ k)
    (m : Mon τ d) (n : Mon σ d) :
    (affMat d M b m n).totalDegree ≤ d * k :=
  (totalDegree_subMat_le Mon.val Mon.val (f := affine M b)
    (fun i => coeff_affine_prop (fun a => totalDegree a ≤ k) (by simp) (hM i) (hb i)) m n).trans
    (Nat.mul_le_mul_right k m.le)

end Graded

section Seminorm

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] {v : F}

lemma seminorm_coeff_monoEval_nonarch_le (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 0 ≤ B) {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, v (coeff n (f i)) ≤ B)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    v (coeff n (monoEval m f)) ≤ B ^ m.degree :=
  coeff_monoEval_graded (fun m a => v a ≤ B ^ m.degree)
    (fun _ => by rw [map_zero]; exact pow_nonneg hB _)
    (by simpa)
    (fun ha hb => (h ..).trans (max_le ha hb))
    (fun ha hb => by
      rw [map_add, pow_add]
      exact (map_mul_le_mul ..).trans (mul_le_mul ha hb (apply_nonneg ..) (pow_nonneg hB _)))
    (fun i n => by simpa using hf i n) m n

lemma seminorm_affMat_nonarch_le [Fintype σ] (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, v (M i j) ≤ B) (hb : ∀ i, v (b i) ≤ B)
    (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (seminorm_coeff_monoEval_nonarch_le h h1 (zero_le_one.trans hB)
    (fun i => coeff_affine_prop (v · ≤ B) (by rw [map_zero]; positivity) (hM i) (hb i))
    m.val n.val).trans (pow_le_pow_right₀ hB m.le)

open scoped NNReal

lemma l1_eq_sum_on (v : F) (r : σ → ℝ≥0) [Fintype I]
    (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    l1 v r p = ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) := by
  let e : I ↪ (σ →₀ ℕ) := ⟨idx, hi⟩
  have h : p.support ⊆ Finset.univ.map e := by
    intro m hm
    obtain ⟨i, rfl⟩ := hp m hm
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [l1_apply_of_support_subset v r h, Finset.sum_map]
  rfl

lemma sum_le_l1 (v : F) (r : σ → ℝ≥0) [Fintype I]
    {idx : I → σ →₀ ℕ} (hi : Function.Injective idx) (p : MvPolynomial σ R) :
    ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) ≤ l1 v r p := by
  classical
  let s := Finset.univ.image idx
  rw [l1_apply_of_support_subset v r (show p.support ⊆ s ∪ p.support from Finset.subset_union_right)]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ => mul_nonneg (apply_nonneg ..) (radiusWeight_nonneg ..)))
  rw [Finset.sum_image hi.injOn]

lemma l1_affine (v : F) (r : σ → ℝ≥0) [Fintype σ]
    (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    l1 v r (affine M b i) = (∑ j, v (M i j) * r j) + v (b i) := by
  let idx (x : Option σ) : σ →₀ ℕ := x.elim 0 (Finsupp.single · 1)
  have hi : Function.Injective idx := by
    rintro (_|x) (_|y) h
    · rfl
    · simpa [idx] using h.symm
    · simp [idx] at h
    · exact congrArg some ((Finsupp.single_left_injective (one_ne_zero (α := ℕ))) h)
  rw [l1_eq_sum_on v r idx hi, Fintype.sum_option, add_comm]
  · simp [idx]
  · intro m hm
    rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩
    · exact ⟨some j, rfl⟩
    · exact ⟨none, rfl⟩

lemma seminorm_monoEval_le (h1 : v 1 ≤ 1)
    {a : σ → R} {r : σ → ℝ≥0} (ha : ∀ i, v (a i) ≤ r i)
    (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ radiusWeight r m := by
  induction m using Finsupp.induction_single_one with
  | zero => simpa
  | step m i ih =>
    rw [monoEval_add, monoEval_single, radiusWeight_add, radiusWeight_single, pow_one, pow_one]
    exact (map_mul_le_mul ..).trans (mul_le_mul ih (ha i) (apply_nonneg ..) (radiusWeight_nonneg ..))

lemma seminorm_monoEval_le_pow (h1 : v 1 ≤ 1) (hB : 0 ≤ B)
    {a : σ → R} (ha : ∀ i, v (a i) ≤ B) (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ B ^ m.degree := by
  exact (seminorm_monoEval_le (r := fun _ => ⟨B, hB⟩) h1 ha m).trans_eq
    (radiusWeight_const ⟨B, hB⟩ m)

lemma sum_seminorm_subMat_le [Fintype J] (h1 : v 1 ≤ 1)
    {f : τ → MvPolynomial σ R}
    {r : σ → ℝ≥0} {s : τ → ℝ≥0} (hf : ∀ i, l1 v r (f i) ≤ s i)
    (out : I → τ →₀ ℕ) {inp : J → σ →₀ ℕ} (hi : Function.Injective inp) (i : I) :
    ∑ j, v (subMat out inp f i j) * radiusWeight r (inp j) ≤ radiusWeight s (out i) :=
  (sum_le_l1 v r hi (monoEval (out i) f)).trans
    (seminorm_monoEval_le (by simpa) hf (out i))

lemma sum_seminorm_affMat_le [Fintype σ] (h1 : v 1 ≤ 1)
    {r : σ → ℝ≥0} {s : τ → ℝ≥0} {M : Matrix τ σ R} {b : τ → R}
    (h : ∀ i, (∑ j, v (M i j) * r j) + v (b i) ≤ s i) (m : Mon τ d) :
    ∑ n, v (affMat d M b m n) * radiusWeight r n.val ≤ radiusWeight s m.val :=
  sum_seminorm_subMat_le h1 (f := affine M b)
    (by simpa only [l1_affine] using h) Mon.val Mon.val_injective m

lemma seminorm_affMat_le [Fintype σ] (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (h : ∀ i, (∑ j, v (M i j)) + v (b i) ≤ B) (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (coeff_le_l1 v n.val (monoEval m.val (affine M b))).trans <|
    (seminorm_monoEval_le_pow (by simpa) (zero_le_one.trans hB)
      (fun i => by simpa [l1_affine] using h i) _).trans
      (pow_le_pow_right₀ hB m.le)

end Seminorm

section Norm

variable [SeminormedCommRing R]

lemma norm_affine [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    ‖affine M b i‖ = (∑ j, ‖M i j‖) + ‖b i‖ := by
  simp [norm_eq_l1, l1_affine]

lemma norm_eq_sum_on [Fintype I] (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ‖p‖ = ∑ i, ‖coeff (idx i) p‖ := by
  rw [norm_eq_l1]
  simpa using l1_eq_sum_on (SeminormedRing.toRingSeminorm R) 1 idx hi hp

lemma sum_norm_coeff_le [Fintype I] {idx : I → σ →₀ ℕ}
    (hi : Function.Injective idx) (p : MvPolynomial σ R) :
    ∑ i, ‖coeff (idx i) p‖ ≤ ‖p‖ := by
  rw [norm_eq_l1]
  simpa using sum_le_l1 (SeminormedRing.toRingSeminorm R) 1 hi p

lemma sum_norm_coeffVec_le [Finite σ] (d : ℕ) (p : MvPolynomial σ R) :
    ∑ m, ‖coeffVec d p m‖ ≤ ‖p‖ :=
  sum_norm_coeff_le Mon.val_injective p

lemma norm_fromCoeffs [Finite σ] (c : Mon σ d → R) :
    ‖fromCoeffs c‖ = ∑ m, ‖c m‖ := by
  rw [norm_eq_sum_on Mon.val Mon.val_injective
    (totalDegree_le_iff_Mon.mp (totalDegree_fromCoeffs c))]
  simp_rw [← coeffVec_apply, coeffVec_fromCoeffs]

lemma sum_norm_affMat_eq [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ = ‖monoEval m.val (affine M b)‖ := by
  rw [← norm_fromCoeffs, fromCoeffs_affMat]

lemma norm_affine_le [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (i : τ) :
    ‖affine M b i‖ ≤ (Fintype.card σ + 1 : ℝ) * B := by
  rw [norm_affine, add_mul, one_mul]
  refine add_le_add ?_ (hb i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)

lemma norm_affine_linear_le [Fintype σ] {M : Matrix τ σ R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (i : τ) :
    ‖affine M 0 i‖ ≤ Fintype.card σ * B := by
  rw [norm_affine]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)

variable [NormOneClass R]

lemma norm_monoEval_le (hB : 0 ≤ B) {a : σ → R}
    (ha : ∀ i, ‖a i‖ ≤ B) (m : σ →₀ ℕ) :
    ‖monoEval m a‖ ≤ B ^ m.degree :=
  seminorm_monoEval_le_pow (v := SeminormedRing.toRingSeminorm R) (by simp) hB ha m

lemma norm_evalVec_le (hB : 1 ≤ B) {a : σ → R} (ha : ∀ i, ‖a i‖ ≤ B) (m : Mon σ d) :
    ‖evalVec d a m‖ ≤ B ^ d :=
  (norm_monoEval_le (zero_le_one.trans hB) ha m.val).trans (pow_le_pow_right₀ hB m.le)

lemma norm_subMat_le (hB : 0 ≤ B)
    {f : τ → MvPolynomial σ R} (hf : ∀ i, ‖f i‖ ≤ B)
    (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (i : I) (j : J) :
    ‖subMat out inp f i j‖ ≤ B ^ (out i).degree :=
  (norm_coeff_le ..).trans (norm_monoEval_le hB hf _)

lemma sum_norm_subMat_le (hB : 0 ≤ B) [Fintype J]
    {f : τ → MvPolynomial σ R} (hf : ∀ i, ‖f i‖ ≤ B)
    (out : I → τ →₀ ℕ) {inp : J → σ →₀ ℕ} (hi : Function.Injective inp) (i : I) :
    ∑ j, ‖subMat out inp f i j‖ ≤ B ^ (out i).degree :=
  (sum_norm_coeff_le hi _).trans (norm_monoEval_le hB hf _)

variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}

lemma sum_norm_affMat_le_of_affine (hB : 1 ≤ B)
    (h : ∀ i, ‖affine M b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d := by
  rw [sum_norm_affMat_eq]
  exact norm_evalVec_le hB h m

lemma sum_norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d :=
  sum_norm_affMat_le_of_affine hB (by simpa only [norm_affine]) m

lemma sum_norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  sum_norm_affMat_le_of_affine (one_le_mul_of_one_le_of_one_le (by simp) hB)
    (norm_affine_le hM hb) m

lemma sum_norm_affMat_linear_le [Nonempty σ] (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M 0 m n‖ ≤ (Fintype.card σ * B) ^ d :=
  sum_norm_affMat_le_of_affine
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos) hB)
    (norm_affine_linear_le hM) m

lemma norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ B ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le_of_sum hB h m)

lemma norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le hB hM hb m)

lemma norm_affMat_linear_le [Nonempty σ] (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M 0 m n‖ ≤ (Fintype.card σ * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_linear_le hB hM m)

end Norm

end OAI.NumberTheory.Transcendence.PolyAction

namespace MvPolynomial

open scoped NNReal OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ τ R S : Type*} {d : ℕ} {B E : ℝ}

section Seminorm

variable [CommRing R] [CommRing S] {F G : Type*}
variable [FunLike F R ℝ] [RingSeminormClass F R ℝ] [FunLike G S ℝ] [RingSeminormClass G S ℝ]
variable {v : F} {w : G} {φ : R →+* S} {x y : σ → S}

/-- Seminorm perturbation bound for variables known to relative errors `E`
(with respect to polyradius `r`, not the values themselves). -/
lemma eval₂Hom_sub_le_l1 {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hE : 0 ≤ E)
    (hx : ∀ i, w (x i) ≤ r i) (hy : ∀ i, w (y i) ≤ r i)
    (hxy : ∀ i, w (x i - y i) ≤ r i * E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    w (eval₂Hom φ x p - eval₂Hom φ y p) ≤ l1 v r p * d * E := by
  conv_lhs => rw [p.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  rw [l1_apply, Finset.sum_mul, Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun m hm => ?_)
  have hd : (m.degree : ℝ) ≤ d := by exact_mod_cast (degree_le_totalDegree hm).trans hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r m))) hE)

  clear hd hm hp
  change w (eval₂Hom φ x (monomial m (p.coeff m)) - eval₂Hom φ y
    (monomial m (p.coeff m))) ≤ v (p.coeff m) * radiusWeight r m * m.degree * E
  generalize p.coeff m = a
  induction m using Finsupp.induction_single_one with
  | zero =>
    change w (eval₂Hom φ x (C a) - eval₂Hom φ y (C a)) ≤ _
    simp
  | step m i ih =>
    have hh : w (eval₂Hom φ y (monomial m a)) ≤ v a * radiusWeight r m := by
      simpa using eval₂Hom_le_l1 hφ hy (monomial m a)
    rw [monomial_add_single, pow_one, map_mul, map_mul, eval₂Hom_X', eval₂Hom_X',
      ← sub_add_sub_cancel _ (eval₂Hom φ y (monomial m a) * x i), ← sub_mul, ← mul_sub]
    refine (map_add_le_add w ..).trans ?_
    refine (add_le_add
      ((map_mul_le_mul ..).trans (mul_le_mul ih (hx i) (apply_nonneg ..)
        ((apply_nonneg ..).trans ih)))
      ((map_mul_le_mul ..).trans (mul_le_mul hh (hxy i) (apply_nonneg ..)
        ((apply_nonneg ..).trans hh)))).trans ?_
    apply le_of_eq
    simp only [radiusWeight_add, radiusWeight_single, pow_one, map_add, Finsupp.degree_single,
      Nat.cast_add, Nat.cast_one]
    ring

lemma eval₂Hom_sub_le_pow
    (hφ : ∀ a, w (φ a) ≤ v a) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, w (x i) ≤ B) (hy : ∀ i, w (y i) ≤ B)
    (hxy : ∀ i, w (x i - y i) ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    w (eval₂Hom φ x p - eval₂Hom φ y p) ≤ l1 v 1 p * (d * B ^ (d - 1)) * E := by
  have hpos : 0 < B := by positivity
  let b : ℝ≥0 := ⟨B, hpos.le⟩
  have he : 0 ≤ E / B := by positivity
  calc
    _ ≤ l1 v (fun _ => b) p * d * (E / B) :=
      eval₂Hom_sub_le_l1 (r := fun _ => b) hφ he hx hy
        (fun i => (hxy i).trans_eq (mul_div_cancel₀ E hpos.ne').symm) hp
    _ ≤ (l1 v 1 p * B ^ d) * d * (E / B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((l1_const_le v (r := b) hB p).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hp) (apply_nonneg ..)))
        (Nat.cast_nonneg _)) he
    _ = _ := by
      cases d with
      | zero => simp
      | succ d =>
        rw [Nat.succ_sub_one, pow_succ]
        linear_combination (l1 v 1 p * B ^ d * (d.succ : ℝ)) * mul_div_cancel₀ E hpos.ne'

end Seminorm

variable [SeminormedCommRing R] [SeminormedCommRing S]

lemma norm_eval₂Hom_sub_le_pow {φ : R →+* S} {x y : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖eval₂Hom φ x p - eval₂Hom φ y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  eval₂Hom_sub_le_pow (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) hφ hB hE hx hy hxy hp

lemma norm_eval_sub_le_pow {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖eval x p - eval y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  norm_eval₂Hom_sub_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hE hx hy hxy hp

lemma norm_bind₁_sub_le_pow {x y : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖bind₁ x p - bind₁ y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  norm_eval₂Hom_sub_le_pow (φ := C) (by simp) hB hE hx hy hxy hp

end MvPolynomial

namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial
open scoped MvPolynomialNorm

variable {σ τ I J : Type*} {R : Type*} {d : ℕ} {B E : ℝ}

lemma affine_sub [CommRing R] [Fintype σ]
    (M N : Matrix τ σ R) (b c : τ → R) (i : τ) :
    affine M b i - affine N c i = affine (M - N) (b - c) i := by
  simp [affine, sub_mul, Finset.sum_sub_distrib, sub_add_sub_comm]

variable [SeminormedCommRing R] [NormOneClass R]

lemma norm_monoEval_sub_le {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {m : σ →₀ ℕ} (hm : m.degree ≤ d) :
    ‖monoEval m x - monoEval m y‖ ≤ d * B ^ (d - 1) * E := by
  have hp : (monomial m (1 : R)).totalDegree ≤ d :=
    (totalDegree_monomial_le ..).trans hm
  simpa [monoEval, eval_monomial] using norm_eval_sub_le_pow hB hE hx hy hxy hp

lemma norm_evalVec_sub_le {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    (m : Mon σ d) :
    ‖evalVec d x m - evalVec d y m‖ ≤ d * B ^ (d - 1) * E :=
  norm_monoEval_sub_le hB hE hx hy hxy m.le

lemma sum_norm_subMat_sub_le [Fintype J] {f g : τ → MvPolynomial σ R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hf : ∀ i, ‖f i‖ ≤ B) (hg : ∀ i, ‖g i‖ ≤ B)
    (hfg : ∀ i, ‖f i - g i‖ ≤ E)
    {out : I → τ →₀ ℕ} {inp : J → σ →₀ ℕ} (hi : Function.Injective inp)
    {i : I} (ho : (out i).degree ≤ d) :
    ∑ j, ‖subMat out inp f i j - subMat out inp g i j‖ ≤ d * B ^ (d - 1) * E := by
  simp only [subMat_apply, ← coeff_sub]
  exact (sum_norm_coeff_le hi _).trans (norm_monoEval_sub_le hB hE hf hg hfg ho)

variable [Fintype σ] {M N : Matrix τ σ R} {b c : τ → R}

lemma sum_norm_affMat_sub_le_of_sum
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hM : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B)
    (hN : ∀ i, (∑ j, ‖N i j‖) + ‖c i‖ ≤ B)
    (h : ∀ i, (∑ j, ‖M i j - N i j‖) + ‖b i - c i‖ ≤ E)
    (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n - affMat d N c m n‖ ≤ d * B ^ (d - 1) * E := by
  apply sum_norm_subMat_sub_le hB hE _ _ _ Mon.val_injective m.le
  · simpa only [norm_affine]
  · simpa only [norm_affine]
  · simpa only [affine_sub, norm_affine]

lemma norm_affMat_sub_le_of_sum
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hM : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B)
    (hN : ∀ i, (∑ j, ‖N i j‖) + ‖c i‖ ≤ B)
    (h : ∀ i, (∑ j, ‖M i j - N i j‖) + ‖b i - c i‖ ≤ E)
    (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n - affMat d N c m n‖ ≤ d * B ^ (d - 1) * E :=
  le_trans (Finset.single_le_sum (f := fun n => ‖affMat d M b m n - affMat d N c m n‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_sub_le_of_sum hB hE hM hN h m)

end OAI.NumberTheory.Transcendence.PolyAction

namespace OAI.NumberTheory.Transcendence.AGL

open PolyAction MvPolynomial
open scoped MvPolynomialNorm

variable {ι : Type*} [Fintype ι] {d : ℕ}

lemma totalDegree_symPoly_le (m n : Mon ι d) :
    (symPoly ι d m n).totalDegree ≤ d := by
  unfold symPoly
  exact (totalDegree_affMat_le (k := 1) (by simp) (by simp) m n).trans (by simp)

lemma norm_symPoly_le (m n : Mon ι d) :
    ‖symPoly ι d m n‖ ≤ (Fintype.card ι + 1 : ℝ) ^ d := by
  unfold symPoly
  exact (norm_affMat_le (B := 1) le_rfl (by simp) (by simp) m n).trans (by simp)

lemma totalDegree_symInvPoly_le (m n : Mon ι d) :
    (symInvPoly ι d m n).totalDegree ≤ d := by
  unfold symInvPoly
  exact (totalDegree_affMat_le (k := 1) (by simp) (by simp) m n).trans (by simp)

lemma norm_symInvPoly_le (m n : Mon ι d) :
    ‖symInvPoly ι d m n‖ ≤ (Fintype.card ι + 1 : ℝ) ^ d := by
  unfold symInvPoly
  exact (norm_affMat_le (B := 1) le_rfl (by simp) (by simp) m n).trans (by simp)

variable {R : Type*} [SeminormedCommRing R] [NormOneClass R]
variable [DecidableEq ι] {g : AGL ι R} {B : ℝ}

lemma norm_sym_le (hB : 1 ≤ B) (h : ∀ j, ‖g.coord j‖ ≤ B)
    (m n : Mon ι d) :
    ‖(sym d g).val m n‖ ≤ ((Fintype.card ι + 1 : ℝ) * B) ^ d :=
  norm_affMat_le hB (fun i j => h (.lin i j)) (fun i => h (.offset i)) m n

lemma norm_sym_inv_le (hB : 1 ≤ B) (h : ∀ j, ‖g.coord j‖ ≤ B)
    (m n : Mon ι d) :
    ‖(sym d g⁻¹).val m n‖ ≤ ((Fintype.card ι + 1 : ℝ) * B) ^ d :=
  norm_affMat_le hB (fun i j => h (.linInv i j)) (fun i => h (.offsetInv i)) m n

end OAI.NumberTheory.Transcendence.AGL
end

-- === OAI.NumberTheory.Transcendence.Exponential.Lift.Completion ===
section


/-
# The completed polynomial register

We implement the completion in P4 § “An equivariant lift of the probes”.
On variables `y,z` (“lower”, “central”), use a high degree cutoff
and box individual degrees in `z`. Complete with an inert, low
relative dimension summand, so basis vectors have product layout:
an arbitrary y monomial (degree up to the cutoff) paired with
an arbitrary z monomial in the box.

`Book.act` is the representation of triangular affines
`(y,z) ↦ (Ay+u, ℓy + t z + v)` on this register (dual to pullback,
plus the identity on the completion). The basic operations
are linear transport `H`, shears `X`, translations `Y,Z` and
central grading operator `scale`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift

open PolyAction MvPolynomial Matrix

structure Book where
  σ : Type
  τ : Type
  [finY : Fintype σ]
  [finZ : Fintype τ]
  [decY : DecidableEq σ]
  [decZ : DecidableEq τ]
  d : ℕ
  m : ℕ
  [pos : NeZero m]

namespace Book

instance (x : Book) : Fintype x.σ := x.finY
instance (x : Book) : Fintype x.τ := x.finZ
instance (x : Book) : DecidableEq x.σ := x.decY
instance (x : Book) : DecidableEq x.τ := x.decZ
instance (x : Book) : NeZero x.m := x.pos

variable (b : Book)

abbrev Lower := Mon b.σ b.d
abbrev Pages := b.τ → Fin b.m
abbrev Leaf := b.Lower × b.Pages

def powers (p : b.Leaf) : b.σ ⊕ b.τ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim p.1.val fun i => (p.2 i).val)

def wt (z : b.Pages) := ∑ i, (z i).val

@[simp] lemma powers_inl (p : b.Leaf) (i) : b.powers p (.inl i) = p.1.val i := rfl
@[simp] lemma powers_inr (p : b.Leaf) (i) : b.powers p (.inr i) = (p.2 i).val := rfl

lemma powers_injective : Function.Injective b.powers := by
  intro p q h
  refine Prod.ext (Mon.ext (Finsupp.ext fun i => ?_)) (funext fun i => Fin.ext ?_)
  · rw [← powers_inl, ← powers_inl, h]
  · rw [← powers_inr, ← powers_inr, h]

lemma degree_powers (p : b.Leaf) :
    (b.powers p).degree = p.1.val.degree + b.wt p.2 := by
  simp [Finsupp.degree_eq_sum, wt, Fintype.sum_sum_type]

lemma powers_surj (a : b.σ ⊕ b.τ →₀ ℕ) (ha : a.degree ≤ b.d)
    (hm : ∀ i, a (.inr i) < b.m) : a ∈ Set.range b.powers := by
  let a' : b.σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => a (.inl i)
  have hae : a'.degree ≤ b.d := by
    rw [Finsupp.degree_eq_sum]
    rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type] at ha
    exact le_trans (Nat.le_add_right ..) ha
  exact ⟨(⟨a', hae⟩, fun i => ⟨_, hm i⟩), Finsupp.ext fun i => by cases i <;> rfl⟩

abbrev Good (p : b.Leaf) := (b.powers p).degree ≤ b.d

/-- Weight including zero on the completion. -/
def weight (p : b.Leaf) := if b.Good p then b.wt p.2 else 0

section Operations

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (A : Matrix b.σ b.σ R) (ℓ : Matrix b.τ b.σ R)
  (t : R) (u : b.σ → R) (v : b.τ → R)

def lin : Matrix (b.σ ⊕ b.τ) (b.σ ⊕ b.τ) R :=
  fromBlocks A 0 ℓ (t • 1)

def raw : Matrix b.Leaf b.Leaf R :=
  subMat b.powers b.powers (affine (b.lin A ℓ t) (Sum.elim u v))

def act : Matrix b.Leaf b.Leaf R :=
  .of fun p q => if b.Good p then b.raw A ℓ t u v p q else (1 : Matrix _ _ R) p q

lemma support {p : b.Leaf} (hp : b.Good p) :
    ∀ n ∈ (monoEval (b.powers p) (affine (b.lin A ℓ t) (Sum.elim u v))).support,
      n.degree ≤ b.d ∧ n ∈ Set.range b.powers := by
  intro n hn
  let r (a c : b.σ ⊕ b.τ →₀ ℕ) :=
    c.degree ≤ a.degree ∧ ∀ i, c (.inr i) ≤ a (.inr i)
  have h : r (b.powers p) n := by
    refine mem_support_monoEval_affine_rel r (by simp [r]) ?_ ?_ (by simp [r]) hn
    · rintro a a' c c' ⟨ha, hc⟩ ⟨ha', hc'⟩
      exact ⟨by simpa using add_le_add ha ha', fun i => add_le_add (hc i) (hc' i)⟩
    · refine fun i j hij => ⟨by simp, ?_⟩
      cases j with
      | inl => simp [Finsupp.single_apply]
      | inr j =>
        have : i = Sum.inr j := by
          cases i <;> contrapose! hij <;> simp_all [lin, one_apply]
        simp [this]
  have hd := h.1.trans hp
  exact ⟨hd, b.powers_surj _ hd fun i =>
    (h.2 i).trans_lt (by rw [powers_inr]; exact (p.2 i).isLt)⟩

lemma act_good {p : b.Leaf} (hp : b.Good p) (q) :
    b.act A ℓ t u v p q = b.raw A ℓ t u v p q := if_pos hp

lemma act_bad {p : b.Leaf} (hp : ¬ b.Good p) (q) :
    b.act A ℓ t u v p q = (1 : Matrix _ _ R) p q := if_neg hp

section Comp

variable (A' : Matrix b.σ b.σ R) (ℓ' : Matrix b.τ b.σ R)
  (t' : R) (u' : b.σ → R) (v' : b.τ → R)

lemma lin_mul :
    b.lin A ℓ t * b.lin A' ℓ' t' =
    b.lin (A * A') (ℓ * A' + t • ℓ') (t * t') := by
  simp [lin, fromBlocks_multiply, smul_smul]
  rw [mul_comm t]

lemma lin_comp :
    b.lin A ℓ t *ᵥ Sum.elim u' v' + Sum.elim u v =
    Sum.elim (A *ᵥ u' + u) (ℓ *ᵥ u' + t • v' + v) := by
  funext i
  cases i <;> simp [lin, fromBlocks_mulVec, Function.comp_def, smul_mulVec]

lemma raw_mul {p : b.Leaf} (hp : b.Good p) (q) :
    (b.raw A ℓ t u v * b.raw A' ℓ' t' u' v') p q =
    b.raw (A * A') (ℓ * A' + t • ℓ') (t * t')
      (A *ᵥ u' + u) (ℓ *ᵥ u' + t • v' + v) p q := by
  unfold raw
  rw [subMat_mul_apply_of_support b.powers_injective
    (fun n hn => (b.support _ _ _ _ _ hp n hn).2)]
  simp_rw [bind₁_affine_affine, lin_mul, lin_comp]

lemma act_mul :
    b.act A ℓ t u v * b.act A' ℓ' t' u' v' =
    b.act (A * A') (ℓ * A' + t • ℓ') (t * t')
      (A *ᵥ u' + u) (ℓ *ᵥ u' + t • v' + v) := by
  ext p q
  by_cases hp : b.Good p
  · rw [act_good _ _ _ _ _ _ hp, ← raw_mul _ _ _ _ _ _ _ _ _ _ _ hp, mul_apply, mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [act_good _ _ _ _ _ _ hp]
    by_cases hk : b.raw A ℓ t u v p k = 0
    · simp [hk]
    rw [act_good _ _ _ _ _ _ (show b.Good k from
      (b.support A ℓ t u v hp _ (mem_support_iff.mpr hk)).1)]
  · rw [mul_apply]
    simp [b.act_bad _ _ _ _ _ hp, one_apply]

end Comp

lemma lin_one : b.lin (1 : Matrix _ _ R) 0 1 = 1 := by
  simp [lin]

lemma act_one : b.act (1 : Matrix _ _ R) 0 1 0 0 = 1 := by
  have he : Sum.elim (0 : b.σ → R) (0 : b.τ → R) = 0 := funext fun i => by cases i <;> rfl
  ext p q
  simp [act, raw, he, lin_one, subMat_X _ b.powers_injective]

lemma map_lin (φ : R →+* S) :
    (b.lin A ℓ t).map φ = b.lin (A.map φ) (ℓ.map φ) (φ t) := by
  ext i j
  cases i <;> cases j <;> simp [lin, one_apply]
  split_ifs <;> simp

lemma map_raw (φ : R →+* S) :
    (b.raw A ℓ t u v).map φ =
    b.raw (A.map φ) (ℓ.map φ) (φ t) (φ ∘ u) (φ ∘ v) := by
  have he : φ ∘ Sum.elim u v = Sum.elim (φ ∘ u) (φ ∘ v) :=
    funext fun i => by cases i <;> rfl
  simp_rw [raw, map_subMat, map_affine, map_lin, he]

lemma map_act (φ : R →+* S) :
    (b.act A ℓ t u v).map φ =
    b.act (A.map φ) (ℓ.map φ) (φ t) (φ ∘ u) (φ ∘ v) := by
  ext p q
  simp only [act, Matrix.map_apply, of_apply]
  split_ifs
  · exact congrFun (congrFun (b.map_raw A ℓ t u v φ) p) q
  · simp [one_apply]

def H := b.act A 0 1 0 0
def X := b.act 1 ℓ 1 0 0
def Y := b.act 1 0 1 u 0
def Z := b.act 1 0 1 0 v
def scale := b.act 1 0 t 0 0

@[simp] lemma H_one : b.H (1 : Matrix b.σ b.σ R) = 1 :=
  b.act_one

lemma H_mul (A' : Matrix b.σ b.σ R) :
    b.H A * b.H A' = b.H (A * A') := by
  simp [H, act_mul]

lemma map_H (φ : R →+* S) :
    (b.H A).map φ = b.H (A.map φ) := by
  simp [H, map_act, Function.comp_def]
  rfl

@[simp] lemma X_zero : b.X (0 : Matrix b.τ b.σ R) = 1 :=
  b.act_one

lemma X_mul (ℓ' : Matrix b.τ b.σ R) :
    b.X ℓ * b.X ℓ' = b.X (ℓ + ℓ') := by
  simp [X, act_mul]

lemma map_X (φ : R →+* S) :
    (b.X ℓ).map φ = b.X (ℓ.map φ) := by
  simp [X, map_act, Function.comp_def]
  rfl

@[simp] lemma Y_zero : b.Y (0 : b.σ → R) = 1 :=
  b.act_one

lemma Y_mul (u' : b.σ → R) :
    b.Y u * b.Y u' = b.Y (u + u') := by
  simp [Y, act_mul, add_comm]

lemma map_Y (φ : R →+* S) :
    (b.Y u).map φ = b.Y (φ ∘ u) := by
  simp [Y, map_act, Function.comp_def]
  rfl

@[simp] lemma Z_zero : b.Z (0 : b.τ → R) = 1 :=
  b.act_one

lemma Z_mul (v' : b.τ → R) :
    b.Z v * b.Z v' = b.Z (v + v') := by
  simp [Z, act_mul, add_comm]

lemma map_Z (φ : R →+* S) :
    (b.Z v).map φ = b.Z (φ ∘ v) := by
  simp [Z, map_act, Function.comp_def]
  rfl

@[simp] lemma scale_one : b.scale (1 : R) = 1 :=
  b.act_one

lemma scale_mul (t' : R) :
    b.scale t * b.scale t' = b.scale (t * t') := by
  simp [scale, act_mul]

lemma map_scale (φ : R →+* S) :
    (b.scale t).map φ = b.scale (φ t) := by
  simp [scale, map_act, Function.comp_def]
  rfl

lemma X_H : b.X ℓ * b.H A = b.H A * b.X (ℓ * A) := by
  simp [X, H, act_mul]

lemma H_Y : b.H A * b.Y u = b.Y (A *ᵥ u) * b.H A := by
  simp [Y, H, act_mul]

lemma X_Y :
    b.X ℓ * b.Y u = b.Y u * b.X ℓ * b.Z (ℓ *ᵥ u) := by
  simp [X, Y, Z, act_mul]

lemma Z_X : b.Z v * b.X ℓ = b.X ℓ * b.Z v := by
  simp [Z, X, act_mul]

lemma Z_Y : b.Z v * b.Y u = b.Y u * b.Z v := by
  simp [Z, Y, act_mul]

lemma Z_H : b.Z v * b.H A = b.H A * b.Z v := by
  simp [Z, H, act_mul]

lemma scale_X : b.scale t * b.X ℓ = b.X (t • ℓ) * b.scale t := by
  simp [scale, X, act_mul]

lemma scale_Y : b.scale t * b.Y u = b.Y u * b.scale t := by
  simp [scale, Y, act_mul]

lemma scale_H : b.scale t * b.H A = b.H A * b.scale t := by
  simp [scale, H, act_mul]

lemma scale_Z : b.scale t * b.Z v = b.Z (t • v) * b.scale t := by
  simp [scale, Z, act_mul]

lemma scale_eq : b.scale t = diagonal fun p => t ^ b.weight p := by
  ext p q
  rw [scale, diagonal_apply]
  by_cases hp : b.Good p
  · have hl : b.lin 1 0 t = diagonal (Sum.elim (fun _ => 1) fun _ => t) := by
      ext i j
      cases i <;> cases j <;> simp [lin, diagonal_apply, one_apply]
    rw [b.act_good _ _ _ _ _ hp, raw, subMat_apply, hl,
        show Sum.elim (0 : b.σ → R) (0 : b.τ → R) = 0 by ext i; cases i <;> rfl,
        monoEval_affine_diagonal, coeff_monomial_apply, weight, if_pos hp]
    simp [b.powers_injective.eq_iff, monoEval_prod, Fintype.prod_sum_type,
      Finset.prod_pow_eq_pow_sum, wt]
  · rw [b.act_bad _ _ _ _ _ hp, weight, if_neg hp, pow_zero, one_apply]

/-- On rows not belonging to the completion, a z translation factors
across central cells. -/
lemma Z_good {p : b.Leaf} (hp : b.Good p) (q : b.Leaf) :
    b.Z v p q = (1 : Matrix _ _ R) p.1 q.1 *
      ∏ i, (((p.2 i).val.choose (q.2 i).val : R) *
        v i ^ ((p.2 i).val - (q.2 i).val)) := by
  have h :=
    coeff_monoEval_affine_shift_prod (0 : b.σ → R) p.1.val q.1.val
  change affMat b.d 1 0 p.1 q.1 = _ at h
  rw [affMat_one] at h
  rw [Z, b.act_good _ _ _ _ _ hp, raw, subMat_apply, lin_one,
    coeff_monoEval_affine_shift_prod, Fintype.prod_sum_type, h]
  rfl

end Operations

section Complexity

lemma totalDegree_H_le {R I : Type*} [CommSemiring R] {r : ℕ}
    {A : Matrix b.σ b.σ (MvPolynomial I R)} (hA : ∀ i j, (A i j).totalDegree ≤ r) (p q) :
    (b.H A p q).totalDegree ≤ b.d * r := by
  unfold H
  by_cases hp : b.Good p
  · rw [b.act_good _ _ _ _ _ hp, raw]
    refine (totalDegree_subMat_le _ _ (d := r) (fun i => ?_) _ _).trans
      (Nat.mul_le_mul_right _ hp)
    refine coeff_affine_prop (fun p => totalDegree p ≤ r) (by simp) (fun j => ?_)
      (by cases i <;> simp)
    cases i <;> cases j <;> simp [lin, hA, one_apply]
    split_ifs <;> simp
  · rw [b.act_bad _ _ _ _ _ hp, one_apply]
    split_ifs <;> simp

lemma norm_H_le {R : Type*} [SeminormedCommRing R] [NormOneClass R] {r : ℝ} (hr : 1 ≤ r)
    {A : Matrix b.σ b.σ R} (hA : ∀ i j, ‖A i j‖ ≤ r) (p q) :
    ‖b.H A p q‖ ≤ ((Fintype.card (b.σ ⊕ b.τ) + 1 : ℝ) * r) ^ b.d := by
  have hr0 := zero_le_one.trans hr
  have hbase : 1 ≤ ((Fintype.card (b.σ ⊕ b.τ) + 1 : ℝ) * r) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) hr
  unfold H
  by_cases hp : b.Good p
  · rw [b.act_good _ _ _ _ _ hp, raw]
    refine (norm_subMat_le (zero_le_one.trans hbase)
      (norm_affine_le (fun i j => ?_) (fun i => by cases i <;> simp [hr0])) _ _ _ _).trans
      (pow_le_pow_right₀ hbase hp)
    cases i <;> cases j <;> simp [lin, one_apply, hA, hr0]
    split_ifs <;> simp [hr, hr0]
  · refine le_trans ?_ (one_le_pow₀ hbase)
    rw [b.act_bad _ _ _ _ _ hp, one_apply]
    split_ifs <;> simp

end Complexity

section Waste

open Fintype

lemma wt_le (z : b.Pages) : b.wt z ≤ card b.τ * b.m :=
  (Finset.sum_le_sum (fun i _ => (z i).isLt.le)).trans (by simp)

private lemma shell (d k z : ℕ) (hz : z ≤ d) :
    ((d+k).choose k - (d-z+k).choose k) * d ≤
      z * k * (d+k).choose k := by
  cases k with
  | zero => simp
  | succ k =>
    have h : (d+k.succ).choose k.succ ≤
        (d-z+k.succ).choose k.succ + z * (d+k).choose k := by
      induction z with
      | zero => simp
      | succ z ih =>
        specialize ih (by omega)
        apply ih.trans
        rw [show d-z+k.succ = (d-z.succ+k.succ).succ by omega,
          Nat.choose_succ_succ, Nat.succ_mul]
        have := Nat.choose_le_choose k (show d-z.succ+k.succ ≤ d+k by omega)
        simp only [Nat.succ_eq_add_one] at *
        omega
    calc
      _ ≤ (z * (d+k).choose k) * (d+k).succ :=
        Nat.mul_le_mul (Nat.sub_le_iff_le_add'.mpr h) (by omega)
      _ = z * ((d+k).succ * (d+k).choose k) := by ac_rfl
      _ = _ := by
        rw [Nat.succ_eq_add_one, Nat.add_one_mul_choose_eq]
        rw [add_assoc]
        ac_rfl

private lemma lower_count (z : ℕ) (hz : z ≤ b.d) :
    (card b.Lower - card (Mon b.σ (b.d-z))) * b.d ≤
      z * card b.σ * card b.Lower := by
  unfold Lower
  rw [Mon.card, Mon.card]
  exact shell _ _ z hz

lemma bad_count (hz : card b.τ * b.m ≤ b.d) :
    card {p // ¬ b.Good p} * b.d ≤
      (card b.τ * b.m * card b.σ) * card b.Leaf := by
  let z := card b.τ * b.m
  let g (m : Mon b.σ (b.d-z)) : b.Lower := ⟨m.val, m.le.trans (Nat.sub_le ..)⟩
  let f (p : Mon b.σ (b.d-z) × b.Pages) : {p // b.Good p} := ⟨(g p.1, p.2), by
    rw [Good, degree_powers]
    exact (Nat.add_le_add p.1.le (b.wt_le p.2)).trans (Nat.sub_add_cancel hz).le⟩
  have hg : Function.Injective g := fun _ _ e => Mon.ext (congrArg (@Mon.val b.σ b.d) e)
  have hf : Function.Injective f := fun _ _ e =>
    Prod.ext (hg (congrArg (·.val.1) e)) (congrArg (·.val.2) e)
  have h := card_le_of_injective f hf
  rw [card_subtype_compl, card_prod]
  rw [card_prod] at h
  apply (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left h (card b.Lower * card b.Pages))).trans
  rw [← Nat.sub_mul, mul_right_comm, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (b.lower_count z hz)

/-- Relative dimension of the trivial completion. -/
def waste : ℝ := card {p // ¬ b.Good p} / (card b.Leaf : ℝ)

lemma waste_nonneg : 0 ≤ b.waste := by unfold waste; positivity

lemma waste_le (hd : 0 < b.d) (hz : card b.τ * b.m ≤ b.d) :
    b.waste ≤ (card b.τ * b.m * card b.σ : ℝ) / b.d := by
  unfold waste
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr card_pos) (by positivity)]
  exact_mod_cast b.bad_count hz

end Waste

private def pagesPow (z : b.Pages) : b.τ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (z i).val

lemma H_good {R : Type*} [CommSemiring R] (A : Matrix b.σ b.σ R) {p : b.Leaf}
    (hp : b.Good p) (q) :
    b.H A p q = affMat b.d A 0 p.1 q.1 * (1 : Matrix _ _ R) p.2 q.2 := by
  rw [H, b.act_good _ _ _ _ _ hp, raw, subMat_apply]
  let f := affine (b.lin A 0 1) (Sum.elim 0 0)
  let e := sumAlgEquiv R b.σ b.τ
  have hl (i) : e (f (.inl i)) = MvPolynomial.map C (affine A 0 i) := by
    simp [f, affine, lin, Fintype.sum_sum_type, e]
  have hr (i) : e (f (.inr i)) = C (MvPolynomial.X i) := by
    simp [f, affine, lin, Fintype.sum_sum_type, e, one_apply]
  change coeff (b.powers q) (monoEval (b.powers p) f) = _
  have h :
      e (monoEval (b.powers p) f) = MvPolynomial.map C (monoEval p.1.val (affine A 0)) *
        C (monoEval (b.pagesPow p.2) MvPolynomial.X) := by
    simp only [monoEval_prod, map_mul, map_prod, map_pow, Fintype.prod_sum_type,
      powers_inl, powers_inr, hl, hr]
    rfl

  have hi : Function.Injective b.pagesPow := by
    intro z z' hz
    have hz' := Finsupp.equivFunOnFinite.symm.injective hz
    exact funext fun i => Fin.ext (congrFun hz' i)
  dsimp only [e] at h
  have he : b.powers q = q.1.val.sumElim (b.pagesPow q.2) := by
    ext i
    cases i <;> rfl
  erw [he, ← coeff_coeff_sumAlgEquiv, h, mul_comm, coeff_C_mul_apply, coeff_map_apply,
    mul_comm, coeff_C_mul_apply,
    monoEval_X, coeff_monomial_apply, affMat_apply, one_apply]
  simp [hi.eq_iff]


end Book
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Lift.Weyl ===
set_option synthInstance.maxSize 1024 in
section


/-
# A common Heisenberg register

For papers 3 and 4. This file: register design, raw instructions and
the Weyl laws (within a block, then globally).

We keep the workspace representative `y` (one column of coordinates
per column label) and `x` (a matrix of linear forms packed across all
row labels). Their commutator pairing is just matrix product, giving
one vector per cell.

Two parallel realizations are used:
* finite semantics modulo n. The central coordinates act by a
  representation on one pad per cell (e.g. translations, or phases).
* polynomial register. Each cell sees the central shift as a scalar.

`Layout` arranges the coordinates. Our matrices and formulas don't
need any group presentation: just the indicated pairings and
operations. Products of commands act with the **rightmost** first.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Matrix MatrixApprox
open scoped Kronecker

-- Instance terms for the finite state layout, with multiple matrices,
-- function spaces and products, can legitimately be large.

/-- `V` indexes carrier coordinates, `T` the coordinates of a central
vector. Other parameters are level n, degree d, scalar shift register
size m, row/column labels, and the tag type `Pad` at each cell. -/
structure Layout where
  n : ℕ
  [pos : NeZero n]
  V : Type
  T : Type
  Row : Type
  Col : Type
  Pad : Type
  [finV : Fintype V]
  [decV : DecidableEq V]
  [finT : Fintype T]
  [decT : DecidableEq T]
  [finRow : Fintype Row]
  [decRow : DecidableEq Row]
  [finCol : Fintype Col]
  [decCol : DecidableEq Col]
  [finPad : Fintype Pad]
  [decPad : DecidableEq Pad]
  [nePad : Nonempty Pad]
  d : ℕ
  m : ℕ
  [mpos : NeZero m]

namespace Layout
instance (x : Layout) : NeZero x.n := x.pos
instance (x : Layout) : Fintype x.V := x.finV
instance (x : Layout) : DecidableEq x.V := x.decV
instance (x : Layout) : Fintype x.T := x.finT
instance (x : Layout) : DecidableEq x.T := x.decT
instance (x : Layout) : Fintype x.Row := x.finRow
instance (x : Layout) : DecidableEq x.Row := x.decRow
instance (x : Layout) : Fintype x.Col := x.finCol
instance (x : Layout) : DecidableEq x.Col := x.decCol
instance (x : Layout) : Fintype x.Pad := x.finPad
instance (x : Layout) : DecidableEq x.Pad := x.decPad
instance (x : Layout) : Nonempty x.Pad := x.nePad
instance (x : Layout) : NeZero x.m := x.mpos

variable (L : Layout)

abbrev Cell := L.Col × L.Row
abbrev Axis := L.Col × L.V
abbrev Lens := L.Row × L.T
abbrev Zn := ZMod L.n

abbrev XDir (R : Type*) := Matrix L.Lens L.V R
abbrev YDir (R : Type*) := Matrix L.V L.Col R
abbrev ZDir (R : Type*) := Matrix L.Lens L.Col R
abbrev Shear (R : Type*) := Matrix L.Row L.V R

abbrev XY := L.XDir L.Zn × L.YDir L.Zn

abbrev book : Book := { σ := L.Axis, τ := L.Cell, d := L.d, m := L.m }

abbrev Leaf := L.book.Leaf
abbrev PadAll := L.Cell → L.Pad
abbrev Reg := L.Leaf × L.PadAll
abbrev Shell (H : Type) := L.XY × H
abbrev State (H : Type) := L.Reg × L.Shell H

abbrev PadRule (R : Type*) := (L.T → L.Zn) → Matrix L.Pad L.Pad R

variable {H : Type} {R S : Type*}

def cell (z : L.ZDir R) (c : L.Cell) : L.T → R :=
  fun i => z (c.2, i) c.1

def padAll [CommMonoid R] (p : L.PadRule R) (z : L.ZDir L.Zn) :
    Matrix L.PadAll L.PadAll R :=
  piKronecker fun c => p (L.cell z c)

structure PadRep [Semiring R] (p : L.PadRule R) : Prop where
  zero : p 0 = 1
  add (x y) : p (x + y) = p x * p y

section Blocks
variable [CommSemiring R] [CommSemiring S]

def hBlock (a : Matrix L.V L.V R) : Matrix L.Reg L.Reg R :=
  L.book.H (1 ⊗ₖ a) ⊗ₖ 1

def xBlock (p : L.PadRule R) (z : L.ZDir L.Zn) (r : L.Shear R) :
    Matrix L.Reg L.Reg R :=
  L.book.X (1 ⊗ₖ r) ⊗ₖ L.padAll p z

def yBlock (v : L.YDir R) : Matrix L.Reg L.Reg R :=
  L.book.Y v.vec ⊗ₖ 1

def zBlock (p : L.PadRule R) (z : L.ZDir L.Zn) (w : Matrix L.Row L.Col R) :
    Matrix L.Reg L.Reg R :=
  L.book.Z w.vec ⊗ₖ L.padAll p z

lemma padAll_zero {p : L.PadRule R} (hp : L.PadRep p) :
    L.padAll p 0 = 1 := by
  change piKronecker (fun _ : L.Cell => p 0) = _
  rw [hp.zero, piKronecker_one]

lemma padAll_add {p : L.PadRule R} (hp : L.PadRep p) (z z' : L.ZDir L.Zn) :
    L.padAll p (z + z') = L.padAll p z * L.padAll p z' := by
  change piKronecker (fun i => p (L.cell z i + L.cell z' i)) = _
  simp_rw [hp.add]
  rw [piKronecker_mul]
  rfl

lemma map_padAll (p : L.PadRule R) (z) (φ : R →+* S) :
    (L.padAll p z).map φ = L.padAll (fun a => (p a).map φ) z :=
  (piKronecker_map _ φ).symm

variable (a a' : Matrix L.V L.V R) (v v' : L.YDir R)
variable (p : L.PadRule R) (z z' : L.ZDir L.Zn)
variable (r r' : L.Shear R) (w w' : Matrix L.Row L.Col R)

lemma map_hBlock (φ : R →+* S) :
    (L.hBlock a).map φ = L.hBlock (a.map φ) := by
  simp [hBlock, map_kronecker, Book.map_H]

lemma map_xBlock (φ : R →+* S) :
    (L.xBlock p z r).map φ = L.xBlock (fun a => (p a).map φ) z (r.map φ) := by
  simp [xBlock, map_kronecker, Book.map_X, map_padAll]

lemma map_yBlock (φ : R →+* S) :
    (L.yBlock v).map φ = L.yBlock (v.map φ) := by
  simp [yBlock, map_kronecker, Book.map_Y, vec_map]

@[simp] lemma hBlock_one :
    L.hBlock (1 : Matrix _ _ R) = 1 := by simp [hBlock]

lemma hBlock_mul :
    L.hBlock a * L.hBlock a' = L.hBlock (a * a') := by
  simp [hBlock, ← mul_kronecker_mul, Book.H_mul]

@[simp] lemma yBlock_zero :
    L.yBlock (0 : L.YDir R) = 1 := by simp [yBlock]

lemma yBlock_mul :
    L.yBlock v * L.yBlock v' = L.yBlock (v + v') := by
  simp [yBlock, ← mul_kronecker_mul, Book.Y_mul]

lemma xBlock_hBlock :
    L.xBlock p z r * L.hBlock a = L.hBlock a * L.xBlock p z (r * a) := by
  simp [xBlock, hBlock, ← mul_kronecker_mul, Book.X_H]

lemma hBlock_yBlock :
    L.hBlock a * L.yBlock v = L.yBlock (a * v) * L.hBlock a := by
  simp [hBlock, yBlock, ← mul_kronecker_mul, Book.H_Y, ← vec_mul_eq_mulVec]

variable {p} (hp : L.PadRep p)
include hp

lemma xBlock_zero : L.xBlock p 0 0 = 1 := by
  simp [xBlock, L.padAll_zero hp]

lemma zBlock_zero : L.zBlock p 0 0 = 1 := by
  simp [zBlock, L.padAll_zero hp]

lemma xBlock_mul :
    L.xBlock p z r * L.xBlock p z' r' = L.xBlock p (z + z') (r + r') := by
  simp [xBlock, ← mul_kronecker_mul, Book.X_mul, L.padAll_add hp, kronecker_add]

lemma zBlock_mul :
    L.zBlock p z w * L.zBlock p z' w' = L.zBlock p (z + z') (w + w') := by
  simp [zBlock, ← mul_kronecker_mul, Book.Z_mul, L.padAll_add hp]

lemma xBlock_yBlock :
    L.xBlock p (z + z') r * L.yBlock v =
      L.yBlock v * L.xBlock p z r * L.zBlock p z' (r * v) := by
  simp [xBlock, yBlock, zBlock, ← mul_kronecker_mul, Book.X_Y, L.padAll_add hp,
    ← vec_mul_eq_mulVec]

lemma zBlock_xBlock :
    L.zBlock p z w * L.xBlock p z' r = L.xBlock p z' r * L.zBlock p z w := by
  simp [zBlock, xBlock, ← mul_kronecker_mul, Book.Z_X, ← L.padAll_add hp, add_comm]

end Blocks

/- ## Instructions

Raw X and Y have a finite increment depending on the spine,
and a polynomial shear or translation. X also acts on pads via
the product of its finite increment with current finite Y-state.
-/

def advX (dx : H → L.XDir L.Zn) : Equiv.Perm (L.Shell H) where
  toFun s := ((s.1.1 + dx s.2, s.1.2), s.2)
  invFun s := ((s.1.1 - dx s.2, s.1.2), s.2)
  left_inv s := by simp
  right_inv s := by simp

def advY (dy : H → L.YDir L.Zn) : Equiv.Perm (L.Shell H) where
  toFun s := ((s.1.1, s.1.2 + dy s.2), s.2)
  invFun s := ((s.1.1, s.1.2 - dy s.2), s.2)
  left_inv s := by simp
  right_inv s := by simp

def advH (σ : Equiv.Perm H) : Equiv.Perm (L.Shell H) :=
  Equiv.prodCongr (.refl L.XY) σ

@[simp] lemma advX_apply (dx : H → L.XDir L.Zn) (s) :
    L.advX dx s = ((s.1.1 + dx s.2, s.1.2), s.2) := rfl

@[simp] lemma advY_apply (dy : H → L.YDir L.Zn) (s) :
    L.advY dy s = ((s.1.1, s.1.2 + dy s.2), s.2) := rfl

@[simp] lemma advH_apply (σ : Equiv.Perm H) (s) :
    L.advH σ s = (s.1, σ s.2) := rfl

section
variable [DecidableEq H] [CommSemiring R] [CommSemiring S]
variable (p : L.PadRule R) (dx : H → L.XDir L.Zn) (dy : H → L.YDir L.Zn)
  (r : L.Shear R) (v : L.YDir R)

/-- X instruction (including pad action). -/
def rawX : Matrix (L.State H) (L.State H) R :=
  route (L.advX dx) fun s => L.xBlock p (dx s.2 * s.1.2) r

/-- Y instruction. -/
def rawY : Matrix (L.State H) (L.State H) R :=
  route (L.advY dy) fun _ => L.yBlock v

lemma map_rawX (φ : R →+* S) :
    (L.rawX p dx r).map φ = L.rawX (fun a => (p a).map φ) dx (r.map φ) := by
  simp [rawX, map_route, map_xBlock]

lemma map_rawY (φ : R →+* S) :
    (L.rawY dy v).map φ = L.rawY dy (v.map φ) := by
  simp [rawY, map_route, map_yBlock]

end

section Inflate

def inflateEquiv (H : Type) : ((H × L.Leaf) × (L.XY × L.PadAll)) ≃ L.State H where
  toFun := fun ((h, k), (xy, j)) => ((k, j), (xy, h))
  invFun := fun ((k, j), (xy, h)) => ((h, k), (xy, j))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Lift a drive command to the layout register by replication. -/
def inflate [Semiring R] (a : Matrix (H × L.Leaf) (H × L.Leaf) R) :
    Matrix (L.State H) (L.State H) R :=
  reindex (L.inflateEquiv H) (L.inflateEquiv H) (a ⊗ₖ 1)

variable [Semiring R] (a : Matrix (H × L.Leaf) (H × L.Leaf) R)

lemma inflate_apply (t s : L.State H) :
    L.inflate a t s =
      if t.2.1 = s.2.1 ∧ t.1.2 = s.1.2 then
        a (t.2.2, t.1.1) (s.2.2, s.1.1) else 0 := by
  change a (t.2.2,t.1.1) (s.2.2,s.1.1) * (1 : Matrix _ _ R) (t.2.1, t.1.2) (s.2.1, s.1.2) = _
  simp [one_apply]

lemma map_inflate [Semiring S] (φ : R →+* S) :
    (L.inflate a).map φ = L.inflate (a.map φ) := by
  rw [inflate, map_reindex, map_kronecker]
  simp [inflate]

end Inflate

open Fintype in
lemma near_inflate [NormedField R] [Fintype H]
    {a b : Matrix (H × L.Leaf) (H × L.Leaf) R} {r e : ℝ}
    (h : Near (r * card (H × L.Leaf)) e a b) :
    Near (r * card (L.State H)) e (L.inflate a) (L.inflate b) := by
  rw [inflate, inflate, ← card_congr (L.inflateEquiv H), card_prod, Nat.cast_mul, ← mul_assoc]
  rw [← add_zero e]
  exact (h.kronecker_right MatSmall.one).reindex _ _

lemma small_inflate [NormedField R]
    {a : Matrix (H × L.Leaf) (H × L.Leaf) R} {u : ℝ}
    (h : MatSmall u a) :
    MatSmall u (L.inflate a) := by
  rw [inflate, ← add_zero u]
  exact (h.kronecker MatSmall.one).reindex _ _

/- ## The exact system

At a reference or saving place we arrange for the finite and
polynomial actions to have the required interaction. Finite
increments are expressed using a moving frame; we can twist to
keep the raw finite formulas the same even across two frame systems.
At a place of interest, use current Betti coordinates unless specified.
-/

section Sense
variable {α : Type}

def sense [Zero R] (ℓ : L.T → R) : Matrix L.Row L.Lens R :=
  .of fun i j => if i = j.1 then ℓ j.2 else 0

lemma sense_mul [Semiring R] (ℓ : L.T → R) (a : Matrix L.Lens α R) (i j) :
    (L.sense ℓ * a) i j = ℓ ⬝ᵥ fun t => a (i,t) j := by
  rw [mul_apply, Fintype.sum_prod_type]
  simp [sense, dotProduct]

def repeatRows [CommSemiring R] (r : GL L.T R) : GL L.Lens R where
  val := 1 ⊗ₖ r.val
  inv := 1 ⊗ₖ r⁻¹.val
  val_inv := by simp [← mul_kronecker_mul]
  inv_val := by simp [← mul_kronecker_mul]

lemma cell_repeatRows [CommSemiring R] (r : GL L.T R) (z : L.ZDir R) (c : L.Cell) :
    L.cell ((L.repeatRows r).val * z) c = r.val *ᵥ L.cell z c := by
  ext i
  change ((((1 : Matrix L.Row L.Row R) ⊗ₖ r.val) * z) (c.2,i) c.1) = _
  simp [mul_apply, Fintype.sum_prod_type, one_apply, mulVec, dotProduct, cell]

end Sense

/-- The comparison and pad of a complex realization, independent of spine. -/
structure System where
  C : GL L.V ℂ
  ℓ : L.T → ℂ
  /-- Sends current central coordinates to pad's coordinates. -/
  twist : GL L.T L.Zn
  p : L.PadRule ℂ
  padRep : L.PadRep p


namespace System
variable {L} (S : System L)

/-- Sends current X (or Z) coordinates to raw. -/
def turn := L.repeatRows S.twist

variable (a b : GL L.V ℤ)
variable (x x' : L.XDir ℤ) (y y' : L.YDir ℤ) (z z' : L.ZDir ℤ)

/-- dR action on V of a current Betti transformation. -/
def lin : Matrix L.V L.V ℂ := S.C.val * (Matrix.map a.val (Int.castRingHom ℂ)) * S.C⁻¹.val

def shear : L.Shear ℂ := L.sense S.ℓ * (Matrix.map x (Int.castRingHom ℂ)) * S.C⁻¹.val

def liftY := S.C.val * (Matrix.map y (Int.castRingHom ℂ))

def liftZ := L.sense S.ℓ * (Matrix.map z (Int.castRingHom ℂ))

def dx (x : L.XDir ℤ) (f : GL L.V L.Zn) : L.XDir L.Zn :=
  S.turn.val * (Matrix.map x (Int.castRingHom L.Zn)) * f.val

def HB := L.hBlock (S.lin a)

def XB (u : L.YDir L.Zn) :=
  L.xBlock S.p (S.turn.val * (Matrix.map x (Int.castRingHom L.Zn)) * u) (S.shear x)

def YB := L.yBlock (S.liftY y)

def ZB := L.zBlock S.p (S.turn.val * (Matrix.map z (Int.castRingHom L.Zn))) (S.liftZ z)

lemma lin_one : S.lin 1 = 1 := by simp [lin]

lemma lin_mul : S.lin (a * b) = S.lin a * S.lin b := by
  simp [lin, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]

lemma shear_mul : S.shear (x * a.val) = S.shear x * S.lin a := by
  simp [shear, lin, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]

lemma liftY_mul : S.liftY (a.val * y) = S.lin a * S.liftY y := by
  simp [liftY, lin, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]

lemma liftZ_mul : S.liftZ (x * y) = S.shear x * S.liftY y := by
  simp [liftZ, shear, liftY, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]

@[simp] lemma HB_one : S.HB 1 = 1 := by simp [HB, lin_one]

lemma HB_mul : S.HB a * S.HB b = S.HB (a * b) := by
  rw [HB, HB, HB, hBlock_mul, lin_mul]

@[simp] lemma YB_zero : S.YB 0 = 1 := by simp [YB, liftY]

lemma YB_mul : S.YB y * S.YB y' = S.YB (y + y') := by
  simp [YB, liftY, yBlock_mul, Matrix.map_add, Matrix.mul_add]

@[simp] lemma ZB_zero : S.ZB 0 = 1 := by simp [ZB, liftZ, L.zBlock_zero S.padRep]

lemma ZB_mul : S.ZB z * S.ZB z' = S.ZB (z + z') := by
  simp [ZB, liftZ, zBlock_mul, Matrix.map_add, Matrix.mul_add, S.padRep]

variable (u : L.YDir L.Zn)

@[simp] lemma XB_zero : S.XB 0 u = 1 := by simp [XB, shear, L.xBlock_zero S.padRep]

lemma XB_mul : S.XB x u * S.XB x' u = S.XB (x + x') u := by
  simp [XB, shear, Matrix.map_add, Matrix.mul_add, Matrix.add_mul, xBlock_mul, S.padRep]

lemma XB_YB :
    S.XB x (u + (Matrix.map y (Int.castRingHom L.Zn))) * S.YB y =
      S.YB y * S.XB x u * S.ZB (x * y) := by
  unfold XB YB ZB
  rw [Matrix.mul_add, Matrix.map_mul, liftZ_mul]
  rw [← Matrix.mul_assoc S.turn.val _ ((Matrix.map y (Int.castRingHom L.Zn)))]
  apply xBlock_yBlock
  exact S.padRep

lemma ZB_XB : S.ZB z * S.XB x u = S.XB x u * S.ZB z := by
  apply zBlock_xBlock
  exact S.padRep

lemma XB_HB :
    S.XB x ((Matrix.map a.val (Int.castRingHom L.Zn)) * u) * S.HB a = S.HB a * S.XB (x * a.val) u := by
  unfold XB HB
  rw [xBlock_hBlock, Matrix.map_mul, shear_mul]
  simp only [Matrix.mul_assoc]

lemma HB_YB :
    S.HB a * S.YB y = S.YB (a.val * y) * S.HB a := by
  unfold HB YB
  rw [hBlock_yBlock, liftY_mul]

end System

def dy (f : GL L.V L.Zn) (y : L.YDir ℤ) :=
  f⁻¹.val * (Matrix.map y (Int.castRingHom L.Zn))

def permY (F : H → GL L.V L.Zn) (y : L.YDir ℤ) :=
  L.advY fun h => L.dy (F h) y

namespace System
variable {L} (S : System L) (F : H → GL L.V L.Zn)
variable (a b : GL L.V ℤ)
variable (x x' : L.XDir ℤ) (y y' : L.YDir ℤ) (z z' : L.ZDir ℤ)

def permX :=
  L.advX fun h => S.dx x (F h)

variable [DecidableEq H]

/-- Exact shear command. -/
def X : Matrix (L.State H) (L.State H) ℂ :=
  L.rawX S.p (fun h => S.dx x (F h)) (S.shear x)

/-- Exact translation command. -/
def Y : Matrix (L.State H) (L.State H) ℂ :=
  L.rawY (fun h => L.dy (F h) y) (S.liftY y)

/-- Exact central command. -/
def Z (H : Type) [DecidableEq H] (z : L.ZDir ℤ) : Matrix (L.State H) (L.State H) ℂ :=
  blockDiagonal fun _ => S.ZB z

/-- Reference ideal motion. -/
def refH (g : Equiv.Perm H) : Matrix (L.State H) (L.State H) ℂ :=
  route (L.advH g) fun _ => S.HB a

lemma X_eq :
    S.X F x = route (S.permX F x) fun s =>
      S.XB x ((F s.2).val * s.1.2) := by
  simp only [X, rawX, permX, XB, dx, Matrix.mul_assoc]

lemma Y_eq :
    S.Y F y = route (L.permY F y) fun _ => S.YB y := rfl

@[simp] lemma X_zero : S.X F 0 = 1 := by
  have h : (S.permX F 0 : L.Shell H → _) = id := funext fun s => by simp [permX, dx]
  simp only [X_eq, h, XB_zero, route_one]

@[simp] lemma Y_zero : S.Y F 0 = 1 := by
  have h : (L.permY F 0 : L.Shell H → _) = id := funext fun s => by simp [permY, dy]
  simp only [Y_eq, h, YB_zero, route_one]

@[simp] lemma Z_zero : S.Z H 0 = 1 := by
  unfold Z; simp only [ZB_zero]
  exact blockDiagonal_one

@[simp] lemma refH_one : S.refH 1 (1 : Equiv.Perm H) = 1 := by
  unfold refH
  simp only [HB_one]
  exact route_one

variable [Fintype H]

lemma Z_mul : S.Z H z * S.Z H z' = S.Z H (z + z') := by
  rw [Z, Z, ← blockDiagonal_mul, Z]
  exact congrArg blockDiagonal (funext fun _ => S.ZB_mul z z')

lemma refH_mul (g g' : Equiv.Perm H) :
    S.refH a g * S.refH b g' = S.refH (a * b) (g * g') := by
  simp only [refH, route_mul, HB_mul]
  rfl

lemma X_mul : S.X F x * S.X F x' = S.X F (x + x') := by
  rw [X_eq, X_eq, route_mul, X_eq]
  have e : S.permX F x ∘ S.permX F x' = S.permX F (x + x') := by
    funext s
    simp [permX, dx, Matrix.map_add, Matrix.add_mul, Matrix.mul_add]
    rw [add_assoc, add_comm (_ * _) (_ * _)]
  rw [e]
  exact congrArg _ (funext fun _ => S.XB_mul ..)

lemma Y_mul : S.Y F y * S.Y F y' = S.Y F (y + y') := by
  rw [Y_eq, Y_eq, route_mul, Y_eq, YB_mul]
  have e : L.permY F y ∘ L.permY F y' = L.permY F (y + y') := by
    funext s
    simp [permY, dy, Matrix.map_add, Matrix.mul_add]
    rw [add_assoc, add_comm (_ * _) (_ * _)]
  rw [e]

lemma X_Y :
    S.X F x * S.Y F y = S.Y F y * S.X F x * S.Z H (x * y) := by
  rw [X_eq, Y_eq, route_mul, route_mul, Z, route_mul_blockDiagonal,
    show S.permX F x ∘ L.permY F y = L.permY F y ∘ S.permX F x from rfl]
  refine congrArg _ (funext fun s => ?_)
  change S.XB x ((F s.2).val * (s.1.2 + ((F s.2)⁻¹.val * (Matrix.map y (Int.castRingHom L.Zn))))) * _ = _
  rw [Matrix.mul_add, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, XB_YB]

lemma commutator :
    S.X F (-x) * S.Y F (-y) * (S.X F x * S.Y F y) = S.Z H (x * y) := by
  rw [S.X_Y F x y, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (S.Y F (-y)), Y_mul, neg_add_cancel, Y_zero, Matrix.mul_one,
    X_mul, neg_add_cancel, X_zero, Matrix.one_mul]

lemma refH_Y (g : Equiv.Perm H)
    (h : ∀ i, (F (g i)).val = (Matrix.map a.val (Int.castRingHom L.Zn)) * (F i).val) :
    S.refH a g * S.Y F y = S.Y F (a.val * y) * S.refH a g := by
  rw [Y_eq, Y_eq, refH, route_mul, route_mul, HB_YB]
  suffices L.advH g ∘ L.permY F y = L.permY F (a.val * y) ∘ L.advH g by rw [this]
  funext s
  suffices L.dy (F s.2) y = L.dy (F (g s.2)) (a.val * y) by
    simp only [Function.comp_apply, permY, advY_apply, advH_apply, this]
  rw [dy, dy, Matrix.map_mul]
  have e : (Matrix.map a.val (Int.castRingHom L.Zn)) = (F (g s.2)).val * (F s.2)⁻¹.val := by
    rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc (F (g s.2))⁻¹.val, Units.inv_mul, Matrix.one_mul]

lemma refH_Y_inv (g : Equiv.Perm H)
    (h : ∀ i, (F (g i)).val = (Matrix.map a.val (Int.castRingHom L.Zn)) * (F i).val) :
    S.refH a g * S.Y F y * S.refH a⁻¹ g⁻¹ = S.Y F (a.val * y) := by
  rw [S.refH_Y F a y g h, Matrix.mul_assoc, refH_mul,
    mul_inv_cancel, mul_inv_cancel, refH_one, Matrix.mul_one]

end System

/- A general motion used for tiled gates: the scalar wire on H,
with a linear action attached to each edge. -/

namespace System
variable {L} (S : System L)
variable (c : Matrix H H ℂ) (a : H → H → GL L.V ℤ)

def bare : Matrix (H × L.Leaf) (H × L.Leaf) ℂ :=
  .of fun j i => c j.1 i.1 * L.book.H (1 ⊗ₖ S.lin (a j.1 i.1)) j.2 i.2

def wire := L.inflate (S.bare c a)

lemma blockAt_wire (t s : L.Shell H) :
    blockAt (S.wire c a) t s =
      if t.1 = s.1 then c t.2 s.2 • S.HB (a t.2 s.2) else 0 := by
  ext ⟨j,u⟩ ⟨i,v⟩
  rw [blockAt_apply, wire, inflate_apply]
  by_cases he : t.1 = s.1
  · rw [if_pos he]
    simp [bare, HB, hBlock, he, one_apply]
  · rw [if_neg he]
    simp [he]

lemma refH_wire [DecidableEq H] (g : Equiv.Perm H) (a : GL L.V ℤ) :
    S.refH a g = S.wire (basisMap ℂ g) (fun _ _ => a) := by
  refine block_ext ?_
  rintro ⟨xy',h'⟩ ⟨xy,h⟩
  rw [refH, blockAt_route, blockAt_wire]
  simp [basisMap_apply, ite_smul, ite_and]

end System
end Layout
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end
end
-- === OAI.NumberTheory.Transcendence.Shared.Grid.Disk ===
section


/-
# Fiberwise interpolation of translations

The grid argument for the central register of the Heisenberg method
(papers 3, 4). States have a finite tag, and per tag m interpolation
nodes. Encoding uses columns of powers. Translating that variable
and acting by weighted permutation on tags implements motion of states
if it agrees in tag and effect on the interpolation variable; any
exceptions cost only their proportion in relative rank.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid
open Matrix MatrixApprox
open scoped Kronecker

variable {m : ℕ}

/-- Translation on the power register (dual of Taylor translation). -/
def shift {R : Type*} [CommSemiring R] (m : ℕ) (z : R) :=
  (translateMat m m z)ᵀ

theorem shift_apply {R : Type*} [CommSemiring R] (z : R) (i j : Fin m) :
    shift m z i j = i.val.choose j.val * z ^ (i.val - j.val) :=
  translateMat_apply ..

theorem shift_pow {R : Type*} [CommSemiring R] (z x : R) (i : Fin m) :
    ∑ j, shift m z i j * x ^ j.val = (x + z) ^ i.val := by
  -- single coefficient via translateMat chain
  have h := congrFun (congrFun (translateMat_mul (ℓ := m) (show m ≤ m from le_rfl) x z)
    (⟨0, Nat.zero_lt_of_lt i.isLt⟩ : Fin m)) i
  simp only [mul_apply, translateMat_apply, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.sub_zero] at h
  simpa [shift_apply, mul_comm] using h

structure Disk (m : ℕ) (Pad Label : Type*) [DecidableEq Pad] [Fintype Label] where
  tag : Label → Pad
  val : Label → ℂ
  card (i : Pad) : Fintype.card {x // tag x = i} = m
  separates {x y} : tag x = tag y → val x = val y → x = y

namespace Disk
variable {Pad Label : Type*} [DecidableEq Pad] [Fintype Label] (D : Disk m Pad Label)

abbrev Fiber (i : Pad) := {x // D.tag x = i}
abbrev node (i : Pad) : D.Fiber i → ℂ := D.val ∘ Subtype.val

theorem injective (i : Pad) : Function.Injective (D.node i) :=
  fun x y e => Subtype.ext (D.separates (x.property.trans y.property.symm) e)

def fiberCoord (i : Pad) : Coord (Fin m) (D.Fiber i) ℂ :=
  (vanderCoord (D.card i) (D.injective i)).transpose

variable [Fintype Pad]

/-- Columns indexed by labels. -/
def coord : Coord (Fin m × Pad) Label ℂ :=
  (Coord.blockDiagonal' D.fiberCoord).reindex
    ((Equiv.sigmaEquivProd Pad _).trans (.prodComm ..))
    (Equiv.sigmaFiberEquiv D.tag)

theorem coord_apply (u : Fin m × Pad) (x : Label) :
    D.coord.mat u x = if u.2 = D.tag x then D.val x ^ u.1.val else 0 := by
  rcases u with ⟨j,i⟩
  change blockDiagonal' (fun i => (D.fiberCoord i).mat) ⟨i,j⟩ ⟨D.tag x, ⟨x, rfl⟩⟩ =
    if i = D.tag x then _ else _
  split_ifs with h
  · subst i
    rw [blockDiagonal'_apply_eq]; rfl
  · rw [blockDiagonal'_apply, dif_neg h]

theorem small {h : ℝ} (ht : ∀ i, Tame h (D.node i)) :
    D.coord.Small (m * (2 * h + 1)) := by
  apply Coord.Small.reindex
  exact Coord.blockDiagonal'_small fun i => ((ht i).small_coord (D.card i)).transpose

theorem action_col (z : ℂ) (A : Matrix Pad Pad ℂ) (x : Label) (u : Fin m × Pad) :
    ((shift m z ⊗ₖ A) * D.coord.mat) u x =
      (D.val x + z) ^ u.1.val * A u.2 (D.tag x) := by
  rw [mul_apply, Fintype.sum_prod_type, ← shift_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [coord_apply]
  ring

theorem rankErr_weight [DecidableEq Label] (z : ℂ)
    (σ : Pad → Pad) (w : Pad → ℂ) (move : Label → Label)
    (good : Label → Prop) [DecidablePred good]
    (htag : ∀ x, good x → D.tag (move x) = σ (D.tag x))
    (hval : ∀ x, good x → D.val (move x) = D.val x + z)
    {ε : ℝ} (hle : Fintype.card {x // ¬ good x} ≤ ε * (Fintype.card Label : ℝ)) :
    RankErr ε (D.coord.symm.change D.coord.symm
        (shift m z ⊗ₖ (basisMap ℂ σ * diagonal w)))
      (basisMap ℂ move * diagonal (w ∘ D.tag)) := by
  have h : RankErr ε ((shift m z ⊗ₖ (basisMap ℂ σ * diagonal w)) * D.coord.mat)
      (D.coord.mat * (basisMap ℂ move * diagonal (w ∘ D.tag))) := by
    refine RankErr.of_cols (fun x => ¬ good x) (fun u x hx => ?_) hle
    have hg := not_not.mp hx
    rw [D.action_col, ← Matrix.mul_assoc, mul_basisMap,
      mul_diagonal, mul_diagonal, basisMap_apply, submatrix_apply, id_eq, D.coord_apply,
      htag x hg, hval x hg]
    split_ifs <;> simp
  have h' := h.mul_left D.coord.inv
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc D.coord.inv D.coord.mat, Coord.inv_mat,
    Matrix.one_mul] at h'
  exact h'

theorem rankErr (z : ℂ)
    (σ : Pad → Pad) (move : Label → Label)
    (good : Label → Prop) [DecidablePred good]
    (htag : ∀ x, good x → D.tag (move x) = σ (D.tag x))
    (hval : ∀ x, good x → D.val (move x) = D.val x + z)
    {ε : ℝ} (hle : Fintype.card {x // ¬ good x} ≤ ε * (Fintype.card Label : ℝ)) :
    RankErr ε (D.coord.symm.change D.coord.symm (shift m z ⊗ₖ basisMap ℂ σ))
      (basisMap ℂ move) := by
  classical
  have h := D.rankErr_weight z σ (fun _ => 1) move good htag hval hle
  simp only [Function.comp_def, diagonal_one, Matrix.mul_one] at h
  exact h

end Disk
end OAI.NumberTheory.Transcendence.Grid
end
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Lift.Grid ===
set_option synthInstance.maxSize 1024 in
section


/-
# Tensoring the central grid

Globalizes a per-cell rank approximation to a grid action,
charging for the polynomial completion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Matrix MatrixApprox Fintype
open scoped Kronecker


lemma Book.rank_waste (b : Book)
    {A B : Matrix b.Leaf b.Leaf ℂ}
    (h : ∀ i j, b.Good i → A i j = B i j) :
    RankErr b.waste A B := by
  refine RankErr.of_rows (fun i => ¬ b.Good i) (by simpa only [not_not] using h) ?_
  rw [Book.waste, div_mul_cancel₀ _ (by positivity)]

lemma Book.rank_Z (b : Book) (w : b.τ → ℂ) :
    RankErr b.waste (b.Z w)
      (1 ⊗ₖ piKronecker (fun i => Grid.shift b.m (w i))) := by
  refine b.rank_waste (fun i j hi => ?_)
  simp [b.Z_good _ hi, piKronecker_apply, Grid.shift_apply]

namespace Layout
variable (L : Layout)

abbrev Line := Fin L.m × L.Pad

/-- Register shape in which each cell stores a grid label. -/
abbrev Model (D : Type) := L.book.Lower × (L.Cell → D)

def joinReg : L.Model L.Line ≃ L.Reg where
  toFun := fun (a,x) => ((a,fun c => (x c).1),fun c => (x c).2)
  invFun := fun ((a,n),p) => (a,fun c => (n c,p c))
  left_inv _ := rfl
  right_inv _ := rfl

variable {D : Type}

/-- Product motion on the model, preserving the lower register. -/
def onCells (a : L.Cell → Matrix D D ℂ) : Matrix (L.Model D) (L.Model D) ℂ :=
  1 ⊗ₖ piKronecker a

lemma onCells_apply (a : L.Cell → Matrix D D ℂ) (i j) :
    L.onCells a i j = if i.1 = j.1 then ∏ c, a c (i.2 c) (j.2 c) else 0 := by
  simp [onCells, one_apply, piKronecker_apply]

lemma onCells_diagonal [DecidableEq D] (w : L.Cell → D → ℂ) :
    L.onCells (fun c => diagonal (w c)) = diagonal (fun i => ∏ c, w c (i.2 c)) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp [onCells_apply, diagonal_apply, Finset.prod_ite_zero, ← funext_iff, ite_and]

variable [Fintype D] (g : Coord L.Line D ℂ)

def modelGrid : Coord (L.Model L.Line) (L.Model D) ℂ :=
  (Coord.refl ℂ _).kronecker (Coord.piKronecker fun _ => g)

/-- Basis in the actual register. -/
def grid : Coord L.Reg (L.Model D) ℂ :=
  (L.modelGrid g).reindex L.joinReg (.refl _)

lemma grid_small {e : ℝ} (h : g.Small e) :
    (L.grid g).Small (card L.Cell * e) := by
  have hp := Coord.piKronecker_small (fun _ : L.Cell => h)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hp
  rw [grid, modelGrid, ← zero_add (_ * _)]
  exact (Coord.refl_small.kronecker hp).reindex _ _

lemma grid_symm :
    (L.grid g).symm =
      ((Coord.refl ℂ _).kronecker
        (Coord.piKronecker fun _ : L.Cell => g.symm)).reindex (.refl _) L.joinReg := rfl

lemma grid_decode (a : L.Cell → Matrix L.Line L.Line ℂ) :
    (L.grid g).symm.change (L.grid g).symm (reindex L.joinReg L.joinReg (L.onCells a)) =
      L.onCells fun c => g.symm.change g.symm (a c) := by
  rw [grid_symm, Coord.reindex_change, reindex_refl_refl, onCells, Coord.kronecker_change,
    Coord.refl_change, Coord.piKronecker_change, onCells]

namespace System
variable {L} (S : L.System)

/-- One cell action of Z-step. -/
def step (v : L.T → ℤ) : Matrix L.Line L.Line ℂ :=
  Grid.shift L.m (S.ℓ ⬝ᵥ fun i => v i) ⊗ₖ S.p (S.twist.val *ᵥ fun i => v i)

variable (z : L.ZDir ℤ)

lemma step_cell (c : L.Cell) :
    S.step (L.cell z c) =
      Grid.shift L.m ((S.liftZ z).vec c) ⊗ₖ
        S.p (L.cell (S.turn.val * (Matrix.map z (Int.castRingHom L.Zn))) c) := by
  rw [step, turn, cell_repeatRows]
  have h : (S.liftZ z).vec c = S.ℓ ⬝ᵥ fun i => (L.cell z c i : ℤ) :=
    L.sense_mul _ _ _ _
  rw [h]
  rfl

lemma ZB_rank :
    RankErr L.book.waste (S.ZB z)
      (reindex L.joinReg L.joinReg (L.onCells fun c => S.step (L.cell z c))) := by
  rw [ZB, zBlock]
  have hr := (L.book.rank_Z (S.liftZ z).vec).kronecker_right
    (L.padAll S.p (S.turn.val * (Matrix.map z (Int.castRingHom L.Zn))))
  refine (congrArg (RankErr _ _) ?_).mp hr
  ext ⟨⟨a,n⟩,p⟩ ⟨⟨b,m⟩,q⟩
  simp [padAll, piKronecker_apply, onCells, joinReg, step_cell,
    Finset.prod_mul_distrib, mul_assoc]

lemma decode_ZB (e : ℝ) {w : L.Cell → Matrix D D ℂ}
    (h : ∀ c, RankErr e (g.symm.change g.symm (S.step (L.cell z c))) (w c)) :
    RankErr (L.book.waste + card L.Cell * e)
      ((L.grid g).symm.change (L.grid g).symm (S.ZB z)) (L.onCells w) := by
  refine ((S.ZB_rank z).change _ _).trans ?_
  rw [grid_decode]
  have hp := RankErr.piKronecker h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hp
  exact hp.kronecker_left _

end System

/-- Reference gauge on the whole state. -/
def refBasis (H : Type) [DecidableEq H] [Fintype H] :
    Coord (L.State H) (L.Model D × L.Shell H) ℂ :=
  Coord.blockDiagonal fun _ => L.grid g

variable (H : Type) [DecidableEq H] [Fintype H]

lemma refBasis_small {e : ℝ} (h : g.Small e) :
    (L.refBasis g H).Small (card L.Cell * e) :=
  Coord.blockDiagonal_small fun _ => L.grid_small g h

namespace System
variable {L}

lemma decode_Z (S : L.System) (z : L.ZDir ℤ) (e : ℝ)
    {w : L.Cell → Matrix D D ℂ}
    (h : ∀ c, RankErr e (g.symm.change g.symm (S.step (L.cell z c))) (w c)) :
    RankErr (L.book.waste + card L.Cell * e)
      ((L.refBasis g H).symm.change (L.refBasis g H).symm (S.Z H z))
      (blockDiagonal fun _ => L.onCells w) := by
  rw [refBasis, blockDiagonal_symm, Z, Coord.blockDiagonal_change]
  exact RankErr.blockDiagonal fun _ => S.decode_ZB g z e h

end System
end Layout
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end
end
-- === OAI.NumberTheory.Transcendence.Shared.Grid.Carry ===
section


/-
# Carries in finite orbits

Suppose a permutation advances residues mod n by a displacement
which is constant along orbits. Then, writing each residue as its
standard representative, and even after taking a further low digit
of length q ≤ n (no divisibility needed), the digit advances exactly
except on a small set.

This avoids having to know that the residues are uniformly distributed.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Carry
open Fintype

variable {X ι : Type*} {n : ℕ}

/-- First take the representative in `[0,n)`, then reduce mod q. -/
def low (q : ℕ) (a : ZMod n) : ℤ := (a.val : ℤ) % q

theorem low_nonneg {q : ℕ} (hq : 0 < q) (a : ZMod n) : 0 ≤ low q a :=
  Int.emod_nonneg _ (by omega)

theorem low_lt {q : ℕ} (hq : 0 < q) (a : ZMod n) : low q a < q :=
  Int.emod_lt_of_pos _ (by omega)

variable [NeZero n]

theorem low_self (a : ZMod n) : low n a = a.val :=
  Int.emod_eq_of_lt (by omega) (by exact_mod_cast a.val_lt)

private def score (q : ℕ) (a : ZMod n) : ℤ :=
  2 * a.val + low q a

private theorem gap {m d : ℤ} (hd : -m < d) (hv : m ∣ d) : d = 0 ∨ m ≤ d := by
  rcases lt_trichotomy d 0 with h | h | h
  · have := Int.le_of_dvd (by omega) (Int.dvd_neg.mpr hv)
    omega
  · exact .inl h
  · exact .inr (Int.le_of_dvd h hv)

private theorem score_bound {q : ℕ} (hq : 0 < q) (hqn : q ≤ n)
    (a b : ZMod n) {d : ℤ} (hd : 0 ≤ d) (he : a + d = b) :
    (if low q a + d = low q b then (0 : ℤ) else q) ≤
      3 * d + score q a - score q b := by
  unfold score
  have dv : (n : ℤ) ∣ (a.val : ℤ) + d - b.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [he]
  have hb := b.val_lt
  have hb' := low_lt hq b
  have ha := low_nonneg hq a
  rcases gap (by omega) dv with h|h
  · have dv' : (q : ℤ) ∣ low q a + d - low q b := by
      rw [show low q a + d - low q b =
        (b.val - low q b) - (a.val - low q a) by omega]
      exact dvd_sub Int.dvd_self_sub_emod Int.dvd_self_sub_emod
    rcases gap (by omega) dv' with g|g <;> split_ifs <;> omega
  · split_ifs <;> omega

private def bias (q : ℕ) (a : ZMod n) (d : ℤ) :=
  if 0 ≤ d then score q a else -(score q a)

private theorem bias_bound {q : ℕ} (hq : 0 < q) (hqn : q ≤ n)
    (a b : ZMod n) (d : ℤ) (he : a + d = b) :
    (if low q a + d = low q b then (0 : ℤ) else q) ≤
      3 * |d| + bias q a d - bias q b d := by
  by_cases hd : 0 ≤ d
  · simpa [bias, hd, abs_of_nonneg hd] using score_bound hq hqn a b hd he
  · rw [abs_of_neg (not_le.mp hd), bias, bias, if_neg hd, if_neg hd]
    have := score_bound hq hqn b a (d := -d) (by omega) (by rw [← he]; simp)
    split_ifs at * <;> omega

variable [Fintype X]

theorem one (π : Equiv.Perm X) (a : X → ZMod n) (d : X → ℤ)
    (hπ : ∀ x, a (π x) = a x + d x) (hδ : ∀ x, d (π x) = d x)
    {q : ℕ} (hq : 0 < q) (hqn : q ≤ n)
    {r : ℝ} (hd : ∀ x, 3 * |(d x : ℝ)| ≤ r * q) :
    (card {x // low q (a x) + d x ≠ low q (a (π x))} : ℝ) ≤ r * card X := by
  let b x : ℝ := bias q (a x) (d x)
  have h x : ((if low q (a x) + d x ≠ low q (a (π x)) then 1 else 0) : ℝ) * q ≤
      r * q + b x - b (π x) := by
    refine le_trans ?_ (sub_le_sub_right (add_le_add_left (hd x) (b x)) (b (π x)))
    simp only [b, hδ, ne_eq, ite_not, ite_mul, zero_mul, one_mul]
    exact_mod_cast bias_bound hq hqn (a x) _ _ (hπ x).symm
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Equiv.sum_comp π b,
    Finset.sum_add_distrib, add_sub_cancel_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_left_comm (card X : ℝ), ← mul_assoc] at hs
  rw [← Finset.sum_filter] at hs
  simpa [card_subtype] using
    le_of_mul_le_mul_right hs (by positivity)

/-- Vector version, budgeting `r` probability per bad coordinate.
The hypothesis `hP` lets one count exceptions to any property
that follows from no carries in any coordinate. -/
theorem many [Fintype ι] (π : Equiv.Perm X) (a : X → ι → ZMod n) (d : X → ι → ℤ)
    (hπ : ∀ x i, a (π x) i = a x i + d x i) (hδ : ∀ x, d (π x) = d x)
    (q : ι → ℕ) (hq : ∀ i, 0 < q i) (hqn : ∀ i, q i ≤ n)
    {r : ℝ} (hd : ∀ x i, 3 * |(d x i : ℝ)| ≤ r * q i)
    {P : X → Prop} [DecidablePred P]
    (hP : ∀ x, (∀ i, low (q i) (a (π x) i) = low (q i) (a x i) + d x i) → P x) :
    (card {x // ¬ P x} : ℝ) ≤ card ι * r * card X := by
  let Bad i := {x // low (q i) (a x i) + d x i ≠ low (q i) (a (π x) i)}
  have hb i : (card (Bad i) : ℝ) ≤ r * card X :=
    one π _ _ (fun x => hπ x i) (fun x => congrFun (hδ x) i)
      (hq i) (hqn i) (fun x => hd x i)
  have hs (x : {x // ¬ P x}) : ∃ y : Σ i, Bad i, y.2.val = x.val := by
    have ht := mt (hP x) x.property
    push Not at ht
    obtain ⟨i, hi⟩ := ht
    exact ⟨⟨i, x, Ne.symm hi⟩, rfl⟩
  choose f hf using hs
  have hf' : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    rw [← hf, ← hf, he]
  refine (Nat.cast_le.mpr (card_le_of_injective f hf')).trans ?_
  rw [Fintype.card_sigma, Nat.cast_sum]
  simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

/-- Standard digits without low part extraction. -/
theorem many_full [Fintype ι] (π : Equiv.Perm X) (a : X → ι → ZMod n) (d : X → ι → ℤ)
    (hπ : ∀ x i, a (π x) i = a x i + d x i) (hδ : ∀ x, d (π x) = d x)
    {r : ℝ} (hd : ∀ x i, 3 * |(d x i : ℝ)| ≤ r * n)
    {P : X → Prop} [DecidablePred P]
    (hP : ∀ x, (∀ i, ((a (π x) i).val : ℤ) = (a x i).val + d x i) → P x) :
    (card {x // ¬ P x} : ℝ) ≤ card ι * r * card X :=
  many π a d hπ hδ (fun _ => n) (fun _ => NeZero.pos _) (fun _ => le_rfl) hd
    (by simpa only [low_self])

end OAI.NumberTheory.Transcendence.Carry
end
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Lift.Tile ===
set_option synthInstance.maxSize 1024 in
section


/-
# Localization gauge for the Heisenberg layout

At a place in which drive gates are localized, use a moving gauge.
If the frame has a tile coordinate `a` relative to center `b`, the
drive ideal acts on the polynomial register along a transition in
the same tile, by linear transport from a to a'. Thus one should
use a coordinate change depending on a. Also gauge away translations
and shears, using the lower finite registers to track them.

More precisely, express these registers in coordinates attached to b.
Take integer representatives `x` in the X register. In the Y register
split the coordinates into high and low parts (`hi`, `lo`), with low
an integer vector. Away from carries these data track X- and Y-moves
exactly. Our gauge, applied before the a-gauge, is
`YB(lo) XB(x,hi)` — with this order Y commands decode trivially,
and X commands have a residual *central* action.

The lemmas include an arbitrary further change of basis on the
register, to analyze that remaining central action.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Layout
open Matrix MatrixApprox Fintype


structure Chart (L : Layout) (H : Type) where
  tile : H → GL L.V ℤ
  F : H → GL L.V L.Zn
  q : L.V → ℕ
  positive : ∀ i, 0 < q i
  upper : ∀ i, q i ≤ L.n

namespace Chart
variable {L : Layout} {H : Type} (C : L.Chart H) (S : L.System)

def center (h : H) :=
  GeneralLinearGroup.map (Int.castRingHom L.Zn) (C.tile h)⁻¹ * C.F h

lemma center_val (h) :
    (C.center h).val = (Matrix.map (C.tile h)⁻¹.val (Int.castRingHom L.Zn)) * (C.F h).val := rfl

lemma center_inv_val (h) :
    (C.center h)⁻¹.val = (C.F h)⁻¹.val * (Matrix.map (C.tile h).val (Int.castRingHom L.Zn)) := by
  rw [center, _root_.mul_inv_rev, map_inv, inv_inv]
  rfl

variable (s : L.Shell H)

/-- Local Y coordinates. -/
def yLoc : L.YDir L.Zn := (C.center s.2).val * s.1.2

/-- Integer low digit of local Y. -/
def lo : L.YDir ℤ :=
  .of fun i j => Carry.low (C.q i) (C.yLoc s i j)

/-- Y after removing low digit. -/
def hi : L.YDir L.Zn := C.yLoc s - (Matrix.map (C.lo s) (Int.castRingHom L.Zn))

/-- Local X coordinates. -/
def xLoc : L.XDir L.Zn := S.turn⁻¹.val * s.1.1 * (C.center s.2)⁻¹.val

/-- Integer lift of local X. -/
def repX : L.XDir ℤ := (C.xLoc S s).map fun z => (z.val : ℤ)

lemma lo_lt (i j) : (C.lo s i j).natAbs < C.q i := by
  have := Carry.low_lt (C.positive i) (C.yLoc s i j)
  have := Carry.low_nonneg (C.positive i) (C.yLoc s i j)
  rw [lo, of_apply]
  omega

lemma hi_add_lo :
    C.hi s + (Matrix.map (C.lo s) (Int.castRingHom L.Zn)) = C.yLoc s := sub_add_cancel ..

/-- First gauge at a shell state (actual register basis from local basis). -/
def here : Coord L.Reg L.Reg ℂ :=
  .ofRightInv
    (S.HB (C.tile s.2) * (S.YB (C.lo s) * S.XB (C.repX S s) (C.hi s)))
    (S.XB (-C.repX S s) (C.hi s) * (S.YB (-C.lo s) * S.HB (C.tile s.2)⁻¹)) (by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (S.XB _ _), System.XB_mul,
        add_neg_cancel, System.XB_zero, Matrix.one_mul,
        ← Matrix.mul_assoc (S.YB _), System.YB_mul, add_neg_cancel, System.YB_zero,
        Matrix.one_mul, System.HB_mul, mul_inv_cancel, System.HB_one])

lemma here_mat :
    (C.here S s).mat =
      S.HB (C.tile s.2) * (S.YB (C.lo s) * S.XB (C.repX S s) (C.hi s)) := rfl

lemma here_inv :
    (C.here S s).inv =
      S.XB (-C.repX S s) (C.hi s) * (S.YB (-C.lo s) * S.HB (C.tile s.2)⁻¹) := rfl

/-- Linear transition attached to a tile edge. -/
def edge (j i : H) := C.tile j * (C.tile i)⁻¹

private lemma undo {t : L.Shell H} {a b}
    (e : a * (C.here S s).mat = (C.here S t).mat * b) :
    (C.here S t).symm.change (C.here S s).symm a = b := by
  symm
  rw [← Coord.change_eq_iff, Coord.change_eq_iff_comm]
  exact e.symm

lemma here_edge (t : L.Shell H) (hs : t.1 = s.1) (hc : C.center t.2 = C.center s.2) :
    (C.here S t).symm.change (C.here S s).symm (S.HB (C.edge t.2 s.2)) = 1 := by
  apply undo
  rw [here_mat, here_mat, ← Matrix.mul_assoc, System.HB_mul, edge,
    inv_mul_cancel_right, Matrix.mul_one]
  simp only [hi, lo, yLoc, repX, xLoc, hs, hc]

variable (y : L.YDir ℤ)

/-- Local increment of a Y-move. -/
def yStep (h : H) := (C.tile h)⁻¹.val * y

lemma yLoc_permY :
    C.yLoc (L.permY C.F y s) = C.yLoc s + (Matrix.map (C.yStep y s.2) (Int.castRingHom L.Zn)) := by
  simp [yLoc, permY, dy, yStep, center_val, Matrix.mul_add, Matrix.map_mul,
    Matrix.mul_assoc, -Int.coe_castRingHom]

abbrev GoodY (y : L.YDir ℤ) (s : L.Shell H) :=
  C.lo (L.permY C.F y s) = C.lo s + C.yStep y s.2

lemma badY_count [Fintype H] {r : ℝ}
    (hr : ∀ h i j, 3 * |(C.yStep y h i j : ℝ)| ≤ r * C.q i) :
    (card {s // ¬ C.GoodY y s} : ℝ) ≤ card L.Axis * r * card (L.Shell H) := by
  refine Carry.many (L.permY C.F y) (fun s => (C.yLoc s).vec) (fun s => (C.yStep y s.2).vec)
    ?_ (fun _ => rfl) (fun i => C.q i.2) (fun _ => C.positive _) (fun _ => C.upper _)
    (fun _ _ => hr ..) ?_
  · intro s i
    rw [yLoc_permY]
    rfl
  · intro s hs
    exact Matrix.ext fun i j => hs (j,i)

lemma here_Y (hs : C.GoodY y s) :
    (C.here S (L.permY C.F y s)).symm.change (C.here S s).symm (S.YB y) = 1 := by
  have hhi : C.hi (L.permY C.F y s) = C.hi s := by
    rw [hi, yLoc_permY, hs, Matrix.map_add, add_sub_add_right_eq_sub, hi]
    exact _root_.map_add _
  have e : S.YB y * S.HB (C.tile s.2) = S.HB (C.tile s.2) * S.YB (C.yStep y s.2) := by
    rw [System.HB_YB, yStep, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  apply undo
  rw [here_mat, here_mat, hhi, hs, Matrix.mul_one, ← Matrix.mul_assoc, e, Matrix.mul_assoc,
    ← Matrix.mul_assoc (S.YB _), System.YB_mul, add_comm]
  rfl

variable (x : L.XDir ℤ)

/-- Local increment of an X-move. -/
def xStep (h : H) := x * (C.tile h).val

lemma xLoc_permX :
    C.xLoc S (S.permX C.F x s) = C.xLoc S s + (Matrix.map (C.xStep x s.2) (Int.castRingHom L.Zn)) := by
  simp only [xLoc, center_inv_val]
  simp [System.permX, System.dx, xStep, Matrix.mul_add, Matrix.add_mul,
    Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]

abbrev GoodX (x : L.XDir ℤ) (s : L.Shell H) :=
  C.repX S (S.permX C.F x s) = C.repX S s + C.xStep x s.2

lemma badX_count [Fintype H] {r : ℝ}
    (hr : ∀ h i j, 3 * |(C.xStep x h i j : ℝ)| ≤ r * L.n) :
    (card {s // ¬ C.GoodX S x s} : ℝ) ≤ card (L.V × L.Lens) * r * card (L.Shell H) := by
  refine Carry.many_full (S.permX C.F x) (fun s => (C.xLoc S s).vec)
    (fun s => (C.xStep x s.2).vec) ?_ (fun _ => rfl) (fun _ _ => hr ..) ?_
  · intro s i
    rw [xLoc_permX]
    rfl
  · intro s hs
    exact Matrix.ext fun i j => hs (j,i)

/-- Central residual. -/
def kick (x : L.XDir ℤ) (s : L.Shell H) := C.xStep x s.2 * C.lo s

lemma here_X (hs : C.GoodX S x s) :
    (C.here S (S.permX C.F x s)).symm.change (C.here S s).symm
      (S.XB x ((C.F s.2).val * s.1.2)) = S.ZB (C.kick x s) := by
  have e : (C.F s.2).val * s.1.2 =
      (Matrix.map (C.tile s.2).val (Int.castRingHom L.Zn)) * (C.hi s + (Matrix.map (C.lo s) (Int.castRingHom L.Zn))) := by
    rw [hi_add_lo, yLoc, center_val, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.map_mul, Units.mul_inv]
    simp
  apply undo
  rw [here_mat, here_mat, hs, e, ← Matrix.mul_assoc, System.XB_HB, Matrix.mul_assoc,
    ← Matrix.mul_assoc (S.XB _ _), System.XB_YB]
  simp only [Matrix.mul_assoc]
  rw [System.ZB_XB, ← Matrix.mul_assoc (S.XB _ _), System.XB_mul, add_comm]
  rw [← Matrix.mul_assoc x]
  rfl

variable [Fintype H] [DecidableEq H]
variable {M : Type} [Fintype M] [DecidableEq M] (g : Coord L.Reg M ℂ)

/-- Combined gauge. -/
def basis : Coord (L.State H) (M × L.Shell H) ℂ :=
  Coord.blockDiagonal fun t => (C.here S t).comp g

lemma decode_Y {r : ℝ} (hr : ∀ h i j, 3 * |(C.yStep y h i j : ℝ)| ≤ r * C.q i) :
    RankErr (card L.Axis * r)
      ((C.basis S g).symm.change (C.basis S g).symm (S.Y C.F y))
      (route (L.permY C.F y) (fun _ => 1)) := by
  rw [basis, blockDiagonal_symm, System.Y_eq, blockDiagonal_change_route, ← add_zero (_ * r)]
  refine route_good _ _ (C.badY_count y hr) le_rfl (fun t ht => ?_)
  rw [Coord.comp_symm_eq, Coord.comp_symm_eq, Coord.comp_change,
    C.here_Y S t y ht, Coord.change_one]
  exact RankErr.refl _

omit [DecidableEq M] in
lemma decode_X {r e : ℝ} (hr : ∀ h i j, 3 * |(C.xStep x h i j : ℝ)| ≤ r * L.n)
    (he : 0 ≤ e) {w : L.Shell H → Matrix M M ℂ}
    (hw : ∀ s, RankErr e (g.symm.change g.symm (S.ZB (C.kick x s))) (w s)) :
    RankErr (card (L.V × L.Lens) * r + e)
      ((C.basis S g).symm.change (C.basis S g).symm (S.X C.F x))
      (route (S.permX C.F x) w) := by
  rw [basis, blockDiagonal_symm, System.X_eq, blockDiagonal_change_route]
  refine route_good _ _ (C.badX_count S x hr) he (fun t ht => ?_)
  rw [Coord.comp_symm_eq, Coord.comp_symm_eq, Coord.comp_change, C.here_X S t x ht]
  exact hw t

lemma decode_wire (c : Matrix H H ℂ)
    (hc : ∀ j i, c j i ≠ 0 → C.center j = C.center i) :
    (C.basis S g).symm.change (C.basis S g).symm (S.wire c C.edge) =
      (.of fun (b,t) (a,s) => if t.1 = s.1 ∧ b = a then c t.2 s.2 else 0) := by
  refine block_ext fun t s => ?_
  rw [basis, blockDiagonal_symm, blockAt_blockDiagonal_change, System.blockAt_wire]
  by_cases he : t.1 = s.1
  · rw [if_pos he]
    by_cases h : c t.2 s.2 = 0
    · rw [h, zero_smul, Coord.change_zero]
      ext
      simp [h]
    · rw [Coord.change_smul, Coord.comp_symm_eq, Coord.comp_symm_eq, Coord.comp_change,
        C.here_edge S s t he (hc _ _ h), Coord.change_one]
      ext
      simp [he, one_apply]
  · rw [if_neg he, Coord.change_zero]
    ext
    simp [he]

end Chart
end OAI.NumberTheory.Transcendence.Exponential.Lift.Layout
end
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Lift.Config ===
set_option synthInstance.maxSize 1024 in
section


/-
# Fixed data of the lift

Carrier coordinates for the layout are all monomials up to the
seed degree, transported by symmetric powers of affine-linear
transformations. In particular we have an excitation: the shift
by the seed x, taking the zero-evaluation vector to an active vector.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Probe Drive PolyAction Layout
open Matrix


structure Config where
  B : Board
  valid : B.Valid
  large : Real.exp 1000 ≤ B.b
  s : Seed B
  κ : (ZMod B.n)ˣ
  activates : s.Activates κ
  pad : B.Pad
  refPad : B.Reference pad
  saves : s.Saves pad
  A : ℕ
  Aeq : A = B.b ^ 5000
  A2 : 2 ≤ A
  cost : ℕ
  cost_le : cost ≤ B.b
  deck : Deck s.F s.ι B.n
  works : deck.Works s.V False 1 cost A
  /-- Power register degree bound. -/
  degree : ℕ
  degree_eq : degree = B.n ^ Fintype.card B.W * B.b ^ 50000

namespace Config

variable (P : Config)

lemma Apos : 0 < P.A := Nat.zero_lt_of_lt P.A2

def pages : ℕ := P.B.n ^ Fintype.card P.B.W

instance : NeZero P.pages := ⟨pow_ne_zero _ (NeZero.ne _)⟩

abbrev V := Mon P.s.ι P.s.d
abbrev Key := (i : P.B.Island) × P.B.Slot × P.B.I i
abbrev T := P.Key × P.V
abbrev Pad := P.B.M → ZMod P.B.n

abbrev L : Layout where
  n := P.B.n
  V := P.V
  T := P.T
  Row := P.B.Row
  Col := P.B.Col
  Pad := P.Pad
  d := P.degree
  m := P.pages

abbrev Zn := ZMod P.B.n
abbrev H := P.deck.H
abbrev Spine (m : ℕ) := P.H × Fin m
abbrev Aux := P.L.book.Lower × P.L.XY
abbrev State (m : ℕ) := P.L.State (P.Spine m)
abbrev Shell (m : ℕ) := P.L.Shell (P.Spine m)
abbrev Model := P.L.Model P.B.Label
abbrev Labels (m : ℕ) := P.B.Sig × P.Aux × P.Spine m

def relabel (m : ℕ) : P.Model × P.Shell m ≃ P.Labels m where
  toFun := fun ((j,s),(xy,h)) => (s ∘ Prod.swap,(j,xy),h)
  invFun := fun (s,(j,xy),h) => ((j,s ∘ Prod.swap),(xy,h))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exponent weight of a state. -/
def wt {m} (t : P.State m) := P.L.book.weight t.1.1

def wtMax := Fintype.card P.L.Cell * P.pages

lemma wt_le {m} (t : P.State m) : P.wt t ≤ P.wtMax := by
  rw [wt, Book.weight]
  split_ifs
  · exact P.L.book.wt_le _
  · exact Nat.zero_le _

def dust := ((P.B.b : ℝ) ^ 30000)⁻¹
def rate := (P.A : ℝ)⁻¹

lemma dust_pos : 0 < P.dust := by
  have := NeZero.pos P.B.b
  unfold dust; positivity

lemma rate_pos : 0 < P.rate := by
  have := P.Apos
  unfold rate; positivity

/-- Truncation for the low part of Y. -/
def window := min P.B.n ⌈Real.exp ((P.B.b : ℝ) ^ 20)⌉₊

section Carrier

abbrev Gal := GK P.s.F

def C : GL P.V ℂ :=
  AGL.sym P.s.d (AGL.linear P.s.V.P)

lemma C_val : P.C.val = affMat P.s.d P.s.V.P.val 0 := rfl

def gale : P.Gal →* GL P.V P.Zn :=
  (AGL.sym P.s.d).comp (AGL.linear.comp (P.s.V.galMod P.B.n))

lemma gale_inv_val (σ : P.Gal) :
    (P.gale σ)⁻¹.val = affMat P.s.d (P.s.V.galMod P.B.n σ)⁻¹.val 0 := by
  unfold gale
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_inv, ← map_inv]
  rfl

def e : P.V → ℤ := evalVec P.s.d 0
def w : P.V → ℤ := evalVec P.s.d P.s.x

lemma w_mod :
    (Int.castRingHom P.Zn) ∘ P.w = evalVec P.s.d (fun i => (P.s.x i : P.Zn)) :=
  funext fun _ => map_evalVec (Int.castRingHom P.Zn) _ _

lemma linear_e {R : Type*} [CommRing R] (g : GL P.s.ι R) :
    (AGL.sym P.s.d (AGL.linear g)).val *ᵥ (Int.castRingHom R ∘ P.e) = Int.castRingHom R ∘ P.e := by
  have h : (Int.castRingHom R ∘ P.e) = evalVec P.s.d 0 := by
    ext j
    rw [Function.comp_apply, e, map_evalVec]
    simp; rfl
  rw [h, AGL.sym_mulVec_evalVec]
  simp [AGL.act]

/-- Sign choice; false is forward. -/
def signed {α : Type*} [Neg α] (b : Bool) (x : α) :=
  if b then -x else x

@[simp] lemma signed_false {α : Type*} [Neg α] (x : α) : signed false x = x := rfl
@[simp] lemma signed_true {α : Type*} [Neg α] (x : α) : signed true x = -x := rfl

def pulse (b : Bool) : Cube P.s.ι P.A :=
  ⟨signed b P.s.x, fun i => by
    have ha : P.B.b ≤ P.A :=
      (show ∀ x k : ℕ, k ≠ 0 → P.A = x ^ k → x ≤ P.A from
        fun x k hk h => (Nat.le_self_pow hk x).trans h.ge) _ 5000 (by decide) P.Aeq
    cases b <;> simpa using (P.s.x_le i).trans ha⟩

def move (b : Bool) : GL P.V ℤ :=
  AGL.sym P.s.d (AGL.shift (P.pulse b).1)

lemma move_true : P.move true = (P.move false)⁻¹ := by
  simp [move, pulse, AGL.shift_neg]

lemma move_e : (P.move false).val *ᵥ P.e = P.w := by
  simp [move, pulse, e, AGL.sym_mulVec_evalVec, AGL.act, w]

def jump (m : ℕ) (b : Bool) : Equiv.Perm (P.Spine m) :=
  Equiv.prodCongr (P.deck.move (P.pulse b).1) (.refl _)

lemma jump_true (m : ℕ) : P.jump m true = (P.jump m false)⁻¹ := by
  have hz : P.deck.move 0 = 1 :=
    mul_left_cancel (by rw [← P.works.move_add 0 0, add_zero, mul_one])
  have hn : P.deck.move (-P.s.x) = (P.deck.move P.s.x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← P.works.move_add, neg_add_cancel, hz])
  simp only [jump, pulse, signed_true, signed_false, hn]
  rfl

def frame (h : P.H) := AGL.sym P.s.d (P.deck.frame h)
def tile (h : P.H) := AGL.sym P.s.d (P.deck.tile P.A h)

lemma frame_gal (σ : P.Gal) (h : P.H) :
    P.frame (P.deck.gal σ h) = P.gale σ * P.frame h := by
  rw [frame, P.works.frame_gal, _root_.map_mul]
  rfl

lemma frame_move (b : Bool) (h : P.H) :
    P.frame (P.deck.move (P.pulse b).1 h) =
      GeneralLinearGroup.map (Int.castRingHom P.Zn) (P.move b) * P.frame h := by
  rw [frame, P.works.frame_move, _root_.map_mul, move, AGL.map_sym, AGL.map_shift]
  rfl

def baseChart : P.L.Chart P.H where
  tile := P.tile
  F := P.frame
  q := fun _ => P.window
  positive := fun _ => lt_min (NeZero.pos _) (by positivity)
  upper := fun _ => min_le_left ..

def chart (m : ℕ) (σ : P.Gal) : P.L.Chart (P.Spine m) where
  tile j := P.tile (P.deck.gal σ j.1)
  F j := P.frame (P.deck.gal σ j.1)
  q := P.baseChart.q
  positive := P.baseChart.positive
  upper := P.baseChart.upper

def F (m : ℕ) (σ : P.Gal) := (P.chart m σ).F

variable (σ : P.Gal) {m : ℕ} (j : P.Spine m)

lemma F_eq :
    P.F m σ j = P.gale σ * P.frame j.1 := P.frame_gal ..

lemma F_one :
    P.F m 1 j = P.frame j.1 := by simp [F_eq]

lemma F_jump (b : Bool) :
    (P.F m 1 (P.jump m b j)).val = (Matrix.map (P.move b).val (Int.castRingHom P.Zn)) * (P.F m 1 j).val := by
  rw [F_one, F_one]
  change (P.frame (P.deck.move _ j.1)).val = _
  rw [frame_move]
  rfl

lemma chart_center :
    (P.chart m σ).center j =
      AGL.sym P.s.d (P.deck.center P.A (P.deck.gal σ j.1)) := by
  simp only [chart, Chart.center, tile, frame, Deck.center, _root_.map_mul, map_inv, AGL.map_sym]

end Carrier
end Config
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Lift.Signals ===
set_option synthInstance.maxSize 1024 in
section


/-
# Two channels of central signals

At the center of the Heisenberg action use a vector of carriers
indexed by keys (position and j). An X-direction embeds the Y
column into these, keyed by a position and weighted by an argument.

* A complex linear functional on the center, using M and displacement
  data T, reads the displacement for interpolation.
* The finite pad reads a phase via another functional using M.
  Its covariance under a mode change uses exactly the `Seed.Rel` identity.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker


variable (P : Config)

variable {R : Type*} [CommRing R]
variable (i : P.B.Island) (k : P.B.Slot)

def key (j : P.B.I i) : P.Key := ⟨i,k,j⟩

/-- Inject one carrier. -/
def atKey (R : Type*) [Zero R] [One R] (p : P.Key) : Matrix P.T P.V R :=
  .of fun t v => if t = (p,v) then 1 else 0

/-- Inject across keys at one position. -/
def select (u : P.B.I i → ℤ) : Matrix P.T P.V ℤ :=
  ∑ j, u j • P.atKey ℤ (P.key i k j)

/-- X-direction at one position, assembled across rows. -/
def x (u : P.B.Row → P.B.I i → ℤ) : P.L.XDir ℤ :=
  .of fun (a,t) v => P.select i k (u a) t v

lemma cell_x (u) (y : P.L.YDir ℤ) (c) :
    P.L.cell (P.x i k u * y) c = P.select i k (u c.2) *ᵥ y.col c.1 := rfl

lemma vecMul_atKey (l : P.T → R) (p) :
    l ᵥ* P.atKey R p = fun v => l (p,v) := by
  ext v
  simp [vecMul, dotProduct, atKey]

lemma cast_select (u) :
    (Matrix.map (P.select i k u) (Int.castRingHom R)) =
      ∑ j, (u j : R) • P.atKey R (P.key i k j) := by
  ext t v
  simp only [select, Matrix.sum_apply, map_apply, Matrix.smul_apply]
  simp [atKey]

lemma vecMul_select (l : P.T → R) (u) :
    l ᵥ* (Matrix.map (P.select i k u) (Int.castRingHom R)) =
      ∑ j, (u j : R) • fun v => l (P.key i k j,v) := by
  rw [cast_select, vecMul_sum]
  simp_rw [vecMul_smul, vecMul_atKey]

lemma sense_x (l : P.T → R) (u) (a : P.B.Row) :
    (P.L.sense l * (Matrix.map (P.x i k u) (Int.castRingHom R))).row a =
      ∑ j, (u a j : R) • fun v => l (P.key i k j,v) := by
  rw [← vecMul_select]
  exact funext fun v => P.L.sense_mul _ _ a v

lemma x_neg (u) : P.x i k (-u) = -P.x i k u := by
  ext ⟨a,t⟩ v
  simp [x, select]

lemma copies_atKey (A : GL P.V R) (p) :
    (Groups.glCopies P.Key A).val * P.atKey R p = P.atKey R p * A.val := by
  ext ⟨q,v⟩ w
  simp [mul_apply, atKey, Groups.glCopies_val_apply]

  by_cases h : q = p <;> simp [h]

lemma copies_select (A : GL P.V R) (u) :
    (Groups.glCopies P.Key A).val * (Matrix.map (P.select i k u) (Int.castRingHom R)) =
      (Matrix.map (P.select i k u) (Int.castRingHom R)) * A.val := by
  rw [cast_select, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, copies_atKey]

lemma copies_x (A : GL P.V R) (u) :
    (P.L.repeatRows (Groups.glCopies P.Key A)).val * (Matrix.map (P.x i k u) (Int.castRingHom R)) =
      (Matrix.map (P.x i k u) (Int.castRingHom R)) * A.val := by
  ext ⟨a,t⟩ v
  change _ = ((Matrix.map (P.select i k (u a)) (Int.castRingHom R)) * A.val) t v
  rw [← copies_select]
  simp only [repeatRows]
  rw [mul_apply, Fintype.sum_prod_type]
  simp [one_apply]
  rfl

/-- Central argument after contraction by M. -/
def arg (u : P.B.I i → ℤ) (v : P.V → ℤ) : P.B.I i → ℤ :=
  ∑ j, u j • (P.s.M i j *ᵥ v)


lemma cast_arg (u v) :
    (Int.castRingHom R ∘ (P.arg i u v)) =
      ∑ j, (u j : R) • ((Matrix.map (P.s.M i j) (Int.castRingHom R)) *ᵥ (Int.castRingHom R ∘ v)) := by
  ext a
  simp [arg, mulVec, dotProduct, Finset.sum_apply]

lemma cast_mulVec {a b : Type*} [Fintype a] (A : Matrix b a ℤ) (v : a → ℤ) :
    (Int.castRingHom R ∘ (A *ᵥ v)) = (Matrix.map A (Int.castRingHom R)) *ᵥ (Int.castRingHom R ∘ v) :=
  funext ((Int.castRingHom R).map_mulVec A v)

/-- Any functional on T whose components read through M
sees a selected shift just via the corresponding argument. -/
lemma detect (u v) (l : P.T → R) (r : P.B.I i → R)
    (h : ∀ j, (fun w => l (P.key i k j,w)) = r ᵥ* (Matrix.map (P.s.M i j) (Int.castRingHom R))) :
    l ⬝ᵥ (Int.castRingHom R ∘ (P.select i k u *ᵥ v)) = r ⬝ᵥ (Int.castRingHom R ∘ (P.arg i u v)) := by
  rw [cast_mulVec, dotProduct_mulVec, vecMul_select, sum_dotProduct,
    cast_arg, dotProduct_sum]
  simp_rw [h, smul_dotProduct, dotProduct_smul, dotProduct_mulVec]

lemma arg_w_mod (u) :
    (Int.castRingHom P.Zn ∘ (P.arg i u P.w)) = P.κ.val • (Int.castRingHom P.Zn ∘ u) := by
  rw [cast_arg, w_mod]
  simp_rw [P.activates i]
  ext j
  simp [Finset.sum_apply, Pi.single_apply, mul_comm]

lemma arg_zero (u) :
    P.arg i u 0 = 0 := by simp [arg]

/-- Interpolation displacement. -/
def offset (u : P.B.I i → ℤ) (v : P.V → ℤ) : P.B.W → ℤ :=
  P.B.T i k *ᵥ P.arg i u v

/-- Exact complex readout (E will be interpolation node data). -/
def link (E : P.B.W → R) : P.T → R
  | (⟨i,k,j⟩,v) =>
    (E ᵥ* (Matrix.map (P.B.T i k) (Int.castRingHom R)) ᵥ* (Matrix.map (P.s.M i j) (Int.castRingHom R))) v

lemma link_select (u v) (E : P.B.W → R) :
    P.link E ⬝ᵥ (Int.castRingHom R ∘ (P.select i k u *ᵥ v)) =
      E ⬝ᵥ (Int.castRingHom R ∘ (P.offset i k u v)) := by
  rw [offset, cast_mulVec (P.B.T i k), dotProduct_mulVec E]
  apply detect
  exact fun _ => rfl

/- ### Finite pad -/

def padLink (t : P.Pad) : P.T → P.Zn
  | (⟨i,_,j⟩,v) => (P.pad i t ᵥ* (Matrix.map (P.s.M i j) (Int.castRingHom P.Zn))) v

def twist (σ : P.Gal) := Groups.glCopies P.Key (P.gale σ)⁻¹

/-- Complex realization pad rule with a cyclotomic multiplier. -/
def padC (a : P.Znˣ) : P.L.PadRule ℂ :=
  fun z => diagonal (fun t => ZMod.stdAddChar (a.val * (P.padLink t ⬝ᵥ z)))

def cyc (σ : P.Gal) := modCyc P.B.n σ.val

def padQ : P.L.PadRule qbar :=
  fun z => diagonal (fun t => tateChar P.B.n (P.padLink t ⬝ᵥ z))

lemma padC_rep (a) : P.L.PadRep (P.padC a) where
  zero := by simp [padC]
  add := by
    intros
    rw [padC, padC, padC, diagonal_mul_diagonal]
    simp [dotProduct_add, mul_add, AddChar.map_add_eq_mul]

def emb (σ : P.Gal) : qbar →+* ℂ :=
  qbar.val.toRingHom.comp σ.val.toAlgHom.toRingHom

lemma map_padQ (σ : P.Gal) (z) :
    (P.padQ z).map (P.emb σ) = P.padC (P.cyc σ) z := by
  ext s t
  by_cases h : s = t
  · rw [padQ, map_apply, padC, h, diagonal_apply_eq, diagonal_apply_eq]
    change (σ.val _ : ℂ) = _
    rw [gal_tateChar, coe_tateChar]
    rfl
  · simp [padQ, padC, h]

/-- Choice of a pad with compatibility `Rel`, and an embedding at which to decode. -/
structure Mode where
  σ : P.Gal
  fixed : σ.val ∈ GK P.s.K
  pad : P.B.Pad
  τ : P.Znˣ
  rel : ∀ i t, P.s.Rel σ τ i (P.pad i t) (pad i t)

def home : P.Mode where
  σ := 1
  fixed := (GK _).one_mem
  pad := P.pad
  τ := 1
  rel := by simp [Seed.Rel]

def freq (m : P.Mode) := P.cyc m.σ * m.τ

lemma freq_home : P.freq P.home = 1 := by simp [freq, cyc, home]

lemma pad_select (u v) (m : P.Mode) (t) :
    P.padLink t ⬝ᵥ
      ((P.twist m.σ).val *ᵥ (Int.castRingHom P.Zn ∘ (P.select i k u *ᵥ v))) =
        m.τ.val * (m.pad i t ⬝ᵥ (Int.castRingHom P.Zn ∘ (P.arg i u v))) := by
  rw [dotProduct_mulVec, ← smul_eq_mul, ← smul_dotProduct]
  refine P.detect i k u v _ _ (fun j => ?_)
  rw [smul_vecMul, ← m.rel i t j]
  have he :
      (P.padLink t ᵥ* (P.twist m.σ).val) ᵥ* P.atKey P.Zn (P.key i k j) =
      (P.pad i t ᵥ* (Matrix.map (P.s.M i j) (Int.castRingHom P.Zn))) ᵥ* (P.gale m.σ)⁻¹.val := by
    rw [twist, vecMul_vecMul, copies_atKey, ← vecMul_vecMul, vecMul_atKey]
    rfl
  rwa [vecMul_atKey, gale_inv_val] at he

/- ### Exact complex system -/

variable (E : P.B.W → ℂ) (σ : P.Gal)

def sys : P.L.System where
  C := P.C
  ℓ := P.link E
  twist := P.twist σ
  p := P.padC (P.cyc σ)
  padRep := P.padC_rep _

lemma sys_dx (u) {m : ℕ} (j : P.Spine m) :
    (P.sys E σ).dx (P.x i k u) (P.F m σ j) =
      (Matrix.map (P.x i k u) (Int.castRingHom P.Zn)) * (P.frame j.1).val := by
  simp only [System.dx, System.turn, sys, twist, F_eq, Units.val_mul]
  rw [copies_x, Matrix.mul_assoc]
  simp

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end
-- === OAI.NumberTheory.Transcendence.MatrixApprox.DFT ===
section


/-
# Character Fourier transform as a Coord
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix Fintype

variable (G : Type*) [Fintype G] [AddCommGroup G]

def dft : Coord (AddChar G ℂ) G ℂ where
  mat := .of fun ξ x => ξ x
  inv := .of fun x ξ => ξ (-x) / card G
  mat_inv := by
    intro
    ext ξ η
    simp only [mul_apply, of_apply, one_apply, ← mul_div_assoc, ← Finset.sum_div,
      ← AddChar.sub_apply]
    rw [AddChar.sum_eq_ite]
    simp [sub_eq_zero, ite_div, card_ne_zero]
  inv_mat := by
    intro
    ext x y
    simp only [mul_apply, of_apply, one_apply, div_mul_eq_mul_div, ← Finset.sum_div,
      ← AddChar.map_add_eq_mul]
    rw [AddChar.sum_apply_eq_ite]
    simp [neg_add_eq_zero, ite_div, card_ne_zero]

theorem dft_mat_apply (ξ x) : (dft G).mat ξ x = ξ x := rfl

theorem dft_inv_apply (x : G) (ξ : AddChar G ℂ) :
    (dft G).inv x ξ = ξ (-x) / card G := rfl

theorem dft_small : (dft G).Small 0 :=
  ⟨fun ξ x => by simp [dft_mat_apply],
   fun x ξ => by
      rw [dft_inv_apply, norm_div, AddChar.norm_apply, Complex.norm_natCast, Real.exp_zero]
      exact one_div_le_one_div_of_le zero_lt_one
        (by exact_mod_cast (card_pos (α := G))) |>.trans (by simp)⟩

variable {G}

theorem dft_change_add [DecidableEq (AddChar G ℂ)] (u : G) :
    (dft G).change (dft G) (basisMap ℂ (· + u)) = diagonal (fun ξ => ξ u) := by
  rw [Coord.change_eq_iff_comm, mul_basisMap]
  ext ξ x
  simp [dft_mat_apply, AddChar.map_add_eq_mul, mul_comm]

theorem dft_change_diagonal [DecidableEq G] (χ : AddChar G ℂ) :
    (dft G).change (dft G) (diagonal (fun x => χ x)) = basisMap ℂ (· - χ) := by
  rw [Coord.change_eq_iff_comm]
  let e := Equiv.addRight χ
  have he : (· - χ) = (e.symm : AddChar G ℂ → _) := funext fun _ => sub_eq_add_neg _ _
  rw [he, basisMap_mul]
  ext ξ x
  simp [dft_mat_apply, e, AddChar.add_apply]

variable {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq (AddChar G ℂ)]

/-- With an idle register carrying weights. -/
theorem dft_change_idle_weight [DecidableEq G] (u : G) (w : I → ℂ) :
    let F := (dft G).kronecker (.refl ℂ I)
    F.change F
        (basisMap ℂ (fun x : G × I => (x.1 + u, x.2)) * diagonal (fun x => w x.2)) =
      diagonal (fun x => x.1 u * w x.2) := by
  dsimp only
  rw [Coord.change_eq_iff_comm, ← Matrix.mul_assoc, mul_basisMap]
  ext ⟨ξ,i⟩ ⟨x,j⟩
  simp [dft_mat_apply, AddChar.map_add_eq_mul, one_apply]
  split_ifs with h
  · subst j; ring
  · ring

theorem dft_change_idle (u : G) :
    let F := (dft G).kronecker (.refl ℂ I)
    F.change F (basisMap ℂ (fun x : G × I => (x.1 + u, x.2))) =
      diagonal (fun x => x.1 u) := by
  classical
  simpa using dft_change_idle_weight u (fun _ : I => 1)

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Lift.Sense ===
set_option synthInstance.maxSize 1024 in
section


/-
# Sensing central commands

Interpolate a selected central step on the full displacement
lattice, then Fourier transform; this exhibits scalar phases read
only via the probes. The estimate is rank distance; costs proportional
to the possible failures of interpolation due to carries, and no
metric error.

The twist used in the pad action, and a unit rescaling of all frequencies,
are set up so that this works in every mode.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker


variable (P : Config)


open Fintype

abbrev Nodes := P.B.W → P.Zn

def char (a : P.Znˣ) (x : P.Nodes) : AddChar P.Nodes ℂ where
  toFun y := ZMod.stdAddChar (a.val * (x ⬝ᵥ y))
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [dotProduct_add, mul_add, AddChar.map_add_eq_mul]

lemma char_injective (a : P.Znˣ) : Function.Injective (P.char a) := by
  intro x y h
  ext i
  have hx : P.char a x (Pi.single i 1) = P.char a y (Pi.single i 1) := h ▸ rfl
  change ZMod.stdAddChar _ = ZMod.stdAddChar _ at hx
  simpa using a.mul_right_inj.mp (ZMod.injective_stdAddChar hx)

def charEquiv (a : P.Znˣ) : P.Nodes ≃ AddChar P.Nodes ℂ :=
  .ofBijective _ ((bijective_iff_injective_and_card _).mpr
    ⟨P.char_injective a, (dft P.Nodes).card.symm⟩)

def fourier (a : P.Znˣ) : Coord P.B.Label P.B.Label ℂ :=
  ((dft P.Nodes).kronecker (.refl ℂ P.Pad)).reindex
    (.prodCongr (P.charEquiv a).symm (.refl _)) (.refl _)

lemma fourier_small (a : P.Znˣ) : (P.fourier a).Small 0 := by
  apply Coord.Small.reindex
  simpa using (dft_small P.Nodes).kronecker (Coord.refl_small (m := P.Pad))

def shiftLabel (u : P.Nodes) : Equiv.Perm P.B.Label :=
  .prodCongr (Equiv.addRight u) (.refl _)

lemma fourier_change (a : P.Znˣ) (u : P.Nodes) (w : P.Pad → ℂ) :
    (P.fourier a).change (P.fourier a)
        (basisMap ℂ (P.shiftLabel u) * diagonal (fun x => w x.2)) =
      diagonal (fun x => ZMod.stdAddChar (a.val * (x.1 ⬝ᵥ u)) * w x.2) := by
  classical
  rw [fourier, ← reindex_refl_refl (_ * _), Coord.reindex_change]
  rw [show (P.shiftLabel u : P.B.Label → _) = fun x => (x.1 + u,x.2) from rfl]
  rw [dft_change_idle_weight]
  ext x y
  simp only [reindex_apply, submatrix_apply, diagonal_apply, EmbeddingLike.apply_eq_iff_eq]
  rfl

/-- Interpolation nodes. -/
def node (E : P.B.W → ℂ) (x : P.Nodes) : ℂ := E ⬝ᵥ fun i => (x i).val

abbrev Sep (E : P.B.W → ℂ) := Function.Injective (P.node E)

variable {E : P.B.W → ℂ} (hE : P.Sep E)

def disk (hE : P.Sep E) : Grid.Disk P.pages P.Pad P.B.Label where
  tag := Prod.snd
  val x := P.node E x.1
  card t := by
    let e : {x : P.B.Label // x.2 = t} ≃ P.Nodes :=
      ⟨fun x => x.1.1, fun x => ⟨(x,t),rfl⟩, fun x => by simp [← x.2], fun _ => rfl⟩
    rw [card_congr e, card_fun, ZMod.card, pages]
  separates h e := Prod.ext (hE e) h

/-- Basis for a central cell. -/
def wave (hE : P.Sep E) (a : P.Znˣ) : Coord P.L.Line P.B.Label ℂ :=
  (P.disk hE).coord.comp (P.fourier a).symm

lemma wave_small {h : ℝ} (ht : Grid.Tame h (P.node E)) (a : P.Znˣ) :
    (P.wave hE a).Small (P.pages * (2 * h + 1) + Real.log (card P.B.Label)) := by
  rw [wave, ← add_zero (_ * _)]
  refine ((P.disk hE).small (fun t => ?_)).comp (P.fourier_small a).symm
  refine ⟨ht.nonneg, fun x => ht.norm_le _, fun x y hxy => ht.sep _ _ (fun he => hxy ?_)⟩
  exact Subtype.ext (Prod.ext he (x.2.trans y.2.symm))

abbrev Short (o : P.B.W → ℤ) :=
  ∀ i, 3 * |(o i : ℝ)| ≤ P.dust * P.B.n

lemma wave_decode (a : P.Znˣ) (o : P.B.W → ℤ) (ho : P.Short o) (w : P.Pad → ℂ) :
    RankErr (card P.B.W * P.dust)
      ((P.wave hE a).symm.change (P.wave hE a).symm
        (Grid.shift P.pages (E ⬝ᵥ (Int.castRingHom ℂ ∘ o)) ⊗ₖ diagonal w))
      (diagonal (fun x => ZMod.stdAddChar (a.val * (x.1 ⬝ᵥ (Int.castRingHom P.Zn ∘ o))) * w x.2)) := by
  classical
  rw [← P.fourier_change, wave, Coord.comp_symm_eq, Coord.comp_change, Coord.symm_symm]
  apply RankErr.change
  let move := P.shiftLabel ((Int.castRingHom P.Zn ∘ o))
  let good (x : P.B.Label) :=
    P.node E (move x).1 = P.node E x.1 + E ⬝ᵥ (Int.castRingHom ℂ ∘ o)
  rw [← Matrix.one_mul (diagonal w), ← basisMap_id]
  refine (P.disk hE).rankErr_weight _ id w move good (fun _ _ => rfl) (fun _ h => h) ?_
  refine Carry.many_full move Prod.fst (fun _ => o) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => ho) (fun x hx => ?_)
  unfold good
  rw [node, node, ← dotProduct_add]
  refine congrArg _ (funext fun i => ?_)
  simp only [Pi.add_apply, Function.comp_apply, Int.coe_castRingHom]
  exact_mod_cast hx i

variable (m : P.Mode) (i : P.B.Island) (k : P.B.Slot)

/-- Cell phase as a function of the probe. -/
def echo (u : P.B.I i → ℤ) (v : P.V → ℤ) (r : P.B.I i → P.Zn) :=
  ZMod.stdAddChar ((P.freq m).val * (r ⬝ᵥ (Int.castRingHom P.Zn ∘ (P.arg i u v))))

lemma sense_cell (u v) (h : P.Short (P.offset i k u v)) :
    RankErr (card P.B.W * P.dust)
      ((P.wave hE (P.freq m)).symm.change (P.wave hE (P.freq m)).symm
        ((P.sys E m.σ).step (P.select i k u *ᵥ v)))
      (diagonal (fun x => P.echo m i u v (P.B.probe m.pad i k x))) := by
  let w (t : P.Pad) := P.echo m i u v (m.pad i t)
  have padshift :
      P.padC (P.cyc m.σ)
        ((P.twist m.σ).val *ᵥ (Int.castRingHom P.Zn ∘ (P.select i k u *ᵥ v))) = diagonal w := by
    rw [padC]
    simp_rw [P.pad_select i k u v m, ← mul_assoc]
    rfl
  have eq (x : P.B.Label) :
      P.echo m i u v (P.B.probe m.pad i k x) =
        ZMod.stdAddChar ((P.freq m).val * (x.1 ⬝ᵥ (Int.castRingHom P.Zn ∘ (P.offset i k u v)))) * w x.2 := by
    rw [echo, Board.probe, add_dotProduct, mul_add, AddChar.map_add_eq_mul,
      offset, cast_mulVec, dotProduct_mulVec]
    rfl
  have hs :
      (P.sys E m.σ).step (P.select i k u *ᵥ v) =
        Grid.shift P.pages (E ⬝ᵥ (Int.castRingHom ℂ ∘ (P.offset i k u v))) ⊗ₖ diagonal w := by
    rw [← padshift, ← link_select]
    rfl
  rw [hs]
  simp_rw [eq]
  exact P.wave_decode hE _ _ h w

def fee := P.L.book.waste + card P.L.Cell * (card P.B.W * P.dust)

lemma fee_nonneg : 0 ≤ P.fee := by
  have := P.L.book.waste_nonneg
  have := P.dust_pos
  unfold fee; positivity

abbrev Hits (u : P.B.Row → P.B.I i → ℤ) (y : P.L.YDir ℤ) :=
  ∀ a c, P.Short (P.offset i k (u a) (y.col c))

/-- Echo product as a function of reads. -/
def response (u : P.B.Row → P.B.I i → ℤ) (y : P.L.YDir ℤ) (r : P.B.Reads i) :=
  ∏ c : P.L.Cell, P.echo m i (u c.2) (y.col c.1) (r c.swap)

def diagResponse (u : P.B.Row → P.B.I i → ℤ) (y : P.L.YDir ℤ) :
    Matrix P.Model P.Model ℂ :=
  diagonal fun z => P.response m i u y (P.B.reads m.pad i k (z.2 ∘ Prod.swap))

def sonde (hE : P.Sep E) (m : P.Mode) :=
  P.L.grid (P.wave hE (P.freq m))

lemma sense (u y) (h : P.Hits i k u y) :
    RankErr P.fee
      ((P.sonde hE m).symm.change (P.sonde hE m).symm ((P.sys E m.σ).ZB (P.x i k u * y)))
      (P.diagResponse m i k u y) := by
  have hc (c : P.L.Cell) := P.sense_cell hE m i k (u c.2) (y.col c.1) (h _ _)
  have hh := (P.sys E m.σ).decode_ZB _ (P.x i k u * y) _ hc
  rw [onCells_diagonal] at hh
  exact hh

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Lift.Letters ===
set_option synthInstance.maxSize 1024 in
section


/-
# The column word and its reference action

A request has address (position, column) and an argument.
Use letters X (shear with those row arguments), Y (pulse at that
column), H (exciting translation from the drive), each with either
sign. For the reference comparison use exact motions for H as
well as X and Y; the commutator then gives a central step activating
the column. In the grid basis, up to controlled rank loss, it
is diagonal with the required phase.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker


variable (P : Config)


/-- Address (position, column) of a column request. -/
structure Addr where
  i : P.B.Island
  k : P.B.Slot
  c : P.B.Col

instance : Finite P.Addr :=
  Finite.of_injective (fun d => (d.i, d.k, d.c)) (by rintro ⟨⟩ ⟨⟩; simp)

abbrev Addr.Arg {P : Config} (d : P.Addr) := P.B.Arg d.i

variable (m : ℕ) (E : P.B.W → ℂ) (σ : P.Gal)
variable (d : P.Addr) (a : d.Arg) (b : Bool)

def pos := P.B.pos d.i d.k

/-- Signed integer row arguments. -/
def coeff : P.B.Row → P.B.I d.i → ℤ :=
  signed b (fun r j => (a (r,d.c) j).val)

def dirX := P.x d.i d.k (P.coeff d a b)

/-- Y column insertion. -/
def insertY {R : Type*} [Zero R] (v : P.V → R) : P.L.YDir R :=
  .of fun j c => if c = d.c then v j else 0

def dirY := signed b (P.insertY d P.e)
def aim := P.insertY d P.w

lemma coeff_lt (r j) : (P.coeff d a b r j).natAbs < P.B.U := by
  cases b <;> simp [coeff]

lemma dirX_true : P.dirX d a true = -P.dirX d a false := P.x_neg _ _ _

lemma dirY_true : P.dirY d true = -P.dirY d false := rfl

section
variable {R : Type*} [CommRing R]

lemma cast_insertY (v) :
    (Matrix.map (P.insertY d v) (Int.castRingHom R)) = P.insertY d ((Int.castRingHom R ∘ v)) := by
  ext
  simp [insertY]

lemma mul_insertY (A : Matrix P.V P.V R) (v) :
    A * P.insertY d v = P.insertY d (A *ᵥ v) := by
  ext j c
  by_cases h : c = d.c
  · simp [mul_apply, insertY, h, mulVec, dotProduct]
  · simp [mul_apply, insertY, h]

lemma linear_dirY (g : GL P.s.ι R) :
    (AGL.sym P.s.d (AGL.linear g)).val * (Matrix.map (P.dirY d b) (Int.castRingHom R)) =
      (Matrix.map (P.dirY d b) (Int.castRingHom R)) := by
  cases b
  · rw [dirY, signed_false, cast_insertY, mul_insertY, linear_e]
  · rw [dirY, signed_true, Matrix.map_neg, Matrix.mul_neg, cast_insertY,
      mul_insertY, linear_e]
    simp

end

lemma move_dirY :
    (P.move false).val * P.dirY d b = signed b (P.aim d) := by
  cases b <;> simp [dirY, aim] <;> rw [mul_insertY, move_e]

lemma response_aim (r : P.B.Reads d.i) :
    P.response P.home d.i (P.coeff d a false) (P.aim d) r =
      Instructions.colPhase P.κ d.i d.c a r := by
  rw [response, Fintype.prod_prod_type, Fintype.prod_eq_single d.c]
  swap
  · intro c hc
    have hz : (P.aim d).col c = 0 := by ext; simp [aim, insertY, hc]
    simp [echo, hz, arg_zero, Function.comp_def]
  have hw : (P.aim d).col d.c = P.w := by ext; simp [aim, insertY]
  simp only [echo, hw, arg_w_mod, freq_home, Units.val_one, one_mul]
  have map_sum (s : Finset P.B.Row) (f : P.B.Row → P.Zn) :
      ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
    induction s using Finset.induction_on <;> simp [*, AddChar.map_add_eq_mul]
  rw [Instructions.colPhase, Finset.mul_sum, map_sum]
  refine Finset.prod_congr rfl fun i _ => congrArg _ ?_
  rw [dotProduct_smul]
  simp [dotProduct, coeff, mul_comm]

inductive Letter
  | X : Bool → Letter
  | Y : Bool → Letter
  | H : Bool → Letter

instance : Finite Letter :=
  Finite.of_surjective (Sum.elim Letter.X (Sum.elim Letter.Y Letter.H)) (by
    rintro (_|_|_)
    · exact ⟨.inl _, rfl⟩
    · exact ⟨.inr (.inl _), rfl⟩
    · exact ⟨.inr (.inr _), rfl⟩)

/-- Commutator word. -/
def word : List Letter :=
  [.X true, .H false, .Y true, .H true,
   .X false, .H false, .Y false, .H true]

lemma word_length : word.length = 8 := rfl
def play {M : Type*} [Monoid M] (g : Letter → M) := (word.map g).prod

lemma play_eq {M : Type*} [Monoid M] (g : Letter → M) :
    play g = g (.X true) * (g (.H false) * g (.Y true) * g (.H true)) *
      (g (.X false) * (g (.H false) * g (.Y false) * g (.H true))) := by
  simp [play, word, mul_assoc]

lemma play_count (r : ℝ) : (word.map (fun _ => r)).sum = 8 * r := by
  rw [List.map_const', word_length, List.sum_replicate]; simp

abbrev GateMat (m : ℕ) (R : Type*) := Matrix (P.State m) (P.State m) R
abbrev ModelMat (m : ℕ) := Matrix (P.Labels m) (P.Labels m) ℂ
abbrev Decoder (m : ℕ) := Coord (P.Labels m) (P.State m) ℂ


/-- Exact command family using a parameterized motion for H. -/
def cmd (motion : Bool → P.GateMat m ℂ) : Letter → P.GateMat m ℂ
  | .X b => (P.sys E σ).X (P.F m σ) (P.dirX d a b)
  | .Y b => (P.sys E σ).Y (P.F m σ) (P.dirY d b)
  | .H b => motion b

def refMotion := (P.sys E 1).refH (P.move b) (P.jump m b)

lemma excited :
    P.refMotion m E false * (P.sys E 1).Y (P.F m 1) (P.dirY d b) * P.refMotion m E true =
      (P.sys E 1).Y (P.F m 1) (signed b (P.aim d)) := by
  rw [refMotion, refMotion, move_true, jump_true,
    System.refH_Y_inv _ _ _ _ _ (fun j => P.F_jump j false), move_dirY]

lemma ref_exact :
    play (P.cmd m E 1 d a (P.refMotion m E)) =
      (P.sys E 1).Z (P.Spine m) (P.dirX d a false * P.aim d) := by
  rw [play_eq]
  simp only [cmd]
  rw [excited, excited, signed_true, signed_false, dirX_true, System.commutator]

/-- Reorder putative labels to the target `Labels` shape. -/
abbrev parade := reindex (P.relabel m) (P.relabel m) (α := ℂ)

abbrev decoder
    (g : Coord (P.State m) (P.Model × P.Shell m) ℂ) : P.Decoder m :=
  g.symm.reindex (P.relabel m) (.refl _)

lemma decode
    (g : Coord (P.State m) (P.Model × P.Shell m) ℂ) (A : P.GateMat m ℂ) :
    (P.decoder m g).change (P.decoder m g) A = P.parade m (g.symm.change g.symm A) :=
  g.symm.reindex_change g.symm (P.relabel m) (.refl _) (P.relabel m) (.refl _) A

def refPlan : P.ModelMat m :=
  diagonal fun z => Instructions.colPhase P.κ d.i d.c a (P.B.reads P.pad d.i d.k z.1)

lemma refPlan_eq :
    P.refPlan m d a =
      P.parade m (blockDiagonal fun _ =>
        P.diagResponse P.home d.i d.k (P.coeff d a false) (P.aim d)) := by
  ext x y
  obtain ⟨⟨u,s⟩, rfl⟩ := (P.relabel m).surjective x
  obtain ⟨⟨v,t⟩, rfl⟩ := (P.relabel m).surjective y
  simp only [refPlan, diagonal_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, parade,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, blockDiagonal_apply, diagResponse,
    response_aim]
  simp only [and_comm (a := u = v), ite_and]
  rfl

variable {E}

def refDecoder (hE : P.Sep E) : P.Decoder m :=
  P.decoder m (Coord.blockDiagonal fun _ => P.sonde hE P.home)

lemma ref_decodes (hE : P.Sep E) (h : P.Hits d.i d.k (P.coeff d a false) (P.aim d)) :
    RankErr P.fee
      ((P.refDecoder m hE).change (P.refDecoder m hE)
        (play (P.cmd m E 1 d a (P.refMotion m E))))
      (P.refPlan m d a) := by
  rw [ref_exact, refDecoder, decode, refPlan_eq]
  apply RankErr.reindex
  rw [blockDiagonal_symm, System.Z, Coord.blockDiagonal_change]
  exact RankErr.blockDiagonal fun _ => P.sense hE P.home _ _ _ _ h

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Lift.Save ===
set_option synthInstance.maxSize 1024 in
section


/-
# Decoding at a saving place

Here H letters will be localized motions. Decode those to pure
spine actions. X,Y letters decode (up to rank) to routed steps,
accessing only a small part of the spine, and reading only probes.

Conclude that decoded words are close in rank to `Ported` families.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker


variable (P : Config)


open Fintype

/-- Y-coordinates of the local section in a tile (using the effective
head, i.e. already applying the Galois permutation at this mode). -/
def localY (h : P.H) (xy : P.L.XY) := (P.tile h).val * P.baseChart.lo (xy,h)

/-- Rank budget hypotheses (discharged later). -/
structure Tight : Prop where
  hits (d : P.Addr) (a : d.Arg) :
    P.Hits d.i d.k (P.coeff d a false) (P.aim d)
  kick (d : P.Addr) (a : d.Arg) (b : Bool) (h : P.H) (xy : P.L.XY) :
    P.Hits d.i d.k (P.coeff d a b) (P.localY h xy)
  x (d : P.Addr) (a : d.Arg) (b : Bool) (h : P.H) (i j) :
    3 * |(P.baseChart.xStep (P.dirX d a b) h i j : ℝ)| ≤ P.dust * P.B.n
  y (d : P.Addr) (b : Bool) (h : P.H) (i j) :
    3 * |(P.baseChart.yStep (P.dirY d b) h i j : ℝ)| ≤ P.dust * P.window
  xFee : card (P.V × P.L.Lens) * P.dust + P.fee ≤ P.rate
  yFee : card P.L.Axis * P.dust ≤ P.rate
  fee : P.fee ≤ P.rate

abbrev Wire (m : ℕ) := Bool → Matrix (P.Spine m) (P.Spine m) ℂ

variable (m : ℕ) (E : P.B.W → ℂ) (M : P.Mode)
variable (w : P.Wire m) (d : P.Addr)

def saveMotion (b : Bool) := (P.sys E M.σ).wire (w b) (P.chart m M.σ).edge

def Respects :=
  ∀ b j i, w b j i ≠ 0 → (P.chart m M.σ).center j = (P.chart m M.σ).center i

def saveDecoder {E} (hE : P.Sep E) : P.Decoder m :=
  P.decoder m ((P.chart m M.σ).basis (P.sys E M.σ) (P.sonde hE M))

def head (j : P.Spine m) : P.H :=
  P.deck.gal M.σ j.1

abbrev Ported (cost : ℝ) (f : d.Arg → P.ModelMat m) :=
  Braid.Ported (fun _ => ()) (fun _ => P.B.reads M.pad d.i d.k) cost f

section Slide

def slide (go : P.H → P.L.XY → P.L.XY)
    (phase : P.H → P.L.XY → P.B.Reads d.i → ℂ) : P.ModelMat m :=
  P.parade m (route
    (fun s => (go (P.head m M s.2) s.1, s.2))
    (fun s => diagonal (fun z => phase (P.head m M s.2) s.1
      (P.B.reads M.pad d.i d.k (z.2 ∘ Prod.swap)))))

lemma sig_swap_injective :
    Function.Injective (fun i : P.B.Sig => i ∘ Prod.swap) :=
  fun _ _ h => funext fun c => congrFun h c.swap

lemma port_slide (go : d.Arg → P.H → P.L.XY → P.L.XY)
    (phase : d.Arg → P.H → P.L.XY → P.B.Reads d.i → ℂ) :
    P.Ported m M d (logCard P.H)
      (fun a => P.slide m M d (go a) (phase a)) := by
  refine ⟨P.H, inferInstance, inferInstance, le_rfl,
    (fun h a r => .of fun u' u =>
      if u' = (u.1, go a h u.2) then phase a h u.2 r else 0),
    (fun h => .of fun j' j => if h = P.head m M j ∧ j' = j then 1 else 0), ?_⟩
  rintro a i' ⟨z',x'⟩ j' i ⟨z,x⟩ j
  rw [Fintype.sum_eq_single (P.head m M j)]
  swap
  · intro h hn; simp [hn]
  simp only [of_apply, slide, parade, reindex_apply, submatrix_apply, relabel, Equiv.coe_fn_symm_mk,
    route_apply, diagonal_apply, Prod.mk.injEq, P.sig_swap_injective.eq_iff, and_true,
    true_and, mul_ite, mul_one, mul_zero]
  by_cases h : i' = i
  · subst i'
    simp only [and_true, ↓reduceIte, ← ite_and]
    exact if_congr (and_assoc.trans (and_comm.trans and_assoc)) rfl rfl
  · simp [h]

def serve (v : Matrix (P.Spine m) (P.Spine m) ℂ) : P.ModelMat m :=
  P.parade m (.of fun (z',s') (z,s) =>
    if s'.1 = s.1 ∧ z' = z then v s'.2 s.2 else 0)

lemma port_serve (v : Matrix (P.Spine m) (P.Spine m) ℂ) :
    P.Ported m M d (logCard P.H) (fun _ => P.serve m v) := by
  refine ⟨Unit, inferInstance, inferInstance, ?_, fun _ _ _ => 1, fun _ => v, ?_⟩
  · rw [logCard_unit]; exact logCard_nonneg _
  rintro a i' ⟨z',x'⟩ j' i ⟨z,x⟩ j
  simp only [serve, parade, reindex_apply, submatrix_apply, relabel, Equiv.coe_fn_symm_mk,
    of_apply, Prod.mk.injEq, P.sig_swap_injective.eq_iff, and_true, one_apply,
    Fintype.sum_unique, ite_mul, one_mul, zero_mul, ← ite_and]
  exact if_congr ⟨fun h => ⟨h.2.2,h.2.1,h.1⟩, fun h => ⟨h.2.2,h.2.1,h.1⟩⟩ rfl rfl

end Slide

variable (a : d.Arg)

def plan : Letter → P.ModelMat m
  | .X b => P.slide m M d
      (fun h xy => (xy.1 + (P.sys E M.σ).dx (P.dirX d a b) (P.frame h), xy.2))
      (fun h xy => P.response M d.i (P.coeff d a b) (P.localY h xy))
  | .Y b => P.slide m M d
      (fun h xy => (xy.1, xy.2 + P.L.dy (P.frame h) (P.dirY d b)))
      (fun _ _ _ => 1)
  | .H b => P.serve m (w b)

lemma port_plan (l) :
    P.Ported m M d (logCard P.H) (fun a => P.plan m E M w d a l) := by
  cases l <;> simp only [plan]
  case X => exact P.port_slide ..
  case Y => exact P.port_slide ..
  case H => exact P.port_serve ..

lemma port_play :
    P.Ported m M d (8 * logCard P.H) (fun a => play (P.plan m E M w d a)) := by
  rw [← play_count]
  exact Braid.Ported.list_prod (g := fun l a => P.plan m E M w d a l)
    (fun l _ => P.port_plan ..)

variable {E}

lemma save_decode (hE : P.Sep E) (hw : P.Respects m M w)
    (ht : P.Tight) (l) :
    RankErr P.rate
      ((P.saveDecoder m M hE).change (P.saveDecoder m M hE)
        (P.cmd m E M.σ d a (P.saveMotion m E M w) l))
      (P.plan m E M w d a l) := by
  rw [saveDecoder, decode]
  cases l
  case H b =>
    rw [cmd, saveMotion, Chart.decode_wire _ _ _ _ (hw b), plan, serve]
    exact (RankErr.refl _).mono P.rate_pos.le
  case Y b =>
    rw [cmd, plan, slide]
    simp only [diagonal_one]
    apply RankErr.reindex
    exact ((P.chart m M.σ).decode_Y (P.sys E M.σ) (P.dirY d b) (P.sonde hE M)
      (fun _ _ _ => ht.y d b _ _ _)).mono ht.yFee
  case X b =>
    rw [cmd, plan, slide]
    apply RankErr.reindex
    apply RankErr.mono _ ht.xFee
    let act (s : P.Shell m) :=
      P.diagResponse M d.i d.k (P.coeff d a b) (P.localY (P.head m M s.2) s.1)
    refine (P.chart m M.σ).decode_X (P.sys E M.σ) (P.dirX d a b) (P.sonde hE M)
      (fun _ _ _ => ht.x d a b _ _ _) P.fee_nonneg (w := act) (fun s => ?_)
    rw [Chart.kick, Chart.xStep, Matrix.mul_assoc]
    exact P.sense hE M _ _ _ _ (ht.kick d a b (P.head m M s.2) s.1)

lemma save_decodes (hE : P.Sep E) (hw : P.Respects m M w)
    (ht : P.Tight) :
    RankErr (8 * P.rate)
      ((P.saveDecoder m M hE).change (P.saveDecoder m M hE)
        (play (P.cmd m E M.σ d a (P.saveMotion m E M w))))
      (play (P.plan m E M w d a)) := by
  rw [← play_count, play, play, Coord.change_list_prod]
  exact RankErr.list_prod fun _ _ => P.save_decode m M w d a hE hw ht _

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Lift.Drive ===
set_option synthInstance.maxSize 1024 in
section


/-
# Drive specialization

Ask the drive for the representation on the completed register,
moving all columns at once by its linear action on the carrier.
Use this for the arithmetic H letter. At reference, the excitation
acts as in `refMotion`. At a saving place get a motion as required
for `save_decodes`, using covariance of the arithmetic gates and
the tile-local description.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker


variable (P : Config)


/-- Drive representation requested. -/
def rep : AGL P.s.ι ℂ →* Matrix P.L.Leaf P.L.Leaf ℂ where
  toFun g := P.L.book.H (1 ⊗ₖ (AGL.sym P.s.d g).val)
  map_one' := by simp
  map_mul' := by
    intro g h
    rw [_root_.map_mul, Units.val_mul, Book.H_mul, ← mul_kronecker_mul, Matrix.one_mul]

/-- Complexity parameter for the drive. -/
def repCost := P.B.n ^ (P.B.b ^ 5)

abbrev Instrument (m : ℕ) := Gate P.s.V P.deck P.rep 1 P.cost P.A P.repCost m

lemma rep_dR (E) (σ) (g : AGL P.s.ι ℤ) :
    P.rep (P.s.V.dR g) =
      P.L.book.H (1 ⊗ₖ (P.sys E σ).lin (AGL.sym P.s.d g)) := by
  have he : P.s.V.dR g =
      AGL.linear P.s.V.P * AGL.map (Int.castRingHom ℂ) g * (AGL.linear P.s.V.P)⁻¹ := rfl
  change P.L.book.H (1 ⊗ₖ (AGL.sym P.s.d (P.s.V.dR g)).val) = _
  rw [he, _root_.map_mul, _root_.map_mul, map_inv, ← AGL.map_sym]
  rfl

open Fintype

abbrev Band (m : ℕ) := P.deck.State m P.L.Leaf

def std (m : ℕ) (b : Bool) : Matrix (P.Band m) (P.Band m) ℂ :=
  P.deck.ideal P.s.V P.rep m (P.pulse b).1

def shiftBand (m : ℕ) (σ : P.Gal) : Equiv.Perm (P.Band m) :=
  .prodCongr (.prodCongr (P.deck.gal σ) (.refl _)) (.refl _)

variable {m : ℕ} (g : P.Instrument m) (E : P.B.W → ℂ) (b : Bool)

def mech : P.GateMat m qbar := P.L.inflate (g.mat (P.pulse b))

lemma mat_gal (σ : P.Gal) :
    (g.mat (P.pulse b)).map (P.emb σ) =
      reindex (P.shiftBand m σ).symm (P.shiftBand m σ).symm
        ((g.mat (P.pulse b)).map qbar.val) := by
  ext ⟨⟨h',i'⟩,j'⟩ ⟨⟨h,i⟩,j⟩
  exact congrArg (qbar.val) (g.invariant _ σ h' i' j' h i j)

lemma mat_ref :
    MatSmall (-(m : ℝ))
      ((g.mat (P.pulse b)).map qbar.val - P.std m b) := by
  simpa only [std, Nat.cast_one, one_mul] using g.ref (P.pulse b)

lemma mech_small (σ : P.Gal) {t : ℝ} (h : MatSmall t (P.std m b)) :
    MatSmall (max (-(m : ℝ)) t + 1) ((P.mech g b).map (P.emb σ)) := by
  rw [mech, map_inflate, mat_gal]
  have hm := (P.mat_ref g b).add h
  rw [sub_add_cancel] at hm
  exact P.L.small_inflate (hm.reindex _ _)

/-- Relative rank times dimension. -/
def rel (m : ℕ) : ℝ := P.rate * card (P.State m)

lemma rel_nonneg : 0 ≤ P.rel m := mul_nonneg P.rate_pos.le (by positivity)

/-- At reference, explains the motion by wire+transport. -/
lemma std_eq :
    P.std m b = (P.sys E 1).bare (basisMap ℂ (P.jump m b)) (fun _ _ => P.move b) := by
  ext ⟨⟨h',i'⟩,j'⟩ ⟨⟨h,i⟩,j⟩
  simp only [std, Deck.ideal, System.bare, of_apply, basisMap_apply]
  rw [P.rep_dR E 1, move]
  simp [jump]

lemma ref_wire :
    P.refMotion m E b =
      (P.sys E 1).wire (basisMap ℂ (P.jump m b)) (fun _ _ => P.move b) :=
  System.refH_wire ..

lemma near_ref :
    Near (P.rel m) (-(m : ℝ)) ((P.mech g b).map (P.emb 1)) (P.refMotion m E b) := by
  rw [mech, map_inflate, ref_wire, System.wire, ← std_eq]
  apply near_inflate
  exact (P.mat_ref g b).near.mono (mul_nonneg P.rate_pos.le (by positivity)) le_rfl

variable (M : P.Mode)

private lemma locate (A : Matrix (P.Band m) (P.Band m) ℂ)
    (hA : P.deck.Localizes P.s.V P.rep P.A A) :
    ∃ c : Matrix (P.Spine m) (P.Spine m) ℂ,
      (∀ j i, c j i ≠ 0 →
        (P.chart m M.σ).center j = (P.chart m M.σ).center i) ∧
      reindex (P.shiftBand m M.σ).symm (P.shiftBand m M.σ).symm A =
        (P.sys E M.σ).bare c (P.chart m M.σ).edge := by
  choose c hc hc' using (fun j i : P.Spine m =>
    hA (P.deck.gal M.σ j.1) j.2 (P.deck.gal M.σ i.1) i.2)
  refine ⟨.of c, fun j i hn => ?_, ?_⟩
  · rw [chart_center, chart_center, hc j i hn]
  · ext ⟨j',k'⟩ ⟨j,k⟩
    refine (hc' j' j k' k).trans ?_
    rw [P.rep_dR E M.σ, _root_.map_mul, map_inv]
    rfl

lemma near_save :
    ∃ w : P.Wire m, P.Respects m M w ∧
      ∀ b, Near (P.rel m) (-(P.A * (m : ℝ)))
        ((P.mech g b).map (P.emb M.σ)) (P.saveMotion m E M w b) := by
  choose A loc near using (fun b => g.loc (P.pulse b) P.A2 le_rfl (P.pulse b).2)
  choose c hc he using (fun b => P.locate E M _ (loc b))
  refine ⟨c, hc, fun b => ?_⟩
  rw [mech, map_inflate, mat_gal, saveMotion, System.wire, ← he]
  apply near_inflate
  rw [rate, mul_comm, ← div_eq_mul_inv]
  exact (near b).reindex _ _

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Lift.Raw ===
set_option synthInstance.maxSize 1024 in
section


/-
# Arithmetic commands and positional scaling

The input to the arithmetic construction, besides the drive, is a
tap vector `u : T → qbar`. In X we use the row components of `u`
to shear. The exponent positional gauge then supplies the desired
exponential factor; any mismatch with the target link must be
accounted for by the accuracy estimates later.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker


variable (P : Config)


section Flat

variable (d : P.Addr)

/-- Scalar grading parameter. -/
def signal := Complex.exp P.s.β ^ P.pos d

def grad (m : ℕ) : Coord (P.State m) (P.State m) ℂ :=
  Instructions.flat P.s.β P.wt (P.pos d)

def level : Matrix P.L.Reg P.L.Reg ℂ := P.L.book.scale (P.signal d) ⊗ₖ 1

variable {m : ℕ}

lemma grad_mat :
    (P.grad d m).mat = blockDiagonal fun _ => P.level d := by
  ext ⟨⟨u,t⟩,s⟩ ⟨⟨v,t'⟩,s'⟩
  simp only [grad, Instructions.flat, level, Book.scale_eq, signal, diagonal_apply, wt,
    blockDiagonal_apply, kroneckerMap_apply, one_apply, Prod.mk.injEq]
  by_cases h : s = s'
  · by_cases he : t = t' <;> simp [h, he]
  · simp [h]

lemma level_hBlock (A) :
    P.level d * P.L.hBlock A = P.L.hBlock A * P.level d := by
  rw [level, hBlock, ← mul_kronecker_mul, ← mul_kronecker_mul, Book.scale_H]

lemma level_yBlock (v) :
    P.level d * P.L.yBlock v = P.L.yBlock v * P.level d := by
  rw [level, yBlock, ← mul_kronecker_mul, ← mul_kronecker_mul, Book.scale_Y]

lemma level_xBlock (p z r) :
    P.level d * P.L.xBlock p z r = P.L.xBlock p z (P.signal d • r) * P.level d := by
  rw [level, xBlock, xBlock, ← mul_kronecker_mul, ← mul_kronecker_mul, Book.scale_X,
    kronecker_smul, Matrix.one_mul, Matrix.mul_one]

lemma grad_wire (S : P.L.System) (c a) :
    (P.grad d m).change (P.grad d m) (S.wire c a) = S.wire c a := by
  rw [Coord.change_eq_iff_comm, grad_mat]
  refine block_ext fun t s => ?_
  rw [blockAt_mul_blockDiagonal, blockAt_blockDiagonal_mul, System.blockAt_wire]
  split_ifs
  · rw [Matrix.mul_smul, Matrix.smul_mul, System.HB, level_hBlock]
  · rw [Matrix.zero_mul, Matrix.mul_zero]

lemma grad_Y (S : P.L.System) (F y) :
    (P.grad d m).change (P.grad d m) (S.Y F y) = S.Y F y := by
  rw [Coord.change_eq_iff_comm, grad_mat, System.Y_eq, route_mul_blockDiagonal,
    blockDiagonal_mul_route, System.YB, level_yBlock]

lemma grad_X (p dx r) :
    (P.grad d m).change (P.grad d m) (P.L.rawX p dx r) =
      P.L.rawX p dx (P.signal d • r) := by
  rw [Coord.change_eq_iff_comm, grad_mat, rawX, rawX, route_mul_blockDiagonal,
    blockDiagonal_mul_route]
  simp_rw [level_xBlock]

end Flat

section Readout
variable {R S : Type*} [CommRing R] [CommRing S]

def readX (u : P.T → R) (d : P.Addr) (a : d.Arg) (b : Bool) : P.L.Shear R :=
  P.L.sense u * (Matrix.map (P.dirX d a b) (Int.castRingHom R))

lemma map_readX (u d a b) (φ : R →+* S) :
    (P.readX u d a b).map φ = P.readX (φ ∘ u) d a b := by
  have es : (P.L.sense u).map φ = P.L.sense (φ ∘ u) := by
    ext; simp [Layout.sense, apply_ite φ]
  have ex : ((Matrix.map (P.dirX d a b) (Int.castRingHom R))).map φ = (Matrix.map (P.dirX d a b) (Int.castRingHom S)) := by ext; simp
  rw [readX, Matrix.map_mul, es, ex, readX]

/-- Target in shear coordinates. -/
def target (E : P.B.W → ℂ) (d : P.Addr) (a : d.Arg) (b : Bool) : P.L.Shear ℂ :=
  P.readX (P.link E) d a b * P.C⁻¹.val

end Readout

variable (m : ℕ)

def incrX (d : P.Addr) (a : d.Arg) (b : Bool) (j : P.Spine m) :=
  (Matrix.map (P.dirX d a b) (Int.castRingHom P.Zn)) * (P.frame j.1).val

def incrY (d : P.Addr) (b : Bool) (j : P.Spine m) :=
  P.L.dy (P.frame j.1) (P.dirY d b)

def mechY (d : P.Addr) (b : Bool) : P.GateMat m qbar :=
  P.L.rawY (P.incrY m d b) ((Matrix.map (P.dirY d b) (Int.castRingHom qbar)))

variable (u : P.T → qbar)

def mechX (d : P.Addr) (a : d.Arg) (b : Bool) : P.GateMat m qbar :=
  P.L.rawX P.padQ (P.incrX m d a b) (P.readX u d a b)

def letter {m} (g : P.Instrument m) (d : P.Addr) (a : d.Arg) : Letter → P.GateMat m qbar
  | .X b => P.mechX m u d a b
  | .Y b => P.mechY m d b
  | .H b => P.mech g b

/-- Arithmetic column gate. -/
def raw {m} (g : P.Instrument m) (d : P.Addr) (a : d.Arg) :=
  play (P.letter u g d a)

variable (E : P.B.W → ℂ) (σ : P.Gal)
variable (d : P.Addr) (a : d.Arg) (b : Bool)

lemma exact_X :
    (P.sys E σ).X (P.F m σ) (P.dirX d a b) =
      P.L.rawX (P.padC (P.cyc σ)) (P.incrX m d a b) (P.target E d a b) := by
  rw [System.X]
  simp_rw [dirX, sys_dx]
  rfl

lemma exact_Y :
    (P.sys E σ).Y (P.F m σ) (P.dirY d b) =
      P.L.rawY (P.incrY m d b) ((Matrix.map (P.dirY d b) (Int.castRingHom ℂ))) := by
  have h (j : P.Spine m) : P.L.dy (P.F m σ j) (P.dirY d b) = P.incrY m d b j := by
    rw [F_eq, incrY, dy, dy, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    rw [← map_inv, gale, MonoidHom.comp_apply, MonoidHom.comp_apply, linear_dirY]
  rw [System.Y, System.liftY, sys]
  dsimp only
  rw [C, linear_dirY]
  simp_rw [h]

lemma map_mechY :
    (P.mechY m d b).map (P.emb σ) = (P.sys E σ).Y (P.F m σ) (P.dirY d b) := by
  have h : ((Matrix.map (P.dirY d b) (Int.castRingHom qbar))).map (P.emb σ) = (Matrix.map (P.dirY d b) (Int.castRingHom ℂ)) := by ext; simp
  rw [exact_Y, mechY, map_rawY, h]

abbrev taps := P.emb 1 ∘ u

lemma map_mechX (h : P.emb σ ∘ u = P.taps u) :
    (P.mechX m u d a b).map (P.emb σ) =
      P.L.rawX (P.padC (P.cyc σ)) (P.incrX m d a b) (P.readX (P.taps u) d a b) := by
  rw [mechX, map_rawX, map_readX, h]
  rw [funext (P.map_padQ σ)]

lemma play_map {m} (g : P.Instrument m) :
    (P.raw u g d a).map (P.emb σ) =
      play (fun l => (P.letter u g d a l).map (P.emb σ)) := by
  rw [raw, play_eq, play_eq]
  simp only [Matrix.map_mul]

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Lift.Build ===
set_option synthInstance.maxSize 1024 in
section


/-
# Putting together column gates

This file assembles the contradiction step conditional on bounds.
We pay rank errors additively and keep a coarser common precision
for tiny errors. At a given jet length we require the decoder
condition numbers and state dimensions negligible (in logarithm)
compared with that length.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker


variable (P : Config)


open Fintype Instructions

/-- Height scale. -/
def price (m : ℕ) : ℝ := (P.B.b : ℝ)^1200 * m

def allowance (m : ℕ) : ℝ := P.price m / (P.B.b : ℝ)^600

/-- Small log-size grade. -/
def token (m : ℕ) : ℝ := m / 1000

/-- Bounds attained once structural parameters and jet length are large. -/
structure Timed (m : ℕ) : Prop where
  tight : P.Tight
  aux : logCard P.Aux ≤ P.B.r * (P.B.b : ℝ)^200
  ports : 8 * logCard P.H ≤ (P.B.b : ℝ)^2000
  rate : 16 * P.rate ≤ ((P.B.b : ℝ)^600)⁻¹
  length : 1000 ≤ (m : ℝ)
  dim : Real.log (card (P.State m)) ≤ token m
  size : logCard (P.State m) ≤ P.price m ^ (0.00001 : ℝ)
  spend : (m : ℝ) ≤ P.allowance m

  refCost : P.price m ^ (0.99 : ℝ) ≤ m / 2
  saveCost : (P.B.b : ℝ)^1000 * P.price m ≤ P.A * (m : ℝ) / 2
  grad (d) : (P.grad d m).Small (token m)
  std (b) : MatSmall (token m) (P.std m b)
  y (d b) :
    MatSmall (token m) (P.L.rawY (P.incrY m d b) ((Matrix.map (P.dirY d b) (Int.castRingHom ℂ))))

/-- Bounds tuned to sequence representatives at this jet length. -/
structure Tuned (m : ℕ) (u : P.T → qbar) (E : P.B.W → ℂ) : Prop where
  sep : P.Sep E
  ref : (P.refDecoder m sep).Small (token m)
  save (M) : (P.saveDecoder m M sep).Small (token m)
  x (M : P.Mode) (d a b) :
    MatSmall (token m) ((P.mechX m u d a b).map (P.emb M.σ))
  error (M : P.Mode) (d a b) :
    MatSmall (-(P.A * (m : ℝ)))
      ((P.grad d m).change (P.grad d m) ((P.mechX m u d a b).map (P.emb M.σ)) -
        (P.sys E M.σ).X (P.F m M.σ) (P.dirX d a b))

variable {m : ℕ}

def Affordable (u : P.T → qbar) (g : P.Instrument m) : Prop :=
  ∀ d, affineHeight (fun x : d.Arg × P.State m × P.State m => P.raw u g d x.1 x.2.1 x.2.2)
    ≤ P.allowance m

variable {P} {u : P.T → qbar} {E : P.B.W → ℂ}
  (T : P.Timed m) (U : P.Tuned m u E)

include T in
lemma Timed.token_one : 1 ≤ token m := by unfold token; linarith [T.length]

include T in
lemma Timed.token_le : token m ≤ P.allowance m := by
  refine le_trans ?_ T.spend
  unfold token; linarith [T.length]

variable (g : P.Instrument m) (M : P.Mode) (d : P.Addr) (a : d.Arg)

include T U

lemma small_letter (l) :
    MatSmall (2 * token m) ((P.letter u g d a l).map (P.emb M.σ)) := by
  have le : token m ≤ 2 * token m := by linarith [T.token_one]
  cases l
  case X => rw [letter]; exact (U.x M _ _ _).mono le
  case Y =>
    rw [letter, P.map_mechY m E, exact_Y]
    exact (T.y _ _).mono le
  case H b =>
    rw [letter]
    refine (P.mech_small g b M.σ (T.std b)).mono ?_
    rw [max_eq_right (by linarith [T.token_one, T.length])]
    linarith [T.token_one]

lemma small_raw :
    MatSmall (P.allowance m) ((P.raw u g d a).map (P.emb M.σ)) := by
  rw [play_map, play]
  refine (MatSmall.list_prod (fun l _ => small_letter T U g M d a l)).mono ?_
  rw [word_length]
  have := T.dim
  unfold token at *
  linarith only [this, T.length, T.spend]

lemma simulate
    (motion : Bool → P.GateMat m ℂ) (v : ℝ)
    (vlo : (m : ℝ) ≤ v) (vhi : v ≤ P.A * (m : ℝ))
    (comm : ∀ b, (P.grad d m).change (P.grad d m) (motion b) = motion b)
    (hH : ∀ b, Near (P.rel m) (-v) ((P.mech g b).map (P.emb M.σ)) (motion b))
    (G : P.Decoder m) (hG : G.Small (token m))
    (w : P.ModelMat m)
    (hw : RankErr (8 * P.rate) (G.change G (play (P.cmd m E M.σ d a motion))) w) :
    Near (card (P.State m) / (P.B.b : ℝ)^600) (-(v / 2))
      ((G.comp (P.grad d m)).change (G.comp (P.grad d m))
        ((P.raw u g d a).map (P.emb M.σ))) w := by
  let f l := (P.grad d m).change (P.grad d m) ((P.letter u g d a l).map (P.emb M.σ))
  have hf (l) : MatSmall (6 * token m) (f l) :=
    ((small_letter T U g M d a l).change (T.grad d) (T.grad d)).mono (by linarith only [T.dim])
  have hn (l) : Near (P.rel m) (6 * token m - v) (f l) (P.cmd m E M.σ d a motion l) := by
    unfold f
    cases l
    case X b =>
      rw [letter, cmd]
      exact (U.error M d a b).near.mono P.rel_nonneg (by linarith only [vhi, T.token_one])
    case Y b =>
      rw [letter, cmd, P.map_mechY m E, grad_Y]
      exact (Near.refl _ _).mono P.rel_nonneg le_rfl
    case H b =>
      rw [letter, cmd, ← comm]
      exact ((hH b).change (T.grad d) (T.grad d)).mono le_rfl (by linarith only [T.dim, T.token_one])
  have hv : 0 ≤ v := (Nat.cast_nonneg _).trans vlo
  rw [Coord.comp_change, play_map, play, Coord.change_list_prod]
  refine (((Near.list_prod hv (fun l _ => hn l) (fun l _ => hf l)).change hG hG).trans_lowRank
    hw.low).mono ?_ ?_
  · rw [G.card, rel, word_length]
    push_cast
    calc
      _ = card (P.State m) * (16 * P.rate) := by ring
      _ ≤ _ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left T.rate (by positivity)
  · rw [word_length]
    have := T.dim
    unfold token at *
    linarith only [this, T.length, vlo]

omit T U

lemma A_mul_ge (P : Config) (m : ℕ) : (m : ℝ) ≤ P.A * (m : ℝ) :=
  le_mul_of_one_le_left (by positivity) (by exact_mod_cast P.Apos)

variable [NeZero m]

def columns (u : P.T → qbar) (g : P.Instrument m) : Columns P.B where
  S := P.State m
  wt := P.wt
  raw i k c := P.raw u g ⟨i,k,c⟩
  Aux := P.Aux
  Spine := P.Spine m

include T U

lemma reference :
    (columns u g).Reference P.s.β (P.price m) := by
  refine ⟨P.pad, P.κ, P.refDecoder m U.sep, P.refPad, U.ref.mono T.token_le, ?_⟩
  intro i k c x
  let d : P.Addr := ⟨i,k,c⟩
  have hs := simulate T U g P.home d x (P.refMotion m E) m le_rfl (P.A_mul_ge m)
    (fun b => by rw [ref_wire, grad_wire])
    (fun b => P.near_ref g E b)
    _ U.ref _ ((P.ref_decodes m d x U.sep (T.tight.hits d x)).mono
      (T.tight.fee.trans (by linarith only [P.rate_pos])))
  exact hs.mono le_rfl (neg_le_neg T.refCost)

lemma saving (hm : P.B.Masked M.pad) :
    (columns u g).Saving P.s.β (P.price m) M.σ.val := by
  refine ⟨(mem_GK _).mp M.fixed _ P.s.β_mem, fun i k c x => small_raw T U g M ⟨i,k,c⟩ x,
    M.pad, P.saveDecoder m M U.sep, hm, (U.save M).mono T.token_le, ?_⟩
  obtain ⟨w, hw, hH⟩ := P.near_save g E M
  intro i k c
  let d : P.Addr := ⟨i,k,c⟩
  refine ⟨fun x => play (P.plan m E M w d x),
    Braid.Ported.mono (P.port_play m E M w d) T.ports, fun x => ?_⟩
  have hs := simulate T U g M d x (P.saveMotion m E M w) (P.A * (m : ℝ)) (P.A_mul_ge m) le_rfl
    (fun b => by rw [saveMotion, grad_wire]) hH
    _ (U.save M) _ (P.save_decodes m M w d x U.sep hw T.tight)
  exact hs.mono le_rfl (neg_le_neg T.saveCost)

lemma valid_columns (hu : P.Affordable u g) :
    (columns u g).Valid P.s.β P.wtMax (P.price m) where
  wt_le := P.wt_le
  size := T.size
  aux_size := T.aux
  height i k c := hu ⟨i,k,c⟩
  reference := reference T U g
  saving := by
    rw [one_div]
    apply Often.mono P.saves le_rfl
    rintro σ ⟨h,h',pad,τ,hm,hr⟩
    exact saving T U g ⟨⟨σ,h'⟩,h,pad,τ,hr⟩ hm

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Lift.Issue ===
set_option synthInstance.maxSize 1024 in
section


/-
# Synthesis, tuning and issue

Construct simultaneously working column instructions using the scale
sequence representatives, assuming resource bounds `CanIssue`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix Filter
open scoped Kronecker


variable (P : Config)

/-
## Synthesizing both complex actions

At the scale field, positional grading of the arithmetic taps agrees
with exact displacement shear. The two actions evaluated at ordinary
sequences therefore have negligible difference. We work on individual
blocks with all combinatorial parameters fixed; replication over jets
of growing length won't affect the entrywise bound.
-/

section

abbrev α := P.s.α

def seedTap : P.T → ℂ
  | (⟨i,k,j⟩,v) => P.s.u i k j v

lemma C_map :
    P.C.val.map P.α.ι = affMat P.s.d (P.s.V.P.val.map P.α.ι) 0 :=
  map_affMat_linear _ _ P.α.ι.toRingHom

lemma solder (d : P.Addr) (a : d.Arg) (b : Bool) :
    P.α.ι (P.signal d) • P.readX P.seedTap d a b =
      P.readX (P.link P.s.ev) d a b * P.C⁻¹.val.map P.α.ι := by
  suffices h :
      P.α.ι (P.signal d) • (P.readX P.seedTap d a b * P.C.val.map P.α.ι) =
      P.readX (P.link P.s.ev) d a b by
    rw [← h, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.map_mul,
      Units.mul_inv, Matrix.map_one, Matrix.mul_one] <;> simp
  ext i v
  refine congrFun (show P.α.ι (P.signal d) •
    ((P.readX P.seedTap d a b).row i ᵥ* P.C.val.map P.α.ι) =
    (P.readX (P.link P.s.ev) d a b).row i from ?_) v
  rw [signal, _root_.map_pow, C_map]
  rw [readX, readX, dirX, sense_x, sense_x, sum_vecMul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_vecMul, smul_comm]
  exact congrArg (_ • ·) (P.s.law _ _ j)

/-- Representatives for taps and interpolation nodes. -/
structure Feed where
  u : P.T → P.α.s.portableAlg
  E : ℕ → P.B.W → ℂ
  repU (t) : P.α.Rep (fun r => P.α.s.portableSpec r (u t)) (P.seedTap t)
  field (t) : ∀ᶠ r in P.α.ultra, (P.α.s.portableSpec r (u t) : ℂ) ∈ P.s.K
  repE (i) : P.α.Rep (fun r => E r i) (P.s.ev i)

lemma exists_feed : Nonempty P.Feed := by
  have tap (t : P.T) :
      ∃ z : P.α.s.portableAlg,
        P.α.Rep (fun r => P.α.s.portableSpec r z) (P.seedTap t) ∧
        ∀ᶠ r in P.α.ultra, (P.α.s.portableSpec r z : ℂ) ∈ P.s.K := by
    obtain ⟨⟨i,k,j⟩,v⟩ := t
    obtain ⟨x, hx, hr, hf⟩ := P.s.u_light i k j v
    obtain ⟨y, hy, he⟩ := hx.light'.floating.portable
    refine ⟨⟨y,hy⟩, hr.congr' he.symm, (he.and hf).mono fun r h => ?_⟩
    have e : (y r : ℂ) = x r := h.1
    exact show (y r : ℂ) ∈ P.s.K from e.symm ▸ h.2
  choose u hu hf using tap
  choose E hE using fun i => P.α.exists_rep (P.s.ev i)
  exact ⟨u, fun r i => E i r, hu, hf, hE⟩

/-- Rep for the part of shear before multiplying by the inverse comparison. -/
lemma rep_sense {l : ℕ → P.T → ℂ} {l₀ : P.T → ℂ}
    (hl : ∀ t, P.α.Rep (fun r => l r t) (l₀ t))
    (x : P.L.XDir ℤ) (i j) :
    P.α.Rep (fun r => (P.L.sense (l r) * (Matrix.map x (Int.castRingHom ℂ))) i j)
      ((P.L.sense l₀ * (Matrix.map x (Int.castRingHom ℂ))) i j) := by
  simp_rw [P.L.sense_mul, dotProduct]
  apply Scale.rep_sum
  intro t _
  exact (hl t).mul (P.α.rep_qbar (x (i,t) j))

namespace Feed
variable {P} (f : P.Feed)

def wireTap (r : ℕ) := P.α.s.portableSpec r ∘ f.u

lemma stable :
    ∀ᶠ r in P.α.ultra, ∀ M : P.Mode, P.emb M.σ ∘ f.wireTap r = P.taps (f.wireTap r) :=
  (eventually_all.mpr f.field).mono fun r h M =>
    funext fun t =>
      congrArg qbar.val ((mem_GK _).mp M.fixed (f.wireTap r t) (h t))

lemma rep_link (t : P.T) :
    P.α.Rep (fun r => P.link (f.E r) t) (P.link P.s.ev t) := by
  obtain ⟨⟨i,k,j⟩,v⟩ := t
  simp only [link, vecMul, dotProduct]
  apply Scale.rep_sum
  intro a _
  apply Scale.Rep.mul _ (P.α.rep_qbar (P.s.M i j a v))
  apply Scale.rep_sum
  intro w _
  exact (f.repE w).mul (P.α.rep_qbar (P.B.T i k w a))

/-- Exact shear for any X, also used in the gauges. -/
lemma rep_exact (x : P.L.XDir ℤ) (i j) :
    P.α.Rep (fun r =>
      (P.L.sense (P.link (f.E r)) * (Matrix.map x (Int.castRingHom ℂ)) * P.C⁻¹.val) i j)
      ((P.L.sense (P.link P.s.ev) * (Matrix.map x (Int.castRingHom ℂ)) * P.C⁻¹.val.map P.α.ι) i j) := by
  apply Scale.rep_sum
  intro k _
  exact (P.rep_sense f.rep_link x i k).mul (P.α.rep_const _)

variable (d : P.Addr) (a : d.Arg) (b : Bool)

/-- Shear from the arithmetic taps. -/
def heard (r : ℕ) := P.readX (P.taps (f.wireTap r)) d a b

lemma rep_heard (i j) :
    P.α.Rep (fun r => f.heard d a b r i j) (P.readX P.seedTap d a b i j) :=
  P.rep_sense f.repU _ _ _

end Feed

/-- Block construction respects scale reduction, by functoriality applied
over the ring of moderate sequences. -/
lemma rep_xBlock (p : P.L.PadRule ℂ) (z)
    {x : ℕ → P.L.Shear ℂ} {x₀ : P.L.Shear ℂ}
    (hx : ∀ i j, P.α.Rep (fun r => x r i j) (x₀ i j)) (i j) :
    P.α.Rep (fun r => P.L.xBlock p z (x r) i j)
      (P.L.xBlock (fun t => (p t).map P.α.ι) z x₀ i j) := by
  let x' : P.L.Shear P.α.s.mildRing := of fun i j => ⟨_, (hx i j).mild⟩
  let p' := fun t => (p t).map P.α.s.mildConst
  have hres :
      (P.L.xBlock p' z x').map P.α.residue.toRingHom =
        P.L.xBlock (fun t => (p t).map P.α.ι) z x₀ := by
    rw [map_xBlock]
    refine congrArg₂ (fun q y => P.L.xBlock q z y) ?_ ?_
    · exact funext fun t => Matrix.ext fun _ _ => P.α.valSeq_const _
    · exact Matrix.ext fun i j => (hx i j).2
  rw [← hres, map_apply]
  apply (P.α.rep_residue _).congr
  intro r
  exact congrFun (congrFun (P.L.map_xBlock p' z x' (P.α.s.mildSpec r).toRingHom) i) j

namespace Feed
variable {P} (f : P.Feed) (d : P.Addr) (a : d.Arg) (b : Bool)

lemma mild_heard (p z i j) :
    P.α.s.Mild (fun r => P.L.xBlock p z (f.heard d a b r) i j) :=
  (P.rep_xBlock p z (f.rep_heard d a b) i j).mild

/-- After grading, discrepancy is negligible. -/
lemma residual (p z i j) :
    P.α.s.Tiny (fun r =>
      P.L.xBlock p z (P.signal d • f.heard d a b r) i j -
      P.L.xBlock p z (P.target (f.E r) d a b) i j) := by
  have hs (i j) :
      P.α.Rep (fun r => (P.signal d • f.heard d a b r) i j)
        ((P.α.ι (P.signal d) • P.readX P.seedTap d a b) i j) :=
    (P.α.rep_const (P.signal d)).mul (f.rep_heard d a b i j)
  rw [P.solder d a b] at hs
  exact ((P.rep_xBlock p z hs i j).eq_iff_tiny
    (P.rep_xBlock p z (f.rep_exact (P.dirX d a b)) i j)).mp rfl

lemma height_xBlock (p z i j) :
    P.α.s.HeightO (fun r =>
      P.L.xBlock p z (P.readX (f.wireTap r) d a b) i j) := by
  let p' := fun t => (p t).map (algebraMap qbar P.α.s.portableAlg)
  let N := P.L.xBlock p' z (P.readX f.u d a b)
  have he (r) :
      P.L.xBlock p z (P.readX (f.wireTap r) d a b) =
      N.map (P.α.s.portableSpec r).toRingHom := by
    rw [map_xBlock, map_readX]
    rfl
  simp_rw [he]
  exact (P.α.s.portableSpec_portable (N i j)).height

end Feed

end

/-
## Tuning

Take jet length an arbitrarily large fixed multiple of scale height,
then specialize at an ultrafilter-generic index. Thus mild-sized
quantities can be taken as small as needed (log-size compared to jet
length), while negligible discrepancies are tiny even at any fixed
exponential in jet length.

This covers all sequence-dependent costs at once: interpolation gets
adequate node separation, both decoders have low cost, and the graded
action of the X letter approximates its target.
-/

section

open Fintype Real

def length (n : ℕ × ℕ) := n.1 * P.α.h n.2
abbrev tick (n : ℕ × ℕ) := token (P.length n)
abbrev along : Filter (ℕ × ℕ) := atTop.curry P.α.ultra

lemma length_top : Tendsto P.length P.along atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right _ (P.α.pos n.2))
    (tendsto_fst.mono_left curry_le_prod)

lemma tick_top : Tendsto P.tick P.along atTop :=
  (tendsto_natCast_atTop_atTop.comp P.length_top).atTop_div_const (by norm_num)

lemma along_ultra : Tendsto Prod.snd P.along P.α.s.U :=
  tendsto_snd.mono_left curry_le_prod

lemma tick_nonneg (n) : 0 ≤ P.tick n := by unfold tick token; positivity

lemma tick_gain (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, c * P.α.s.B n.2 ≤ P.tick n / d := by
  rw [along, eventually_curry_iff]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1000*d*c))]
    with k hk
  exact Eventually.of_forall fun r => by
    rw [le_div_iff₀ hd, tick, token, le_div_iff₀ (by norm_num)]
    simp only [Scale.s_B, length, Nat.cast_mul]
    calc
      _ = 1000*d*c * (P.α.h r : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk (by positivity)

lemma tick_for_mild {x : ℕ → ℂ} (hx : P.α.s.Mild x) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, ‖x n.2‖ ≤ exp (P.tick n / d) := by
  obtain ⟨c, _, h⟩ := P.α.s.mild_iff.mp hx
  filter_upwards [P.along_ultra.eventually h, P.tick_gain c hd] with n hn hle
  exact hn.trans (exp_le_exp.mpr hle)

lemma tick_for_sep {x : ℕ → ℂ} (hx : ¬ P.α.s.Tiny x) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, exp (-(P.tick n / d)) ≤ ‖x n.2‖ := by
  obtain ⟨c, _, h⟩ := P.α.s.not_tiny_iff.mp hx
  filter_upwards [P.along_ultra.eventually h, P.tick_gain c hd] with n hn hle
  exact le_trans (exp_le_exp.mpr (by rwa [neg_mul, neg_le_neg_iff])) hn

lemma tiny_along {x : ℕ → ℂ} (hx : P.α.s.Tiny x) :
    ∀ᶠ n in P.along, ‖x n.2‖ ≤ exp (-(P.A * (P.length n : ℝ))) := by
  rw [along, eventually_curry_iff]
  exact Eventually.of_forall fun k => by
    simpa only [Scale.s_U, Scale.s_B, neg_mul, mul_assoc, length, Nat.cast_mul]
      using P.α.s.tiny_iff.mp hx (P.A * (k : ℝ))

lemma ev_sep : P.Sep P.s.ev := by
  intro x y h
  have he := linearIndependent_iffₛ.mp P.s.ev_indep
    (fun i => ((x i).val : ℚ)) (fun i => ((y i).val : ℚ)) (by
      simpa only [Rat.cast_natCast, Rat.smul_def, node, dotProduct, mul_comm] using h)
  funext i
  exact ZMod.val_injective _ (by exact_mod_cast he i)

namespace Feed
variable {P} (f : P.Feed)

lemma rep_node (x : P.Nodes) :
    P.α.Rep (fun r => P.node (f.E r) x) (P.node P.s.ev x) := by
  apply Scale.rep_sum
  intro i _
  exact (f.repE i).mul (P.α.rep_qbar (x i).val)

lemma tame {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, Grid.Tame (P.tick n / d) (P.node (f.E n.2)) := by
  have hu := eventually_all.mpr fun x => P.tick_for_mild (f.rep_node x).mild hd
  have hl :
      ∀ᶠ n in P.along, ∀ x y : P.Nodes, x ≠ y →
        exp (-(P.tick n / d)) ≤ ‖P.node (f.E n.2) x - P.node (f.E n.2) y‖ := by
    simp only [eventually_all]
    exact fun x y h => P.tick_for_sep
      (mt ((f.rep_node x).eq_iff_tiny (f.rep_node y)).mpr (P.ev_sep.ne h)) hd
  exact (hu.and hl).mono fun n h => ⟨div_nonneg (P.tick_nonneg _) hd.le, h.1, h.2⟩

private lemma soaks (P : Config) (c d : ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ n in P.along, c * (P.tick n / e) + d ≤ P.tick n / 3 := by
  obtain ⟨e, he⟩ := exists_gt (max (6*c) 0)
  obtain ⟨he, ep⟩ := max_lt_iff.mp he
  refine ⟨e, ep, ?_⟩
  filter_upwards [P.tick_top.eventually (eventually_ge_atTop (6*d))] with n hn
  have h : 6*c * (P.tick n / e) ≤ P.tick n := by
    rw [← mul_div_assoc, div_le_iff₀ ep, mul_comm _ e]
    exact mul_le_mul_of_nonneg_right he.le (P.tick_nonneg _)
  linarith

lemma sonde_ok :
    ∀ᶠ n in P.along, ∃ he : P.Sep (f.E n.2), ∀ M, (P.sonde he M).Small (P.tick n / 3) := by
  obtain ⟨e, ep, h⟩ := soaks P (card P.L.Cell * (P.pages * 2))
    (card P.L.Cell * (P.pages + log (card P.B.Label)))
  filter_upwards [h, f.tame ep] with n hn ht
  refine ⟨ht.injective, fun M =>
    (P.L.grid_small _ (P.wave_small ht.injective ht (P.freq M))).mono ?_⟩
  exact le_trans (le_of_eq (by ring)) hn

/- ### Cost of tile gauges
Only finitely many different parameters can occur (apart from evaluation index).
-/

section Gauge
variable (a : GL P.T P.Zn) (c : P.Znˣ)

private def exactSys (r : ℕ) : P.L.System where
  C := P.C
  ℓ := P.link (f.E r)
  twist := a
  p := P.padC c
  padRep := P.padC_rep c

private abbrev MildMat (P : Config) (g : ℕ → Matrix P.L.Reg P.L.Reg ℂ) :=
  ∀ i j, P.α.s.Mild (fun r => g r i j)

private lemma mild_mat_mul {g h} (hg : MildMat P g) (hh : MildMat P h) :
    MildMat P (fun r => g r * h r) := by
  intro i j
  apply ExpScale.mild_sum
  exact fun k _ => (hg i k).mul (hh k j)

private lemma mild_XB (x y) :
    MildMat P (fun r => (f.exactSys a c r).XB x y) :=
  fun i j => (P.rep_xBlock (P.padC c)
    ((P.L.repeatRows a).val * (Matrix.map x (Int.castRingHom P.Zn)) * y) (f.rep_exact x) i j).mild

private lemma mild_HB (g) :
    MildMat P (fun r => (f.exactSys a c r).HB g) :=
  fun i j => P.α.s.mild_const ((f.exactSys a c 0).HB g i j)

private lemma mild_YB (y) :
    MildMat P (fun r => (f.exactSys a c r).YB y) :=
  fun i j => P.α.s.mild_const ((f.exactSys a c 0).YB y i j)

private lemma here_eventually (s : P.L.Shell P.H) :
    ∀ᶠ n in P.along, (P.baseChart.here (f.exactSys a c n.2) s).Small (P.tick n / 3) := by
  let g r := P.baseChart.here (f.exactSys a c r) s
  let x := P.baseChart.repX (f.exactSys a c 0) s
  have h : MildMat P (fun r => (g r).mat) := mild_mat_mul (f.mild_HB a c (P.tile s.2))
    (mild_mat_mul (f.mild_YB a c (P.baseChart.lo s)) (f.mild_XB a c x (P.baseChart.hi s)))
  have h' : MildMat P (fun r => (g r).inv) := mild_mat_mul (f.mild_XB a c (-x) (P.baseChart.hi s))
    (mild_mat_mul (f.mild_YB a c (-P.baseChart.lo s)) (f.mild_HB a c (P.tile s.2)⁻¹))
  have low (m) (hm : MildMat P m) :
      ∀ᶠ n in P.along, MatSmall (P.tick n / 3) (m n.2) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => P.tick_for_mild (hm i j) (by norm_num)
  exact ((low _ h).and (low _ h')).mono fun _ h => ⟨h.1,h.2⟩

end Gauge

lemma gauges_ok :
    ∀ᶠ n in P.along, ∃ he : P.Sep (f.E n.2),
      (P.refDecoder (P.length n) he).Small (P.tick n) ∧
      ∀ M, (P.saveDecoder (P.length n) M he).Small (P.tick n) := by
  have hr := eventually_all.mpr fun a => eventually_all.mpr fun c =>
    eventually_all.mpr (f.here_eventually a c)
  filter_upwards [f.sonde_ok, hr,
    P.tick_top.eventually (eventually_ge_atTop (3 * log (card P.L.Reg)))] with n hg hn hd
  obtain ⟨he, hs⟩ := hg
  refine ⟨he, ?_, fun M => ?_⟩
  · apply Coord.Small.reindex
    apply Coord.Small.symm
    exact Coord.blockDiagonal_small fun _ => (hs P.home).mono (by linarith [P.tick_nonneg n])
  · apply Coord.Small.reindex
    apply Coord.Small.symm
    refine Coord.blockDiagonal_small fun s => ?_
    have hl :
        ((P.chart _ M.σ).here (P.sys (f.E n.2) M.σ) s).Small (P.tick n / 3) :=
      hn (P.twist M.σ) (P.cyc M.σ) (s.1, P.head _ M s.2)
    exact (hl.comp (hs M)).mono (by linarith)

/-- Simultaneous tuning for all letters. -/
lemma tune :
    ∀ᶠ n in P.along, P.Tuned (P.length n) (f.wireTap n.2) (f.E n.2) := by
  have low :
      ∀ᶠ n in P.along, ∀ c z d a b, MatSmall (P.tick n)
        (P.L.xBlock (P.padC c) z (f.heard d a b n.2)) := by
    simp only [MatSmall, eventually_all]
    intro c z d a b i j
    simpa using P.tick_for_mild (f.mild_heard d a b (P.padC c) z i j) one_pos
  have err :=
    eventually_all.mpr fun c => eventually_all.mpr fun z => eventually_all.mpr fun d =>
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
    P.tiny_along (f.residual d a b (P.padC c) z i j)
  filter_upwards [P.along_ultra.eventually f.stable, f.gauges_ok, low, err]
    with n h hg hl he
  obtain ⟨sep, h₁, h₂⟩ := hg
  refine ⟨sep, h₁, h₂, fun M d a b => ?_, fun M d a b => ?_⟩
  · rw [P.map_mechX _ _ _ _ _ _ (h M)]
    apply MatSmall.route
    exact fun _ => hl _ _ d a b
  · rw [P.map_mechX _ _ _ _ _ _ (h M), grad_X, exact_X]
    intro i j
    rw [Matrix.sub_apply, rawX, rawX, route_apply, route_apply]
    split_ifs
    · exact he _ _ d a b i.1 j.1
    · rw [sub_zero, norm_zero]; exact exp_nonneg _

end Feed

end

/-
## Paying for and issuing instructions

Jets have growing lengths but all arithmetic data outside the drive
have controlled *joint* height as they simply replicate an
already fixed finite layout of height O(scale). Thus we can issue
column instructions at unbounded price scale once all numerical
resource bounds are verified.
-/

section

open Instructions Real

private lemma tick_matHeight {X m n : Type} [Fintype X] [Fintype m] [Fintype n]
    (g : ℕ → X → Matrix m n qbar)
    (h : ∀ x i j, P.α.s.HeightO (fun r => g r x i j)) :
    ∀ᶠ n in P.along, MatHeight (P.tick n) (g n.2) := by
  obtain ⟨c, _, hc⟩ := P.α.s.isBigO_B_iff.mp
    (ExpScale.affineHeightO (fun z : X × m × n => h z.1 z.2.1 z.2.2))
  filter_upwards [P.along_ultra.eventually hc, P.tick_gain c one_pos] with k hk he
  exact matHeight_iff.mpr ((le_abs_self _).trans (hk.trans (by simpa using he)))

private lemma height_magnetX (f : P.Feed) :
    ∀ᶠ n in P.along, ∀ d b,
      MatHeight (P.tick n) (fun a => P.mechX (P.length n) (f.wireTap n.2) d a b) := by
  simp only [eventually_all]
  intro d b
  let g r (x : d.Arg × P.L.ZDir P.Zn) :=
    P.L.xBlock P.padQ x.2 (P.readX (f.wireTap r) d x.1 b)
  filter_upwards [P.tick_matHeight g (fun _ => f.height_xBlock _ _ _ _ _)] with n hn
  refine hn.restrict fun a i j => ?_
  rw [mechX, rawX, route_apply]
  split_ifs
  · exact fun _ => ⟨(a,_), _, _, rfl⟩
  · simp

private lemma height_magnetY :
    ∀ᶠ n in P.along, ∀ d b, SmallHeight (P.tick n) (P.mechY (P.length n) d b) := by
  simp only [eventually_all]
  intro d b
  filter_upwards [P.tick_matHeight
    (fun _ (_ : Unit) => P.L.yBlock ((Matrix.map (P.dirY d b) (Int.castRingHom qbar))))
    (fun _ _ _ => P.α.s.heightO_const _)] with n hn
  refine hn.restrict fun _ i j => ?_
  rw [mechY, rawY, route_apply]
  split_ifs
  · exact fun _ => ⟨(), _, _, rfl⟩
  · simp

/-- Remaining resource bounds. -/
structure CanIssue : Prop where
  timed : ∀ᶠ m in atTop, P.Timed m
  drive (m : ℕ) : P.cost * m * log ((P.B.n : ℝ) * P.repCost * P.A) ≤ P.allowance m / 16
  cost : 2 ≤ P.repCost
  rep : SmallRep P.repCost P.rep

variable {P} (W : P.CanIssue)
include W

private lemma height_mech {m} (g : P.Instrument m) (b) :
    SmallHeight (P.allowance m / 16) (P.mech g b) := by
  have hh : MatHeight (P.allowance m / 16) g.mat :=
    matHeight_iff.mpr (g.height.trans (W.drive m))
  rw [mech, inflate, ← add_zero (_ / _)]
  exact ((hh.eval _).kronecker SmallHeight.one).reindex _ _

private lemma issue (f : P.Feed) :
    ∀ᶠ n in P.along, ∃ C : Columns P.B, C.Valid P.s.β P.wtMax (P.price (P.length n)) := by
  have instr : ∀ᶠ m in atTop, Nonempty (P.Instrument m) :=
    ((eventually_ge_atTop _).and (eventually_ge_atTop _)).mono
      fun _ h => P.works.gate W.cost h.1 h.2 W.rep
  filter_upwards [P.height_magnetX f, P.height_magnetY, f.tune,
    P.length_top.eventually (eventually_gt_atTop 0), P.length_top.eventually W.timed,
    P.length_top.eventually instr] with n hX hY U hz T hg
  have : NeZero (P.length n) := ⟨hz.ne'⟩
  obtain ⟨g⟩ := hg
  refine ⟨_, valid_columns T U g ?_⟩
  intro d
  have le : P.tick n ≤ P.allowance (P.length n) / 16 := by
    unfold tick token; linarith [T.spend, T.length]
  have hh (l) : MatHeight (P.allowance (P.length n) / 16)
      (fun a => P.letter (f.wireTap n.2) g d a l) := by
    cases l <;> simp only [letter]
    case X => exact (hX _ _).mono le
    case Y => exact ((hY _ _).mono le).const
    case H => exact (height_mech W g _).const
  refine ((MatHeight.list_prod (l := word) (fun l _ => hh l)).mono ?_).affineHeight_le
  rw [word_length]
  linarith [T.dim]

/-- Column instructions occur at arbitrarily high price. -/
lemma CanIssue.frequent :
    ∃ᶠ D in atTop, ∃ C : Columns P.B, C.Valid P.s.β P.wtMax D := by
  obtain ⟨f⟩ := P.exists_feed
  have hp : Tendsto (P.price ∘ P.length) P.along atTop :=
    (tendsto_natCast_atTop_atTop.comp P.length_top).const_mul_atTop
      (by have := NeZero.pos P.B.b; positivity)
  intro h
  obtain ⟨k,hk⟩ := (eventually_curry_iff.mp ((issue W f).and (hp.eventually h))).exists
  obtain ⟨r,h₁,h₂⟩ := hk.exists
  exact h₂ h₁

end

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
-- === OAI.NumberTheory.Transcendence.Exponential.Lift.Budget ===
section


/-
# Norm and height budgets for commands

Copying entries through an affine polynomial action: the source bound a
gives the bound d(a + log(1+N)) on logs, for local size (archimedean) or
logarithmic affine height. Here d is degree and N the number of variables.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Matrix MatrixApprox PolyAction Fintype
open Real (log exp)
open scoped Kronecker

namespace MatrixApprox
open Arith Emb

variable {K m n I J X Y σ τ : Type*}
variable {a b : ℝ}

/-- Entry from A, zero or one. -/
inductive Pin [Zero K] [One K] (A : Matrix m n K) : K → Prop where
  | zero : Pin A 0
  | one : Pin A 1
  | entry (i j) : Pin A (A i j)

/-- Copied through a polynomial action (or zero or one). -/
inductive ViaAffine (σ τ : Type*) [Fintype σ] (d : ℕ) [CommSemiring K] (A : Matrix m n K) :
    K → Prop where
  | zero : ViaAffine σ τ d A 0
  | one : ViaAffine σ τ d A 1
  | coeff (M : Matrix τ σ K) (u : τ → K)
    (_ : ∀ i j, Pin A (M i j)) (_ : ∀ i, Pin A (u i)) (p q) :
    ViaAffine σ τ d A (affMat d M u p q)

variable [Fintype σ] {d : ℕ}

lemma MatSmall.viaAffine [NormedField K] {A : Matrix m n K} {B : Matrix I J K}
    (h : MatSmall a A) (ha : 0 ≤ a) (hb : ∀ i j, ViaAffine σ τ d A (B i j)) :
    MatSmall (d * (log (card σ + 1) + a)) B := by
  have ha1 := Real.one_le_exp ha
  have hh {z} (hz : Pin A z) : ‖z‖ ≤ exp a := by
    cases hz
    · rw [norm_zero]; exact Real.exp_nonneg _
    · rw [norm_one]; exact ha1
    · apply h
  intro i j
  have hz := hb i j
  generalize B i j = z at *
  cases hz with
  | zero => rw [norm_zero]; exact Real.exp_nonneg _
  | one =>
    rw [norm_one]
    apply Real.one_le_exp
    exact mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg (by simp)) ha)
  | coeff M u hM hu p q =>
    rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (by positivity)]
    exact norm_affMat_le ha1 (fun i j => hh (hM i j)) (fun i => hh (hu i)) p q

variable [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

lemma MatHeight.viaAffine {A : X → Matrix m n K} {B : X → Matrix I J K}
    (h : MatHeight a A) (hb : ∀ x i j, ViaAffine σ τ d (A x) (B x i j)) :
    MatHeight (d * (log (card σ + 1) + a)) B := by
  obtain ⟨f,hf,h⟩ := h
  have hn : 0 ≤ log (card σ + 1) := Real.log_nonneg (by simp)
  have g := ((Budget.arch hn).add hf).const_mul (Nat.cast_nonneg (α := ℝ) d)
  refine ⟨_,g, fun v x i j => ?_⟩
  have hv := Real.one_le_exp (hf.nonneg v)
  have hh {z} (hz : Pin (A x) z) : v.abv z ≤ exp (f v) := by
    cases hz
    · rw [map_zero]; exact Real.exp_nonneg _
    · rw [map_one]; exact hv
    · apply h
  have hz := hb x i j
  generalize B x i j = z at *
  cases hz with
  | zero => rw [map_zero]; exact Real.exp_nonneg _
  | one => rw [map_one]; exact Real.one_le_exp (g.nonneg v)
  | coeff M u hM hu p q =>
    simp only [Real.exp_nat_mul, arch]
    split
    · rw [Real.exp_add, Real.exp_log (by positivity)]
      refine seminorm_affMat_le (by simp) (one_le_mul_of_one_le_of_one_le (by simp) hv)
        (fun i => ?_) p q
      rw [add_mul, one_mul]
      refine add_le_add ?_ (hh (hu i))
      exact (Finset.sum_le_card_nsmul _ _ _ (fun j _ => hh (hM i j))).trans (by simp)
    · rw [zero_add]
      exact seminorm_affMat_nonarch_le (v.isNonarchimedean ‹_›) (by simp)
        hv (fun i j => hh (hM i j)) (fun i => hh (hu i)) p q

lemma MatHeight.sumElim {A : X → Matrix m n K} {B : Y → Matrix m n K}
    (h : MatHeight a A) (h' : MatHeight b B) : MatHeight (a+b) (Sum.elim A B) := by
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨g,hg,h'⟩ := h'
  refine ⟨_,hf.add hg, ?_⟩
  rintro v (x|y) i j
  · exact (h v x i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hg.nonneg v)))
  · exact (h' v y i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hf.nonneg v)))

end MatrixApprox

namespace Exponential.Lift
variable {m n K : Type*} [CommSemiring K]

namespace Book
variable (b : Book)

/-- Copied through an affine polynomial action with parameters of this book. -/
abbrev Via (A : Matrix m n K) :=
  ViaAffine (b.σ ⊕ b.τ) (b.σ ⊕ b.τ) b.d A

lemma via_act {A : Matrix m n K}
    {g : Matrix b.σ b.σ K} {ℓ : Matrix b.τ b.σ K} {t : K}
    {u : b.σ → K} {v : b.τ → K}
    (hg : ∀ i j, Pin A (g i j)) (hℓ : ∀ i j, Pin A (ℓ i j)) (ht : Pin A t)
    (hu : ∀ i, Pin A (u i)) (hv : ∀ i, Pin A (v i))
    (p q) : b.Via A (b.act g ℓ t u v p q) := by
  by_cases hp : b.Good p
  · rw [b.act_good _ _ _ _ _ hp]
    by_cases h : b.raw g ℓ t u v p q = 0
    · rw [h]; exact .zero
    have hq := (b.support g ℓ t u v hp (b.powers q) (MvPolynomial.mem_support_iff.mpr h)).1
    refine ViaAffine.coeff (b.lin g ℓ t) (Sum.elim u v) ?_ ?_ ⟨_,hp⟩ ⟨_,hq⟩
    · rintro (i|i) (j|j)
      · exact hg i j
      · exact Pin.zero
      · exact hℓ i j
      · simp [lin, one_apply]; split <;> [exact ht; exact Pin.zero]
    · rintro (i|i) <;> [exact hu i; exact hv i]
  · rw [b.act_bad _ _ _ _ _ hp, one_apply]
    split
    · exact .one
    · exact .zero
end Book

namespace Layout
variable (L : Layout) {H : Type} [DecidableEq H]

private lemma pin_one {a : Type*} [DecidableEq a] {A : Matrix m n K} (i j : a) :
    Pin A ((1 : Matrix a a K) i j) := by
  rw [one_apply]; split <;> [exact .one; exact .zero]

private lemma pin_copies {a : Type*} [DecidableEq a] {A : Matrix m n K}
    (i : a × m) (j : a × n) : Pin A ((1 ⊗ₖ A) i j) := by
  simp [one_apply]
  split <;> [exact .entry ..; exact .zero]

lemma via_rawX {p : L.PadRule K}
    (hp : ∀ z i j, L.padAll p z i j = 0 ∨ L.padAll p z i j = 1)
    (dx : H → L.XDir L.Zn) (r : L.Shear K) (i j) :
    L.book.Via r (L.rawX p dx r i j) := by
  rw [rawX, route_apply]
  split
  · rw [xBlock, kroneckerMap_apply]
    rcases hp (dx j.2.2 * j.2.1.2) i.1.2 j.1.2 with h | h
    · rw [h, mul_zero]; exact .zero
    rw [h, mul_one]
    apply L.book.via_act pin_one pin_copies .one (fun _ => Pin.zero) (fun _ => Pin.zero)
  · exact .zero

lemma via_rawY (dy : H → L.YDir L.Zn) (v : L.YDir K) (i j) :
    L.book.Via v (L.rawY dy v i j) := by
  rw [rawY, route_apply]
  simp [yBlock, one_apply]
  split_ifs
  · apply L.book.via_act pin_one (fun _ _ => Pin.zero) .one _ (fun _ => Pin.zero)
    exact fun k => Pin.entry k.2 k.1
  all_goals exact .zero

lemma System.via_refH {L : Layout} (S : L.System) (a : GL L.V ℤ) (g : Equiv.Perm H) (i j) :
    L.book.Via (S.lin a) (S.refH a g i j) := by
  rw [System.refH, route_apply]
  simp [HB, hBlock, one_apply]
  split_ifs
  · apply L.book.via_act pin_copies (fun _ _ => Pin.zero) .one
      (fun _ => Pin.zero) (fun _ => Pin.zero)
  all_goals exact .zero

lemma card_XY :
    card L.XY = L.n ^ (card L.Lens * card L.V + card L.V * card L.Col) := by
  rw [card_prod, pow_add, card_congr (Matrix.of (m := L.Lens)).symm,
    card_congr (Matrix.of (m := L.V)).symm]
  simp only [card_fun, Zn, ZMod.card, pow_mul']

end Layout
end Exponential.Lift
end OAI.NumberTheory.Transcendence
end
end
end


noncomputable section
set_option synthInstance.maxSize 1024 in
section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift
namespace Config
open Probe Drive PolyAction MatrixApprox Layout Instructions
open Matrix Filter Fintype Real
open scoped Kronecker

variable (P : Config)

/- ### Elementary scale helpers from `P.large : exp 1000 ≤ P.B.b` -/

lemma b_ge_1000 : (1000 : ℝ) ≤ P.B.b := by
  have h1 : (1000 : ℝ) ≤ exp 1000 := by linarith [add_one_le_exp (1000 : ℝ)]
  exact h1.trans P.large

lemma b_ge_1000_nat : 1000 ≤ P.B.b := by
  exact_mod_cast P.b_ge_1000

lemma b_pos : (0 : ℝ) < P.B.b := by linarith [P.b_ge_1000]

lemma b_ge_one : (1 : ℝ) ≤ P.B.b := by linarith [P.b_ge_1000]

lemma log_b_le_b : log (P.B.b : ℝ) ≤ P.B.b := by
  linarith [log_le_sub_one_of_pos P.b_pos]

lemma log_b_ge_1000 : (1000 : ℝ) ≤ log (P.B.b : ℝ) :=
  (le_log_iff_exp_le P.b_pos).mpr P.large

lemma log_b_pos : (0 : ℝ) < log (P.B.b : ℝ) := by linarith [P.log_b_ge_1000]

lemma b_pow_le {k l : ℕ} (h : k ≤ l) : (P.B.b : ℝ) ^ k ≤ (P.B.b : ℝ) ^ l :=
  pow_le_pow_right₀ P.b_ge_one h

lemma b_pow_le_nat {k l : ℕ} (h : k ≤ l) : P.B.b ^ k ≤ P.B.b ^ l := by
  have := P.b_ge_1000_nat; exact Nat.pow_le_pow_right (by omega) h

/- ### Dimensions -/

lemma pop : 0 < P.B.n := NeZero.pos _

lemma cardW : card P.B.W ≤ P.B.b := by
  simpa using P.valid.card_W

lemma cardI (i) : card (P.B.I i) ≤ P.B.b := by
  simpa using P.valid.card_I i

lemma cardV : card P.V ≤ P.B.b := by
  simpa using P.s.card_Mon

lemma cardInputs : card P.s.ι ≤ P.B.b := by
  simpa using P.s.card_ι

lemma cardCol : card P.B.Col = P.B.b ^ 500 := (card_fin _).trans P.valid.c_eq

lemma cardAxis : card P.L.Axis ≤ P.B.b ^ 502 := by
  rw [card_prod]
  change card P.B.Col * card P.V ≤ _
  calc card P.B.Col * card P.V
      ≤ P.B.b ^ 500 * P.B.b := Nat.mul_le_mul P.cardCol.le P.cardV
    _ = P.B.b ^ 501 := by rw [← pow_succ]
    _ ≤ P.B.b ^ 502 := P.b_pow_le_nat (by omega)

lemma cardCell : card P.L.Cell ≤ P.B.b ^ 10502 := by
  rw [card_prod, card_fin P.B.r]
  change card P.B.Col * P.B.r ≤ _
  rw [P.cardCol, P.valid.r_eq]
  have h2 : 2 ≤ P.B.b := by have := P.b_ge_1000_nat; omega
  calc P.B.b ^ 500 * (2 * P.B.b ^ 10000)
      = 2 * (P.B.b ^ 500 * P.B.b ^ 10000) := by ring
    _ ≤ P.B.b * P.B.b ^ 10500 := by
        rw [← pow_add]; exact Nat.mul_le_mul_right _ h2
    _ = P.B.b ^ 10501 := by rw [← pow_succ']
    _ ≤ P.B.b ^ 10502 := P.b_pow_le_nat (by omega)

lemma cardKey : card P.Key ≤ P.B.b ^ 5 := by
  rw [card_sigma]
  have hslot : P.B.L ≤ P.B.b := P.valid.L_eq.trans_le P.valid.b_low
  have hs : P.B.s ≤ P.B.b := (Nat.le_self_pow (by decide) _).trans P.valid.b_low
  have hib := P.valid.ib_le.trans hs
  calc
    _ ≤ ∑ _i : P.B.Island, P.B.b * P.B.b := Finset.sum_le_sum fun i _ => by
      rw [card_prod, card_fin]
      exact Nat.mul_le_mul hslot (P.cardI i)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, card_option, card_fin, smul_eq_mul]
      have hb : 1 ≤ P.B.b := by have := P.b_ge_1000_nat; omega
      have h1 : P.B.ib + 1 ≤ P.B.b ^ 2 := by
        calc P.B.ib + 1 ≤ P.B.b + P.B.b := Nat.add_le_add hib hb
          _ = 2 * P.B.b := by ring
          _ ≤ P.B.b * P.B.b := Nat.mul_le_mul_right _ (by have := P.b_ge_1000_nat; omega)
          _ = P.B.b ^ 2 := by ring
      calc (P.B.ib + 1) * (P.B.b * P.B.b)
          ≤ P.B.b ^ 2 * P.B.b ^ 2 := by rw [← sq]; exact Nat.mul_le_mul_right _ h1
        _ = P.B.b ^ 4 := by ring
        _ ≤ P.B.b ^ 5 := P.b_pow_le_nat (by omega)

lemma cardLens : card P.L.Lens ≤ P.B.b ^ 10010 := by
  rw [card_prod, card_prod, card_fin]
  rw [P.valid.r_eq]
  have h2 : 2 ≤ P.B.b := by have := P.b_ge_1000_nat; omega
  rw [← mul_assoc]
  calc 2 * P.B.b ^ 10000 * card P.Key * card P.V
      ≤ P.B.b * P.B.b ^ 10000 * P.B.b ^ 5 * P.B.b :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ h2) P.cardKey) P.cardV
    _ = P.B.b ^ 10007 := by ring
    _ ≤ P.B.b ^ 10010 := P.b_pow_le_nat (by omega)

lemma powerPage : P.degree = P.pages * P.B.b ^ 50000 := P.degree_eq

lemma pages_pos : 0 < P.pages := NeZero.pos _

lemma degree_pos : 0 < P.degree := by
  rw [P.powerPage]; exact Nat.mul_pos P.pages_pos (pow_pos (NeZero.pos _) _)

lemma pages_log : log P.pages ≤ (P.B.b : ℝ) ^ 103 := by
  unfold pages
  rw [Nat.cast_pow, log_pow]
  have hw : (card P.B.W : ℝ) ≤ P.B.b := by exact_mod_cast P.cardW
  have hn : 0 ≤ log (P.B.n : ℝ) := log_nonneg (by exact_mod_cast P.pop)
  calc (card P.B.W : ℝ) * log (P.B.n : ℝ)
      ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 101 := mul_le_mul hw P.valid.n_high hn P.b_pos.le
    _ = (P.B.b : ℝ) ^ 102 := by ring
    _ ≤ (P.B.b : ℝ) ^ 103 := P.b_pow_le (by omega)

lemma degree_log : log (P.degree + 1) ≤ (P.B.b : ℝ) ^ 104 := by
  have hb_pos := P.b_pos
  have hd_pos : (0 : ℝ) < P.degree := by exact_mod_cast P.degree_pos
  have h1 : (P.degree : ℝ) + 1 ≤ 2 * (P.degree : ℝ) := by
    have : (1 : ℝ) ≤ P.degree := by exact_mod_cast P.degree_pos
    linarith
  have h2 : log ((P.degree : ℝ) + 1) ≤ log (2 * (P.degree : ℝ)) :=
    log_le_log (by positivity) h1
  have h3 : log (2 * (P.degree : ℝ)) = log 2 + log (P.pages : ℝ) + 50000 * log (P.B.b : ℝ) := by
    rw [P.powerPage, Nat.cast_mul, Nat.cast_pow,
      log_mul (by norm_num) (mul_pos (by exact_mod_cast P.pages_pos) (pow_pos P.b_pos _)).ne',
      log_mul (by exact_mod_cast P.pages_pos.ne') (pow_pos P.b_pos _).ne',
      log_pow]
    push_cast; ring
  have hlog2 : log 2 ≤ (P.B.b : ℝ) := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), P.b_ge_1000]
  have h50k : (50000 : ℝ) * log (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 3 := by
    have h1 : (50000 : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by
      have := P.b_ge_1000; nlinarith
    calc (50000 : ℝ) * log (P.B.b : ℝ)
        ≤ (P.B.b : ℝ) ^ 2 * (P.B.b : ℝ) := mul_le_mul h1 P.log_b_le_b P.log_b_pos.le (by positivity)
      _ = (P.B.b : ℝ) ^ 3 := by ring
  have hsum : log 2 + log (P.pages : ℝ) + 50000 * log (P.B.b : ℝ) ≤ 3 * (P.B.b : ℝ) ^ 103 := by
    have hb1 : (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 103 := by simpa using P.b_pow_le (k := 1) (l := 103) (by omega)
    have hb3 : (P.B.b : ℝ) ^ 3 ≤ (P.B.b : ℝ) ^ 103 := P.b_pow_le (by omega)
    linarith [P.pages_log]
  calc log ((P.degree : ℝ) + 1)
      ≤ 3 * (P.B.b : ℝ) ^ 103 := by linarith
    _ ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 103 := by
        have := P.b_ge_1000; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (P.B.b : ℝ) ^ 104 := by ring

lemma lower_log : logCard P.L.book.Lower ≤ (P.B.b : ℝ) ^ 610 := by
  rw [logCard_eq_log_fintype_card]
  change log (card (Mon P.L.Axis P.degree)) ≤ _
  have hcard : (card (Mon P.L.Axis P.degree) : ℝ) ≤ ((P.degree : ℝ) + 1) ^ card P.L.Axis := by
    exact_mod_cast Mon.card_le P.L.Axis P.degree
  have hpos : (0 : ℝ) < card (Mon P.L.Axis P.degree) := by
    have : 0 < card (Mon P.L.Axis P.degree) := Fintype.card_pos_iff.mpr ⟨⟨0, by simp⟩⟩
    exact_mod_cast this
  calc log (card (Mon P.L.Axis P.degree) : ℝ)
      ≤ log (((P.degree : ℝ) + 1) ^ card P.L.Axis) := log_le_log hpos hcard
    _ = (card P.L.Axis : ℝ) * log ((P.degree : ℝ) + 1) := log_pow _ _
    _ ≤ (P.B.b : ℝ) ^ 502 * (P.B.b : ℝ) ^ 104 := by
        have hax : (card P.L.Axis : ℝ) ≤ (P.B.b : ℝ) ^ 502 := by exact_mod_cast P.cardAxis
        have hdeg_nn : (0 : ℝ) ≤ P.degree := Nat.cast_nonneg _
        exact mul_le_mul hax P.degree_log (log_nonneg (by linarith)) (by positivity)
    _ = (P.B.b : ℝ) ^ 606 := by ring
    _ ≤ (P.B.b : ℝ) ^ 610 := P.b_pow_le (by omega)

lemma xy_log : logCard P.L.XY ≤ (P.B.b : ℝ) ^ 10120 := by
  rw [logCard_eq_log_fintype_card, card_XY, Nat.cast_pow, log_pow]
  change ((card P.L.Lens * card P.V + card P.V * card P.B.Col : ℕ) : ℝ) * log P.B.n ≤ _
  have h1 : ((card P.L.Lens * card P.V + card P.V * card P.B.Col : ℕ) : ℝ) ≤ 2 * (P.B.b : ℝ) ^ 10011 := by
    have hl : (card P.L.Lens : ℝ) ≤ (P.B.b : ℝ) ^ 10010 := by exact_mod_cast P.cardLens
    have hv : (card P.V : ℝ) ≤ P.B.b := by exact_mod_cast P.cardV
    have hc : (card P.B.Col : ℝ) = (P.B.b : ℝ) ^ 500 := by exact_mod_cast P.cardCol
    push_cast
    have ha : (card P.L.Lens : ℝ) * card P.V ≤ (P.B.b : ℝ) ^ 10011 := by
      calc (card P.L.Lens : ℝ) * card P.V ≤ (P.B.b : ℝ) ^ 10010 * P.B.b :=
            mul_le_mul hl hv (Nat.cast_nonneg _) (pow_nonneg P.b_pos.le _)
        _ = (P.B.b : ℝ) ^ 10011 := by ring
    have hb : (card P.V : ℝ) * card P.B.Col ≤ (P.B.b : ℝ) ^ 10011 := by
      rw [hc]
      calc (card P.V : ℝ) * (P.B.b : ℝ) ^ 500 ≤ P.B.b * (P.B.b : ℝ) ^ 500 :=
            mul_le_mul_of_nonneg_right hv (pow_nonneg P.b_pos.le _)
        _ = (P.B.b : ℝ) ^ 501 := by ring
        _ ≤ (P.B.b : ℝ) ^ 10011 := P.b_pow_le (by omega)
    linarith
  have hn : 0 ≤ log (P.B.n : ℝ) := log_nonneg (by exact_mod_cast P.pop)
  calc ((card P.L.Lens * card P.V + card P.V * card P.B.Col : ℕ) : ℝ) * log (P.B.n : ℝ)
      ≤ 2 * (P.B.b : ℝ) ^ 10011 * (P.B.b : ℝ) ^ 101 := mul_le_mul h1 P.valid.n_high hn (mul_nonneg (by norm_num) (pow_nonneg P.b_pos.le _))
    _ ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 10112 := by
        have := P.b_ge_1000
        have : 2 * (P.B.b : ℝ) ^ 10011 * (P.B.b : ℝ) ^ 101 = 2 * (P.B.b : ℝ) ^ 10112 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg P.b_pos.le _)
    _ = (P.B.b : ℝ) ^ 10113 := by ring
    _ ≤ (P.B.b : ℝ) ^ 10120 := P.b_pow_le (by omega)

lemma aux_log : logCard P.Aux ≤ P.B.r * (P.B.b : ℝ) ^ 200 := by
  rw [logCard_prod]
  have hr : (P.B.r : ℝ) = 2 * (P.B.b : ℝ) ^ 10000 := by exact_mod_cast P.valid.r_eq
  rw [hr]
  have h1 : (P.B.b : ℝ) ^ 610 ≤ (P.B.b : ℝ) ^ 10200 := P.b_pow_le (by omega)
  have h2 : (P.B.b : ℝ) ^ 10120 ≤ (P.B.b : ℝ) ^ 10200 := P.b_pow_le (by omega)
  have h3 : 2 * (P.B.b : ℝ) ^ 10000 * (P.B.b : ℝ) ^ 200 = 2 * (P.B.b : ℝ) ^ 10200 := by ring
  linarith [P.lower_log, P.xy_log]

lemma leaf_log : logCard P.L.Leaf ≤ (P.B.b : ℝ) ^ 10610 := by
  rw [logCard_prod, logCard_fun, logCard_fin, Nat.card_eq_fintype_card]
  change logCard P.L.book.Lower + (card P.L.Cell : ℝ) * log P.pages ≤ _
  have hc : (card P.L.Cell : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := by exact_mod_cast P.cardCell
  have hpl : 0 ≤ log (P.pages : ℝ) := log_nonneg (by exact_mod_cast P.pages_pos)
  have hprod : (card P.L.Cell : ℝ) * log (P.pages : ℝ) ≤ (P.B.b : ℝ) ^ 10605 := by
    calc (card P.L.Cell : ℝ) * log (P.pages : ℝ)
        ≤ (P.B.b : ℝ) ^ 10502 * (P.B.b : ℝ) ^ 103 := mul_le_mul hc P.pages_log hpl (pow_nonneg P.b_pos.le _)
      _ = (P.B.b : ℝ) ^ 10605 := by ring
  have hlo : (P.B.b : ℝ) ^ 610 ≤ (P.B.b : ℝ) ^ 10605 := P.b_pow_le (by omega)
  have h2 : 2 * (P.B.b : ℝ) ^ 10605 ≤ (P.B.b : ℝ) ^ 10610 := by
    calc 2 * (P.B.b : ℝ) ^ 10605
        ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 10605 :=
          mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (pow_nonneg P.b_pos.le _)
      _ = (P.B.b : ℝ) ^ 10606 := by ring
      _ ≤ (P.B.b : ℝ) ^ 10610 := P.b_pow_le (by omega)
  linarith [P.lower_log]

lemma ports_log : 8 * logCard P.H ≤ (P.B.b : ℝ) ^ 2000 := by
  rw [logCard_eq_log_fintype_card]
  change 8 * log (card P.deck.H) ≤ _
  have hcard : (card P.deck.H : ℝ) ≤ ((P.B.n : ℝ) * P.A) ^ P.cost := by
    exact_mod_cast P.works.card
  have hpos : (0 : ℝ) < card P.deck.H := by
    have : 0 < card P.deck.H := Fintype.card_pos
    exact_mod_cast this
  have hlogA : log (P.A : ℝ) ≤ 5000 * (P.B.b : ℝ) := by
    rw [P.Aeq, Nat.cast_pow, log_pow]
    exact mul_le_mul_of_nonneg_left P.log_b_le_b (by norm_num)
  have hlognA : log ((P.B.n : ℝ) * P.A) ≤ (P.B.b : ℝ) ^ 102 := by
    rw [log_mul (by exact_mod_cast P.pop.ne') (by exact_mod_cast P.Apos.ne')]
    have h5k : (5000 : ℝ) * P.B.b ≤ (P.B.b : ℝ) ^ 101 := by
      have h5 : (5000 : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by have := P.b_ge_1000; nlinarith
      calc (5000 : ℝ) * P.B.b ≤ (P.B.b : ℝ) ^ 2 * P.B.b := mul_le_mul_of_nonneg_right h5 P.b_pos.le
        _ = (P.B.b : ℝ) ^ 3 := by ring
        _ ≤ (P.B.b : ℝ) ^ 101 := P.b_pow_le (by omega)
    have h2 : 2 * (P.B.b : ℝ) ^ 101 ≤ (P.B.b : ℝ) ^ 102 := by
      calc 2 * (P.B.b : ℝ) ^ 101 ≤ P.B.b * (P.B.b : ℝ) ^ 101 :=
            mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (by positivity)
        _ = (P.B.b : ℝ) ^ 102 := by ring
    linarith [P.valid.n_high]
  have hcost : (P.cost : ℝ) ≤ P.B.b := by exact_mod_cast P.cost_le
  have hlog_nn : 0 ≤ log ((P.B.n : ℝ) * P.A) := by
    apply log_nonneg
    have h1 : (1 : ℝ) ≤ P.B.n := by exact_mod_cast P.pop
    have h2 : (1 : ℝ) ≤ P.A := by exact_mod_cast P.Apos
    nlinarith
  calc 8 * log (card P.deck.H : ℝ)
      ≤ 8 * log (((P.B.n : ℝ) * P.A) ^ P.cost) := mul_le_mul_of_nonneg_left (log_le_log hpos hcard) (by norm_num)
    _ = 8 * ((P.cost : ℝ) * log ((P.B.n : ℝ) * P.A)) := by rw [log_pow]
    _ ≤ 8 * ((P.B.b : ℝ) * (P.B.b : ℝ) ^ 102) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hcost hlognA hlog_nn P.b_pos.le) (by norm_num)
    _ = 8 * (P.B.b : ℝ) ^ 103 := by ring
    _ ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 103 :=
        mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (pow_nonneg P.b_pos.le _)
    _ = (P.B.b : ℝ) ^ 104 := by ring
    _ ≤ (P.B.b : ℝ) ^ 2000 := P.b_pow_le (by omega)

/- ### Cost of drive representation -/

lemma rep_lower : (P.B.b : ℝ) ^ 105 ≤ log P.repCost := by
  unfold repCost
  rw [Nat.cast_pow, log_pow]
  have h : ((P.B.b ^ 5 : ℕ) : ℝ) * (P.B.b : ℝ) ^ 100 = (P.B.b : ℝ) ^ 105 := by push_cast; ring
  rw [← h]
  exact mul_le_mul_of_nonneg_left P.valid.n_low (by positivity)

lemma rep_upper : log P.repCost ≤ (P.B.b : ℝ) ^ 107 := by
  unfold repCost
  rw [Nat.cast_pow, log_pow]
  have h : ((P.B.b ^ 5 : ℕ) : ℝ) * (P.B.b : ℝ) ^ 101 = (P.B.b : ℝ) ^ 106 := by push_cast; ring
  calc ((P.B.b ^ 5 : ℕ) : ℝ) * log (P.B.n : ℝ)
      ≤ ((P.B.b ^ 5 : ℕ) : ℝ) * (P.B.b : ℝ) ^ 101 := mul_le_mul_of_nonneg_left P.valid.n_high (by positivity)
    _ = (P.B.b : ℝ) ^ 106 := h
    _ ≤ (P.B.b : ℝ) ^ 107 := P.b_pow_le (by omega)

lemma rep_nat : 2 ≤ P.repCost := by
  have h1 : (2 : ℝ) ≤ exp ((P.B.b : ℝ) ^ 105) := by
    have hb : (1 : ℝ) ≤ (P.B.b : ℝ) ^ 105 := by simpa using P.b_pow_le (k := 0) (l := 105) (by omega)
    linarith [add_one_le_exp ((P.B.b : ℝ) ^ 105)]
  have hpos : (0 : ℝ) < P.repCost := by
    unfold repCost; exact_mod_cast pow_pos P.pop _
  have h2 : exp ((P.B.b : ℝ) ^ 105) ≤ P.repCost :=
    (le_log_iff_exp_le hpos).mp P.rep_lower
  exact_mod_cast h1.trans h2

lemma drive_bill (m : ℕ) :
    P.cost * m * log ((P.B.n : ℝ) * P.repCost * P.A) ≤ P.allowance m / 16 := by
  have hb_pos := P.b_pos
  unfold allowance price
  have hlogn : log (P.B.n : ℝ) ≤ (P.B.b : ℝ) ^ 101 := P.valid.n_high
  have hlogA : log (P.A : ℝ) ≤ 5000 * (P.B.b : ℝ) := by
    rw [P.Aeq, Nat.cast_pow, log_pow]
    exact mul_le_mul_of_nonneg_left P.log_b_le_b (by norm_num)
  have hrep_pos : (0 : ℝ) < P.repCost := by exact_mod_cast Nat.zero_lt_of_lt P.rep_nat
  have hn_pos : (0 : ℝ) < P.B.n := by exact_mod_cast P.pop
  have hA_pos : (0 : ℝ) < P.A := by exact_mod_cast P.Apos
  have hlog_all : log ((P.B.n : ℝ) * P.repCost * P.A) ≤ (P.B.b : ℝ) ^ 108 := by
    rw [log_mul (mul_pos hn_pos hrep_pos).ne' hA_pos.ne',
        log_mul (by exact_mod_cast P.pop.ne') hrep_pos.ne']
    have h1 : (P.B.b : ℝ) ^ 101 ≤ (P.B.b : ℝ) ^ 107 := P.b_pow_le (by omega)
    have h2 : (5000 : ℝ) * P.B.b ≤ (P.B.b : ℝ) ^ 107 := by
      have h5 : (5000 : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by have := P.b_ge_1000; nlinarith
      calc (5000 : ℝ) * P.B.b ≤ (P.B.b : ℝ) ^ 2 * P.B.b := mul_le_mul_of_nonneg_right h5 P.b_pos.le
        _ = (P.B.b : ℝ) ^ 3 := by ring
        _ ≤ (P.B.b : ℝ) ^ 107 := P.b_pow_le (by omega)
    have h3 : 3 * (P.B.b : ℝ) ^ 107 ≤ (P.B.b : ℝ) ^ 108 := by
      calc 3 * (P.B.b : ℝ) ^ 107 ≤ P.B.b * (P.B.b : ℝ) ^ 107 :=
            mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (by positivity)
        _ = (P.B.b : ℝ) ^ 108 := by ring
    linarith [P.rep_upper, hlogn, hlogA]
  have hcost : (P.cost : ℝ) ≤ P.B.b := by exact_mod_cast P.cost_le
  have hlog_nn : 0 ≤ log ((P.B.n : ℝ) * P.repCost * P.A) := by
    apply log_nonneg
    have h1 : (1 : ℝ) ≤ P.B.n := by exact_mod_cast P.pop
    have h2 : (1 : ℝ) ≤ P.repCost := by exact_mod_cast Nat.le_of_lt P.rep_nat
    have h3 : (1 : ℝ) ≤ P.A := by exact_mod_cast P.Apos
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hrhs : (P.B.b : ℝ) ^ 1200 * m / (P.B.b : ℝ) ^ 600 / 16 = (P.B.b : ℝ) ^ 600 / 16 * m := by
    have hb0 : (P.B.b : ℝ) ≠ 0 := P.b_pos.ne'
    field_simp [hb0]
  rw [hrhs]
  have hcoef : (P.cost : ℝ) * log ((P.B.n : ℝ) * P.repCost * P.A) ≤ (P.B.b : ℝ) ^ 600 / 16 := by
    calc (P.cost : ℝ) * log ((P.B.n : ℝ) * P.repCost * P.A)
        ≤ P.B.b * (P.B.b : ℝ) ^ 108 := mul_le_mul hcost hlog_all hlog_nn P.b_pos.le
      _ = (P.B.b : ℝ) ^ 109 := by ring
      _ ≤ (P.B.b : ℝ) ^ 600 / 16 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
          calc (P.B.b : ℝ) ^ 109 * 16 ≤ (P.B.b : ℝ) ^ 109 * P.B.b :=
                mul_le_mul_of_nonneg_left (by linarith [P.b_ge_1000]) (by positivity)
            _ = (P.B.b : ℝ) ^ 110 := by ring
            _ ≤ (P.B.b : ℝ) ^ 600 := P.b_pow_le (by omega)
  calc (P.cost : ℝ) * m * log ((P.B.n : ℝ) * P.repCost * P.A)
      = (P.cost : ℝ) * log ((P.B.n : ℝ) * P.repCost * P.A) * m := by ring
    _ ≤ (P.B.b : ℝ) ^ 600 / 16 * m := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg m)

def variablesMat := (1 : Matrix P.B.Col P.B.Col _) ⊗ₖ AGL.symPoly P.s.ι P.s.d

open scoped MvPolynomialNorm

lemma variablesMat_degree (i j) : (P.variablesMat i j).totalDegree ≤ P.s.d := by
  simp [variablesMat, one_apply]
  split_ifs <;> simp [AGL.totalDegree_symPoly_le]

lemma variablesMat_norm (i j) : ‖P.variablesMat i j‖ ≤ exp ((P.B.b : ℝ) ^ 3) := by
  simp [variablesMat, one_apply]
  split
  · refine (AGL.norm_symPoly_le _ _).trans ?_
    have hi : (card P.s.ι : ℝ) + 1 ≤ 2 * P.B.b := by
      have : (card P.s.ι : ℝ) ≤ P.B.b := by exact_mod_cast P.cardInputs
      linarith [P.b_ge_one]
    have h2b : 2 * (P.B.b : ℝ) ≤ exp (P.B.b : ℝ) := by
      have hsq : (1 + (P.B.b : ℝ) / 2) ^ 2 ≤ (exp ((P.B.b : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp ((P.B.b : ℝ) / 2)]) 2
      rw [← exp_nat_mul] at hsq
      have heq : (2 : ℕ) * ((P.B.b : ℝ) / 2) = P.B.b := by push_cast; ring
      rw [heq] at hsq
      nlinarith [P.b_ge_1000]
    have hpow : ((card P.s.ι : ℝ) + 1) ^ P.s.d ≤ (exp (P.B.b : ℝ)) ^ P.s.d :=
      pow_le_pow_left₀ (by positivity) (hi.trans h2b) P.s.d
    rw [← exp_nat_mul] at hpow
    refine hpow.trans (exp_le_exp.mpr ?_)
    have hd : (P.s.d : ℝ) ≤ P.B.b := by exact_mod_cast P.s.d_le
    calc (P.s.d : ℝ) * P.B.b ≤ (P.B.b : ℝ) * P.B.b := mul_le_mul_of_nonneg_right hd P.b_pos.le
      _ = (P.B.b : ℝ) ^ 2 := by ring
      _ ≤ (P.B.b : ℝ) ^ 3 := P.b_pow_le (by omega)
  · rw [norm_zero]; exact exp_nonneg _

lemma complexity : SmallRep P.repCost P.rep := by
  have hb_pos := P.b_pos
  have hdp : (0 : ℝ) < P.degree := by exact_mod_cast P.degree_pos
  constructor
  · rw [← Nat.card_eq_fintype_card, ← logCard_le_iff_le_exp]
    have h1 : (P.B.b : ℝ) ^ 10610 ≤ exp ((P.B.b : ℝ) ^ 105) := by
      have hlog : log ((P.B.b : ℝ) ^ 10610) ≤ (P.B.b : ℝ) ^ 105 := by
        rw [log_pow]
        have h10k : (10610 : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by have := P.b_ge_1000; nlinarith
        calc (10610 : ℝ) * log (P.B.b : ℝ)
            ≤ (P.B.b : ℝ) ^ 2 * P.B.b := mul_le_mul h10k P.log_b_le_b P.log_b_pos.le (by positivity)
          _ = (P.B.b : ℝ) ^ 3 := by ring
          _ ≤ (P.B.b : ℝ) ^ 105 := P.b_pow_le (by omega)
      rw [← exp_log (by positivity : (0 : ℝ) < (P.B.b : ℝ) ^ 10610)]; exact exp_le_exp.mpr hlog
    have h2 : exp ((P.B.b : ℝ) ^ 105) ≤ P.repCost :=
      (le_log_iff_exp_le (by exact_mod_cast Nat.zero_lt_of_lt P.rep_nat)).mp P.rep_lower
    exact P.leaf_log.trans (h1.trans h2)
  intro i j
  refine ⟨P.L.book.H P.variablesMat i j, ?_, ?_, fun g => ?_⟩
  · refine (P.L.book.totalDegree_H_le P.variablesMat_degree i j).trans ?_
    change P.degree * P.s.d ≤ P.repCost
    have hpos : (0 : ℝ) < P.repCost := by exact_mod_cast Nat.zero_lt_of_lt P.rep_nat
    have hdeg_le : (P.degree : ℝ) ≤ exp ((P.B.b : ℝ) ^ 104) := by
      have h1 : log (P.degree : ℝ) ≤ (P.B.b : ℝ) ^ 104 :=
        (log_le_log (by exact_mod_cast P.degree_pos) (by linarith)).trans P.degree_log
      rw [← exp_log hdp]; exact exp_le_exp.mpr h1
    have hd_le : (P.s.d : ℝ) ≤ exp (P.B.b : ℝ) := by
      have : (P.s.d : ℝ) ≤ P.B.b := by exact_mod_cast P.s.d_le
      linarith [add_one_le_exp (P.B.b : ℝ)]
    have hprod : (P.degree : ℝ) * P.s.d ≤ exp ((P.B.b : ℝ) ^ 105) := by
      calc (P.degree : ℝ) * P.s.d
          ≤ exp ((P.B.b : ℝ) ^ 104) * exp (P.B.b : ℝ) := mul_le_mul hdeg_le hd_le (by positivity) (exp_nonneg _)
        _ = exp ((P.B.b : ℝ) ^ 104 + P.B.b) := (exp_add _ _).symm
        _ ≤ exp ((P.B.b : ℝ) ^ 105) := exp_le_exp.mpr (by
            have hb1 : (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 104 := by simpa using P.b_pow_le (k := 1) (l := 104) (by omega)
            have h2 : 2 * (P.B.b : ℝ) ^ 104 ≤ (P.B.b : ℝ) ^ 105 := by
              calc 2 * (P.B.b : ℝ) ^ 104 ≤ P.B.b * (P.B.b : ℝ) ^ 104 :=
                    mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (by positivity)
                _ = (P.B.b : ℝ) ^ 105 := by ring
            linarith)
    have hrep : exp ((P.B.b : ℝ) ^ 105) ≤ P.repCost := (le_log_iff_exp_le hpos).mp P.rep_lower
    exact_mod_cast hprod.trans hrep
  · rw [← MvPolynomial.norm_eq_sum]
    refine (P.L.book.norm_H_le (one_le_exp (by positivity)) P.variablesMat_norm i j).trans ?_
    rw [card_sum]
    change (((card P.L.Axis + card P.L.Cell : ℕ) + 1 : ℝ) * exp ((P.B.b : ℝ) ^ 3)) ^ P.degree ≤ _
    calc
      _ ≤ exp ((P.B.b : ℝ) ^ 4) ^ P.degree := by
        apply pow_le_pow_left₀ (by positivity)
        have hax : (card P.L.Axis : ℝ) ≤ (P.B.b : ℝ) ^ 502 := by exact_mod_cast P.cardAxis
        have hce : (card P.L.Cell : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := by exact_mod_cast P.cardCell
        have hsum : ((card P.L.Axis + card P.L.Cell : ℕ) + 1 : ℝ) ≤ 3 * (P.B.b : ℝ) ^ 10502 := by
          push_cast
          have h1 : (P.B.b : ℝ) ^ 502 ≤ (P.B.b : ℝ) ^ 10502 := P.b_pow_le (by omega)
          have h2 : (1 : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := by simpa using P.b_pow_le (k := 0) (l := 10502) (by omega)
          linarith
        have h3b : 3 * (P.B.b : ℝ) ^ 10502 ≤ exp ((P.B.b : ℝ) ^ 3) := by
          have hlog : log (3 * (P.B.b : ℝ) ^ 10502) ≤ (P.B.b : ℝ) ^ 3 := by
            rw [log_mul (by norm_num) (pow_pos P.b_pos _).ne', log_pow]
            push_cast
            have hlog3 : log 3 ≤ P.B.b := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3), P.b_ge_1000]
            have h10k : (10502 : ℝ) ≤ (P.B.b : ℝ) ^ 2 / 2 := by have := P.b_ge_1000; nlinarith
            have hprod : (10502 : ℝ) * log (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 3 / 2 := by
              calc (10502 : ℝ) * log (P.B.b : ℝ)
                  ≤ ((P.B.b : ℝ) ^ 2 / 2) * P.B.b := mul_le_mul h10k P.log_b_le_b P.log_b_pos.le (by positivity)
                _ = (P.B.b : ℝ) ^ 3 / 2 := by ring
            have hb3 : (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 3 / 2 := by have := P.b_ge_1000; nlinarith [sq_nonneg ((P.B.b : ℝ) - 1000)]
            linarith
          rw [← exp_log (mul_pos (by norm_num) (pow_pos P.b_pos _))]
          exact exp_le_exp.mpr hlog
        calc ((card P.L.Axis + card P.L.Cell : ℕ) + 1 : ℝ) * exp ((P.B.b : ℝ) ^ 3)
            ≤ exp ((P.B.b : ℝ) ^ 3) * exp ((P.B.b : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_right (hsum.trans h3b) (exp_nonneg _)
          _ = exp (2 * (P.B.b : ℝ) ^ 3) := by rw [← exp_add]; ring_nf
          _ ≤ exp ((P.B.b : ℝ) ^ 4) := exp_le_exp.mpr (by
              calc 2 * (P.B.b : ℝ) ^ 3 ≤ P.B.b * (P.B.b : ℝ) ^ 3 :=
                    mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (by positivity)
                _ = (P.B.b : ℝ) ^ 4 := by ring)
      _ ≤ _ := by
        rw [← exp_nat_mul]
        apply exp_le_exp.mpr
        have hpos : (0 : ℝ) < P.repCost := by exact_mod_cast Nat.zero_lt_of_lt P.rep_nat
        have hdeg_le : (P.degree : ℝ) ≤ exp ((P.B.b : ℝ) ^ 104) := by
          have h1 : log (P.degree : ℝ) ≤ (P.B.b : ℝ) ^ 104 :=
            (log_le_log (by exact_mod_cast P.degree_pos) (by linarith)).trans P.degree_log
          rw [← exp_log hdp]; exact exp_le_exp.mpr h1
        have hb4_le : (P.B.b : ℝ) ^ 4 ≤ exp ((P.B.b : ℝ) ^ 4) := by
          linarith [add_one_le_exp ((P.B.b : ℝ) ^ 4)]
        have hprod : (P.degree : ℝ) * (P.B.b : ℝ) ^ 4 ≤ exp ((P.B.b : ℝ) ^ 105) := by
          calc (P.degree : ℝ) * (P.B.b : ℝ) ^ 4
              ≤ exp ((P.B.b : ℝ) ^ 104) * exp ((P.B.b : ℝ) ^ 4) :=
                mul_le_mul hdeg_le hb4_le (by positivity) (exp_nonneg _)
            _ = exp ((P.B.b : ℝ) ^ 104 + (P.B.b : ℝ) ^ 4) := (exp_add _ _).symm
            _ ≤ exp ((P.B.b : ℝ) ^ 105) := exp_le_exp.mpr (by
                have h4 : (P.B.b : ℝ) ^ 4 ≤ (P.B.b : ℝ) ^ 104 := P.b_pow_le (by omega)
                have h2 : 2 * (P.B.b : ℝ) ^ 104 ≤ (P.B.b : ℝ) ^ 105 := by
                  calc 2 * (P.B.b : ℝ) ^ 104 ≤ P.B.b * (P.B.b : ℝ) ^ 104 :=
                        mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (by positivity)
                    _ = (P.B.b : ℝ) ^ 105 := by ring
                linarith)
        exact hprod.trans ((le_log_iff_exp_le hpos).mp P.rep_lower)
  · change (P.L.book.H P.variablesMat).map (MvPolynomial.aeval g.coord).toRingHom i j = _
    rw [Book.map_H, variablesMat, map_kronecker]
    simp [rep, AGL.map_symPoly]

/- ### Tile, window and carry estimates -/

lemma tile_small (h : P.H) (i j) :
    ‖(P.tile h).val i j‖ ≤ exp ((P.B.b : ℝ) ^ 8) ∧
      ‖(P.tile h)⁻¹.val i j‖ ≤ exp ((P.B.b : ℝ) ^ 8) := by
  have ht (k) :
      ‖(P.deck.tile P.A h).coord k‖ ≤ exp ((P.B.b : ℝ) ^ 4) := by
    rw [Int.norm_eq_abs]
    have hsm : |((P.deck.tile P.A h).coord k : ℝ)| ≤ (P.A : ℝ) ^ P.cost := by
      have hnat := P.works.small P.A2 le_rfl h k
      have : |((P.deck.tile P.A h).coord k : ℝ)| = (((P.deck.tile P.A h).coord k).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      rw [this]; exact_mod_cast hnat
    refine hsm.trans ?_
    rw [P.Aeq, Nat.cast_pow, ← pow_mul]
    have hlog : log ((P.B.b : ℝ) ^ (5000 * P.cost)) ≤ (P.B.b : ℝ) ^ 4 := by
      rw [log_pow, Nat.cast_mul]
      have hcost : (P.cost : ℝ) ≤ P.B.b := by exact_mod_cast P.cost_le
      have h5k : (5000 : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by have := P.b_ge_1000; nlinarith
      calc (5000 : ℝ) * P.cost * log (P.B.b : ℝ)
          ≤ (P.B.b : ℝ) ^ 2 * P.B.b * P.B.b :=
            mul_le_mul (mul_le_mul h5k hcost (by positivity) (by positivity)) P.log_b_le_b P.log_b_pos.le (by positivity)
        _ = (P.B.b : ℝ) ^ 4 := by ring
    have hb_pos := P.b_pos
    rw [← exp_log (by positivity : (0 : ℝ) < (P.B.b : ℝ) ^ (5000 * P.cost))]
    exact exp_le_exp.mpr hlog
  have ho : 1 ≤ exp ((P.B.b : ℝ) ^ 4) := one_le_exp (by positivity)
  have up :
      ((card P.s.ι + 1) * exp ((P.B.b : ℝ) ^ 4)) ^ P.s.d ≤ exp ((P.B.b : ℝ) ^ 8) := by
    have hi : (card P.s.ι : ℝ) + 1 ≤ exp ((P.B.b : ℝ) ^ 4) := by
      have h1 : (card P.s.ι : ℝ) ≤ P.B.b := by exact_mod_cast P.cardInputs
      have h2 : (P.B.b : ℝ) + 1 ≤ (P.B.b : ℝ) ^ 4 := by
        have := P.b_ge_1000; nlinarith [P.b_pow_le (k := 2) (l := 4) (by omega)]
      linarith [add_one_le_exp ((P.B.b : ℝ) ^ 4)]
    have hmul : ((card P.s.ι : ℝ) + 1) * exp ((P.B.b : ℝ) ^ 4) ≤ exp (2 * (P.B.b : ℝ) ^ 4) := by
      calc ((card P.s.ι : ℝ) + 1) * exp ((P.B.b : ℝ) ^ 4)
          ≤ exp ((P.B.b : ℝ) ^ 4) * exp ((P.B.b : ℝ) ^ 4) := mul_le_mul_of_nonneg_right hi (exp_nonneg _)
        _ = exp (2 * (P.B.b : ℝ) ^ 4) := by rw [← exp_add]; ring_nf
    calc (((card P.s.ι : ℝ) + 1) * exp ((P.B.b : ℝ) ^ 4)) ^ P.s.d
        ≤ (exp (2 * (P.B.b : ℝ) ^ 4)) ^ P.s.d := pow_le_pow_left₀ (by positivity) hmul P.s.d
      _ = exp (P.s.d * (2 * (P.B.b : ℝ) ^ 4)) := (exp_nat_mul _ _).symm
      _ ≤ exp ((P.B.b : ℝ) ^ 8) := exp_le_exp.mpr (by
          have hd : (P.s.d : ℝ) ≤ P.B.b := by exact_mod_cast P.s.d_le
          calc (P.s.d : ℝ) * (2 * (P.B.b : ℝ) ^ 4)
              ≤ P.B.b * (2 * (P.B.b : ℝ) ^ 4) := mul_le_mul_of_nonneg_right hd (by positivity)
            _ = 2 * (P.B.b : ℝ) ^ 5 := by ring
            _ ≤ P.B.b * (P.B.b : ℝ) ^ 5 := mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (by positivity)
            _ = (P.B.b : ℝ) ^ 6 := by ring
            _ ≤ (P.B.b : ℝ) ^ 8 := P.b_pow_le (by omega))
  rw [tile, ← map_inv]
  exact ⟨(AGL.norm_sym_le ho ht i j).trans up, (AGL.norm_sym_inv_le ho ht i j).trans up⟩

lemma window_bounds :
    exp ((P.B.b : ℝ) ^ 20) ≤ P.window ∧ (P.window : ℝ) ≤ exp ((P.B.b : ℝ) ^ 21) := by
  unfold window
  have hn : exp ((P.B.b : ℝ) ^ 20) ≤ P.B.n := by
    have h1 : (P.B.b : ℝ) ^ 20 ≤ log (P.B.n : ℝ) := (P.b_pow_le (by omega)).trans P.valid.n_low
    exact (le_log_iff_exp_le (by exact_mod_cast P.pop)).mp h1
  have hceil : exp ((P.B.b : ℝ) ^ 20) ≤ (⌈exp ((P.B.b : ℝ) ^ 20)⌉₊ : ℝ) := Nat.le_ceil _
  constructor
  · rw [Nat.cast_min]; exact le_min hn hceil
  · rw [Nat.cast_min]
    refine (min_le_right _ _).trans ?_
    have hlt : (⌈exp ((P.B.b : ℝ) ^ 20)⌉₊ : ℝ) ≤ exp ((P.B.b : ℝ) ^ 20) + 1 := (Nat.ceil_lt_add_one (exp_nonneg _)).le
    have h1 : (1 : ℝ) ≤ exp ((P.B.b : ℝ) ^ 20) := one_le_exp (by positivity)
    have h2 : 2 * exp ((P.B.b : ℝ) ^ 20) ≤ exp ((P.B.b : ℝ) ^ 21) := by
      calc 2 * exp ((P.B.b : ℝ) ^ 20)
          ≤ exp 1 * exp ((P.B.b : ℝ) ^ 20) := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (1 : ℝ)]) (exp_nonneg _)
        _ = exp (1 + (P.B.b : ℝ) ^ 20) := (exp_add _ _).symm
        _ ≤ exp ((P.B.b : ℝ) ^ 21) := exp_le_exp.mpr (by
            have h1b : (1 : ℝ) ≤ (P.B.b : ℝ) ^ 20 := by simpa using P.b_pow_le (k := 0) (l := 20) (by omega)
            have h2b : 2 * (P.B.b : ℝ) ^ 20 ≤ (P.B.b : ℝ) ^ 21 := by
              calc 2 * (P.B.b : ℝ) ^ 20 ≤ P.B.b * (P.B.b : ℝ) ^ 20 :=
                    mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (by positivity)
                _ = (P.B.b : ℝ) ^ 21 := by ring
            linarith)
    linarith

lemma gap_tame {z : ℤ} (hz : ‖z‖ ≤ P.B.U * exp ((P.B.b : ℝ) ^ 40)) :
    3 * |(z : ℝ)| ≤ P.dust * P.B.n := by
  rw [← Int.norm_eq_abs]
  unfold dust
  have hU_pos : (0 : ℝ) < P.B.U := by exact_mod_cast NeZero.pos P.B.U
  have hn_pos : (0 : ℝ) < P.B.n := by exact_mod_cast P.pop
  have hratio : (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 50) ≤ P.B.n := by
    have h1 : log ((P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 50)) ≤ log (P.B.n : ℝ) := by
      rw [log_mul hU_pos.ne' (exp_pos _).ne', log_exp]
      linarith [P.valid.U_gap]
    exact (log_le_log_iff (by positivity) hn_pos).mp h1
  have hb_pos := P.b_pos
  have hsmall : 3 * (P.B.b : ℝ) ^ 30000 * exp ((P.B.b : ℝ) ^ 40) ≤ exp ((P.B.b : ℝ) ^ 50) := by
    have h3b : 3 * (P.B.b : ℝ) ^ 30000 ≤ exp ((P.B.b : ℝ) ^ 40) := by
      have hlog : log (3 * (P.B.b : ℝ) ^ 30000) ≤ (P.B.b : ℝ) ^ 40 := by
        rw [log_mul (by norm_num) (pow_pos P.b_pos _).ne', log_pow]
        push_cast
        have hlog3 : log 3 ≤ P.B.b := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3), P.b_ge_1000]
        have h30k : (30000 : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by have := P.b_ge_1000; nlinarith
        have hprod : (30000 : ℝ) * log (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 3 := by
          calc (30000 : ℝ) * log (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 * P.B.b :=
                mul_le_mul h30k P.log_b_le_b P.log_b_pos.le (by positivity)
            _ = (P.B.b : ℝ) ^ 3 := by ring
        have h1 : (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 3 := by simpa using P.b_pow_le (k := 1) (l := 3) (by omega)
        have h2 : 2 * (P.B.b : ℝ) ^ 3 ≤ (P.B.b : ℝ) ^ 40 := by
          calc 2 * (P.B.b : ℝ) ^ 3 ≤ P.B.b * (P.B.b : ℝ) ^ 3 :=
                mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (by positivity)
            _ = (P.B.b : ℝ) ^ 4 := by ring
            _ ≤ (P.B.b : ℝ) ^ 40 := P.b_pow_le (by omega)
        linarith
      rw [← exp_log (mul_pos (by norm_num) (pow_pos P.b_pos _))]
      exact exp_le_exp.mpr hlog
    calc 3 * (P.B.b : ℝ) ^ 30000 * exp ((P.B.b : ℝ) ^ 40)
        ≤ exp ((P.B.b : ℝ) ^ 40) * exp ((P.B.b : ℝ) ^ 40) := mul_le_mul_of_nonneg_right h3b (exp_nonneg _)
      _ = exp (2 * (P.B.b : ℝ) ^ 40) := by rw [← exp_add]; ring_nf
      _ ≤ exp ((P.B.b : ℝ) ^ 50) := exp_le_exp.mpr (by
          calc 2 * (P.B.b : ℝ) ^ 40 ≤ P.B.b * (P.B.b : ℝ) ^ 40 :=
                mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (pow_nonneg P.b_pos.le _)
            _ = (P.B.b : ℝ) ^ 41 := by ring
            _ ≤ (P.B.b : ℝ) ^ 50 := P.b_pow_le (by omega))
  rw [inv_mul_eq_div, le_div_iff₀ (pow_pos P.b_pos _)]
  calc 3 * ‖z‖ * (P.B.b : ℝ) ^ 30000
      ≤ 3 * ((P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 40)) * (P.B.b : ℝ) ^ 30000 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num)) (pow_nonneg P.b_pos.le _)
    _ = (P.B.U : ℝ) * (3 * (P.B.b : ℝ) ^ 30000 * exp ((P.B.b : ℝ) ^ 40)) := by ring
    _ ≤ (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 50) := mul_le_mul_of_nonneg_left hsmall hU_pos.le
    _ ≤ P.B.n := hratio

lemma dot_step {I : Type} [Fintype I] {u v : I → ℤ} {a b : ℝ}
    (ha : ∀ i, ‖u i‖ ≤ a) (hb : ∀ i, ‖v i‖ ≤ b) :
    ‖u ⬝ᵥ v‖ ≤ card I * (a * b) := by
  suffices ∀ i, ‖u i * v i‖ ≤ a * b from
    (norm_sum_le_of_le _ (fun i _ => this i)).trans (by simp)
  exact fun i => (norm_mul_le ..).trans
    (mul_le_mul (ha i) (hb i) (norm_nonneg _) ((norm_nonneg _).trans (ha i)))

section
variable (d : P.Addr) (a : d.Arg) (b : Bool)

lemma coeff_small (r j) : ‖P.coeff d a b r j‖ ≤ P.B.U := by
  rw [Int.norm_eq_abs]
  simpa using Nat.cast_le (α := ℝ) |>.mpr (P.coeff_lt d a b r j).le

lemma dirX_small (i j) :
    ‖P.dirX d a b i j‖ ≤ card (P.B.I d.i) * ((P.B.U : ℝ) * 1) := by
  simp only [dirX, x, of_apply, select, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply dot_step (P.coeff_small d a b _)
  intro k; simp [atKey]; split <;> simp

lemma x_carry (h : P.H) (i j) :
    3 * |(P.baseChart.xStep (P.dirX d a b) h i j : ℝ)| ≤ P.dust * P.B.n := by
  apply P.gap_tame
  refine (dot_step (I := P.V) (P.dirX_small d a b i)
    (fun k => (P.tile_small h k j).1)).trans ?_
  have hv : (card P.V : ℝ) ≤ P.B.b := by exact_mod_cast P.cardV
  have hi : (card (P.B.I d.i) : ℝ) ≤ P.B.b := by exact_mod_cast P.cardI d.i
  have hb2 : (P.B.b : ℝ) ^ 2 ≤ exp ((P.B.b : ℝ) ^ 8) := by
    have h1 : (P.B.b : ℝ) ^ 2 ≤ (P.B.b : ℝ) ^ 8 := P.b_pow_le (by omega)
    linarith [add_one_le_exp ((P.B.b : ℝ) ^ 8)]
  calc (card P.V : ℝ) * (card (P.B.I d.i) * ((P.B.U : ℝ) * 1) * exp ((P.B.b : ℝ) ^ 8))
      = (P.B.U : ℝ) * ((card P.V : ℝ) * card (P.B.I d.i) * exp ((P.B.b : ℝ) ^ 8)) := by ring
    _ ≤ (P.B.U : ℝ) * ((P.B.b : ℝ) ^ 2 * exp ((P.B.b : ℝ) ^ 8)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
        calc (card P.V : ℝ) * card (P.B.I d.i) ≤ P.B.b * P.B.b := mul_le_mul hv hi (by positivity) P.b_pos.le
          _ = (P.B.b : ℝ) ^ 2 := by ring
    _ ≤ (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 40) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        calc (P.B.b : ℝ) ^ 2 * exp ((P.B.b : ℝ) ^ 8)
            ≤ exp ((P.B.b : ℝ) ^ 8) * exp ((P.B.b : ℝ) ^ 8) := mul_le_mul_of_nonneg_right hb2 (exp_nonneg _)
          _ = exp (2 * (P.B.b : ℝ) ^ 8) := by rw [← exp_add]; ring_nf
          _ ≤ exp ((P.B.b : ℝ) ^ 40) := exp_le_exp.mpr (by
              calc 2 * (P.B.b : ℝ) ^ 8 ≤ P.B.b * (P.B.b : ℝ) ^ 8 :=
                    mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (by positivity)
                _ = (P.B.b : ℝ) ^ 9 := by ring
                _ ≤ (P.B.b : ℝ) ^ 40 := P.b_pow_le (by omega))

lemma dirY_small (i j) : ‖P.dirY d b i j‖ ≤ 1 := by
  have he : ‖P.e i‖ ≤ 1 := by
    simpa [e] using norm_evalVec_le (a := (0 : P.s.ι → ℤ)) le_rfl (by simp) i
  cases b <;> simp [dirY, insertY] <;> split <;> simp [he]

lemma y_carry (h : P.H) (i j) :
    3 * |(P.baseChart.yStep (P.dirY d b) h i j : ℝ)| ≤ P.dust * P.window := by
  rw [← Int.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (dot_step (I := P.V) (fun k => (P.tile_small h i k).2)
    (fun k => P.dirY_small d b k j)) (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
  unfold dust
  have hb_pos := P.b_pos
  rw [inv_mul_eq_div, le_div_iff₀ (pow_pos P.b_pos _)]
  have hv : (card P.V : ℝ) ≤ P.B.b := by exact_mod_cast P.cardV
  have h3b : 3 * (P.B.b : ℝ) ^ 30001 ≤ exp ((P.B.b : ℝ) ^ 8) := by
    have hlog : log (3 * (P.B.b : ℝ) ^ 30001) ≤ (P.B.b : ℝ) ^ 8 := by
      rw [log_mul (by norm_num) (pow_pos P.b_pos _).ne', log_pow]
      push_cast
      have hlog3 : log 3 ≤ P.B.b := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3), P.b_ge_1000]
      have h30k : (30001 : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by have := P.b_ge_1000; nlinarith
      have hprod : (30001 : ℝ) * log (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 3 := by
        calc (30001 : ℝ) * log (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 * P.B.b :=
              mul_le_mul h30k P.log_b_le_b P.log_b_pos.le (by positivity)
          _ = (P.B.b : ℝ) ^ 3 := by ring
      have h1 : (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 3 := by simpa using P.b_pow_le (k := 1) (l := 3) (by omega)
      have h2 : 2 * (P.B.b : ℝ) ^ 3 ≤ (P.B.b : ℝ) ^ 8 := by
        calc 2 * (P.B.b : ℝ) ^ 3 ≤ P.B.b * (P.B.b : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (by positivity)
          _ = (P.B.b : ℝ) ^ 4 := by ring
          _ ≤ (P.B.b : ℝ) ^ 8 := P.b_pow_le (by omega)
      linarith
    rw [← exp_log (mul_pos (by norm_num) (pow_pos P.b_pos _))]
    exact exp_le_exp.mpr hlog
  calc 3 * ((card P.V : ℝ) * (exp ((P.B.b : ℝ) ^ 8) * 1)) * (P.B.b : ℝ) ^ 30000
      ≤ 3 * (P.B.b * (exp ((P.B.b : ℝ) ^ 8) * 1)) * (P.B.b : ℝ) ^ 30000 := by
        gcongr
    _ = 3 * (P.B.b : ℝ) ^ 30001 * exp ((P.B.b : ℝ) ^ 8) := by ring
    _ ≤ exp ((P.B.b : ℝ) ^ 8) * exp ((P.B.b : ℝ) ^ 8) := mul_le_mul_of_nonneg_right h3b (exp_nonneg _)
    _ = exp (2 * (P.B.b : ℝ) ^ 8) := by rw [← exp_add]; ring_nf
    _ ≤ exp ((P.B.b : ℝ) ^ 20) := exp_le_exp.mpr (by
        calc 2 * (P.B.b : ℝ) ^ 8 ≤ P.B.b * (P.B.b : ℝ) ^ 8 :=
              mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (by positivity)
          _ = (P.B.b : ℝ) ^ 9 := by ring
          _ ≤ (P.B.b : ℝ) ^ 20 := P.b_pow_le (by omega))
    _ ≤ P.window := P.window_bounds.1

lemma localY_small (h xy i j) : ‖P.localY h xy i j‖ ≤ exp ((P.B.b : ℝ) ^ 25) := by
  have hl (k) : ‖P.baseChart.lo (xy, h) k j‖ ≤ P.window := by
    rw [Int.norm_eq_abs]
    simpa using! Nat.cast_le (α := ℝ) |>.mpr (P.baseChart.lo_lt (xy, h) k j).le
  refine (dot_step (I := P.V) (fun k => (P.tile_small h i k).1) hl).trans ?_
  have hv : (card P.V : ℝ) ≤ exp (P.B.b : ℝ) := by
    have : (card P.V : ℝ) ≤ P.B.b := by exact_mod_cast P.cardV
    linarith [add_one_le_exp (P.B.b : ℝ)]
  calc (card P.V : ℝ) * (exp ((P.B.b : ℝ) ^ 8) * P.window)
      ≤ exp (P.B.b : ℝ) * (exp ((P.B.b : ℝ) ^ 8) * exp ((P.B.b : ℝ) ^ 21)) := by
        apply mul_le_mul hv (mul_le_mul_of_nonneg_left P.window_bounds.2 (exp_nonneg _)) (by positivity) (exp_nonneg _)
    _ = exp ((P.B.b : ℝ) + (P.B.b : ℝ) ^ 8 + (P.B.b : ℝ) ^ 21) := by rw [← exp_add, ← exp_add]; ring_nf
    _ ≤ exp ((P.B.b : ℝ) ^ 25) := exp_le_exp.mpr (by
        have h1 : (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 21 := by simpa using P.b_pow_le (k := 1) (l := 21) (by omega)
        have h2 : (P.B.b : ℝ) ^ 8 ≤ (P.B.b : ℝ) ^ 21 := P.b_pow_le (by omega)
        have h3 : 3 * (P.B.b : ℝ) ^ 21 ≤ (P.B.b : ℝ) ^ 25 := by
          calc 3 * (P.B.b : ℝ) ^ 21 ≤ P.B.b * (P.B.b : ℝ) ^ 21 :=
                mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (by positivity)
            _ = (P.B.b : ℝ) ^ 22 := by ring
            _ ≤ (P.B.b : ℝ) ^ 25 := P.b_pow_le (by omega)
        linarith)

lemma aim_small (i j) : ‖P.aim d i j‖ ≤ exp ((P.B.b : ℝ) ^ 25) := by
  have hx (i) : ‖P.s.x i‖ ≤ P.B.b := by
    simpa [Int.norm_eq_abs] using Nat.cast_le (α := ℝ) |>.mpr (P.s.x_le i)
  rw [aim, insertY, of_apply]
  split
  · refine (norm_evalVec_le (by exact_mod_cast NeZero.pos P.B.b) hx i).trans ?_
    change (P.B.b : ℝ) ^ P.s.d ≤ _
    have h1 : (P.B.b : ℝ) ≤ exp (P.B.b : ℝ) := by linarith [add_one_le_exp (P.B.b : ℝ)]
    calc (P.B.b : ℝ) ^ P.s.d
        ≤ (exp (P.B.b : ℝ)) ^ P.s.d := pow_le_pow_left₀ P.b_pos.le h1 P.s.d
      _ = exp ((P.s.d : ℝ) * P.B.b) := (exp_nat_mul _ _).symm
      _ ≤ exp ((P.B.b : ℝ) ^ 25) := exp_le_exp.mpr (by
          have hd : (P.s.d : ℝ) ≤ P.B.b := by exact_mod_cast P.s.d_le
          calc (P.s.d : ℝ) * P.B.b ≤ P.B.b * P.B.b := mul_le_mul_of_nonneg_right hd P.b_pos.le
            _ = (P.B.b : ℝ) ^ 2 := by ring
            _ ≤ (P.B.b : ℝ) ^ 25 := P.b_pow_le (by omega))
  · rw [norm_zero]; exact exp_nonneg _

lemma hits (y : P.L.YDir ℤ) (hy : ∀ i j, ‖y i j‖ ≤ exp ((P.B.b : ℝ) ^ 25)) :
    P.Hits d.i d.k (P.coeff d a b) y := by
  intro r j w
  have hT (i) : ‖P.B.T d.i d.k w i‖ ≤ exp P.B.b := by
    rw [Int.norm_eq_abs]; exact P.valid.T_le ..
  have hM (i i' k) : ‖P.s.M d.i i i' k‖ ≤ exp P.B.b := by
    rw [Int.norm_eq_abs]; exact P.s.M_le ..
  have ha (i) :
      ‖P.arg d.i (P.coeff d a b r) (y.col j) i‖ ≤ P.B.U * exp ((P.B.b : ℝ) ^ 30) := by
    simp only [arg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (dot_step (P.coeff_small d a b r) (fun k =>
      dot_step (I := P.V) (hM k i) (fun u => hy u j))).trans ?_
    have hi : (card (P.B.I d.i) : ℝ) ≤ exp (P.B.b : ℝ) := by
      have : (card (P.B.I d.i) : ℝ) ≤ P.B.b := by exact_mod_cast P.cardI d.i
      linarith [add_one_le_exp (P.B.b : ℝ)]
    have hv : (card P.V : ℝ) ≤ exp (P.B.b : ℝ) := by
      have : (card P.V : ℝ) ≤ P.B.b := by exact_mod_cast P.cardV
      linarith [add_one_le_exp (P.B.b : ℝ)]
    calc (card (P.B.I d.i) : ℝ) * ((P.B.U : ℝ) * ((card P.V : ℝ) * (exp P.B.b * exp ((P.B.b : ℝ) ^ 25))))
        = (P.B.U : ℝ) * ((card (P.B.I d.i) : ℝ) * (card P.V : ℝ) * (exp P.B.b * exp ((P.B.b : ℝ) ^ 25))) := by ring
      _ ≤ (P.B.U : ℝ) * (exp (P.B.b : ℝ) * exp (P.B.b : ℝ) * (exp P.B.b * exp ((P.B.b : ℝ) ^ 25))) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul hi hv (by positivity) (exp_nonneg _)) (by positivity)
      _ = (P.B.U : ℝ) * exp (3 * P.B.b + (P.B.b : ℝ) ^ 25) := by
          rw [← exp_add, ← exp_add, ← exp_add]; congr 2; ring
      _ ≤ (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 30) := by
          apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (Nat.cast_nonneg _)
          have h1 : (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 25 := by simpa using P.b_pow_le (k := 1) (l := 25) (by omega)
          have h2 : 4 * (P.B.b : ℝ) ^ 25 ≤ (P.B.b : ℝ) ^ 30 := by
            calc 4 * (P.B.b : ℝ) ^ 25 ≤ P.B.b * (P.B.b : ℝ) ^ 25 :=
                  mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (by positivity)
              _ = (P.B.b : ℝ) ^ 26 := by ring
              _ ≤ (P.B.b : ℝ) ^ 30 := P.b_pow_le (by omega)
          linarith
  apply P.gap_tame
  refine (dot_step hT ha).trans ?_
  have hi : (card (P.B.I d.i) : ℝ) ≤ exp (P.B.b : ℝ) := by
    have : (card (P.B.I d.i) : ℝ) ≤ P.B.b := by exact_mod_cast P.cardI d.i
    linarith [add_one_le_exp (P.B.b : ℝ)]
  calc (card (P.B.I d.i) : ℝ) * (exp P.B.b * ((P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 30)))
      = (P.B.U : ℝ) * ((card (P.B.I d.i) : ℝ) * (exp P.B.b * exp ((P.B.b : ℝ) ^ 30))) := by ring
    _ ≤ (P.B.U : ℝ) * (exp P.B.b * (exp P.B.b * exp ((P.B.b : ℝ) ^ 30))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right hi (by positivity)
    _ = (P.B.U : ℝ) * exp (2 * P.B.b + (P.B.b : ℝ) ^ 30) := by
        rw [← exp_add, ← exp_add]; congr 2; ring
    _ ≤ (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 40) := by
        apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (Nat.cast_nonneg _)
        have h1 : (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 30 := by simpa using P.b_pow_le (k := 1) (l := 30) (by omega)
        have h2 : 3 * (P.B.b : ℝ) ^ 30 ≤ (P.B.b : ℝ) ^ 40 := by
          calc 3 * (P.B.b : ℝ) ^ 30 ≤ P.B.b * (P.B.b : ℝ) ^ 30 :=
                mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (by positivity)
            _ = (P.B.b : ℝ) ^ 31 := by ring
            _ ≤ (P.B.b : ℝ) ^ 40 := P.b_pow_le (by omega)
        linarith

end

lemma waste_small : P.L.book.waste ≤ P.dust := by
  have h : card P.L.Cell * P.pages ≤ P.degree := by
    rw [P.powerPage, mul_comm P.pages]
    exact Nat.mul_le_mul_right _ (P.cardCell.trans (P.b_pow_le_nat (by omega)))
  refine (P.L.book.waste_le P.degree_pos h).trans ?_
  change (card P.L.Cell * (P.pages : ℝ) * card P.L.Axis) / P.degree ≤ _
  unfold dust
  rw [P.powerPage, Nat.cast_mul, Nat.cast_pow]
  have hp0 : (P.pages : ℝ) ≠ 0 := by exact_mod_cast P.pages_pos.ne'
  have hsimp : (card P.L.Cell : ℝ) * (P.pages : ℝ) * card P.L.Axis / ((P.pages : ℝ) * (P.B.b : ℝ) ^ 50000) =
      (card P.L.Cell : ℝ) * card P.L.Axis / (P.B.b : ℝ) ^ 50000 := by
    field_simp [hp0]
  have hb_pos := P.b_pos
  rw [hsimp, div_le_iff₀ (pow_pos P.b_pos _)]
  have hce : (card P.L.Cell : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := by exact_mod_cast P.cardCell
  have hax : (card P.L.Axis : ℝ) ≤ (P.B.b : ℝ) ^ 502 := by exact_mod_cast P.cardAxis
  have hrhs : ((P.B.b : ℝ) ^ 30000)⁻¹ * (P.B.b : ℝ) ^ 50000 = (P.B.b : ℝ) ^ 20000 := by
    have hb0 : (P.B.b : ℝ) ^ 30000 ≠ 0 := (pow_pos P.b_pos _).ne'
    field_simp [hb0]
  rw [hrhs]
  calc (card P.L.Cell : ℝ) * card P.L.Axis
      ≤ (P.B.b : ℝ) ^ 10502 * (P.B.b : ℝ) ^ 502 := mul_le_mul hce hax (Nat.cast_nonneg _) (pow_nonneg P.b_pos.le _)
    _ = (P.B.b : ℝ) ^ 11004 := by ring
    _ ≤ (P.B.b : ℝ) ^ 20000 := P.b_pow_le (by omega)

lemma fee_small : P.fee ≤ P.rate / 2 := by
  unfold fee rate
  rw [P.Aeq, Nat.cast_pow]
  have hce : (card P.L.Cell : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := by exact_mod_cast P.cardCell
  have hw : (card P.B.W : ℝ) ≤ P.B.b := by exact_mod_cast P.cardW
  have h1 : P.L.book.waste + card P.L.Cell * (card P.B.W * P.dust) ≤
      (1 + (P.B.b : ℝ) ^ 10503) * P.dust := by
    have hmul : (card P.L.Cell : ℝ) * (card P.B.W : ℝ) ≤ (P.B.b : ℝ) ^ 10503 := by
      calc (card P.L.Cell : ℝ) * card P.B.W ≤ (P.B.b : ℝ) ^ 10502 * P.B.b :=
            mul_le_mul hce hw (Nat.cast_nonneg _) (pow_nonneg P.b_pos.le _)
        _ = (P.B.b : ℝ) ^ 10503 := by ring
    have := mul_le_mul_of_nonneg_right hmul P.dust_pos.le
    linarith [P.waste_small]
  refine h1.trans ?_
  have hb_pos := P.b_pos
  unfold dust
  rw [inv_eq_one_div ((P.B.b : ℝ) ^ 5000), div_div, le_div_iff₀ (mul_pos (pow_pos P.b_pos _) (by norm_num))]
  have h2 : (1 + (P.B.b : ℝ) ^ 10503) * ((P.B.b : ℝ) ^ 30000)⁻¹ * ((P.B.b : ℝ) ^ 5000 * 2) =
      2 * (1 + (P.B.b : ℝ) ^ 10503) / (P.B.b : ℝ) ^ 25000 := by
    have hb0 : (P.B.b : ℝ) ^ 25000 ≠ 0 := (pow_pos P.b_pos _).ne'
    field_simp [hb0]
  rw [h2, div_le_one (pow_pos P.b_pos _)]
  have hb1 : (1 : ℝ) ≤ (P.B.b : ℝ) ^ 10503 := by simpa using P.b_pow_le (k := 0) (l := 10503) (by omega)
  calc 2 * (1 + (P.B.b : ℝ) ^ 10503)
      ≤ 4 * (P.B.b : ℝ) ^ 10503 := by linarith
    _ ≤ P.B.b * (P.B.b : ℝ) ^ 10503 := mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (pow_nonneg P.b_pos.le _)
    _ = (P.B.b : ℝ) ^ 10504 := by ring
    _ ≤ (P.B.b : ℝ) ^ 25000 := P.b_pow_le (by omega)

lemma tight_proven : P.Tight where
  hits d a := P.hits d a false _ (P.aim_small d)
  kick d a b h xy := P.hits d a b _ (P.localY_small h xy)
  x := P.x_carry
  y := P.y_carry
  xFee := by
    rw [card_prod]
    have hv : (card P.V : ℝ) ≤ P.B.b := by exact_mod_cast P.cardV
    have hl : (card P.L.Lens : ℝ) ≤ (P.B.b : ℝ) ^ 10010 := by exact_mod_cast P.cardLens
    have h1 : (card P.V * card P.L.Lens : ℝ) * P.dust ≤ P.rate / 2 := by
      have hb_pos := P.b_pos
      unfold dust rate
      rw [P.Aeq, Nat.cast_pow, inv_eq_one_div ((P.B.b : ℝ) ^ 5000), div_div, le_div_iff₀ (mul_pos (pow_pos P.b_pos _) (by norm_num))]
      have hmul : (card P.V : ℝ) * card P.L.Lens ≤ (P.B.b : ℝ) ^ 10011 := by
        calc (card P.V : ℝ) * card P.L.Lens ≤ P.B.b * (P.B.b : ℝ) ^ 10010 :=
              mul_le_mul hv hl (Nat.cast_nonneg _) P.b_pos.le
          _ = (P.B.b : ℝ) ^ 10011 := by ring
      calc (card P.V : ℝ) * card P.L.Lens * ((P.B.b : ℝ) ^ 30000)⁻¹ * ((P.B.b : ℝ) ^ 5000 * 2)
          ≤ (P.B.b : ℝ) ^ 10011 * ((P.B.b : ℝ) ^ 30000)⁻¹ * ((P.B.b : ℝ) ^ 5000 * 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (pow_nonneg P.b_pos.le _))) (mul_nonneg (pow_nonneg P.b_pos.le _) (by norm_num))
        _ = 2 * (P.B.b : ℝ) ^ 10011 / (P.B.b : ℝ) ^ 25000 := by
            have hb0 : (P.B.b : ℝ) ^ 25000 ≠ 0 := (pow_pos P.b_pos _).ne'
            field_simp [hb0]
        _ ≤ 1 := by
            rw [div_le_one (pow_pos P.b_pos _)]
            calc 2 * (P.B.b : ℝ) ^ 10011 ≤ P.B.b * (P.B.b : ℝ) ^ 10011 :=
                  mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (pow_nonneg P.b_pos.le _)
              _ = (P.B.b : ℝ) ^ 10012 := by ring
              _ ≤ (P.B.b : ℝ) ^ 25000 := P.b_pow_le (by omega)
    push_cast
    linarith [P.fee_small]
  yFee := by
    have hb_pos := P.b_pos
    unfold dust rate
    rw [P.Aeq, Nat.cast_pow, inv_eq_one_div ((P.B.b : ℝ) ^ 5000), le_div_iff₀ (pow_pos P.b_pos _)]
    have hax : (card P.L.Axis : ℝ) ≤ (P.B.b : ℝ) ^ 502 := by exact_mod_cast P.cardAxis
    calc (card P.L.Axis : ℝ) * ((P.B.b : ℝ) ^ 30000)⁻¹ * (P.B.b : ℝ) ^ 5000
        ≤ (P.B.b : ℝ) ^ 502 * ((P.B.b : ℝ) ^ 30000)⁻¹ * (P.B.b : ℝ) ^ 5000 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hax (inv_nonneg.mpr (pow_nonneg P.b_pos.le _))) (pow_nonneg P.b_pos.le _)
      _ = (P.B.b : ℝ) ^ 502 / (P.B.b : ℝ) ^ 25000 := by
          have hb0 : (P.B.b : ℝ) ^ 25000 ≠ 0 := (pow_pos P.b_pos _).ne'
          field_simp [hb0]
      _ ≤ 1 := by
          rw [div_le_one (pow_pos P.b_pos _)]
          exact P.b_pow_le (by omega)
  fee := P.fee_small.trans (half_le_self P.rate_pos.le)

/- ### Jet length -/

lemma token_big (z : ℂ) : ∀ᶠ m in atTop, ‖z‖ ≤ exp (token m) :=
  (tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))).eventually
    (eventually_ge_atTop _)

lemma grad_small :
    ∀ᶠ m in atTop, ∀ d, (P.grad d m).Small (token m) := by
  apply eventually_all.mpr
  intro d
  let f i := P.signal d ^ P.L.book.weight i
  filter_upwards [eventually_all.mpr fun i => token_big (f i),
    eventually_all.mpr fun i => token_big (f i)⁻¹] with m h h'
  exact ⟨MatSmall.diagonal (fun _ => h _), MatSmall.diagonal (fun _ => h' _)⟩

lemma y_small :
    ∀ᶠ m in atTop, ∀ d b,
      MatSmall (token m) (P.L.rawY (P.incrY m d b) ((Matrix.map (P.dirY d b) (Int.castRingHom ℂ)))) := by
  rw [eventually_all]; intro d
  rw [eventually_all]; intro b
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    token_big (P.L.yBlock ((Matrix.map (P.dirY d b) (Int.castRingHom ℂ))) i j)] with m h
  exact MatSmall.route (fun _ => h) _

lemma std_small :
    ∀ᶠ m in atTop, ∀ b, MatSmall (token m) (P.std m b) := by
  rw [eventually_all]; intro b
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    token_big (P.rep (P.s.V.dR (AGL.shift (P.pulse b).1)) i j)] with m h
  rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩
  simp only [std, Deck.ideal, of_apply]
  split
  · apply h
  · rw [norm_zero]; exact exp_nonneg _

def staticCost := logCard P.L.Reg + logCard P.L.XY + logCard P.H

lemma state_log (m : ℕ) [NeZero m] :
    logCard (P.State m) = P.staticCost + log m := by
  rw [logCard_prod, logCard_prod P.L.XY, logCard_prod P.H, logCard_fin, staticCost]
  ring

lemma timed : ∀ᶠ m in atTop, P.Timed m := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdim : ∀ᶠ m : ℕ in atTop, P.staticCost + log (m : ℝ) ≤ (m : ℝ) / 1000 := by
    have hlog : ∀ᶠ x : ℝ in atTop, log x ≤ x / 2000 := by
      have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2000))
      filter_upwards [h0, eventually_gt_atTop (0 : ℝ)] with x hx hxp
      simp only [pow_one, one_mul, add_zero] at hx
      exact (div_lt_iff₀ hxp).mp hx |> fun h => by linarith
    filter_upwards [ht.eventually hlog, ht.eventually (eventually_ge_atTop (2000 * |P.staticCost|))] with m hm1 hm2
    have : P.staticCost ≤ |P.staticCost| := le_abs_self _
    linarith
  have hsize : ∀ᶠ m : ℕ in atTop, P.staticCost + log (m : ℝ) ≤ P.price m ^ (0.00001 : ℝ) := by
    have hpow : Tendsto (fun x : ℝ => x ^ (0.00001 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    have hlog : ∀ᶠ x : ℝ in atTop, log x ≤ x ^ (0.00001 : ℝ) / 2 := by
      have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.00001)).bound (by norm_num : (0 : ℝ) < 1 / 2)
      filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with x hx hx1
      rw [Real.norm_of_nonneg (log_nonneg hx1), Real.norm_of_nonneg (rpow_nonneg (by linarith) _)] at hx
      linarith
    have hst : ∀ᶠ x : ℝ in atTop, P.staticCost ≤ x ^ (0.00001 : ℝ) / 2 :=
      (hpow.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually (eventually_ge_atTop P.staticCost)
    filter_upwards [ht.eventually hlog, ht.eventually hst, eventually_ge_atTop 1] with m hm1 hm2 hm0
    have hge : (m : ℝ) ≤ P.price m := by
      unfold price
      have h1 : (1 : ℝ) ≤ (P.B.b : ℝ) ^ 1200 := by simpa using P.b_pow_le (k := 0) (l := 1200) (by omega)
      nlinarith [show (0 : ℝ) ≤ m by positivity]
    have hp : (m : ℝ) ^ (0.00001 : ℝ) ≤ P.price m ^ (0.00001 : ℝ) :=
      rpow_le_rpow (Nat.cast_nonneg m) hge (by norm_num)
    linarith
  have href : ∀ᶠ m : ℕ in atTop, P.price m ^ (0.99 : ℝ) ≤ (m : ℝ) / 2 := by
    have hpow : Tendsto (fun x : ℝ => x ^ (0.01 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    filter_upwards [ht.eventually (hpow.eventually (eventually_ge_atTop (2 * ((P.B.b : ℝ) ^ 1200) ^ (0.99 : ℝ)))),
        eventually_ge_atTop 1] with m hm hm1
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    unfold price
    rw [mul_rpow (by positivity) hm_pos.le]
    have hsplit : (m : ℝ) = (m : ℝ) ^ (0.99 : ℝ) * (m : ℝ) ^ (0.01 : ℝ) := by
      rw [← rpow_add hm_pos]; norm_num
    have hstep : 2 * ((P.B.b : ℝ) ^ 1200) ^ (0.99 : ℝ) * (m : ℝ) ^ (0.99 : ℝ) ≤
        (m : ℝ) ^ (0.01 : ℝ) * (m : ℝ) ^ (0.99 : ℝ) :=
      mul_le_mul_of_nonneg_right hm (rpow_nonneg hm_pos.le _)
    linarith
  filter_upwards [P.grad_small, P.std_small, P.y_small, eventually_ge_atTop 1000, hdim, hsize, href]
    with m hg hs hy hm1000 hdm hsz hrf
  have hm0 : 0 < m := by omega
  have : NeZero m := ⟨hm0.ne'⟩
  refine ⟨P.tight_proven, P.aux_log, P.ports_log, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hg, hs, hy⟩
  · unfold rate
    have hb_pos := P.b_pos
    rw [P.Aeq, Nat.cast_pow, inv_eq_one_div, inv_eq_one_div,
        mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 16 * (P.B.b : ℝ) ^ 600 ≤ P.B.b * (P.B.b : ℝ) ^ 600 :=
          mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (by positivity)
      _ = (P.B.b : ℝ) ^ 601 := by ring
      _ ≤ (P.B.b : ℝ) ^ 5000 := P.b_pow_le (by omega)
      _ = 1 * (P.B.b : ℝ) ^ 5000 := (one_mul _).symm
  · exact_mod_cast hm1000
  · rw [← logCard_eq_log_fintype_card, P.state_log]; exact hdm
  · rw [P.state_log]; exact hsz
  · unfold allowance price
    have hb_pos := P.b_pos
    rw [le_div_iff₀ (by positivity)]
    have h1 : (P.B.b : ℝ) ^ 600 ≤ (P.B.b : ℝ) ^ 1200 := P.b_pow_le (by omega)
    nlinarith [show (0 : ℝ) ≤ m by positivity]
  · exact hrf
  · unfold price
    rw [P.Aeq, Nat.cast_pow]
    have h1 : 2 * (P.B.b : ℝ) ^ 2200 ≤ (P.B.b : ℝ) ^ 5000 := by
      calc 2 * (P.B.b : ℝ) ^ 2200 ≤ P.B.b * (P.B.b : ℝ) ^ 2200 :=
            mul_le_mul_of_nonneg_right (by linarith [P.b_ge_1000]) (by positivity)
        _ = (P.B.b : ℝ) ^ 2201 := by ring
        _ ≤ (P.B.b : ℝ) ^ 5000 := P.b_pow_le (by omega)
    have hlhs : (P.B.b : ℝ) ^ 1000 * ((P.B.b : ℝ) ^ 1200 * m) = (P.B.b : ℝ) ^ 2200 * m := by ring
    rw [hlhs]
    nlinarith [show (0 : ℝ) ≤ m by positivity]

lemma issues : P.CanIssue :=
  ⟨P.timed, P.drive_bill, P.rep_nat, P.complexity⟩

end Config

open Probe Instructions Filter

/-- Construct column instructions from a hypothetical lift,
contradicting the column obstruction. -/
theorem NoLift.assemblyStep (stop : NoColumn) : NoLift := by
  have big : ∀ᶠ s : ℕ in atTop, Real.exp 1000 ≤ s :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [stop, big] with s stop hb
  intro B he v S κ ha pad href hs
  have large : Real.exp 1000 ≤ B.b := by
    rw [← he] at hb
    exact hb.trans (Nat.cast_le.mpr ((Nat.le_self_pow (by decide) _).trans v.b_low))
  have hn : 2 ≤ B.n := v.m_low.trans (v.m_lt_U.trans v.U_lt_n).le
  obtain ⟨cost, hcost, hdeck⟩ := S.decks
  let A := B.b ^ 5000
  have hA : 2 ≤ A := by
    have hb2 : 2 ≤ B.b := by
      have h1 : (2 : ℝ) ≤ Real.exp 1000 := by linarith [Real.add_one_le_exp (1000 : ℝ)]
      exact_mod_cast h1.trans large
    exact hb2.trans (Nat.le_self_pow (by decide) B.b)
  obtain ⟨deck, works⟩ := hdeck hn hA
  let P : Config := ⟨B, v, large, S, κ, ha, pad, href, hs, A, rfl, hA, cost, hcost, deck, works, _, rfl⟩
  obtain ⟨_, ⟨C, hC⟩, bad⟩ :=
    (P.issues.frequent.and_eventually (stop P.B he.symm P.valid P.s.β P.wtMax)).exists
  exact bad C hC

end OAI.NumberTheory.Transcendence.Exponential.Lift

end

theorem OMA.solution : OMA.R_oeis_a019609_R1_H1_R1_H3_R1_H3_R1.H4 :=
  fun hNC => OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assemblyStep hNC
