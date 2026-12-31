-- Credit: @GusEllerm
-- Adapted from OpenAI's openai/math (https://github.com/openai/math, commit 0364b3e06d1c3b91010358658966a9ae79491f15),
-- Copyright OpenAI, licensed under the Apache License, Version 2.0 (Apache-2.0).
-- Source files: OAI/NumberTheory/Transcendence/{Exponential/Exclude,Exponential/ME/*,MixedTate/Elliptic/*,Shared/*,Arith/*}.lean

import OMAReductions.R_oeis_a342011_R1
import Mathlib

noncomputable section


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Columns ===
section


/- # Interpolation columns for ME
In papers 3 and 4 we need the multiplicative (binomial) exclusions of
“Multiplicative independence of e and π via elliptic interpolation”
(ME). This file specifies shared ingredients of that argument: columns
made out of Eisenstein series, periods, and (jets of) exponentials.

We work at modular weight `12*k`, clearing poles compared with ME.
In a cusp chart we evaluate the columns on
* q in the unit disk;
* a pair X,Y of complex numbers, corresponding to frame coordinates;
* additionally, the exponential variable, via the test coefficients below.

No period geometry needed for these definitions.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME

/-- Fourier coefficients of E₂, E₄, E₆, parameterized by power and multiplier. -/
def eisCoeff (p : ℕ) (c : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 1 else c * ArithmeticFunction.sigma p n

def eis (p : ℕ) (c : ℤ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, eisCoeff p c n * q ^ n

abbrev eq2 := eis 1 (-24)
abbrev eq4 := eis 3 240
abbrev eq6 := eis 5 (-504)

/-- Column indices: fibre degree index, second-coordinate exponent
index, modular power index. There are `d*d*k` such columns. -/
abbrev Col (k d : ℕ) := Fin d × Fin d × Fin k

section

variable {k d L : ℕ}

/-- Total degree after including the exponential factor. -/
def total (d : ℕ) := 8 * d

def fiberDegree (i : Fin d) := 4 * (d + i.val)
def frequency (i : Fin d) := total d - fiberDegree i

lemma fiber_degree_add (i : Fin d) :
    fiberDegree i + frequency i = total d := by
  unfold frequency total fiberDegree
  omega

lemma frequency_injective : Function.Injective (frequency (d := d)) := by
  intro i j h
  have hi := fiber_degree_add i
  have hj := fiber_degree_add j
  unfold fiberDegree at hi hj
  exact Fin.ext (by omega)

namespace Col

variable (c : Col k d)

def e := 2 * c.2.1.val
def x := fiberDegree c.1 - c.e
def a := 2 * c.2.2.val
def b := 3 * (k - c.2.2.val) + (d + c.1.val - c.2.1.val)

lemma fiber_degree : c.x + c.e = fiberDegree c.1 := by
  unfold x e fiberDegree
  omega

/-- Modular weight equation. -/
lemma weight : 4 * c.b + 6 * c.a + c.e = 12 * k + c.x := by
  have := c.fiber_degree
  unfold fiberDegree e at this
  unfold b a e
  omega

/-- The column before including the exponential-polynomial factor. -/
def val {R : Type*} [CommSemiring R] (E4 E6 X B : R) : R :=
  E4 ^ c.b * E6 ^ c.a * X ^ c.x * B ^ c.e

def cusp (q X Y : ℂ) : ℂ :=
  c.val (eq4 q) (eq6 q) X (eq2 q * X + 12 * Y)

end Col

/-- `r`-th derivative at zero of `t^i exp(nt)`. -/
def jet (r n i : ℕ) : ℕ :=
  r.descFactorial i * n ^ (r - i)

/-- Coefficients specifying an auxiliary function. -/
abbrev ArrayCoeff (k d L : ℕ) := (Col k d × Fin L) → ℤ

namespace ArrayCoeff

/-- Coefficients in the test corresponding to derivative index `r`. -/
def test (P : ArrayCoeff k d L) (r : ℕ) (c : Col k d) : ℤ :=
  ∑ i : Fin L, P (c, i) * (jet r (frequency c.1) i.val : ℤ)

def testCusp (P : ArrayCoeff k d L) (r : ℕ) (q X Y : ℂ) : ℂ :=
  ∑ c : Col k d, (P.test r c : ℂ) * c.cusp q X Y

end ArrayCoeff

end

open Filter

/- Parameters with iterated limits. The depth and fibre degree
depend on the first, slow, parameter; weight and length on the second. -/

abbrev Param := ℕ × ℕ
abbrev large : Filter Param := atTop.curry atTop

namespace Param

variable (p : Param)

def depth : ℕ := p.1 ^ 40
def d : ℕ := p.1 ^ 53

def L : ℕ := 2 ^ p.2
def k : ℕ := p.2 * p.L

/-- Number of endpoint tests. -/
def tests : ℕ := p.depth * p.L

abbrev ArrayCoeff := ME.ArrayCoeff p.k p.d p.L

/-- Nonzero certificate, tests small throughout a deep cusp chart. -/
structure Deep (c V : ℝ) (θ : ℂ) (P : p.ArrayCoeff) : Prop where
  nz : P ≠ 0
  coefficients (r : ℕ) (hr : r < p.tests) (j : Col p.k p.d) :
    |(P.test r j : ℝ)| ≤ Real.exp ((p.1 : ℝ) ^ 2 * p.k)
  small (r : ℕ) (hr : r < p.tests) (q X : ℂ)
    (hq : ‖q‖ ≤ Real.exp (-c * p.depth)) (hX : ‖X‖ ≤ V) :
    ‖P.testCusp r q X θ‖ ≤ Real.exp (-((p.1 : ℝ) ^ 43 * p.k))

end Param

/-- Propagation objective. For a target ratio θ, no nonzero certificate
can have all of its tests small even on this restricted chart. -/
def Obstruction (θ : ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ V : ℕ → ℝ,
    ∀ᶠ p : Param in large, ∀ P : p.ArrayCoeff, ¬ p.Deep c (V p.1) θ P

end OAI.NumberTheory.Transcendence.Exponential.ME
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Spec ===
section


/-
# Binomial exclusion inputs (papers 3,4)
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME

/-- Separation from algebraic numbers of fixed but arbitrary bounded degree,
at a cost linear in logarithmic height. -/
def Separated (z : ℂ) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ κ : qbar, (minpoly ℚ κ).natDegree ≤ d →
    Real.exp (-C * (1 + Arith.height κ)) ≤ ‖z - κ‖

/-- The mixed binomial exclusion for exponentials and (powers of)
the Tate period, in the basic case of Tate degree one. Other nonzero
degrees follow using roots. -/
def TateSeparation : Prop :=
  ∀ α : qbar, Separated ((2 * Real.pi * Complex.I) * Complex.exp α)

def ExpSeparation : Prop :=
  ∀ α : qbar, α ≠ 0 → Separated (Complex.exp α)

def LindemannWeierstrass : Prop :=
  LinearIndependent qbar (fun x : qbar => Complex.exp x)

/-- Arithmetic auxiliary-function part of binomial exclusions, both
Tate and CM versions. -/
def Auxiliary : Prop :=
  ∀ θ : ℂ, θ ≠ 0 → Obstruction θ → ∀ α : qbar, Separated (Complex.exp α / θ)

lemma Separated.transcendental {z : ℂ} (hz : Separated z) : Transcendental qbar z := by
  intro h
  have hm := mem_algebraicClosure_iff.mpr h
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure qbar ℂ),
    IntermediateField.mem_bot] at hm
  obtain ⟨κ, hκ⟩ := hm
  change (κ : ℂ) = z at hκ
  obtain ⟨C, _, hb⟩ := hz (minpoly ℚ κ).natDegree
  have := hb κ le_rfl
  rw [hκ, sub_self, norm_zero] at this
  exact (Real.exp_pos _).not_ge this

end OAI.NumberTheory.Transcendence.Exponential.ME
end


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


-- === OAI.NumberTheory.Transcendence.Arith.AlgHeight.Degree ===
section


/-
# Degree for families of algebraic numbers

The tuples need not be finite so long as their range is, allowing for example
families of all coefficients of sparse polynomials.

In applications over subfields of ℂ one may find
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom`
helps align `Algebra ℚ` instances.
-/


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

/-- The field generated by the family over ℚ. -/
def jointField (x : ι → K) : IntermediateField ℚ K := adjoin ℚ (Set.range x)

lemma jointDegree_eq (x : ι → K) : jointDegree x = Module.finrank ℚ (jointField x) := rfl

lemma mem_jointField (x : ι → K) (i : ι) : x i ∈ jointField x :=
  subset_adjoin ℚ _ ⟨i, rfl⟩

lemma jointField_le {F : IntermediateField ℚ K} :
    jointField x ≤ F ↔ ∀ i, x i ∈ F :=
  adjoin_le_iff.trans Set.range_subset_iff

lemma jointField_mono (h : Set.range x ⊆ Set.range y) :
    jointField x ≤ jointField y :=
  adjoin.mono ℚ _ _ h

/-- The family considered as living in its own field. -/
def jointRep (x : ι → K) (i : ι) : jointField x := ⟨x i, mem_jointField x i⟩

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


-- === OAI.NumberTheory.Transcendence.Arith.Adelic.Defs ===
section


/-
# Adelic averaging by embeddings

For algebraic K/ℚ, `Emb K` indexes places with multiplicities: all embeddings at
infinity and at each rational prime. We use embeddings rather than places so one
may work in a fixed normed, algebraically closed field (`closureAt`; also its completion
`completedAt`) for each rational place. In particular finite restriction only
needs counting embeddings.

`Emb.mean K` integrates real place costs with the usual height normalization,
without having to keep track of number field of definition. It is positive on data
dominated by a summable function downstairs on places of ℚ (`Emb.light`).
We only need finite additivity and agreement on number fields.
We use no σ-additivity, to allow arbitrary bounded functions on embeddings over
a rational place without measurability hypotheses. Nor do we assume any Galois
invariance on such arbitrary functions.
-/


namespace OAI.NumberTheory.Transcendence.Arith


-- Kept local; one may re-enable in client code.
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

/-- Algebraic closure of the corresponding completion of ℚ.
Reduces to `ℂ`/`PadicAlgCl` when the place has constructor form. -/
abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val

/-- Completed algebraic closure; reduces to `ℂ`/`PadicComplex`.
As usual with Mathlib's completion, watch out for diamonds for `SMul ℚ` and
`Algebra ℤ`. E.g., `eval₂` with `Int.castRingHom` may work better than `aeval`
for integer coefficients. -/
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

/-- Embeddings into algebraic closures of completions of ℚ. -/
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

/-- For losses at archimedean places only. -/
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

/-- The domain of monotonicity we use: place costs dominated by summable functions
on rational places. -/
def light (f : Emb K → ℝ) : Prop :=
  ∃ g : Option Nat.Primes → ℝ, Summable g ∧ ∀ w, |f w| ≤ g w.base

end Emb

namespace Emb

/- ## A linear summation functional -/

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

/- ## Restricting embeddings -/

open scoped BigOperators

section

variable {E F A : Type*} [Field E] [Field F] [Field A]

/-- An embedding into an algebraically closed field extends across an algebraic extension. -/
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

/- ## Local mean via finite subextensions -/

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

/-- Averaging over all embeddings at a fixed rational place.

For each finite subextension we average over one lift of each of its embeddings.
Pass to an ultrafilter limit over finite subextensions, giving a mean on bounded
functions. Extend linearly without any requirements to all functions.
-/
def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear (Ultrafilter.of (atTop : Filter (Stage K)) : Filter _)).comp
    (LinearMap.pi (fun s : Stage K ↦ s.approx))

variable {K} {p : Option Nat.Primes}

lemma localMean_mem_Icc {f : (K →+* closureAt p) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : localMean K p f ∈ Set.Icc a b :=
  limLinear_mem _ isCompact_Icc (fun s : Stage K ↦ s.approx_mem_Icc h)

/-- The local mean agrees with the usual probability on embeddings of any number
field in K. -/
lemma localMean_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* closureAt p) → ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  rw [localMean, LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm

/- ## Global mean -/

/-- Contribution at the rational place p. -/
def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))

lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl

variable (K) in
/-- A linear functional summing local means whenever these are summable. -/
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


-- === OAI.NumberTheory.Transcendence.Arith.Adelic.Basic ===
section



/-
# Basic properties of adèlic embeddings and mean

* `light` calculus: the class of place costs dominated by summable functions of
  the place downstairs.
* `light.hasSum`: the global mean is the sum of local means on that class.
* `mean_mono`: monotonicity on that class.
* `mean_arch` and more generally mean of costs supported at one rational place.
* `mean_comap`: mean of a restriction from a number field.
-/


namespace OAI.NumberTheory.Transcendence.Arith.Emb

variable {K L : Type*} [Field K] [Field L]

section

variable [CharZero K] [CharZero L] [Algebra.IsAlgebraic ℚ L]

lemma base_surjective : Function.Surjective (base (K := L)) :=
  fun p ↦ ⟨⟨p, Classical.ofNonempty⟩, rfl⟩

instance : Nonempty (Emb L) := base_surjective.nonempty

lemma comap_surjective (i : K →+* L) : Function.Surjective (comap i) := by
  rintro ⟨p, σ⟩
  obtain ⟨τ, ht⟩ := exists_comp_eq i σ
  exact ⟨⟨p, τ⟩, congrArg (mk p) ht⟩

end

/- ## Domination -/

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

/- ## Positivity of the mean -/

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

/- Linearity lemmas in lambda style -/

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

/- ## Embeddings specified into completed fields -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] (p : Option Nat.Primes)

/-- Passage from embeddings into the local closure to embeddings into its completion. -/
def completedEquiv : (K →+* closureAt p) ≃ (K →+* completedAt p) :=
  (RingHom.equivRatAlgHom K (closureAt p)).trans
    ((Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits _ _ (fun _ ↦ IsAlgClosed.splits _)).trans
      (RingHom.equivRatAlgHom K (completedAt p)).symm)

/-- Specify an adèlic embedding by its realization into the completed field. -/
abbrev ofCompleted (κ : K →+* completedAt p) : Emb K :=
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


-- === OAI.NumberTheory.Transcendence.Arith.Place.Defs ===
section


/- # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
* `Place.Completion` wraps the completion at `abv`. Use `algebraMap` for the
  embedding (`norm_algebraMap`).
-/


-- APIs intended for uniform use over number fields


open NumberField IsDedekindDomain
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

/-- Finite places, represented as prime ideals. Use the abbrev to
enable dot notation. -/
abbrev FinPlace := HeightOneSpectrum (𝓞 K)

/-- A place of a number field. -/
inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)

variable {K}
variable {L : Type*} [Field L] [NumberField L]

namespace FinPlace

variable (v : FinPlace K)

/-- The rational prime below a prime. -/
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

/-- Absolute ramification index. -/
def e : ℕ := v.asIdeal.ramificationIdx ℤ

/-- Absolute inertia degree. -/
def f : ℕ := v.asIdeal.inertiaDeg ℤ

def deg : ℕ := v.e * v.f

lemma e_pos : 0 < v.e := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..

lemma f_pos : 0 < v.f := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..

lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos

/-- The Mathlib finite place (alternative absolute value normalization). -/
def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v

lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm

lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))

/-- The absolute value extending the usual p-adic one. For Mathlib's
normalization `v.mathlib`, take this to the power `v.deg`. -/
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

/-- Restrict a finite place along a field embedding. -/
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

/-- A finite place of specified residue characteristic `p`. -/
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

/-- Normalized to extend the usual absolute values on ℚ. -/
def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv

def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg

/-- The place of ℚ below this place (`none` denotes infinity). -/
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

/-- Restrict along a field embedding. -/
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

/-- Wrapped completion of K. -/
structure Completion where
  toRaw : AbsoluteValue.Completion v.abv

def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- The cast of a rational in place completions is defined by composing
with the map from K. This avoids a diamond for the ℚ-algebra instance in
the special case K = ℚ. -/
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

/-- Extend a norm-preserving embedding to completion. -/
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


-- === OAI.NumberTheory.Transcendence.Arith.Place.Value ===
section


/- # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Pullback, uniqueness, integral elements, finite support.
-/



open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}

namespace FinPlace

variable (v : FinPlace K)

/-- Inverse norm of a uniformizer, i.e. the smallest value > 1. -/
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

/-- Translate a valuation into a normalized absolute value. -/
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


-- === OAI.NumberTheory.Transcendence.Arith.Place.Padic ===
section


/- # Finite places, embeddings and completions

* `PPlace.ofHom` for an embedding into any ultrametric field over ℚ_p.
* Normed ℚ_p-algebra and finite dimensionality.
* Local-global correspondence of embeddings.
* `PPlace.finrank` and `PPlace.card_fiber` both giving the degree `e f`,
  proved by applying the norm to a generator of a principal power of a
  prime ideal.
-/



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

/-- Place induced by an embedding to an ultrametric field over ℚ_p. -/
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

/-- Extend a field embedding to a completion. -/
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

/-- A chosen embedding into an algebraic closure of ℚ_p. -/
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


-- === OAI.NumberTheory.Transcendence.Arith.Place.Product ===
section


/- # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Identifying weighted sums with the adelic mean.
-/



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
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]; rintro _ ⟨w,rfl⟩ ⟨u,h⟩; cases h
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

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

/-- Place induced by an embedding. -/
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


-- === OAI.NumberTheory.Transcendence.Arith.AlgHeight.Logs ===
section


/-
# Local estimates and the product formula for embeddings

We use bounds of the form `v.abv x ≤ exp a` (rather than `log (v.abv x) ≤ a`,
to avoid problems at zero). This file gives elementary ways of combining
such bounds, and introduces local contributions to height.
-/


namespace OAI.NumberTheory.Transcendence.Arith.Emb

open Real
variable {K L ι : Type*} [Field K] [Field L] (v : Emb K)

/- ## Local estimates -/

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

/- ## Product formula and integrality -/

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

/- ## Local contributions -/

/-- Local log-sup (0 for the zero tuple). -/
def logs (x : ι → K) : ℝ := log (⨆ i, v.abv (x i))

/-- Local log-sup with 1 adjoined. -/
def logsAff (x : ι → K) : ℝ := v.logs (fun o ↦ Option.elim o 1 x)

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

/-- The log-sup is at most `a` as long as the family is nonzero and
`exp a` is an upper bound. -/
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


-- === OAI.NumberTheory.Transcendence.Arith.Place.Budget ===
section


/- # Height budgets and denominators in number fields

* `Place.logHeight_eq`: rewrite Mathlib's logarithmic height per degree as
  a sum with the absolute weights.
* `Place.exists_denominator'`: simultaneous archimedean and denominator
  bounds for a tuple.
-/



open NumberField Function Filter
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

variable (v : Place K)

/-- Local sup of a tuple (intended for finite range). -/
def abvMax (x : ι → K) : ℝ := ⨆ i, v.abv (x i)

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
      w.isNonarchimedean.apply_natCast_le_one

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


-- === OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic ===
section


/-
# Heights of algebraic numbers

* `{projectiveHeight,affineHeight,height}_map`: invariance under embeddings.
* `{projectiveHeight,affineHeight,height}_eq`: computation in any number field via
  Mathlib.
* `Emb.mean_logs`, `Emb.mean_logsAff`: mean local logs.
* `Emb.{projectiveHeight,affineHeight}_le`: height upper bounds via light
  majorants.
* `exists_nat_denom`, `Emb.abv_le`: denominator and (any-place) norm upper
  bounds.
-/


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

/- ## Mean logs -/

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

/- ## Local bounds and denominators -/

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


-- === OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations ===
section


/-
# Heights of tuples: operations

Throughout, the ambient field here is an algebraic extension of ℚ; one can e.g.
apply these lemmas in a relative algebraic closure. Recall invariance under
embeddings (`affineHeight_map`, etc).
-/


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

/- ## Arithmetic -/

namespace Emb

/-- A light nonnegative local error budget with a bound on its cost.
A convenience for writing height inequalities. -/
structure Budget (f : Emb K → ℝ) (a : ℝ) : Prop where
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

/- ## Lower bounds -/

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

/- ## Bounds via integrality -/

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


-- === OAI.NumberTheory.Transcendence.Arith.Galois ===
section


/-
# Absolute Galois groups

`GQ` is the Galois group of the algebraic numbers inside `ℂ`, with its Krull topology.
`GK K` is the subgroup fixing the algebraic numbers in a field `K` inside `ℂ`.

This file provides a few reusable lemmas about the topology and a convenience API for the
interaction between `IntermediateField ℚ ℂ` and `IntermediateField ℚ qbar`.

For the `.instances` diamond between the `Algebra ℚ _` instances on intermediate fields,
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom` may help.
-/


open IntermediateField Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence

/- ### The Krull topology -/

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

/-- Criterion for convergence (or continuity) into a Galois group. -/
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

/- ### Global groups -/

/-- Absolute Galois group of the rationals, using `qbar`. -/
abbrev GQ := Gal(qbar/ℚ)

/-- Restriction to the algebraic numbers. -/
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

/-- The algebraic part of a complex field. -/
def qPart : IntermediateField ℚ qbar := K.comap qbar.val

@[simp]
theorem mem_qPart {x : qbar} : x ∈ qPart K ↔ (x : ℂ) ∈ K := Iff.rfl

/-- Subgroup of the absolute Galois group fixing the algebraic numbers in `K`. -/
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
  ext x
  constructor
  · intro hx; obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hx; exact IntermediateField.mem_bot.mpr ⟨y, Subtype.ext hy⟩
  · intro hx; obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp hx; exact IntermediateField.mem_bot.mpr ⟨y, rfl⟩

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

/- ### Number fields inside `ℂ` -/

section Finite

variable [NumberField K]

theorem nf_le_qbar : K ≤ qbar := le_algebraicClosure ℚ ℂ K

/-- Inclusion into the algebraic numbers. -/
def inclQbar : K →ₐ[ℚ] qbar := inclusion (nf_le_qbar K)

@[simp]
theorem coe_inclQbar (x : K) : (inclQbar K x : ℂ) = x := rfl

theorem inclQbar_injective : Function.Injective (inclQbar K) := (inclQbar K).injective

/-- Identification with the algebraic part. -/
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
  refine le_antisymm ?_ (sup_le (fun x hx => (le_sup_left (a := K) (b := L)) hx)
    (fun x hx => (le_sup_right (a := K) (b := L)) hx))
  have hK : K ≤ (qPart K ⊔ qPart L).map qbar.val := fun x hx => ⟨inclQbar K ⟨x, hx⟩, (le_sup_left (a := qPart K) (b := qPart L)) hx, rfl⟩
  have hL : L ≤ (qPart K ⊔ qPart L).map qbar.val := fun x hx => ⟨inclQbar L ⟨x, hx⟩, (le_sup_right (a := qPart K) (b := qPart L)) hx, rfl⟩
  intro x hx; obtain ⟨y, hy, hxy⟩ := sup_le hK hL hx; exact Subtype.ext hxy ▸ hy

theorem GK_sup : GK (K ⊔ L) = GK K ⊓ GK L := by
  unfold GK
  rw [qPart_sup, fixingSubgroup_sup]

end Finite

/-- Every identity neighborhood contains some `GK`, even imposing that its field be
Galois and contain a given number field. -/
theorem exists_galois_GK_subset [NumberField K] {s : Set GQ} (hs : s ∈ 𝓝 (1 : GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧ K ≤ L ∧
      (GK L : Set GQ) ⊆ s := by
  obtain ⟨L, hL, hLn, hLs⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ qbar _).mp
    (inter_mem hs ((isOpen_GK K).mem_nhds (GK K).one_mem))
  have hnf : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := hL }
  have hG : IsGalois ℚ L := { to_normal := hLn, to_isSeparable := inferInstance }
  have hex : (GK (L.map qbar.val) : Set GQ) ⊆ s ∩ (GK K : Set GQ) := by
    rw [GK_map]; exact hLs
  have hnf' : NumberField (L.map qbar.val) :=
    NumberField.of_ringEquiv (↥L) (↥(L.map qbar.val)) (L.equivMap qbar.val).toRingEquiv
  exact ⟨_, hnf', (L.equivMap qbar.val).transfer_galois.mp hG,
    (GK_le_iff _ _).mp (hex.trans Set.inter_subset_right), hex.trans Set.inter_subset_left⟩

/-- Every open subgroup is some `GK`. -/
theorem exists_GK_eq (U : Subgroup GQ) (h : IsOpen (U : Set GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ GK L = U := by
  let L := fixedField U
  have he : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen h⟩
  have hf : FiniteDimensional ℚ L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [he]; exact h)
  have hnf : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := hf }
  exact ⟨L.map qbar.val, NumberField.of_ringEquiv (↥L) (↥(L.map qbar.val)) (L.equivMap qbar.val).toRingEquiv, (GK_map L).trans he⟩

theorem exists_galois_GK_subset' [NumberField K] {s : Set (GK K)} (hs : s ∈ 𝓝 1) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧
      ∃ h : K ≤ L, ∀ g : GK L, Subgroup.inclusion (GK_antitone h) g ∈ s := by
  rw [nhds_subtype] at hs
  obtain ⟨t, ht, hts⟩ := hs
  obtain ⟨L, hL, hG, hK, hLt⟩ := exists_galois_GK_subset K ht
  exact ⟨L, hL, hG, hK, fun g => hts (hLt g.prop)⟩

section Restrict

variable [NumberField K] [Normal ℚ K]

/-- Restriction to a Galois number field. -/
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


-- === OAI.NumberTheory.Transcendence.Deep.PBC.Kummer ===
section




namespace OAI.NumberTheory.Transcendence.Deep.PBC

open Finset Polynomial

structure Kummer (p : ℕ) (R : Type*) [CommRing R] where
  ζ : R
  root : ∑ i ∈ range p, ζ ^ i = 0

lemma Kummer.ext {p : ℕ} {R : Type*} [CommRing R] {a b : Kummer p R} (h : a.ζ = b.ζ) : a = b := by
  cases a; cases b; cases h; rfl

namespace Kummer

variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]

variable (K : Kummer p R)

def map (f : R →+* S) : Kummer p S :=
  ⟨f K.ζ, by simpa using congrArg f K.root⟩

@[simp] theorem ζ_map (f : R →+* S) : (K.map f).ζ = f K.ζ := rfl

theorem ζ_pow : K.ζ ^ p = 1 := by
  rw [← sub_eq_zero, ← mul_geom_sum, K.root, mul_zero]

theorem isUnit_ζ [NeZero p] : IsUnit K.ζ :=
  (isUnit_pow_iff (NeZero.ne p)).mp (K.ζ_pow ▸ isUnit_one)

def L : R := K.ζ - 1

theorem map_L (f : R →+* S) : f K.L = (K.map f).L := by simp [L]

/-- Interpolating from additive to multiplicative. -/
def dir (x : R) : R := 1 + K.L * x

@[simp] theorem dir_zero : K.dir 0 = 1 := by simp [dir]

@[simp] theorem dir_one : K.dir 1 = K.ζ := by simp [dir, L]

theorem map_dir (f : R →+* S) (x : R) :
    f (K.dir x) = (K.map f).dir (f x) := by simp [dir, map_L]

/-- Deformed addition. -/
def op (x y : R) : R := x + K.dir x * y

@[simp] theorem zero_op (x : R) : K.op 0 x = x := by simp [op]

@[simp] theorem op_zero (x : R) : K.op x 0 = x := by simp [op]

theorem dir_op (x y : R) : K.dir (K.op x y) = K.dir x * K.dir y := by
  unfold op dir
  ring

theorem op_comm (x y : R) : K.op x y = K.op y x := by
  unfold op dir
  ring

theorem op_assoc (x y z : R) : K.op (K.op x y) z = K.op x (K.op y z) := by
  unfold op dir
  ring

theorem cancel {x : R} (hx : IsUnit (K.dir x)) : Function.Injective (K.op x) :=
  fun _ _ eq => hx.mul_left_cancel (add_left_cancel eq)

theorem op_surjective {x : R} (hx : IsUnit (K.dir x)) : Function.Surjective (K.op x) := by
  intro y
  obtain ⟨z, hz⟩ := (hx.dvd : K.dir x ∣ y - x)
  exact ⟨z, by rw [op, ← hz, add_sub_cancel]⟩

theorem map_op (f : R →+* S) (x y : R) :
    f (K.op x y) = (K.map f).op (f x) (f y) := by simp [op, map_dir]

/-- `n`-fold deformed sum of `1`. -/
def step (n : ℕ) : R := ∑ i ∈ range n, K.ζ ^ i

@[simp] theorem dir_step (n : ℕ) : K.dir (K.step n) = K.ζ ^ n := by
  rw [dir, L, step, mul_geom_sum, add_sub_cancel]

theorem step_add (m n : ℕ) : K.step (m + n) = K.op (K.step m) (K.step n) := by
  rw [op, dir_step]
  simp [step, sum_range_add, pow_add, mul_sum]

/-- Enumerate the kernel. -/
def e (i : ZMod p) : R := K.step i.val

theorem map_e (f : R →+* S) (i : ZMod p) : f (K.e i) = (K.map f).e i := by
  simp [e, step]

theorem e_natCast (n : ℕ) : K.e n = K.step n := by
  have per : Function.Periodic K.step p := by
    intro m
    rw [step_add, show K.step p = 0 from K.root, op_zero]
  rw [e, ZMod.val_natCast, per.map_mod_nat]

@[simp] theorem e_zero : K.e 0 = 0 := by simp [e, step]

@[simp] theorem e_one : K.e 1 = 1 := by simpa [step] using K.e_natCast 1

theorem dir_e_pow (i : ZMod p) : K.dir (K.e i) ^ p = 1 := by
  rw [e, dir_step, pow_right_comm, ζ_pow, one_pow]

theorem isUnit_dir_e [NeZero p] (i : ZMod p) : IsUnit (K.dir (K.e i)) := by
  rw [e, dir_step]
  exact K.isUnit_ζ.pow _

theorem e_add [NeZero p] (i j : ZMod p) : K.e (i + j) = K.op (K.e i) (K.e j) := by
  rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j,
    ← Nat.cast_add, e_natCast, e_natCast, e_natCast, step_add]

theorem dvd_e_mul [NeZero p] (i j : ZMod p) : K.e i ∣ K.e (i * j) := by
  rw [← ZMod.natCast_zmod_val j]
  induction j.val with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, e_add, op]
    exact dvd_add ih (dvd_mul_left ..)

variable [Fact p.Prime]

theorem isUnit_e {i : ZMod p} (hi : i ≠ 0) : IsUnit (K.e i) := by
  rw [isUnit_iff_dvd_one]
  simpa only [mul_inv_cancel₀ hi, e_one] using K.dvd_e_mul i i⁻¹

theorem isUnit_e_sub {i j : ZMod p} (hne : i ≠ j) : IsUnit (K.e i - K.e j) := by
  rw [← add_sub_cancel j i, e_add, op, add_sub_cancel_left]
  exact (K.isUnit_dir_e j).mul (K.isUnit_e (sub_ne_zero.mpr hne))

theorem e_injective [Nontrivial R] : Function.Injective K.e := by
  intro i j h
  by_contra ne
  exact (K.isUnit_e_sub ne).ne_zero (sub_eq_zero.mpr h)

/-- Deformed $p$-th power polynomial. -/
def poly : R[X] := ∏ i, (X - C (K.e i))

theorem monic : K.poly.Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

@[simp] theorem natDegree_poly [Nontrivial R] : K.poly.natDegree = p := by
  rw [poly, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp [ZMod.card]

theorem map_poly (f : R →+* S) : K.poly.map f = (K.map f).poly := by
  simp [poly, Polynomial.map_prod]
  simp only [map_e]

/-- Deformed $p$-th power operation. -/
def P (x : R) : R := K.poly.eval x

theorem P_eq (x : R) : K.P x = ∏ i, (x - K.e i) := by simp [P, poly, eval_prod]

theorem map_P (f : R →+* S) (x : R) : f (K.P x) = (K.map f).P (f x) := by
  simp [P_eq, map_e]

@[simp] theorem P_e (i : ZMod p) : K.P (K.e i) = 0 := by
  rw [P_eq]
  exact prod_eq_zero (mem_univ i) (sub_self _)

@[simp] theorem P_zero : K.P 0 = 0 := by simpa using K.P_e 0

@[simp] theorem P_one : K.P 1 = 0 := by simpa using K.P_e 1

theorem P_eq_zero_iff [NoZeroDivisors R] (x : R) :
    K.P x = 0 ↔ ∃ i, x = K.e i := by
  nontriviality R
  simp [P_eq, prod_eq_zero_iff, sub_eq_zero]

theorem isUnit_coeff_one : IsUnit (K.poly.coeff 1) := by
  classical
  rw [poly, ← mul_prod_erase _ _ (mem_univ 0), e_zero, map_zero, sub_zero,
    coeff_X_mul _ 0, coeff_zero_eq_eval_zero, eval_prod, IsUnit.prod_iff]
  intro i hi
  rw [eval_sub, eval_X, eval_C, zero_sub]
  exact (K.isUnit_e (mem_erase.mp hi).1).neg

/- ### Interpolation -/

theorem poly_dvd {q : R[X]} (hq : ∀ i, q.eval (K.e i) = 0) : K.poly ∣ q :=
  Fintype.prod_dvd_of_coprime
    (fun _ _ hne => isCoprime_X_sub_C_of_isUnit_sub (K.isUnit_e_sub hne))
    (fun i => dvd_iff_isRoot.mpr (hq i))

/-- Interpolation in degree ≤ p at the separated values e(i). -/
theorem eq_of_eval_e_zero {q : R[X]} (hq : ∀ i, q.eval (K.e i) = 0)
    (hd : q.natDegree ≤ p) : q = C (q.coeff p) * K.poly := by
  nontriviality R
  have eqn := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le K.monic
    (K.poly_dvd hq) (by simpa using hd)
  have : q.coeff p = q.leadingCoeff := by
    calc
      _ = (C q.leadingCoeff * K.poly).coeff p := congrArg (fun f => f.coeff p) eqn
      _ = _ := by
        rw [coeff_C_mul, show K.poly.coeff p = 1 by simpa using K.monic.coeff_natDegree,
          mul_one]
  rwa [this]

private theorem interpolation (m : R) (b : ZMod p → R) (y : R)
    (h : ∀ j, ∏ i, (m * K.e j + b i) = y) (x : R) :
    ∏ i, (m * x + b i) = y + m ^ p * K.P x := by
  let l i : R[X] := C m * X + C (b i)
  let q := (∏ i, l i) - C y
  have he (z : R) : q.eval z = (∏ i, (m * z + b i)) - y := by
    simp [q, l, eval_prod]
  have hd : q.natDegree ≤ p := by
    refine (natDegree_sub_le ..).trans (max_le ?_ (by simp))
    calc
      _ ≤ ∑ i, (l i).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _i : ZMod p, 1 := sum_le_sum (fun _ _ => natDegree_linear_le)
      _ = _ := by simp [ZMod.card]
  have hc : q.coeff p = m ^ p := by
    rw [coeff_sub, coeff_C, if_neg (NeZero.ne p), sub_zero]
    simpa [l, coeff_C_mul_X, coeff_C, ZMod.card] using
      coeff_prod_of_natDegree_le univ l 1 (fun _ _ => natDegree_linear_le)
  rw [← sub_eq_iff_eq_add', ← he, K.eq_of_eval_e_zero (fun i => by rw [he, h, sub_self]) hd,
    hc, eval_mul, eval_C, P]

/- ### Power and translation laws -/

/-- Power law. -/
theorem dir_pow (x : R) : K.dir x ^ p = 1 + K.L ^ p * K.P x := by
  have aux (z : R) : ∏ _ : ZMod p, (K.L * z + 1) = K.dir z ^ p := by
    simp [ZMod.card, dir, add_comm]
  simpa only [aux] using K.interpolation K.L (fun _ => 1) 1
    (fun j => by rw [aux, dir_e_pow]) x

private theorem translation (x y : R)
    (h : ∀ i, K.P (K.op x (K.e i)) = y) (z : R) :
    K.P (K.op x z) = y + K.dir x ^ p * K.P z := by
  have aux (w : R) :
      ∏ i, (K.dir x * w + (x - K.e i)) = K.P (K.op x w) := by
    rw [P_eq, op]
    simp only [← add_sub_assoc, add_comm x]
  simpa only [aux] using K.interpolation (K.dir x) (fun i => x - K.e i) y
    (fun i => by rw [aux, h]) z

@[simp] theorem P_op_e (x : R) (i : ZMod p) : K.P (K.op x (K.e i)) = K.P x := by
  rw [op_comm, K.translation _ 0 (fun j => by rw [← e_add, P_e]),
    dir_e_pow, one_mul, zero_add]

/-- Translation law. -/
theorem P_op (x y : R) : K.P (K.op x y) = K.P x + K.dir x ^ p * K.P y :=
  K.translation x _ (K.P_op_e x) y

theorem isUnit_dir_iff (x : R) : IsUnit (K.dir x) ↔ IsUnit (1 + K.L ^ p * K.P x) := by
  rw [← dir_pow, isUnit_pow_iff (NeZero.ne p)]

theorem isUnit_dir {x : R} (hx : K.P x = 0) : IsUnit (K.dir x) := by
  rw [isUnit_dir_iff, hx, mul_zero, add_zero]
  exact isUnit_one

theorem fiber {x y : R} (hx : IsUnit (K.dir x)) (h : K.P x = K.P y) :
    ∃ z, K.P z = 0 ∧ K.op x z = y := by
  obtain ⟨z, rfl⟩ := K.op_surjective hx y
  refine ⟨z, (hx.pow p).mul_left_cancel ?_, rfl⟩
  rw [mul_zero, ← add_right_inj (K.P x), ← P_op, add_zero, ← h]

theorem fiber_field {F : Type*} [Field F] (k : Kummer p F) {x y : F}
    (h : k.P x = k.P y) : ∃ i, k.op x (k.e i) = y := by
  by_cases hx : k.dir x = 0
  · have hy : k.dir y = 0 := by
      apply (pow_eq_zero_iff (NeZero.ne p)).mp
      rw [dir_pow, ← h, ← dir_pow, hx, zero_pow (NeZero.ne p)]
    refine ⟨0, ?_⟩
    rw [e_zero, op_zero]
    calc
      x = k.op x y := by rw [op, hx, zero_mul, add_zero]
      _ = y := by rw [op_comm, op, hy, zero_mul, add_zero]
  · obtain ⟨z, hz, hz'⟩ := k.fiber (isUnit_iff_ne_zero.mpr hx) h
    obtain ⟨i, rfl⟩ := (k.P_eq_zero_iff z).mp hz
    exact ⟨i, hz'⟩

/- ### Idempotents and transitions -/

theorem dvd_P (x : R) : x * (x - 1) ∣ K.P x := by
  have h : IsCoprime x (x - 1) := ⟨1, -1, by ring⟩
  apply h.mul_dvd
  · have : x - 0 ∣ K.P x - K.P 0 := sub_dvd_eval_sub x 0 _
    simpa using this
  · have : x - 1 ∣ K.P x - K.P 1 := sub_dvd_eval_sub x 1 _
    simpa using this

theorem P_idem {d : R} (hd : IsIdempotentElem d) : K.P d = 0 := by
  simpa [mul_sub, hd.eq] using K.dvd_P d

omit [Fact p.Prime] in
theorem op_mul_idem {d : R} (hd : IsIdempotentElem d) (x y : R) :
    K.op x y * d = K.op (x * d) (y * d) := by
  unfold op dir
  linear_combination - K.L * x * y * hd.eq

omit [Fact p.Prime] in
theorem isUnit_dir_mul_idem {d x : R} (hd : IsIdempotentElem d)
    (hx : IsUnit (K.dir x)) : IsUnit (K.dir (x * d)) := by
  have : K.dir x = K.dir (x * d) * K.dir (x * (1 - d)) := by
    unfold dir
    linear_combination K.L ^ 2 * x ^ 2 * hd.eq
  exact (IsUnit.mul_iff.mp (this ▸ hx)).1

/-- Alter `d` to have invertible direction, using the difference of $p$th powers. -/
private theorem isUnit_dir_sub {d r : R} (hr : r ^ p = K.P d) :
    IsUnit (K.dir (d - r)) := by
  have := sub_dvd_pow_sub_pow (K.dir d) (K.L * r) p
  rw [dir_pow, mul_pow, hr, add_sub_cancel_right] at this
  rwa [isUnit_iff_dvd_one, dir, mul_sub, ← add_sub_assoc]

/-- Interpolate between zero mod `y` and one mod `x` in the deformed group
whenever ordinary $p$th roots exist. First interpolate in the ring modulo
higher powers; then alter to get invertible direction.
-/
theorem transition {x y : R} (h : IsCoprime x y)
    (hs : Function.Surjective (fun z : R => z ^ p)) :
    ∃ u v, y ∣ u ∧ x ∣ v ∧ IsUnit (K.dir u) ∧ IsUnit (K.dir v) ∧ u = K.op 1 v := by
  obtain ⟨a, b, hab⟩ := h.pow (m := p) (n := p)
  let d := b * y ^ p
  have hyd : y ^ p ∣ d := dvd_mul_left ..
  have hxd : x ^ p ∣ d - 1 := by
    refine ⟨-a, ?_⟩
    unfold d
    linear_combination hab
  obtain ⟨c, hc⟩ := (mul_dvd_mul hyd hxd).trans (K.dvd_P d)
  obtain ⟨w, hw⟩ := hs c
  change w ^ p = c at hw
  let u := d - y * x * w
  have hu : IsUnit (K.dir u) := K.isUnit_dir_sub (by rw [mul_pow, mul_pow, hw, hc])
  have h1 : IsUnit (K.dir 1) := by simpa using K.isUnit_ζ
  obtain ⟨v, hv⟩ := K.op_surjective h1 u
  refine ⟨u, v, ?_, ?_, hu, ?_, hv.symm⟩
  · exact dvd_sub ((dvd_pow dvd_rfl (NeZero.ne p)).trans hyd)
      (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  · apply h1.dvd_mul_left.mp
    rw [← add_sub_cancel_left 1 (K.dir 1 * v), ← op, hv,
      show u - 1 = d - 1 - y * x * w from sub_right_comm ..]
    exact dvd_sub ((dvd_pow dvd_rfl (NeZero.ne p)).trans hxd)
      (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  · rw [← hv, dir_op] at hu
    exact (IsUnit.mul_iff.mp hu).2

end Kummer

end OAI.NumberTheory.Transcendence.Deep.PBC
end


-- === OAI.NumberTheory.Transcendence.Deep.PBC.AIC ===
section


/-
# Rings with all monic polynomials split

These arise in proper base change by taking the integral closure in an
algebraically closed field, then passing to the special fiber.

Second half: the binary-cover lemma (`IsAIC.decompose`). This is the key
to vanishing of higher étale mod-`p` cohomology on these affines. The transition construction
was inspired by the Stacks-project style approach to acyclicity.
-/



namespace OAI.NumberTheory.Transcendence.Deep

open Polynomial PBC

/-- Absolute integral closedness: every nonconstant monic polynomial has a root. -/
def IsAIC (R : Type*) [CommRing R] : Prop :=
  ∀ p : R[X], p.Monic → p.natDegree ≠ 0 → ∃ x : R, p.eval x = 0

namespace IsAIC

variable {R S : Type*} [CommRing R] [CommRing S]

variable (h : IsAIC R)

section
include h

private theorem root_of_lifts {f : R →+* S} {p : S[X]} (hl : p ∈ lifts f)
    (hm : p.Monic) (hd : p.natDegree ≠ 0) : ∃ x : S, p.eval x = 0 := by
  obtain ⟨q, rfl, hqd, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  obtain ⟨x, hx⟩ := h q hqm (hqd.trans_ne hd)
  exact ⟨f x, by rw [eval_map_apply, hx, map_zero]⟩

theorem of_surjective (f : R →+* S) (hf : Function.Surjective f) : IsAIC S :=
  fun p => h.root_of_lifts (f := f) (map_surjective f hf p)

theorem localization (M : Submonoid R) (A : Type*) [CommRing A]
    [Algebra R A] [IsLocalization M A] : IsAIC A := by
  intro p hm hd
  have hl := IsLocalization.scaleRoots_commonDenom_mem_lifts M p (by simp [hm.leadingCoeff])
  obtain ⟨x, hx⟩ := h.root_of_lifts hl ((monic_scaleRoots_iff _).mpr hm)
    ((natDegree_scaleRoots ..).trans_ne hd)
  have hu := IsLocalization.map_units A (IsLocalization.commonDenom M p.support p.coeff)
  obtain ⟨y, rfl⟩ := hu.dvd (a := x)
  exact ⟨y, (hu.pow p.natDegree).mul_left_cancel (by rw [← scaleRoots_eval_mul, hx, mul_zero])⟩

theorem eval_surjective {q : R[X]} (hm : q.Monic) (hd : q.natDegree ≠ 0) :
    Function.Surjective (fun x => q.eval x) := by
  intro y
  have hd' := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
  simpa [sub_eq_zero] using h (q - C y) (hm.sub_of_left (degree_C_le.trans_lt hd'))
    (natDegree_sub_C.trans_ne hd)

theorem pow_surjective {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (fun x : R => x ^ n) := by
  intro y
  nontriviality R
  simpa using h.eval_surjective (monic_X_pow n) ((natDegree_X_pow ..).trans_ne hn) y

theorem exists_kummer (p : ℕ) [Fact p.Prime] : Nonempty (Kummer p R) := by
  cases subsingleton_or_nontrivial R
  · exact ⟨⟨0, Subsingleton.elim ..⟩⟩
  · obtain ⟨ζ, hζ⟩ := h _ (cyclotomic.monic p R) (natDegree_pos_iff_degree_pos.mpr
      (degree_cyclotomic_pos p R (NeZero.pos p))).ne'
    exact ⟨⟨ζ, by simpa [cyclotomic_prime, eval_finsetSum] using hζ⟩⟩

theorem kummer_surjective {p : ℕ} [Fact p.Prime] (K : Kummer p R) :
    Function.Surjective K.P := by
  intro y
  nontriviality R
  exact h.eval_surjective K.monic (K.natDegree_poly.trans_ne (NeZero.ne p)) y

theorem monic_induction (P : R[X] → Prop) (one : P 1)
    (mul : ∀ x q, q.Monic → P q → P ((X - C x) * q))
    (p : R[X]) (hp : p.Monic) : P p := by
  induction hd : p.natDegree generalizing p with
  | zero => rwa [eq_one_of_monic_natDegree_zero hp hd]
  | succ n ih =>
    cases subsingleton_or_nontrivial R
    · rwa [Subsingleton.elim p 1]
    obtain ⟨x, hx⟩ := h p hp (hd.trans_ne n.succ_ne_zero)
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hx
    have hq := (monic_X_sub_C x).of_mul_monic_left hp
    rw [(monic_X_sub_C x).natDegree_mul hq, natDegree_X_sub_C] at hd
    exact mul x q hq (ih q hq (by omega))

theorem splits {p : R[X]} (hp : p.Monic) : p.Splits :=
  h.monic_induction Splits Splits.one (fun x _ _ => (Splits.X_sub_C x).mul) p hp

/-- Hensel lifting at any prime, without simplicity. -/
theorem lift_root {I : Ideal R} (hI : I.IsPrime) {p : R[X]} (hp : p.Monic) (x : R) :
    p.eval x ∈ I → ∃ y, p.eval y = 0 ∧ y - x ∈ I := by
  refine h.monic_induction (fun q => q.eval x ∈ I → ∃ y, q.eval y = 0 ∧ y - x ∈ I)
    ?_ ?_ p hp
  · simp [hI.one_notMem]
  · intro y q _ ih
    rw [eval_mul, eval_sub, eval_X, eval_C]
    intro hx
    rcases hI.mem_or_mem hx with hy | hq
    · exact ⟨y, by simp, neg_sub x y ▸ I.neg_mem hy⟩
    · obtain ⟨z, hz, hz'⟩ := ih hq
      exact ⟨z, by simp [hz], hz'⟩

theorem henselianLocalRing [IsLocalRing R] : HenselianLocalRing R where
  is_henselian _ hp x hx _ := h.lift_root inferInstance hp x hx

end

theorem iff_isAlgClosed (F : Type*) [Field F] : IsAIC F ↔ IsAlgClosed F :=
  ⟨fun hf => IsAlgClosed.of_exists_root F (fun p hm hi => hf p hm hi.natDegree_pos.ne'),
   fun _ p _ hd => IsAlgClosed.exists_root p
     (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)).ne'⟩

theorem residueField [IsLocalRing R] (h : IsAIC R) :
    IsAlgClosed (IsLocalRing.ResidueField R) :=
  (iff_isAlgClosed _).mp <| h.of_surjective _ IsLocalRing.residue_surjective

theorem of_isIntegrallyClosedIn [Algebra R S] [IsIntegrallyClosedIn R S]
    (hS : IsAIC S) : IsAIC R := by
  intro p hm hd
  nontriviality R
  have hinj := IsIntegralClosure.algebraMap_injective R R S
  have : Nontrivial S := hinj.nontrivial
  obtain ⟨x, hx⟩ := hS _ (hm.map (algebraMap R S)) ((hm.natDegree_map _).trans_ne hd)
  have : IsIntegral R x := ⟨p, hm, (eval_map_algebraMap p x).symm.trans hx⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral this
  exact ⟨y, hinj (by rw [map_zero, ← eval_map_apply]; exact hx)⟩

end IsAIC

namespace PBC

/- ## Locally constant functions and Kummer kernel -/

variable {R A B D : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing D]

/-- Mayer-Vietoris decomposition of locally constant functions. -/
def Decomposable (p : ℕ) (f : A →+* D) (g : B →+* D) : Prop :=
  ∀ h : LocallyConstant (PrimeSpectrum D) (ZMod p),
    ∃ a : LocallyConstant (PrimeSpectrum A) (ZMod p),
      ∃ b : LocallyConstant (PrimeSpectrum B) (ZMod p),
        ∀ P, h P = a (PrimeSpectrum.comap f P) + b (PrimeSpectrum.comap g P)

variable {p : ℕ} [Fact p.Prime]

namespace Kummer

/-- A kernel element defines a locally constant function by reduction at primes. -/
theorem exists_lc (K : Kummer p R) {x : R} (hx : K.P x = 0) :
    ∃ h : LocallyConstant (PrimeSpectrum R) (ZMod p),
      ∀ Q, x - K.e (h Q) ∈ Q.asIdeal := by
  let q (Q : PrimeSpectrum R) := Ideal.Quotient.mk Q.asIdeal
  have (Q : PrimeSpectrum R) : ∃ i, q Q x = (K.map (q Q)).e i := by
    apply ((K.map (q Q)).P_eq_zero_iff _).mp
    rw [← map_P, hx, map_zero]
  choose h hh using this
  have spec Q i : h Q = i ↔ x - K.e i ∈ Q.asIdeal := by
    rw [← Ideal.Quotient.eq]
    change h Q = i ↔ q Q x = q Q (K.e i)
    rw [hh, map_e, (K.map _).e_injective.eq_iff]
  refine ⟨⟨h, ?_⟩, fun Q => (spec Q _).mp rfl⟩
  intro s
  have : (h ⁻¹' s)ᶜ = ⋃ i ∈ sᶜ, PrimeSpectrum.zeroLocus {x - K.e i} := by
    ext Q
    simp [PrimeSpectrum.mem_zeroLocus, ← spec Q]
  rw [← isClosed_compl_iff, this]
  exact (Set.toFinite _).isClosed_biUnion (fun _ _ => PrimeSpectrum.isClosed_zeroLocus _)

omit [Fact p.Prime] in
private theorem map_mem (f : A →+* D) {K : Kummer p A} {k : Kummer p D} (hf : K.map f = k)
    (Q : PrimeSpectrum D) {x : A} {i : ZMod p}
    (hx : x - K.e i ∈ (PrimeSpectrum.comap f Q).asIdeal) :
    Ideal.Quotient.mk Q.asIdeal (f x) = (k.map (Ideal.Quotient.mk Q.asIdeal)).e i := by
  rw [← map_e, Ideal.Quotient.eq, ← hf, ← map_e, ← map_sub]
  exact hx

private theorem lc_sum {X : Type*} [TopologicalSpace X] (x : X)
    (a : ZMod p → LocallyConstant X (ZMod p)) : (∑ i, a i) x = ∑ i, (a i) x :=
  map_sum (LocallyConstant.evalRingHom x) a Finset.univ

/-- To get decomposition it suffices to write any idempotent as deformed sum
of kernel elements. -/
theorem decomposable (f : A →+* D) (g : B →+* D)
    (Ka : Kummer p A) (Kb : Kummer p B) (K : Kummer p D)
    (ha : Ka.map f = K) (hb : Kb.map g = K)
    (split : ∀ d : D, IsIdempotentElem d →
      ∃ x y, Ka.P x = 0 ∧ Kb.P y = 0 ∧ d = K.op (f x) (g y)) :
    Decomposable p f g := by
  intro h
  have hsplit (i : ZMod p) :
      ∃ (a : LocallyConstant (PrimeSpectrum A) (ZMod p))
        (b : LocallyConstant (PrimeSpectrum B) (ZMod p)), ∀ Q,
        a (PrimeSpectrum.comap f Q) + b (PrimeSpectrum.comap g Q) =
          if h Q = i then 1 else 0 := by
    obtain ⟨d, hd, hd'⟩ := PrimeSpectrum.isClopen_iff.mp (h.isLocallyConstant.isClopen_fiber i)
    obtain ⟨x, y, hx, hy, hxy⟩ := split d hd
    obtain ⟨a, ha'⟩ := Ka.exists_lc hx
    obtain ⟨b, hb'⟩ := Kb.exists_lc hy
    refine ⟨a, b, fun Q => (K.map (Ideal.Quotient.mk Q.asIdeal)).e_injective ?_⟩
    rw [e_add, ← map_mem f ha Q (ha' _), ← map_mem g hb Q (hb' _), ← map_op, ← hxy]
    have : h Q = i ↔ Ideal.Quotient.mk Q.asIdeal d ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem, ← PrimeSpectrum.mem_basicOpen]
      exact Set.ext_iff.mp hd' Q
    split
    · rw [e_one]
      exact (IsIdempotentElem.iff_eq_zero_or_one.mp (hd.map _)).resolve_left (this.mp ‹_›)
    · rw [e_zero]
      exact not_not.mp (this.not.mp ‹_›)
  choose a b hab using hsplit
  refine ⟨∑ i, i • a i, ∑ i, i • b i, ?_⟩
  intro Q
  rw [lc_sum, lc_sum, ← Finset.sum_add_distrib]
  simp [LocallyConstant.smul_apply, ← mul_add, hab, mul_ite]

end Kummer

/- ## The binary lemma -/

open IsLocalization

namespace Kummer

omit [Fact p.Prime] in
/-- Given an idempotent after localization, we can extend `u*d` provided `u` clears
denominators, preserving invertibility of direction. -/
private theorem clearing [Algebra R D] (y : R) [Away y D]
    (K : Kummer p R) {d : D} (hd : IsIdempotentElem d) :
    ∃ n : ℕ, ∀ u : R, y ^ n ∣ u → IsUnit (K.dir u) →
      ∃ a : R, algebraMap R D a = algebraMap R D u * d ∧ IsUnit (K.dir a) := by
  obtain ⟨n, t, ht⟩ := Away.surj y d
  refine ⟨n + 1, ?_⟩
  rintro u ⟨v, hv⟩ hu
  let a := t * v * y
  have ha : algebraMap R D a = algebraMap R D u * d := by
    simp only [a, hv, pow_succ, map_mul, map_pow, ← ht]
    ring
  refine ⟨a, ha, ?_⟩
  have : IsUnit (algebraMap R D (K.dir a)) := by
    rw [map_dir, ha]
    exact isUnit_dir_mul_idem _ hd (K.map_dir (algebraMap R D) u ▸ hu.map (algebraMap R D))
  obtain ⟨k, hk⟩ := (Away.algebraMap_isUnit_iff y).mp this
  have hcop : IsCoprime (K.dir a) y :=
    ⟨1, - (K.L * (t * v)), by unfold a dir; ring⟩
  exact hcop.pow_right.isUnit_of_dvd hk

omit [Fact p.Prime] in
private theorem clearing_map (K : Kummer p R) (y : R) (T : Type*) [CommRing T]
    [Algebra R T] [Algebra R D] [Algebra T D] [IsScalarTower R T D]
    [Away (algebraMap R T y) D] {d : D} (hd : IsIdempotentElem d) :
    ∃ n : ℕ, ∀ u : R, y ^ n ∣ u → IsUnit (K.dir u) →
      ∃ a : T, algebraMap T D a = algebraMap R D u * d ∧
        IsUnit ((K.map (algebraMap R T)).dir a) := by
  obtain ⟨n, hn⟩ := (K.map (algebraMap R T)).clearing (algebraMap R T y) hd
  refine ⟨n, fun u hu hu' => ?_⟩
  rw [IsScalarTower.algebraMap_apply R T D]
  apply hn
  · rw [← map_pow]
    exact map_dvd _ hu
  · rw [← map_dir]
    exact hu'.map _

end Kummer

variable [Algebra R A] [Algebra R B] [Algebra R D]
  [Algebra A D] [Algebra B D] [IsScalarTower R A D] [IsScalarTower R B D]

private theorem glue_aux (x : R) [Away x A] [Away (algebraMap R B x) D]
    {a : A} {b : B} (hab : algebraMap A D a = algebraMap B D b) :
    ∃ (n : ℕ) (r : R), algebraMap R A r = algebraMap R A (x ^ n) * a ∧
      algebraMap R B r = algebraMap R B (x ^ n) * b := by
  obtain ⟨m, s, hs⟩ := Away.surj x a
  rw [mul_comm, ← map_pow] at hs
  have heq : algebraMap B D (algebraMap R B s) =
      algebraMap B D (algebraMap R B (x ^ m) * b) := by
    rw [map_mul, ← hab, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply R A D s,
      IsScalarTower.algebraMap_apply R A D (x ^ m), ← map_mul, hs]
  obtain ⟨k, hk⟩ := Away.exists_of_eq (algebraMap R B x) heq
  refine ⟨k + m, x ^ k * s, ?_, ?_⟩
  · rw [map_mul, pow_add, map_mul, mul_assoc, hs]
  · rw [map_mul, pow_add, map_mul, map_pow, mul_assoc, hk]

variable {x y : R} [Away x A] [Away y B]
  [Away (algebraMap R A y) D] [Away (algebraMap R B x) D]

private theorem glue (hxy : IsCoprime x y) {a : A} {b : B}
    (hab : algebraMap A D a = algebraMap B D b) :
    ∃ r : R, algebraMap R A r = a ∧ algebraMap R B r = b := by
  obtain ⟨m, r, hra, hrb⟩ := glue_aux x hab
  obtain ⟨n, s, hsb, hsa⟩ := glue_aux y hab.symm
  obtain ⟨u, v, huv⟩ := hxy.pow (m := m) (n := n)
  refine ⟨u * r + v * s, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, hra, hsa]
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← map_mul, ← map_mul, ← map_add,
      huv, map_one, one_mul]
  · rw [map_add, map_mul, map_mul, hrb, hsb]
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← map_mul, ← map_mul, ← map_add,
      huv, map_one, one_mul]

variable (p A B D)

open Kummer in
/-- Binary-cover lemma: over an AIC ring, locally constant mod-`p` functions on
the overlap in a two-element principal cover always split as a sum. -/
theorem _root_.OAI.NumberTheory.Transcendence.Deep.IsAIC.decompose
    (h : IsAIC R) (hxy : IsCoprime x y) :
    Decomposable p (algebraMap A D) (algebraMap B D) := by
  obtain ⟨K⟩ := h.exists_kummer p
  let Ka := K.map (algebraMap R A)
  let Kb := K.map (algebraMap R B)
  let k := K.map (algebraMap R D)
  have ha : Ka.map (algebraMap A D) = k :=
    Kummer.ext (IsScalarTower.algebraMap_apply R A D K.ζ).symm
  have hb : Kb.map (algebraMap B D) = k :=
    Kummer.ext (IsScalarTower.algebraMap_apply R B D K.ζ).symm
  refine decomposable _ _ Ka Kb k ha hb ?_
  intro d hd
  -- Using transitions that clear denominators, arrange
  -- a = b ⋆ d on the overlap, with a, b both deformed units.
  obtain ⟨n, hn⟩ := K.clearing_map y A hd
  obtain ⟨m, hm⟩ := K.clearing_map x B hd
  obtain ⟨u, v, hu, hv, hu', hv', huv⟩ :=
    K.transition (hxy.pow (m := m) (n := n)) (h.pow_surjective (NeZero.ne p))
  obtain ⟨a, ha₁, ha₂⟩ := hn u hu hu'
  obtain ⟨b, hb₁, hb₂⟩ := hm v hv hv'
  have hab : algebraMap A D a = k.op (algebraMap B D b) d := by
    rw [ha₁, hb₁, huv, map_op, op_mul_idem _ hd, map_one, one_mul, op_comm]
  -- Hence P(a) and P(b) glue; extract a deformed root globally.
  have heq : algebraMap A D (Ka.P a) = algebraMap B D (Kb.P b) := by
    rw [map_P, map_P, ha, hb, hab, P_op, k.P_idem hd, mul_zero, add_zero]
  obtain ⟨r, hra, hrb⟩ := glue hxy heq
  obtain ⟨z, rfl⟩ := h.kummer_surjective K r
  have hza : Ka.P (algebraMap R A z) = Ka.P a :=
    (K.map_P _ z).symm.trans hra
  have hzb : Kb.P (algebraMap R B z) = Kb.P b :=
    (K.map_P _ z).symm.trans hrb
  have hz : IsUnit (Ka.dir (algebraMap R A z)) := by
    rw [isUnit_dir_iff, hza, ← isUnit_dir_iff]
    exact ha₂
  -- Dividing against z produces the desired decomposition.
  obtain ⟨s, hs, hsa⟩ := Ka.fiber hz hza
  obtain ⟨t, ht, htb⟩ := Kb.fiber hb₂ hzb.symm
  have hb' : IsUnit (k.dir (algebraMap B D b)) := by
    rw [← hb, ← map_dir]
    exact hb₂.map _
  refine ⟨s, t, hs, ht, ?_⟩
  rw [op_comm]
  apply k.cancel hb'
  rw [← hab, ← op_assoc, ← hsa, map_op, ha]
  congr 1
  rw [← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply R B D, ← htb, map_op, hb]

end PBC

end OAI.NumberTheory.Transcendence.Deep
end


-- === OAI.NumberTheory.Transcendence.Fields.Automorphism ===
section


/- # Homogeneity of algebraically closed fields

Main results:

* `exists_algHom_tb` and `exists_equiv_tb`: prescribe images on a transcendence basis.
* `exists_extend`: extend a homomorphism from a small subfield to a field automorphism.
* `fixed_iff`: fixed elements under all automorphisms, in characteristic zero.
-/


open Function Set IntermediateField Cardinal

universe u v

namespace OAI.NumberTheory.Transcendence.Fields

variable {F : Type*} {E : Type u} {D : Type v} [Field F] [Field E] [Field D]
  [Algebra F E] [Algebra F D]
  {I : Type*} {a : I → E} {b : I → D}
  {K : IntermediateField F E}

theorem exists_adjoin_equiv (ha : AlgebraicIndependent F a)
    (hb : AlgebraicIndependent F b) :
    ∃ e : adjoin F (range a) ≃ₐ[F] adjoin F (range b),
      ∀ i, (e ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ : D) = b i := by
  refine ⟨ha.aevalEquivField.symm.trans hb.aevalEquivField, fun i => ?_⟩
  let p : MvPolynomial I F := MvPolynomial.X i
  have h : ha.aevalEquivField (algebraMap _ _ p) =
      ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ :=
    Subtype.ext (by rw [ha.aevalEquivField_algebraMap_apply_coe]; exact MvPolynomial.aeval_X ..)
  rw [← h, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    hb.aevalEquivField_algebraMap_apply_coe]
  exact MvPolynomial.aeval_X ..

theorem exists_algHom_tb [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : AlgebraicIndependent F b) :
    ∃ f : E →ₐ[F] D, ∀ i, f (a i) = b i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha.1 hb
  have := ha.isAlgebraic_field
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := E)
    ((adjoin F (range b)).val.comp e.toAlgHom)
  refine ⟨f, fun i => ?_⟩
  have h := DFunLike.congr_fun hf ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩
  exact h.trans (he i)

theorem exists_equiv_tb [IsAlgClosed E] [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : IsTranscendenceBasis F b) :
    ∃ e : E ≃ₐ[F] D, ∀ i, e (a i) = b i := by
  obtain ⟨f, hf⟩ := exists_algHom_tb ha hb.1
  have : IsAlgClosed f.fieldRange := isAlgClosed_transfer f.equivFieldRange.toRingEquiv
  have hr : adjoin F (range b) ≤ f.fieldRange :=
    adjoin_le_iff.mpr (range_subset_iff.mpr fun i => ⟨_, hf i⟩)
  replace hr := acl_mono hr
  rw [(tb_iff.mp hb).2, acl_eq_self] at hr
  have hs : Surjective f := fun y => hr (show y ∈ (⊤ : IntermediateField F D) from trivial)
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective, hs⟩, hf⟩

theorem equiv_trdeg [IsAlgClosed E] [IsAlgClosed D]
    (h : Cardinal.lift.{v} (Algebra.trdeg F E) = Cardinal.lift.{u} (Algebra.trdeg F D)) :
    Nonempty (E ≃ₐ[F] D) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F D
  rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp h
  obtain ⟨f, _⟩ := exists_equiv_tb hs ((isTranscendenceBasis_equiv e).mpr ht)
  exact ⟨f⟩

theorem algHom_trdeg [IsAlgClosed D]
    (h : Cardinal.lift.{v} (Algebra.trdeg F E) ≤ Cardinal.lift.{u} (Algebra.trdeg F D)) :
    Nonempty (E →ₐ[F] D) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F D
  rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp h
  obtain ⟨f, _⟩ := exists_algHom_tb hs (ht.1.comp e e.injective)
  exact ⟨f⟩

private theorem cancel_small {x y z t : Cardinal.{u}} (h₁ : x + y = t) (h₂ : x + z = t)
    (h : x < ℵ₀ ∨ x < t) : y = z := by
  rcases lt_or_ge x ℵ₀ with hf | hi
  · rw [add_comm] at h₁ h₂
    exact (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₁.trans h₂.symm).le).antisymm
      (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₂.trans h₁.symm).le)
  have hx := h.resolve_left hi.not_gt
  have hi' := hi.trans hx.le
  have eq {w : Cardinal} (hw : x + w = t) : w = t :=
    (le_add_self.trans_eq hw).antisymm (not_lt.mp fun hw' =>
      (add_lt_of_lt hi' hx hw').ne hw)
  exact (eq h₁).trans (eq h₂).symm

variable [IsAlgClosed E]

theorem exists_extend_equiv {B : Type u} [Field B] [Algebra F B] [IsAlgClosed B]
    (f : K →ₐ[F] B)
    (h : Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E)
    (he : Algebra.trdeg F E = Algebra.trdeg F B) :
    ∃ σ : E ≃ₐ[F] B, ∀ x : K, σ x = f x := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower F K B := .of_algebraMap_eq (fun x => (f.commutes x).symm)
  have hd : Algebra.trdeg K E = Algebra.trdeg K B :=
    cancel_small (trdeg_add_eq F K) ((trdeg_add_eq F K).trans he.symm) h
  obtain ⟨e⟩ : Nonempty (E ≃ₐ[K] B) := equiv_trdeg (by simpa)
  exact ⟨e.restrictScalars F, fun x => e.commutes x⟩

/-- Extend an embedding from an intermediate field of small transcendence degree
to an automorphism. -/
theorem exists_extend (f : K →ₐ[F] E)
    (h : Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E) :
    ∃ σ : E ≃ₐ[F] E, ∀ x : K, σ x = f x :=
  exists_extend_equiv f h rfl

theorem exists_extend_adjoin {s : Set E} (h : s.Finite) (f : adjoin F s →ₐ[F] E) :
    ∃ σ : E ≃ₐ[F] E, ∀ x : adjoin F s, σ x = f x := by
  apply exists_extend f
  left
  rw [trdeg_adjoin_eq_cRk]
  exact (Matroid.cRk_le_cardinalMk _ _).trans_lt (mk_lt_aleph0_iff.mpr h.to_subtype)

theorem exists_auto_ai [Finite I] {a' : I → E}
    (ha : AlgebraicIndependent F a) (ha' : AlgebraicIndependent F a') :
    ∃ σ : E ≃ₐ[F] E, ∀ i, σ (a i) = a' i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha ha'
  obtain ⟨σ, hσ⟩ := exists_extend_adjoin (finite_range a)
    ((adjoin F (range a')).val.comp e.toAlgHom)
  exact ⟨σ, fun i => (hσ ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩).trans (he i)⟩

theorem exists_auto_transcendental {x y : E} (hx : Transcendental F x)
    (hy : Transcendental F y) :
    ∃ σ : E ≃ₐ[F] E, σ x = y := by
  obtain ⟨σ, hσ⟩ := exists_auto_ai (algebraicIndependent_iff_transcendental.mpr hx)
    (algebraicIndependent_iff_transcendental.mpr hy)
  exact ⟨σ, hσ 0⟩

variable (F)

theorem fixed_iff [CharZero F] (x : E) :
    (∀ σ : E ≃ₐ[F] E, σ x = x) ↔ x ∈ (⊥ : IntermediateField F E) := by
  refine ⟨fun h => ?_, ?_⟩
  · have ha : IsAlgebraic F x := by
      by_contra hx
      have hy : Transcendental F (x + 1) :=
        fun h' => hx (by simpa using h'.sub isAlgebraic_one)
      obtain ⟨σ, hσ⟩ := exists_auto_transcendental hx hy
      have := hσ.symm.trans (h σ)
      simp at this
    have huniq (f : F⟮x⟯ →ₐ[F] E) : f = F⟮x⟯.val := by
      obtain ⟨σ, hσ⟩ := exists_extend_adjoin (finite_singleton x) f
      apply adjoin_algHom_ext
      intro y hy
      obtain rfl : y = x := hy
      exact (hσ ⟨y, mem_adjoin_simple_self _ _⟩).symm.trans (h σ)
    have : Unique (F⟮x⟯ →ₐ[F] E) := ⟨⟨_⟩, huniq⟩
    have he : F⟮x⟯ = ⊥ := by
      rw [← IntermediateField.finrank_eq_one_iff, adjoin.finrank ha.isIntegral,
        ← card_algHom_adjoin_integral (K := E) F ha.isIntegral
          (minpoly.irreducible ha.isIntegral).separable (IsAlgClosed.splits _)]
      exact Nat.card_unique
    exact he ▸ mem_adjoin_simple_self F x
  · rintro ⟨y, rfl⟩ σ
    exact σ.commutes y

variable {F}

theorem fixed_iff_mem [CharZero E] (K : IntermediateField F E) (x : E) :
    (∀ σ : E ≃ₐ[K] E, σ x = x) ↔ x ∈ K := by
  rw [fixed_iff]
  exact ⟨fun ⟨y,hy⟩ => hy ▸ y.2, fun h => ⟨⟨x,h⟩,rfl⟩⟩

theorem exists_auto_eqOn (f : E →ₐ[F] E) {s : Set E} (h : s.Finite) :
    ∃ σ : E ≃ₐ[F] E, EqOn σ f s := by
  obtain ⟨σ, hσ⟩ := exists_extend_adjoin h (f.comp (adjoin F s).val)
  exact ⟨σ, fun _ hx => hσ ⟨_, subset_adjoin _ _ hx⟩⟩

theorem isAlgebraic_of_countable_orbit [Uncountable E] (x : E)
    (h : (range fun σ : E ≃ₐ[F] E => σ x).Countable) :
    IsAlgebraic F x := by
  by_contra hx
  let s := range fun σ : E ≃ₐ[F] E => σ x
  have hcover : Set.univ ⊆ s ∪ ((· - x) '' s) := by
    intro y _
    by_cases hy : IsAlgebraic F y
    · right
      exact ⟨y + x, exists_auto_transcendental hx
        (fun ha => hx (by simpa using ha.sub hy)), add_sub_cancel_right ..⟩
    · left
      exact exists_auto_transcendental hx hy
  exact not_countable_univ ((h.union (h.image _)).mono hcover)

end OAI.NumberTheory.Transcendence.Fields
end


-- === OAI.NumberTheory.Transcendence.Arith.Scale.Quotient ===
section


/-
# The sequence field quotient

Existence of scales. Both the full sequence field and
the variant of the small parameter field allowing varying number fields
are algebraically closed, by analogous arguments bounding roots.
-/


namespace OAI.NumberTheory.Transcendence

open Deep Polynomial

private lemma aic_of_spec {ι R K : Type*} [CommRing R] [Field K] [IsAlgClosed K]
    (f : ι → R →+* K) (hext : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (hlift : ∀ (p : Polynomial R), p.Monic → ∀ x : ι → K,
      (∀ i, (p.map (f i)).IsRoot (x i)) → ∃ a, ∀ i, f i a = x i) :
    IsAIC R := by
  intro p hp hd
  choose x hx using fun i ↦ (IsAIC.iff_isAlgClosed K).mpr inferInstance _
    (hp.map (f i)) ((hp.natDegree_map _).trans_ne hd)
  obtain ⟨a, ha⟩ := hlift p hp x hx
  exact ⟨a, hext _ _ (fun i ↦ by rw [map_zero, ← eval_map_apply, ha]; exact hx i)⟩

namespace ExpScale

variable {ι : Type*} (s : ExpScale ι)

private lemma portableAIC : IsAIC s.portableAlg :=
  aic_of_spec (fun i ↦ (s.portableSpec i).toRingHom)
    (fun _ _ h ↦ s.portableSpec_ext h)
    (fun _ hp x hx ↦ ⟨⟨x, s.portable_root hp hx⟩, fun _ ↦ rfl⟩)

end ExpScale

instance (σ : Arith.Scale) : IsAlgClosed σ.S' :=
  (IsAIC.iff_isAlgClosed _).mp
    (σ.s.portableAIC.of_surjective σ.portableResidue.toRingHom σ.portable_surjective)

namespace ExpScale

variable {ι : Type*} (s : ExpScale ι)

lemma mild_root {p : Polynomial s.mildRing} (hp : p.Monic) {x : ι → ℂ}
    (h : ∀ i, (p.map (s.mildSpec i).toRingHom).IsRoot (x i)) :
    s.Mild x := by
  have := p.finite_range_coeff.to_subtype
  let := Fintype.ofFinite (Set.range p.coeff)
  let c (i) (a : Set.range p.coeff) := s.mildSpec i a
  have hc : s.Mild c := mild_pi.mpr fun _ ↦ s.mildSpec_mild _
  refine hc.mono (.of_bound 2 (.of_forall fun i ↦ ?_))
  refine Arith.norm_root_le (hp.map _ |>.ne_zero) (h i) (fun j ↦ ?_)
  rw [coeff_map, (hp.map _).leadingCoeff, norm_one, mul_one]
  exact norm_le_pi_norm (c i) ⟨_, Set.mem_range_self j⟩

private lemma mildAIC : IsAIC s.mildRing :=
  aic_of_spec (fun i ↦ (s.mildSpec i).toRingHom) (fun _ _ h ↦ s.mildSpec_ext h)
    (fun _ hp x hx ↦ ⟨⟨x, s.mild_root hp hx⟩, fun _ ↦ rfl⟩)

private def tinyIdeal : Ideal s.mildRing where
  carrier := {x | s.Tiny x.val}
  zero_mem' := s.tiny_zero
  add_mem' := Tiny.add
  smul_mem' x _ hy := (s.mildSpec_mild x).mul_tiny hy

private lemma tinyIdeal_maximal : s.tinyIdeal.IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨mt (s.tiny_const (1 : ℂ)).mp one_ne_zero, ?_⟩
  intro J x h hx hx'
  obtain ⟨hne, hmi⟩ := s.not_tiny_iff_inv.mp (show ¬s.Tiny x.val from hx)
  let y : s.mildRing := ⟨_, hmi⟩
  have hxy : 1 - y * x ∈ s.tinyIdeal :=
    s.tiny_zero.congr' (hne.mono fun i hi ↦ by
      change 0 = 1 - (x.val i)⁻¹ * x.val i
      simp [hi])
  exact (J.sub_mem_iff_left (J.mul_mem_left _ hx')).mp (h hxy)

open Cardinal

private lemma trdeg {K : Type} [Field K] [IsAlgClosed K] [Algebra qbar K]
    (hc : #K = 𝔠) : Algebra.trdeg qbar K = 𝔠 := by
  have hq : #↥qbar ≤ ℵ₀ := by
    simpa only [Cardinal.mkRat, max_self] using Algebra.IsAlgebraic.cardinalMk_le_max ℚ qbar
  obtain ⟨_, h⟩ := exists_isTranscendenceBasis qbar K
  rw [← h.cardinalMk_eq_trdeg,
    ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ h hq
      (hc.symm ▸ aleph0_lt_continuum), hc]

private lemma exists_residue (s : ExpScale ℕ) :
    ∃ f : s.mildRing →ₐ[qbar] ℂ, Function.Surjective f ∧
      ∀ x, f x = 0 ↔ s.Tiny x.val := by
  have := s.tinyIdeal_maximal
  let K := ↥s.mildRing ⧸ s.tinyIdeal
  let : Field K := Ideal.Quotient.field _
  let q : s.mildRing →ₐ[qbar] K := Ideal.Quotient.mkₐ _ _
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective _ _
  have : IsAlgClosed K :=
    (IsAIC.iff_isAlgClosed _).mp (s.mildAIC.of_surjective q.toRingHom hq)
  have hc : #K = 𝔠 := by
    apply le_antisymm
    · calc
        _ ≤ #↥s.mildRing := mk_le_of_surjective hq
        _ ≤ #(ℕ → ℂ) := mk_le_of_injective Subtype.val_injective
        _ = 𝔠 := by rw [mk_arrow, lift_id, lift_id, mk_complex, mk_nat, continuum_power_aleph0]
    · rw [← mk_complex]
      exact mk_le_of_injective (q.comp s.mildConst).injective
  obtain ⟨e⟩ : Nonempty (K ≃ₐ[qbar] ℂ) :=
    Fields.equiv_trdeg (by rw [trdeg hc, trdeg mk_complex])
  exact ⟨e.toAlgHom.comp q, e.surjective.comp hq,
    fun x ↦ (show e (q x) = 0 ↔ _ from map_eq_zero e).trans Ideal.Quotient.eq_zero_iff_mem⟩

private def conjMild : s.mildRing →+* s.mildRing where
  toFun x := ⟨_, (s.mildSpec_mild x).star⟩
  map_zero' := s.mildSpec_ext (fun _ ↦ star_zero _)
  map_one' := s.mildSpec_ext (fun _ ↦ star_one _)
  map_add' x y := s.mildSpec_ext (fun i ↦ star_add (s.mildSpec i x) (s.mildSpec i y))
  map_mul' x y := s.mildSpec_ext (fun i ↦ star_mul' (s.mildSpec i x) (s.mildSpec i y))

private lemma conjResidue (f : s.mildRing →+* ℂ) (hf : Function.Surjective f)
    (h : ∀ x, f x = 0 ↔ s.Tiny x.val) :
    ∃ g : ℂ ≃+* ℂ, ∀ x, g (f x) = f (s.conjMild x) := by
  have hk : RingHom.ker f ≤ RingHom.ker (f.comp s.conjMild) := by
    intro x hx
    exact RingHom.mem_ker.mpr ((h (s.conjMild x)).mpr ((h x).mp hx).star)
  let g := f.liftOfSurjective hf ⟨_, hk⟩
  have hg (x) : g (f x) = f (s.conjMild x) :=
    f.liftOfSurjective_comp_apply hf ⟨_, hk⟩ _
  have hb : Function.Involutive g := by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    rw [hg, hg]
    exact congrArg f (s.mildSpec_ext (fun i ↦ star_star (s.mildSpec i x)))
  exact ⟨RingEquiv.ofBijective g hb.bijective, hg⟩

private lemma imageField (f : s.mildRing →ₐ[qbar] ℂ) (p : (ι → ℂ) → Prop)
    (c : ∀ a : qbar, p (fun _ ↦ a))
    (add : ∀ {x y}, p x → p y → p (fun i ↦ x i + y i))
    (mul : ∀ {x y}, p x → p y → p (fun i ↦ x i * y i))
    (inv : ∀ {x}, p x → p (fun i ↦ (x i)⁻¹))
    (mild : ∀ {x}, p x → s.Mild x) :
    ∃ K : IntermediateField qbar ℂ, ∀ a, a ∈ K ↔ ∃ x : s.mildRing, p x ∧ f x = a := by
  exact ⟨{
    carrier := {a | ∃ x : s.mildRing, p x ∧ f x = a}
    algebraMap_mem' a := ⟨algebraMap _ _ a, c a, f.commutes a⟩
    add_mem' := by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x+y, add hx hy, map_add f x y⟩
    mul_mem' := by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x*y, mul hx hy, map_mul f x y⟩
    inv_mem' := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨_, mild (inv hx)⟩, inv hx, mild_map_inv (fun _ ↦ rfl) f.toRingHom⟩
    }, fun _ ↦ Iff.rfl⟩

end ExpScale

namespace Arith
open Filter ExpScale

theorem scaleExistence : ScaleExistence := by
  classical
  intro h hpos ht u hu
  let t := ht.mono_left hu
  let s := natScale u t
  obtain ⟨f, hf, hf0⟩ := s.exists_residue
  obtain ⟨g, hg⟩ := s.conjResidue f.toRingHom hf hf0
  obtain ⟨S, hS⟩ := s.imageField f s.Moored s.moored_const
    Moored.add Moored.mul Moored.inv (fun hx ↦ hx.floating.mild)
  obtain ⟨S', hS'⟩ := s.imageField f s.Floating (fun a ↦ (s.moored_const a).floating)
    Floating.add Floating.mul Floating.inv Floating.mild

  let val (x : ℕ → ℂ) := if hx : s.Mild x then f ⟨x, hx⟩ else 0
  have e (x : s.mildRing) : val x.val = f x := dif_pos x.2
  have hm (x : s.mildRing) : ScaleModerate h u x := (mild_natScale u t).mp x.2
  have lift {x} (hx : ScaleModerate h u x) : ∃ y : s.mildRing, y.val = x :=
    ⟨⟨x, (mild_natScale u t).mpr hx⟩, rfl⟩

  have transfer (p q : (ℕ → ℂ) → Prop) (hp : ∀ x, p x ↔ q x) (a) :
      (∃ x : s.mildRing, p x ∧ f x = a) ↔
        ∃ x, q x ∧ ScaleModerate h u x ∧ val x = a := by
    refine ⟨fun ⟨x, hx, h⟩ ↦ ⟨_, (hp _).mp hx, hm x, (e x).trans h⟩, ?_⟩
    rintro ⟨x, hx, hm, h⟩
    obtain ⟨x, rfl⟩ := lift hm
    exact ⟨x, (hp _).mpr hx, (e x).symm.trans h⟩
  exact ⟨{
    h := h, pos := hpos, tends := ht, ultra := u, ultra_free := hu
    valSeq := val
    valSeq_add hx hy := by
      obtain ⟨x, rfl⟩ := lift hx
      obtain ⟨y, rfl⟩ := lift hy
      rw [e, e]
      exact (e (x + y)).trans (map_add f x y)
    valSeq_mul hx hy := by
      obtain ⟨x, rfl⟩ := lift hx
      obtain ⟨y, rfl⟩ := lift hy
      rw [e, e]
      exact (e (x * y)).trans (map_mul f x y)
    valSeq_surj a := by
      obtain ⟨x, rfl⟩ := hf a
      exact ⟨_, hm x, e x⟩
    valSeq_eq_zero hx := by
      obtain ⟨x, rfl⟩ := lift hx
      rw [e, hf0]
      exact tiny_natScale u t
    ι := f.comp s.mildConst
    valSeq_const a := e (s.mildConst a)
    conj := g
    conj_spec hx := by
      obtain ⟨x, rfl⟩ := lift hx
      rw [e]
      exact (hg x).trans (e (s.conjMild x)).symm
    S := S
    S' := S'
    S_spec a := (hS a).trans (transfer s.Moored (ScaleLight h u)
      (fun _ ↦ moored_natScale u t) a)
    S'_spec a := (hS' a).trans (transfer s.Floating (ScaleLight' h u)
      (fun _ ↦ floating_natScale u t) a)
    }, rfl, rfl⟩

theorem assemblyStepScaleExistence : ScaleExistence := scaleExistence

instance : Nonempty Scale :=
  (scaleExistence Nat.succ Nat.succ_pos (tendsto_atTop_mono Nat.le_succ tendsto_id)
    _ (Ultrafilter.of_le _)).nonempty

end Arith
end OAI.NumberTheory.Transcendence
end


-- === OAI.NumberTheory.Transcendence.Arith.Scale.Algebraic ===
section


/-
# Algebraic closure of the parameter field

The variant with varying number fields equals the (relative) algebraic closure.
As a consequence we can detect transcendence over the parameter field solely
by separation from light elements.
-/


namespace OAI.NumberTheory.Transcendence.Arith.Scale

open Polynomial Filter Real IntermediateField

variable (σ : Scale)

private lemma light_minpoly {x : ℕ → qbar} (hx : σ.s.Portable x) (j : ℕ) :
    σ.Light (fun i ↦ ((minpoly ℚ (x i)).coeff j : ℂ)) := by
  obtain ⟨d, hd⟩ := hx.degree
  refine σ.moored_iff.mp ⟨(σ.s.heightO_map (algebraMap ℚ ℂ)
    (fun i ↦ (minpoly ℚ (x i)).coeff j)).mpr ?_, ⊥, inferInstance,
    .of_forall fun _ ↦ (⊥ : IntermediateField ℚ ℂ).algebraMap_mem _⟩
  refine σ.s.isBigO_smaller (((σ.s.isBigO_const (log 2)).add hx.height.bound).const_mul_left
    (d : ℝ)) (fun _ ↦ height_nonneg _) fun i ↦ ?_
  exact ((height_le_affineHeight (minpoly ℚ (x i)).finite_range_coeff j).trans
    (affineHeight_minpoly_le _)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd i)
      (add_nonneg (log_nonneg (by norm_num)) (height_nonneg _)))

lemma S'_le_acl : σ.S' ≤ σ.S.acl := by
  intro a ha
  obtain ⟨x', hx', hxa'⟩ := mem_S'.mp ha
  obtain ⟨x, hx, he⟩ := hx'.floating.portable
  have hxa := hxa'.congr' he.symm
  obtain ⟨d, hd⟩ := hx.degree
  let t := Finset.range (d + 1)

  let c (j i : ℕ) : ℂ := (minpoly ℚ (x i)).coeff j
  have hc (j) : σ.Light (c j) := σ.light_minpoly hx j
  let b (j) : σ.S := ⟨_, mem_S.mpr ⟨_, hc j, (hc j).moderate.rep⟩⟩
  have hb (j) : σ.Rep (c j) (b j) := (hc j).moderate.rep
  refine mem_acl.mpr ⟨∑ j ∈ t, monomial j (b j), ?_, ?_⟩
  · intro h
    have hall : ∀ᶠ i in σ.ultra, ∀ j ∈ t, c j i = 0 := by
      refine (eventually_all_finset t).mpr fun j hj ↦
        (hc j).light'.negligible_iff.mp ((hb j).eq_zero.mp ?_)
      have h' : b j = 0 := by
        simpa only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', hj,
          ite_true, coeff_zero] using congrArg (·.coeff j) h
      exact congrArg (fun a : σ.S ↦ (a : ℂ)) h'
    obtain ⟨i, hi⟩ := hall.exists
    have h1 := hi (minpoly ℚ (x i)).natDegree (Finset.mem_range.mpr (Nat.lt_succ_of_le (hd i)))
    have hm := minpoly.monic
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x i)).isIntegral
    simp [c, hm.coeff_natDegree] at h1
  · rw [map_sum]
    simp only [aeval_monomial]
    have hr : σ.Rep (fun i ↦ ∑ j ∈ t, c j i * (x i : ℂ) ^ j)
        (∑ j ∈ t, (b j : ℂ) * a ^ j) :=
      rep_sum (fun j _ ↦ (hb j).mul (hxa.pow j))

    refine hr.eq_of_eq σ.rep_zero (.of_forall fun i ↦ ?_)
    have hp : aeval (x i : ℂ) (minpoly ℚ (x i)) = 0 := by
      have e : minpoly ℚ (x i : ℂ) = minpoly ℚ (x i) :=
        minpoly.algHom_eq qbar.val qbar.val.injective (x i)
      rw [← e]
      exact minpoly.aeval _ _
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (hd i))] at hp
    simp only [Algebra.smul_def] at hp
    exact hp

lemma acl_S : σ.S.acl = σ.S' :=
  le_antisymm ((acl_mono σ.S_le).trans_eq (acl_eq_self _)) σ.S'_le_acl

lemma transcendental_iff {a : ℂ} :
    Transcendental σ.S a ↔ a ∉ σ.S' := by
  rw [← acl_S, mem_acl]
  rfl

lemma transcendental_of_sep {z : ℂ}
    (hz : ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ κ : qbar, (minpoly ℚ κ).natDegree ≤ d →
      exp (-C * (1 + height κ)) ≤ ‖z - κ‖) :
    Transcendental σ.S (σ.ι z) := by
  rw [transcendental_iff]
  intro h
  obtain ⟨x', hx', hxz'⟩ := mem_S'.mp h
  obtain ⟨x, hx, he⟩ := hx'.floating.portable
  have ht := ((σ.rep_const z).eq_iff_tiny (hxz'.congr' he.symm)).mp rfl
  obtain ⟨d, hd⟩ := hx.degree
  obtain ⟨C, hC, hz⟩ := hz d
  obtain ⟨D, hD, hh⟩ := σ.s.heightO_iff.mp hx.height
  refine σ.s.not_tiny_iff.mpr ⟨C * (1 + D), by positivity, ?_⟩ ht
  filter_upwards [hh, σ.s.tendsto.eventually (eventually_ge_atTop 1)] with i hi hi'
  refine le_trans (exp_le_exp.mpr ?_) (hz _ (hd i))
  rw [neg_mul, neg_mul, mul_assoc, add_mul, one_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (add_le_add hi' hi) hC.le

end OAI.NumberTheory.Transcendence.Arith.Scale
end


-- === OAI.NumberTheory.Transcendence.Exponential.Exclude ===
section


/- From degree-one separation to exclusion. -/


namespace OAI.NumberTheory.Transcendence.Exponential

open Complex Arith ME

theorem _root_.Transcendental.zpow {K L : Type*} [Field K] [Field L] [Algebra K L] {x : L}
    (hx : Transcendental K x) {m : ℤ} (hm : m ≠ 0) : Transcendental K (x ^ m) := by
  obtain (m|m) := m
  · change (m : ℤ) ≠ 0 at hm
    change Transcendental K (x ^ (m : ℤ))
    rw [zpow_natCast]
    apply hx.pow
    omega
  intro h
  apply hx.pow (Nat.succ_pos m)
  rw [zpow_negSucc] at h
  simpa only [inv_inv] using h.inv

lemma excludes_mixed {x : ℂ} (hx : ∀ α : qbar, Separated (x * exp α)) (σ : Scale) (β : qbar)
    {m : ℤ} (hm : m ≠ 0) : Transcendental σ.S (σ.ι (x ^ m * exp β)) := by
  have eq : exp β = exp (β / m : qbar) ^ m := by
    rw [← exp_int_mul]
    congr 1
    push_cast
    field_simp
  rw [eq, ← mul_zpow, map_zpow₀]
  exact (σ.transcendental_of_sep (hx _)).zpow hm

theorem BasicExclusion.assemblyStep (te : TateSeparation) (ex : ExpSeparation) :
    BasicExclusion := by
  intro σ β hβ m
  by_cases hm : m = 0
  · rw [hm, zpow_zero, div_one]
    exact σ.transcendental_of_sep (ex β hβ)
  rw [div_eq_mul_inv, mul_comm, ← zpow_neg]
  exact excludes_mixed te σ β (neg_ne_zero.mpr hm)

end OAI.NumberTheory.Transcendence.Exponential
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Rank ===
section


/- # Statement of the modular-form zero estimate used in Tate separation

The estimate is at the cusp only and uses the column at frame coordinates (1,0).
For convenience we include the modular inversion law needed in the arc argument.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Complex Filter
open scoped Real

structure Rank : Prop where
  /-- The Taylor series at the cusp cannot all vanish to high order. -/
  vanishing : ∀ᶠ p : Param in large, ∀ P : p.ArrayCoeff,
    (∀ r : ℕ, r < p.tests →
      ↑(p.depth ^ 2 * p.k : ℕ) ≤ analyticOrderAt (fun q => P.testCusp r q 1 0) 0) → P = 0
  /-- Inversion relates the Tate frame to a horizontal frame involving `2πi`. -/
  inversion {k d L : ℕ} (P : ArrayCoeff k d L) (r : ℕ) (z : ℂ) (hz : 0 < z.im) :
    P.testCusp r (exp (2 * π * I * (-1/z))) 1 0 =
      z ^ (12*k) * P.testCusp r (exp (2 * π * I * z)) z (1/(2 * π * I))

end OAI.NumberTheory.Transcendence.Exponential.ME
end


-- === OAI.NumberTheory.Transcendence.Shared.TaylorSeries ===
section


/-
# Taylor series (formal) of a holomorphic function

`OAI.NumberTheory.Transcendence.taylorSeries x f` is a `PowerSeries ℂ`, the series whose
evaluation at `z - x` is supposed to give `f z`. This is the same
convention as `HasFPowerSeriesAt`, in the case of scalar-valued functions
of one variable. This file establishes the connection with that Mathlib
API, and the basic algebra, differentiation, order, Cauchy bounds etc.
We provide e.g. `taylorSeries_mul` for multiplicativity on `AnalyticAt`
functions and also a bundled algebra morphism `taylorSeriesHom`.
-/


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

@[simp] lemma taylorSeries_fun_neg (x : ℂ) (f : ℂ → ℂ) : taylorSeries x (fun z => -f z) = -taylorSeries x f := taylorSeries_neg x f
lemma taylorSeries_fun_add {x : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : taylorSeries x (fun z => f z + g z) = taylorSeries x f + taylorSeries x g := taylorSeries_add hf hg
lemma taylorSeries_fun_sub {x : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : taylorSeries x (fun z => f z - g z) = taylorSeries x f - taylorSeries x g := taylorSeries_sub hf hg
lemma taylorSeries_fun_mul {x : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : taylorSeries x (fun z => f z * g z) = taylorSeries x f * taylorSeries x g := taylorSeries_mul hf hg
lemma taylorSeries_fun_pow {x : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (n : ℕ) : taylorSeries x (fun z => f z ^ n) = taylorSeries x f ^ n := taylorSeries_pow hf n
lemma taylorSeries_fun_inv {x : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) : taylorSeries x (fun z => (f z)⁻¹) = (taylorSeries x f)⁻¹ := taylorSeries_inv hf hn
lemma taylorSeries_fun_div {x : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) : taylorSeries x (fun z => f z / g z) = taylorSeries x f * (taylorSeries x g)⁻¹ := taylorSeries_div hf hg hn
lemma taylorSeries_fun_prod {ι : Type*} {x : ℂ} {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) : taylorSeries x (fun z => ∏ i ∈ s, f i z) = ∏ i ∈ s, taylorSeries x (f i) := by
  have heq : (fun z => ∏ i ∈ s, f i z) = ∏ i ∈ s, f i := funext fun z => (Finset.prod_apply z s f).symm
  rw [heq]; exact taylorSeries_prod h
lemma taylorSeries_fun_sum {ι : Type*} {x : ℂ} {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) : taylorSeries x (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, taylorSeries x (f i) := by
  have heq : (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := funext fun z => (Finset.sum_apply z s f).symm
  rw [heq]; exact taylorSeries_sum h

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

/- ## Composition -/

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
    have : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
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


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Fourier ===
section


/- # Fourier expansions: holomorphy, integrality, growth
This file works directly with the integral q-series, independently
of modular transformations.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME

open PowerSeries Metric

variable {q : ℂ}

private lemma eis_majorant (p : ℕ) (c : ℤ) (hq : ‖q‖ < 1) :
    ∃ g, HasSum g ((1 + |(c : ℝ)|) * (p+1).factorial / (1 - ‖q‖) ^ (p+2)) ∧
      ∀ n, ‖(eisCoeff p c n : ℂ) * q ^ n‖ ≤ g n := by
  rw [div_eq_mul_one_div]
  exact ⟨_, (hasSum_choose_mul_geometric_of_norm_lt_one (r := ‖q‖) (p+1)
    (by simpa using hq)).mul_left _, by
      intro n
      rw [← mul_assoc, norm_mul, norm_pow, mul_assoc (1 + _), ← Nat.cast_mul,
        ← Nat.ascFactorial_eq_factorial_mul_choose]
      gcongr
      unfold eisCoeff
      split
      · simp only [Int.cast_one, norm_one]
        refine one_le_mul_of_one_le_of_one_le (by simp) ?_
        exact_mod_cast (Nat.one_le_pow _ _ (Nat.succ_pos n)).trans
          (Nat.pow_succ_le_ascFactorial _ (p+1))
      · rw [Int.cast_mul, Int.cast_natCast, norm_mul, Complex.norm_intCast, Complex.norm_natCast]
        gcongr
        · simp
        · exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ p n).trans
            ((Nat.pow_le_pow_left (Nat.le_succ n) _).trans (Nat.pow_succ_le_ascFactorial ..))⟩

lemma hasSum_eis (p c) (hq : ‖q‖ < 1) :
    HasSum (fun n => (eisCoeff p c n : ℂ) * q ^ n) (eis p c q) := by
  obtain ⟨_, hs, hb⟩ := eis_majorant p c hq
  exact (hs.summable.of_norm_bounded hb).hasSum

lemma norm_eis_le (p c) (hq : ‖q‖ < 1) :
    ‖eis p c q‖ ≤ (1 + |(c : ℝ)|) * (p+1).factorial / (1 - ‖q‖) ^ (p+2) := by
  obtain ⟨_, hs, hb⟩ := eis_majorant p c hq
  exact tsum_of_norm_bounded hs hb

lemma analyticAt_eis (p c) (hq : ‖q‖ < 1) : AnalyticAt ℂ (eis p c) q := by
  apply analyticOnNhd_ball_of_hasSum (x := 0) (r := 1)
    (a := fun n => eisCoeff p c n) _ q (by simpa)
  simpa using (@hasSum_eis · p c)

lemma coeff_taylorSeries_eis (p c n) :
    coeff n (taylorSeries 0 (eis p c)) = eisCoeff p c n := by
  refine coeff_taylorSeries_of_eventually_hasSum (a := fun n => eisCoeff p c n) ?_ n
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with q hq
  rw [sub_zero]
  exact hasSum_eis p c (by simpa using hq)

@[simp] lemma eis_zero (p c) : eis p c 0 = 1 := by
  simpa [eisCoeff] using coeff_taylorSeries_eis p c 0

def eisSeries (p : ℕ) (c : ℤ) : PowerSeries ℤ := PowerSeries.mk (eisCoeff p c)

lemma taylorSeries_eis (p c) :
    taylorSeries 0 (eis p c) = (eisSeries p c).map (Int.castRingHom ℂ) := by
  ext
  rw [coeff_taylorSeries_eis, coeff_map, eisSeries, coeff_mk]
  rfl

variable {k d L : ℕ}

namespace Col

variable (c : Col k d)

lemma analyticAt_cusp (X Y : ℂ) (hq : ‖q‖ < 1) :
    AnalyticAt ℂ (fun q => c.cusp q X Y) q := by
  unfold cusp val
  exact ((((analyticAt_eis _ _ hq).pow _).mul ((analyticAt_eis _ _ hq).pow _)).mul
    analyticAt_const).mul ((((analyticAt_eis _ _ hq).mul analyticAt_const).add
    analyticAt_const).pow _)

lemma cusp_smul (q X Y t : ℂ) :
    c.cusp q (t * X) (t * Y) = t ^ fiberDegree c.1 * c.cusp q X Y := by
  unfold cusp val
  rw [← fiber_degree, pow_add, mul_pow, show eq2 q * (t * X) + 12 * (t * Y) =
    t * (eq2 q * X + 12 * Y) from by ring, mul_pow]
  ring

/-- Integral series giving the expansion in q. -/
def cuspSeries (X Y : ℤ) : PowerSeries ℤ :=
  c.val (eisSeries 3 240) (eisSeries 5 (-504)) (C X)
    (eisSeries 1 (-24) * C X + C (12 * Y))

lemma taylorSeries_cusp_int (X Y : ℤ) :
    taylorSeries 0 (fun q => c.cusp q X Y) =
      (c.cuspSeries X Y).map (Int.castRingHom ℂ) := by
  have h (p c) := analyticAt_eis p c (q := 0) (by simp)
  unfold cusp cuspSeries val eq2 eq4 eq6
  simp (disch := fun_prop) only [taylorSeries_fun_mul, taylorSeries_fun_pow,
    taylorSeries_fun_add, taylorSeries_const, taylorSeries_eis]
  simp [map_ofNat]

lemma coeff_taylorSeries_cusp_int (X Y : ℤ) (n) :
    coeff n (taylorSeries 0 (fun q => c.cusp q X Y)) =
      (coeff n (c.cuspSeries X Y) : ℤ) := by
  rw [taylorSeries_cusp_int, coeff_map]
  rfl

end Col

/-- Lagrange interpolation in X from integer nodes with Y fixed. -/
lemma exists_weights (k d) (X Y : ℂ) :
    ∃ w : Fin (total d + 1) → ℂ, ∀ (c : Col k d) (q : ℂ),
      c.cusp q X Y = ∑ i, w i * c.cusp q (i.val : ℂ) Y := by
  let v : Fin (total d + 1) → ℂ := fun i => i.val
  have hv : Function.Injective v := fun _ _ h => Fin.ext (Nat.cast_inj (R := ℂ) |>.mp h)
  refine ⟨fun i => (Lagrange.basis Finset.univ v i).eval X, fun c q => ?_⟩
  let f : Polynomial ℂ :=
    c.val (Polynomial.C (eq4 q)) (Polynomial.C (eq6 q)) Polynomial.X
      (Polynomial.C (eq2 q) * Polynomial.X + Polynomial.C (12 * Y))
  have hd : f.natDegree ≤ total d := by
    unfold f Col.val
    compute_degree!
    rw [c.fiber_degree]
    have := fiber_degree_add c.1
    omega
  have hd' : f.degree < (Finset.univ : Finset (Fin (total d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact f.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hd)
  have heval (z) : f.eval z = c.cusp q z Y := by simp [f, Col.cusp, Col.val]
  have he := congrArg (Polynomial.eval X) (Lagrange.eq_interpolate hv.injOn hd')
  simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, heval, v, mul_comm] using he

lemma exists_coeff_weights (k d) (X : ℂ) {θ : ℂ} (hθ : θ ≠ 0) :
    ∃ w : Fin (total d + 1) → ℂ, ∀ (c : Col k d) (m : ℕ),
      θ ^ frequency c.1 * coeff m (taylorSeries 0 (fun q => c.cusp q X θ)) =
        ∑ i, w i * (coeff m (c.cuspSeries i.val 1) : ℤ) := by
  obtain ⟨w, hw⟩ := exists_weights k d (X / θ) 1
  let v i := θ ^ total d * w i
  refine ⟨v, fun c m => ?_⟩
  have he : (fun q => θ ^ frequency c.1 * c.cusp q X θ) =
      (fun q => ∑ i, v i * c.cusp q (i.val : ℂ) 1) := by
    funext q
    have := c.cusp_smul q (X / θ) 1 θ
    rw [mul_one, mul_div_cancel₀ _ hθ] at this
    rw [this, hw, ← mul_assoc, ← pow_add, add_comm, fiber_degree_add]
    simp_rw [v, mul_assoc]
    rw [Finset.mul_sum]
  rw [← coeff_C_mul, ← taylorSeries_const_mul, he, taylorSeries_fun_sum, map_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [taylorSeries_const_mul, coeff_C_mul, ← c.coeff_taylorSeries_cusp_int,
      Int.cast_one, Int.cast_natCast]
  · exact fun _ _ => analyticAt_const.mul (c.analyticAt_cusp _ _ (by simp))

namespace Col

variable (c : Col k d)

lemma norm_val_le {E4 E6 X B : ℂ} {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (h4 : ‖E4‖ ≤ U) (h6 : ‖E6‖ ≤ U) (hX : ‖X‖ ≤ V) (hB : ‖B‖ ≤ U * V) :
    ‖c.val E4 E6 X B‖ ≤ U ^ (12*k + total d) * V ^ total d := by
  simp only [val, norm_mul, norm_pow]
  have td : c.x + c.e ≤ total d := by
    rw [c.fiber_degree]; have := fiber_degree_add c.1; omega
  calc
    _ ≤ U ^ c.b * U ^ c.a * V ^ c.x * (U * V) ^ c.e := by gcongr
    _ = U ^ (c.b + c.a + c.e) * V ^ (c.x + c.e) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr U ^ ?_ * V ^ ?_; have := c.weight; omega

lemma norm_cusp_le {ρ V : ℝ} {X Y : ℂ} (hq : ‖q‖ ≤ ρ) (hr : ρ < 1)
    (hV : 1 ≤ V) (hX : ‖X‖ ≤ V) (hY : ‖Y‖ ≤ V) :
    ‖c.cusp q X Y‖ ≤ (10^6 / (1 - ρ)^7) ^ (12*k + total d) * V ^ total d := by
  have hr0 := (norm_nonneg q).trans hq
  have hd : (1 - ρ)^7 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hp := sub_pos.mpr hr
  have hn (p : ℕ) (a : ℤ) (hp' : p+2 ≤ 7)
      (ha : (1 + |(a : ℝ)|) * ((p+1).factorial : ℝ) + 12 ≤ 10^6) :
      ‖eis p a q‖ + 12 ≤ 10^6 / (1 - ρ)^7 := by
    have hh : (1 - ρ)^7 ≤ (1 - ‖q‖)^(p+2) :=
      (pow_le_pow_of_le_one hp.le (by linarith) hp').trans (by gcongr)
    apply (le_div_iff₀ (by positivity)).mpr
    rw [add_mul]
    refine le_trans (add_le_add ?_ (mul_le_of_le_one_right (by norm_num) hd)) ha
    exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans
      ((le_div_iff₀ ((pow_pos hp _).trans_le hh)).mp (norm_eis_le p a (hq.trans_lt hr)))
  have h2 := hn 1 (-24) (by decide) (by norm_num [Nat.factorial])
  apply c.norm_val_le _ hV _ _ hX
  · apply (norm_add_le ..).trans
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity))
    unfold eq2
    rw [add_mul]
    gcongr
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · exact le_trans (le_add_of_nonneg_right (by norm_num)) (hn _ _ (by decide) (by norm_num [Nat.factorial]))
  · exact le_trans (le_add_of_nonneg_right (by norm_num)) (hn _ _ (by decide) (by norm_num [Nat.factorial]))

lemma abs_coeff_cuspSeries_le (i : Fin (total d + 1)) (n : ℕ) :
    |((coeff n (c.cuspSeries i.val 1) : ℤ) : ℝ)| ≤
      (10^6 / (1 - 1/2)^7) ^ (12*k + total d) * ((total d : ℝ)+1) ^ total d * 2^n := by
  rw [← Complex.norm_intCast, ← coeff_taylorSeries_cusp_int, Int.cast_natCast, Int.cast_one,
    ← div_inv_eq_mul, ← inv_pow, ← one_div]
  apply norm_coeff_taylorSeries_le (by norm_num)
  · apply DifferentiableOn.diffContOnCl_ball _ (closedBall_subset_ball (show 1/2 < (1:ℝ) by norm_num))
    exact fun q hq => (c.analyticAt_cusp _ _ (by simpa using hq)).differentiableAt.differentiableWithinAt
  · intro q hq
    have : ‖q‖ = 1/2 := by simpa using hq
    refine c.norm_cusp_le this.le (by norm_num) (by simp) ?_ (by simp)
    rw [Complex.norm_natCast]
    exact_mod_cast i.isLt.le

end Col

namespace ArrayCoeff

variable (P : ME.ArrayCoeff k d L)

lemma analyticAt_testCusp (r) (X Y : ℂ) (hq : ‖q‖ < 1) :
    AnalyticAt ℂ (fun q => P.testCusp r q X Y) q := by
  unfold testCusp
  exact Finset.analyticAt_fun_sum _ fun _ _ =>
    analyticAt_const.mul (Col.analyticAt_cusp _ _ _ hq)

/-- q-coefficients are integers. -/
lemma exists_int_coeff_taylorSeries_testCusp (r) (X Y : ℤ) (n) :
    ∃ a : ℤ, coeff n (taylorSeries 0 (fun q => P.testCusp r q X Y)) = a := by
  use ∑ c, P.test r c * coeff n (c.cuspSeries X Y)
  unfold testCusp
  rw [taylorSeries_fun_sum, map_sum, Int.cast_sum]
  · simp_rw [taylorSeries_const_mul, coeff_C_mul, Col.coeff_taylorSeries_cusp_int, Int.cast_mul]
  · exact fun c _ => analyticAt_const.mul (Col.analyticAt_cusp _ _ _ (by simp))

lemma norm_testCusp_le (r) {A ρ V : ℝ} {X Y : ℂ}
    (hA : ∀ c, |(P.test r c : ℝ)| ≤ A)
    (hq : ‖q‖ ≤ ρ) (hr : ρ < 1)
    (hV : 1 ≤ V) (hX : ‖X‖ ≤ V) (hY : ‖Y‖ ≤ V) :
    ‖P.testCusp r q X Y‖ ≤
      (d * (d * (k : ℝ))) *
        (A * ((10^6 / (1 - ρ)^7) ^ (12*k + total d) * V ^ total d)) := by
  rw [show d * (d * (k : ℝ)) = Fintype.card (Col k d) by simp [Col]]
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  apply norm_sum_le_of_le
  intro c _
  rw [norm_mul, Complex.norm_intCast]
  exact mul_le_mul (hA c) (c.norm_cusp_le hq hr hV hX hY) (norm_nonneg _)
    ((abs_nonneg _).trans (hA c))

end ArrayCoeff

end OAI.NumberTheory.Transcendence.Exponential.ME
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Arc ===
section


/-
# Arc estimate

For the propagation in the Tate case we need to save from small
values on an "arc", without paying too much for the order at 0
(when estimating the leading coefficient there).

Here we give a shortcut via a little circle rather than an arc,
using only the maximum modulus principle. Conceptually, the harmonic
measure (from 0) on this circle is large enough: ≥ radius/(2 ×
distance of centre). We use an explicit barrier rather than measure
theory.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Metric PowerSeries
open scoped Topology

lemma exists_div_power {s : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f s) (hs : 0 ∈ s) {n : ℕ} (hn : n ≤ analyticOrderAt f 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g s ∧ (∀ z, f z = z ^ n * g z) ∧
      coeff n (taylorSeries 0 f) = g 0 := by
  obtain ⟨g, ha, hg⟩ := (hf _ hs).exists_eq_sum_add_pow_mul n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf _ hs)] at hn
  have he z : f z = z ^ n * g z := by
    rw [hg, Finset.sum_eq_zero, zero_add, smul_eq_mul]
    exact fun i hi => by rw [hn i (Finset.mem_range.mp hi), smul_zero]
  refine ⟨g, ?_, he, ?_⟩
  · intro z hz
    by_cases hz0 : z = 0
    · rwa [hz0]
    have hd : AnalyticAt ℂ (fun w => f w / w ^ n) z :=
      (hf z hz).div (analyticAt_id.pow _) (pow_ne_zero _ hz0)
    apply hd.congr
    filter_upwards [eventually_ne_nhds hz0] with w hw
    rw [he, mul_div_cancel_left₀ _ (pow_ne_zero _ hw)]
  · have : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
    rw [funext he, taylorSeries_fun_mul (this.fun_pow n) ha, taylorSeries_fun_pow this]
    simpa using coeff_X_pow_mul (taylorSeries 0 g) n 0

private lemma re_kernel_nonpos {a z : ℂ} (h : ‖a‖ ≤ ‖z‖) :
    ((a+z) / (a-z)).re ≤ 0 := by
  rw [Complex.div_re, ← add_div]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (Complex.normSq_nonneg _)
  have h' := pow_le_pow_left₀ (norm_nonneg a) h 2
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply] at h'
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  linarith

private lemma re_kernel_le (a z : ℂ) (hn : a - z ≠ 0) :
    ((a+z) / (a-z)).re ≤ 2 * ‖a‖ / ‖a-z‖ := by
  rw [show (a+z)/(a-z) = 2*a/(a-z)-1 from by field_simp; ring,
    Complex.sub_re, Complex.one_re]
  grw [sub_le_self _ zero_le_one, Complex.re_le_norm]
  simp

/-- Bound the leading coefficient using a global upper bound on an
outer circle and an improved bound on another circle, off-centre.
The saving in the log is proportional to the radius of the latter circle. -/
lemma arc {a : ℂ} {R r A B : ℝ} (hr : 0 < r) (hr' : r < ‖a‖) (ha : ‖a‖ ≤ R)
    (hB : 0 ≤ B) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    {n : ℕ} (hn : n ≤ analyticOrderAt f 0)
    (hOuter : ∀ z, ‖z‖ = R → ‖f z‖ ≤ ‖z‖ ^ n * Real.exp A)
    (hInner : ∀ z, ‖a-z‖ = r → ‖f z‖ ≤ ‖z‖ ^ n * Real.exp (A - B * (2 * ‖a‖ / r))) :
    ‖coeff n (taylorSeries 0 f)‖ ≤ Real.exp (A - B) := by
  have ha0 := hr.trans hr'
  have hR := ha0.trans_le ha
  obtain ⟨g, hg, he, hc⟩ := exists_div_power hf (mem_closedBall_self hR.le) hn
  let F z := g z * Complex.exp (B * ((a+z)/(a-z)))
  let s := closedBall 0 R \ ball a r
  have hs : IsClosed s := isClosed_closedBall.sdiff isOpen_ball
  have mem (z) : z ∈ s ↔ ‖z‖ ≤ R ∧ r ≤ ‖a-z‖ := by
    simp [s, norm_sub_rev, dist_eq_norm]
  have interior_mem (z) (ho : ‖z‖ < R) (hi : r < ‖a-z‖) : z ∈ interior s := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [continuous_norm.continuousAt.eventually_le_const ho,
      (continuousAt_const.sub (continuousAt_id' z)).norm.eventually_const_le hi]
      with w ho hi using (mem w).mpr ⟨ho, hi⟩
  have hz0 := interior_mem 0 (by simpa) (by simpa)
  have hfa : AnalyticOnNhd ℂ F s := by
    intro z hz
    have hz' : a - z ≠ 0 := norm_pos_iff.mp (hr.trans_le ((mem z).mp hz).2)
    exact (hg z hz.1).mul (analyticAt_const.mul
      ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) hz')).cexp
  have nf (z) : ‖F z‖ = ‖g z‖ * Real.exp (B * ((a+z)/(a-z)).re) := by
    simp [F, Complex.norm_exp]
  rw [hc, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  have nf0 : ‖F 0‖ = ‖g 0‖ * Real.exp B := by
    simp [nf, norm_pos_iff.mp ha0]
  rw [← nf0]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (hU := isBounded_closedBall.subset (Set.sdiff_subset : s ⊆ _))
    (hd := .mk hfa.differentiableOn (by rw [hs.closure_eq]; exact hfa.continuousOn))
    (hz := subset_closure (interior_subset hz0))
  intro z hz
  have hz' := (mem z).mp (hs.frontier_subset hz)
  have hnz : z ≠ 0 := fun h => hz.2 (h.symm ▸ hz0)
  rw [nf, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
  apply (mul_le_mul_iff_right₀ (pow_pos (norm_pos_iff.mpr hnz) n)).mp
  rw [show ‖z‖ ^ n * ‖g z‖ = ‖f z‖ by rw [he, norm_mul, norm_pow]]
  rcases hz'.1.eq_or_lt with ho | ho
  · apply (hOuter z ho).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp, le_sub_iff_add_le, add_le_iff_nonpos_right]
    exact mul_nonpos_of_nonneg_of_nonpos hB (re_kernel_nonpos (ho.symm ▸ ha))
  · have hi : ‖a - z‖ = r := by
      exact le_antisymm (not_lt.mp fun h => hz.2 (interior_mem z ho h)) hz'.2
    apply (hInner z hi).trans
    gcongr
    simpa only [hi] using re_kernel_le a z (norm_pos_iff.mp (hr.trans_le hz'.2))

private lemma pow_loss {x t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hx : 1 - t ≤ x) (n : ℕ) :
    Real.exp (-2 * n * t) ≤ x ^ n := by
  rw [show (-2 : ℝ) * n * t = n * (-(2*t)) by ring, Real.exp_nat_mul]
  gcongr
  apply le_trans _ hx
  rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by linarith)]
  apply le_trans _ (Real.add_one_le_exp _)
  rw [← one_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- Vanishing order from smallness on a circle near 1, with
explicit dependence on its depth y. -/
lemma arc_vanishing {f : ℂ → ℂ} {y G : ℝ} (hy : 0 < y) (hy' : y ≤ 1/8)
    (hG : 0 < G) (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hi : ∀ n, ∃ a : ℤ, coeff n (taylorSeries 0 f) = a)
    (hOuter : ∀ z, ‖z‖ = 1 - y^2 → ‖f z‖ ≤ Real.exp G)
    (hInner : ∀ z, ‖(1 - y : ℂ) - z‖ = y/2 → ‖f z‖ ≤ Real.exp (-32 * G/y))
    (N : ℕ) (hN : N * y^2 ≤ G) :
    ↑N ≤ analyticOrderAt f 0 := by
  have h0 := hf 0 (by simp)
  rw [natCast_le_analyticOrderAt_iff_coeff_taylorSeries h0]
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn' : n ≤ analyticOrderAt f 0 :=
      (natCast_le_analyticOrderAt_iff_coeff_taylorSeries h0 n).mpr
        fun i h => ih i h (h.trans hn)
    have hnG : n * y^2 ≤ G :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.le) (sq_nonneg y)).trans hN
    suffices h : ‖coeff n (taylorSeries 0 f)‖ ≤ Real.exp (3*G - 4*G) by
      obtain ⟨a, ha⟩ := hi n
      rw [ha, Complex.norm_intCast] at h
      have : a = 0 := Int.abs_lt_one_iff.mp
        (by exact_mod_cast h.trans_lt (Real.exp_lt_one_iff.mpr (by linarith)))
      simp [ha, this]
    have ha : ‖(1-y : ℂ)‖ = 1-y := by
      simpa using Complex.norm_of_nonneg (show 0 ≤ 1-y by linarith)
    refine arc (a := 1-y) (r := y/2) (R := 1-y^2) (by positivity)
      (by rw [ha]; linarith) (by rw [ha]; nlinarith) (by positivity)
      (hf.mono (closedBall_subset_ball (by nlinarith))) hn' ?_ ?_
    · intro z hz
      grw [hOuter z hz, ← pow_loss (sq_nonneg y) (by nlinarith) hz.ge]
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    · intro z hz
      have hl : 1 - 2*y ≤ ‖z‖ := by
        linarith [norm_sub_norm_le (1 - y : ℂ) z]
      grw [hInner z hz, ← pow_loss (by positivity) (by linarith) hl]
      rw [← Real.exp_add, Real.exp_le_exp, ha]
      field_simp
      nlinarith

/- ## Tate cusp propagation -/

open Complex
open scoped Real

private lemma inner_circle {y : ℝ} {q : ℂ} (hy : 0 < y) (hy' : y ≤ 1/8)
    (hq : ‖1 - y - q‖ = y/2) :
    ∃ z : ℂ, 0 < z.im ∧ ‖z‖ ≤ 20/y ∧ ‖exp (2*π*I*z)‖ ≤ Real.exp (-1/y) ∧
      exp (2*π*I*(-1/z)) = q := by
  have ha : ‖(1-y : ℂ)‖ = 1-y := by
    simpa using Complex.norm_of_nonneg (show 0 ≤ 1-y by linarith)
  have hq0 : 0 < ‖q‖ := by linarith [norm_sub_norm_le (1-y : ℂ) q]
  have hr : (log q).re ≤ -y/2 := by
    have := norm_sub_norm_le q (1-y)
    rw [norm_sub_rev q, hq, ha] at this
    rw [log_re]
    linarith [Real.log_le_sub_one_of_pos hq0]
  have hl : y/2 ≤ ‖log q‖ := by linarith [(abs_le.mp (abs_re_le_norm (log q))).1]
  have hl0 := (half_pos hy).trans_le hl
  have hx : ‖q - 1‖ ≤ y/2 + y := by
    rw [norm_sub_rev, ← hq]
    simpa [abs_of_pos hy, show 1 - y - q + y = 1 - q by ring] using norm_add_le (1 - y - q) (y : ℂ)
  have hu : ‖log q‖ ≤ 3*y := by
    have := norm_log_one_add_half_le_self (z := q-1) (by linarith)
    rw [add_sub_cancel] at this
    linarith
  let z := -(2*π*I) / log q
  have hz : 1/(4*y) ≤ z.im := by
    have : z.im = 2 * π * (-(log q).re) / ‖log q‖^2 := by
      simp [z, Complex.div_im, normSq_eq_norm_sq]
    rw [this]
    calc
      _ ≤ 2 * 3 * (y/2) / (3*y)^2 := by field_simp; norm_num
      _ ≤ _ := by
        have hr0 : 0 ≤ -(log q).re := by linarith
        gcongr <;> linarith [Real.pi_gt_three]
  refine ⟨z, lt_of_lt_of_le (by positivity) hz, ?_, ?_, ?_⟩
  · unfold z
    rw [norm_div, norm_neg, norm_mul, norm_mul, norm_I, norm_ofNat, mul_one,
      Complex.norm_of_nonneg Real.pi_pos.le]
    grw [Real.pi_lt_four, ← hl]
    field_simp
    norm_num
  · rw [norm_exp, Real.exp_le_exp]
    have : (2*π*I*z).re = -(2*π*z.im) := by simp
    rw [this, neg_div, neg_le_neg_iff]
    grw [← hz, ← Real.pi_gt_three]
    field_simp
    norm_num
  · have : 2*π*I*(-1/z) = log q := by unfold z; field_simp [I_ne_zero, Real.pi_ne_zero]
    rw [this, exp_log (norm_pos_iff.mp hq0)]

namespace Param

def y (p : Param) := (p.depth : ℝ)⁻¹

/-- Numerical conditions sufficient for Tate propagation. -/
structure ArcConditions (p : Param) (G : ℝ) : Prop where
  y_pos : 0 < p.y
  y_le : p.y ≤ 1/8
  pos : 0 < G
  order : (↑(p.depth ^ 2 * p.k : ℕ)) * p.y^2 ≤ G
  outer :
    (p.d * (p.d * (p.k : ℝ))) *
      (Real.exp ((p.1 : ℝ)^2 * p.k) *
        (10^6 / (p.y^2)^7) ^ (12*p.k + total p.d)) ≤ Real.exp G
  inner :
    (20/p.y) ^ (12*p.k) * Real.exp (-((p.1 : ℝ)^43 * p.k)) ≤
      Real.exp (-32 * G / p.y)

end Param

lemma obstruction_tate (rank : Rank)
    (h : ∀ᶠ p : Param in large, ∃ G, p.ArcConditions G) :
    Obstruction (1/(2*π*I)) := by
  refine ⟨1, one_pos, (fun z => 20 * (↑(z^40 : ℕ) : ℝ)), ?_⟩
  filter_upwards [rank.vanishing, h] with p hv hac
  obtain ⟨G, ac⟩ := hac
  intro P hd
  refine hd.nz (hv P fun r hr => ?_)
  refine arc_vanishing ac.y_pos ac.y_le ac.pos
    (fun q hq => P.analyticAt_testCusp _ _ _ (by simpa using hq)) ?_ ?_ ?_ _ ac.order
  · intro n
    simpa using P.exists_int_coeff_taylorSeries_testCusp r 1 0 n
  · intro q hq
    apply (P.norm_testCusp_le _ (hd.coefficients _ hr) hq.le
      (sub_lt_self _ (pow_pos ac.y_pos 2)) le_rfl (by simp) (by simp)).trans
    simpa using ac.outer
  · intro q hq
    obtain ⟨z, hz, hzn, hq', he⟩ := inner_circle ac.y_pos ac.y_le hq
    rw [← he, rank.inversion _ _ _ hz, norm_mul, norm_pow]
    apply le_trans _ ac.inner
    have := ac.y_pos
    gcongr
    exact hd.small r hr _ z (by simpa [Param.y] using hq')
      (by simpa [Param.y, Param.depth] using hzn)

end OAI.NumberTheory.Transcendence.Exponential.ME
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Blocks ===
section


/- # A block-divisibility phenomenon in the frame recurrence

Let `M_i` be the 2-by-2 matrix in that recurrence, before
dividing by `6*(i+1)`. The product of p consecutive `M_i`'s
centered at a multiple of p vanishes modulo p (prime p ≥ 5).
This is because of the reflection identity

  M(j) M(0) M(−j) = det * (1 − 36j²) * M(0),

where det = b² − a³ is a scalar.

We work in an arbitrary commutative ring.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den

variable {R : Type*} [CommRing R] (a b : R)

def mat (i : R) (w : R × R) : R × R :=
  let x := (6*i+1) * w.1
  let y := (6*i-1) * w.2
  (-b * x - a * y, -(a^2) * x - b * y)

lemma mat_smul (i c : R) (w : R × R) :
    mat a b i (c • w) = c • mat a b i w := by
  ext <;> simp [mat] <;> ring

lemma reflection (i : R) (w : R × R) :
    mat a b i (mat a b 0 (mat a b (-i) w)) =
      ((b^2 - a^3) * (1-36*i^2)) • mat a b 0 w := by
  ext <;> simp [mat] <;> ring

/-- Iterate for the stated number of steps starting at index i. -/
def evolve (i : R) (w : R × R) : ℕ → R × R
  | 0 => w
  | n+1 => mat a b (i+n) (evolve i w n)

lemma evolve_add (i : R) (w : R × R) (k n : ℕ) :
    evolve a b i w (k+n) = evolve a b (i+k) (evolve a b i w k) n := by
  induction n with
  | zero => simp [evolve]
  | succ n ih => rw [← Nat.add_assoc, evolve, ih, evolve,
      Nat.cast_add, add_assoc]

lemma evolve_smul (i c : R) (w : R × R) (n : ℕ) :
    evolve a b i (c • w) n = c • evolve a b i w n := by
  induction n with
  | zero => simp [evolve]
  | succ n ih => rw [evolve, ih, mat_smul, evolve]

lemma evolve_map {S : Type*} [CommRing S] (f : R →+* S)
    (i : R) (w : R × R) (n : ℕ) :
    Prod.map f f (evolve a b i w n) =
      evolve (f a) (f b) (f i) (Prod.map f f w) n := by
  induction n with
  | zero => simp [evolve]
  | succ n ih =>
    rw [evolve, evolve, ← ih]
    simp [Prod.map, mat, map_ofNat]

private lemma symmetric (h : ℕ) (w : R × R) :
    evolve a b (-h) w (2*h+1) =
      (∏ j ∈ Finset.Icc 1 h, (b^2-a^3) * (1-36*(j:R)^2)) • mat a b 0 w := by
  induction h generalizing w with
  | zero => simp [evolve]
  | succ h ih =>
    rw [show 2*(h+1)+1 = (1+(2*h+1))+1 by omega, evolve, evolve_add,
      show -(↑(h+1):R) + ↑(1+(2*h+1)) = ↑(h+1) by push_cast; ring,
      show -(↑(h+1):R) + ↑(1:ℕ) = -h by push_cast; ring,
      ih, mat_smul]
    rw [evolve, evolve, Nat.cast_zero, add_zero, reflection,
      Finset.prod_Icc_succ_top (by omega), ← mul_smul]

private lemma vanish {p h : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hh : 2*h+1 = p) (hz : (p:R) = 0) (w : R × R) :
    evolve a b (-h) w p = 0 := by
  have h3 : p % 3 ≠ 0 := by
    intro he
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero he)
    omega
  let j := (p+1)/6
  have hj : j ∈ Finset.Icc 1 h := Finset.mem_Icc.mpr (by unfold j; omega)
  have hj0 : 1 - 36 * (j:R)^2 = 0 := by
    rw [show (1:R) - 36 * j^2 = -((6*j+1) * (6*j-1)) by ring]
    rcases show 6*j+1 = p ∨ 6*j = p+1 by unfold j; omega with e|e
    · have h := congrArg (Nat.cast : ℕ → R) e
      push_cast at h
      rw [h, hz, zero_mul, neg_zero]
    · have h := congrArg (Nat.cast : ℕ → R) e
      push_cast at h
      rw [h, hz, zero_add, sub_self, mul_zero, neg_zero]
  rw [← hh, symmetric, Finset.prod_eq_zero hj (by rw [hj0, mul_zero]), zero_smul]

private lemma block {p h : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hh : 2*h+1 = p)
    (k : ℕ) (w : R × R) :
    ∃ v, evolve a b (↑(h+1+k*p)) w p = (p:R) • v := by
  let f := Ideal.Quotient.mk (Ideal.span {(p:R)})
  have ker (x) : f x = 0 ↔ (p:R) ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hz := (ker p).mpr dvd_rfl
  rw [map_natCast] at hz
  have hi : f (↑(h+1+k*p)) = -h := by
    rw [map_natCast, eq_neg_iff_add_eq_zero, ← Nat.cast_add,
      show h+1+k*p+h = p+k*p by omega, Nat.cast_add, Nat.cast_mul, hz]
    ring
  have e : Prod.map f f (evolve a b (↑(h+1+k*p)) w p) = 0 := by
    rw [evolve_map, hi]
    exact vanish _ _ hp hp3 hh hz _
  obtain ⟨x,hx⟩ := (ker _).mp (congrArg Prod.fst e)
  obtain ⟨y,hy⟩ := (ker _).mp (congrArg Prod.snd e)
  exact ⟨⟨x,y⟩, Prod.ext hx hy⟩

/-- How many whole blocks fit in n steps (conservative). -/
def gain (p n : ℕ) : ℕ := if 3 < p then n/p - 1 else 0

theorem gain_evolve {p : ℕ} (hp : p.Prime) (w : R × R) (n : ℕ) :
    ∃ v, evolve a b 0 w n = (p:R) ^ gain p n • v := by
  set g := gain p n
  by_cases hg : g = 0
  · simp [hg]
  have hp3 : 3 < p := by unfold g gain at hg; split at hg <;> omega
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have iter (k : ℕ) :
      ∃ v, evolve a b 0 w (h+1+k*p) = (p:R)^k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨v,hv⟩ := ih
      obtain ⟨u,hu⟩ := block a b hp hp3 hh.symm k v
      refine ⟨u, ?_⟩
      rw [Nat.succ_mul, ← Nat.add_assoc, evolve_add, hv, zero_add,
        evolve_smul, hu, pow_succ, mul_smul]
  have hn : h+1+g*p ≤ n := by
    have e : g = n/p - 1 := if_pos hp3
    have := Nat.div_mul_le_self n p
    rw [show n/p = g+1 by omega, Nat.succ_mul] at this
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨v,hv⟩ := iter g
  rw [hm, evolve_add, hv, evolve_smul]
  exact ⟨_,rfl⟩

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Fees ===
section


/- # Universal denominators

The p-valuation of n! is bounded by gain + fee, where gain is
the block-divisibility saving and the remaining fee is of size
O(n/p² + min(1,n/p)).

In products with up to r factors, at total order n, we charge
O(n/p² + min(r,n/p)). The second term reflects the loss of at
most one block per factor, while the first covers higher powers
and bad primes.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den

def fee (p r n : ℕ) := (9*n)/p^2 + min r (n/p)

lemma fee_add (p r s n k : ℕ) :
    fee p r n + fee p s k ≤ fee p (r+s) (n+k) := by
  unfold fee
  rw [Nat.mul_add]
  have h₁ : n/p + k/p ≤ (n+k)/p := Nat.div_add_div_le_add_div
  have h₂ : (9*n)/p^2 + (9*k)/p^2 ≤ (9*n+9*k)/p^2 := Nat.div_add_div_le_add_div
  omega

lemma covers {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p n.factorial ≤ fee p 1 n + gain p n := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 := Nat.pow_pos hp.pos (n := 2)
  unfold fee gain
  split
  · have recu (m : ℕ) :
        padicValNat p m.factorial = padicValNat p (m/p).factorial + m/p :=
      (padicValNat_mul_div_factorial m).symm.trans (padicValNat_factorial_mul _)
    rw [recu n, recu (n/p), Nat.div_div_eq_div_mul, ← pow_two]
    have h := padicValNat_factorial_le p (n/p^2)
    have h' : 2*(n/p^2) ≤ (9*n)/p^2 := by
      rw [Nat.le_div_iff_mul_le hp2, Nat.mul_assoc]
      have := Nat.div_mul_le_self n (p^2)
      omega
    omega
  · have h := padicValNat_factorial_le p n
    have h' : n ≤ (9*n)/p^2 := by
      rw [Nat.le_div_iff_mul_le hp2, Nat.mul_comm 9]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : p ≤ 3) 2)
    rw [Nat.add_zero]
    exact (h.trans h').trans (Nat.le_add_right _ _)

def primes (n : ℕ) := (Finset.range (9*n+1)).filter Nat.Prime

lemma mem_primes {n p : ℕ} : p ∈ primes n ↔ p ≤ 9*n ∧ p.Prime := by
  simp [primes]

def bill (r n : ℕ) := ∏ p ∈ primes n, p ^ fee p r n

lemma fee_dvd {p : ℕ} (hp : p.Prime) (r n : ℕ) : p ^ fee p r n ∣ bill r n := by
  by_cases h : p ≤ 9*n
  · exact Finset.dvd_prod_of_mem _ (mem_primes.mpr ⟨h,hp⟩)
  · have h₂ := Nat.le_mul_of_pos_right p hp.pos
    simp [fee, pow_two, Nat.div_eq_of_lt (by omega : 9*n < p*p),
      Nat.div_eq_of_lt (by omega : n < p)]

lemma bill_add (r s n k : ℕ) : bill r n * bill s k ∣ bill (r+s) (n+k) := by
  have aux {i j} (h : j ≤ n+k) :
      bill i j ∣ ∏ p ∈ primes (n+k), p ^ fee p i j :=
    Finset.prod_dvd_prod_of_subset _ _ _ fun p hp =>
      let ⟨hle,hp'⟩ := mem_primes.mp hp
      mem_primes.mpr ⟨by omega, hp'⟩
  refine dvd_trans (Nat.mul_dvd_mul (aux (by omega)) (aux (by omega))) ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
  rw [← pow_add]
  exact pow_dvd_pow _ (fee_add ..)

/-- Common denominator, including input denominators m and factors of 6. -/
def den (m r n : ℕ) := m^r * 6^n * bill r n

lemma den_pos {m : ℕ} (hm : 0 < m) (r n : ℕ) : 0 < den m r n :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hm) (Nat.pow_pos (by decide)))
    (Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr
      fun _ h => (Nat.pow_pos (mem_primes.mp h).2.pos).ne')

lemma den_add (m r s n k : ℕ) :
    den m r n * den m s k ∣ den m (r+s) (n+k) := by
  unfold den
  rw [mul_mul_mul_comm, mul_mul_mul_comm (m^r), ← pow_add, ← pow_add]
  exact Nat.mul_dvd_mul dvd_rfl (bill_add ..)

lemma den_mono {m r s n : ℕ} (h : r ≤ s) : den m r n ∣ den m s n := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  exact dvd_trans (dvd_mul_right ..) (den_add m r t n 0)

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Bill ===
section


/- # Cost of universal denominators

Sum the fees times log p. For the tail part we use convergence
of ∑ log p / p²; for the lost-block part Chebyshev's bound summed
over depth j ≤ r, applied to primes ≤ n/j.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den

open Real

private lemma tail :
    ∃ C : ℝ, ∀ n : ℕ,
      ∑ p ∈ primes n, (↑(9*n / p^2 : ℕ) : ℝ) * log p ≤ n * C := by
  let f (p : ℕ) := 1 / (p:ℝ) ^ (3/2:ℝ)
  have hf : Summable f := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine ⟨18 * ∑' p, f p, fun n => ?_⟩
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hf.sum_le_tsum (primes n) (by intros; unfold f; positivity)) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have h : 0 < (p:ℝ) := by exact_mod_cast (mem_primes.mp hp).2.pos
  refine (mul_le_mul (Nat.cast_div_le (m := 9*n) (n := p^2)) (Real.log_le_rpow_div h.le (by norm_num : (0:ℝ)<1/2))
    (Real.log_natCast_nonneg p) (by positivity)).trans (le_of_eq ?_)
  push_cast
  unfold f
  have e : (p:ℝ)^2 = (p:ℝ)^(1/2:ℝ) * (p:ℝ)^(3/2:ℝ) := by
    rw [← Real.rpow_add h, ← Real.rpow_two]
    norm_num
  rw [e]
  field_simp
  ring

private lemma loss (n r : ℕ) :
    ∑ p ∈ primes n, ((min r (n/p) : ℕ) : ℝ) * log p ≤ n * log 4 * (1 + log r) := by
  have rep (p : ℕ) : ((min r (n/p) : ℕ) : ℝ) * log p =
      ∑ j ∈ Finset.Icc 1 r, if j ≤ n/p then log p else 0 := by
    rw [← Finset.sum_filter, show (Finset.Icc 1 r).filter (· ≤ n/p) =
      Finset.Icc 1 (min r (n/p)) by ext; simp [and_assoc]]
    simp
  simp_rw [rep]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log r)
    (by positivity))
  rw [Finset.sum_comm, harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j from (Finset.mem_Icc.mp hj).1)
  push_cast
  rw [← Finset.sum_filter, mul_comm (n:ℝ), mul_assoc, ← div_eq_mul_inv]
  refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (by positivity))
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => Real.log_natCast_nonneg p)
  intro p hp
  obtain ⟨hp,h⟩ := Finset.mem_filter.mp hp
  have prime := (mem_primes.mp hp).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨prime.pos, Nat.le_floor ?_⟩, prime⟩
  rw [le_div_iff₀ hj', mul_comm]
  exact_mod_cast (Nat.le_div_iff_mul_le prime.pos).mp h

theorem log_den {m : ℕ} (hm : 0 < m) :
    ∃ C : ℝ, ∀ r n : ℕ,
      log (den m r n) ≤ r * log m + n * (C + log 4 * log r) := by
  obtain ⟨C,hC⟩ := tail
  refine ⟨log 6 + C + log 4, fun r n => ?_⟩
  have hne (p : ℕ) (hp : p ∈ primes n) : (p:ℝ)^fee p r n ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (mem_primes.mp hp).2.ne_zero)
  unfold den bill
  push_cast
  rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hne),
    Real.log_mul (by positivity) (by positivity), Real.log_prod hne]
  simp only [Real.log_pow, fee, Nat.cast_add]
  simp_rw [add_mul, Finset.sum_add_distrib]
  linarith [hC n, loss n r]

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.CMSpec ===
section


/- # CM binomial exclusion input (paper 3)

This is a prerequisite from the multiplicative-independence argument.
We phrase the period hypothesis purely analytically, in terms of scaled
Eisenstein series. `Ω` corresponds to a holomorphic period on a CM elliptic
curve. The statement gives fixed-degree separation for both twists by
periods `Ω` and `2πi/Ω`.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Complex ModularForm
open UpperHalfPlane hiding I
open scoped Real

def CMSeparation : Prop :=
  ∀ (τ : ℍ) (Ω : ℂ), Ω ≠ 0 → (minpoly ℚ (τ : ℂ)).natDegree = 2 →
    E₄ τ / (Ω / (2 * π * I)) ^ 4 ∈ qbar →
    E₆ τ / (Ω / (2 * π * I)) ^ 6 ∈ qbar →
    ∀ α : qbar, Separated (Ω * exp α) ∧ Separated ((2 * π * I) / Ω * exp α)

end OAI.NumberTheory.Transcendence.Exponential.ME
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Hecke ===
section


/- # Upper triangular Hecke representatives

Integral matrices of positive determinant n, modulo SL(2, ℤ) on the left,
have unique normalized upper triangular representatives. We index them
by pairs (d, b) with d | n and 0 ≤ b < d. Right multiplication by SL(2, ℤ)
induces permutations.
-/


namespace OAI.NumberTheory.Transcendence

open Matrix
open scoped MatrixGroups

/-- Upper triangular representatives for determinant n (empty when n = 0). -/
abbrev Hecke (n : ℕ) := (d : ↥n.divisors) × Fin d.val

namespace Hecke

variable {n : ℕ}

section

variable (h : Hecke n)

def d := h.1.val
def b := h.2.val
def a := n / h.d

/-- Normalized representative. -/
def mat : Matrix (Fin 2) (Fin 2) ℤ :=
  !![h.a, h.b; 0, h.d]

lemma b_lt : h.b < h.d := h.2.isLt

lemma d_pos : 0 < h.d := lt_of_le_of_lt (Nat.zero_le _) h.b_lt

lemma mem_divisors : h.d ∈ n.divisors := h.1.property

lemma d_dvd : h.d ∣ n := (Nat.mem_divisors.mp h.mem_divisors).1

lemma ad : h.a * h.d = n := Nat.div_mul_cancel h.d_dvd

lemma pos (_h : Hecke n) : 0 < n := Nat.pos_of_ne_zero (Nat.mem_divisors.mp _h.mem_divisors).2

lemma d_le : h.d ≤ n := Nat.le_of_dvd h.pos h.d_dvd

lemma a_pos : 0 < h.a := Nat.div_pos h.d_le h.d_pos

lemma a_le : h.a ≤ n := Nat.div_le_self ..

lemma det : h.mat.det = (n : ℤ) := by
  simpa [mat, det_fin_two] using congrArg (Nat.cast (R := ℤ)) h.ad

end

lemma ext {h h' : Hecke n} (hd : h.d = h'.d) (hb : h.b = h'.b) : h = h' := by
  rcases h with ⟨⟨d, _⟩, b⟩
  rcases h' with ⟨⟨d', _⟩, b'⟩
  change d = d' at hd
  subst d'
  have : b = b' := Fin.ext hb
  subst b'
  rfl

lemma card (n : ℕ) : Fintype.card (Hecke n) = ∑ d ∈ n.divisors, d := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  exact Finset.sum_attach n.divisors id

/-- The distinguished representative diag(n, 1). -/
def high (hn : 0 < n) : Hecke n := ⟨⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩⟩, ⟨0, one_pos⟩⟩

lemma high_d (hn : 0 < n) : (high hn).d = 1 := rfl
lemma high_b (hn : 0 < n) : (high hn).b = 0 := rfl
lemma high_a (hn : 0 < n) : (high hn).a = n := Nat.div_one n

lemma of_d_one {h : Hecke n} (hd : h.d = 1) : h = high h.pos :=
  ext hd (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (h.b_lt.trans_eq hd)))


/-- Row reduction: make lower left zero and lower right nonnegative. -/
lemma triangularize (M : (Matrix (Fin 2) (Fin 2) ℤ)) :
    ∃ γ : SL(2, ℤ), (γ.val * M) 1 0 = 0 ∧ 0 ≤ (γ.val * M) 1 1 := by
  induction h : (M 1 0).natAbs using Nat.strong_induction_on generalizing M with
  | h i ih =>
    by_cases hc : M 1 0 = 0
    · rcases le_total 0 (M 1 1) with hd|hd
      · exact ⟨1, by simpa using And.intro hc hd⟩
      · exact ⟨⟨-1, by simp [det_neg]⟩, by simp [hc, hd]⟩
    let γ : SL(2, ℤ) := ⟨!![0, -1; 1, -(M 0 0 / M 1 0)], by simp⟩
    have he : (γ.val * M) 1 0 = M 0 0 % M 1 0 := by
      simp [mul_apply, Fin.sum_univ_two, γ, Int.emod_def, sub_eq_add_neg, mul_comm (M 1 0)]
    have hlt : ((γ.val * M) 1 0).natAbs < i := by
      rw [he]
      have := Int.emod_nonneg (M 0 0) hc
      have := Int.emod_lt (M 0 0) hc
      omega
    obtain ⟨δ, hδ⟩ := ih _ hlt (γ.val * M) rfl
    exact ⟨δ * γ, by rw [show (δ * γ).val = δ.val * γ.val from rfl, mul_assoc]; exact hδ⟩

private lemma factor_upper (M : (Matrix (Fin 2) (Fin 2) ℤ)) (hn : 0 < n) (hM : M.det = n) (hc : M 1 0 = 0)
    (hd : 0 ≤ M 1 1) :
    ∃ (γ : SL(2, ℤ)) (h : Hecke n), M = γ.val * h.mat := by
  rw [det_fin_two, hc, mul_zero, sub_zero] at hM
  have hp : 0 < M 0 0 * M 1 1 := by rw [hM]; exact_mod_cast hn
  have ha := pos_of_mul_pos_left hp hd
  have hd' := pos_of_mul_pos_right hp ha.le
  have hprod : (M 0 0).toNat * (M 1 1).toNat = n := by
    zify
    simpa [ha.le, hd] using hM
  have hmem : (M 1 1).toNat ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨dvd_of_mul_left_eq _ hprod, hn.ne'⟩
  let r := M 0 1 % M 1 1
  have hr : 0 ≤ r := Int.emod_nonneg _ hd'.ne'
  have hr' : r < M 1 1 := Int.emod_lt_of_pos _ hd'
  have hlt : r.toNat < (M 1 1).toNat := by omega
  let h : Hecke n := ⟨⟨_, hmem⟩, ⟨_, hlt⟩⟩
  have ha' : h.a = (M 0 0).toNat :=
    Nat.eq_of_mul_eq_mul_right h.d_pos (h.ad.trans hprod.symm)

  refine ⟨⟨!![1, M 0 1 / M 1 1; 0, 1], by simp⟩, h, ?_⟩
  rw [mat, ha', Int.toNat_of_nonneg ha.le, show (h.d : ℤ) = _ from Int.toNat_of_nonneg hd,
    show (h.b : ℤ) = _ from Int.toNat_of_nonneg hr]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, hc]
  rw [mul_comm]
  exact (Int.emod_add_mul_ediv _ _).symm

theorem factor (M : (Matrix (Fin 2) (Fin 2) ℤ)) (hn : 0 < n) (hM : M.det = n) :
    ∃ (γ : SL(2, ℤ)) (h : Hecke n), M = γ.val * h.mat := by
  obtain ⟨δ, hc, hd⟩ := triangularize M
  obtain ⟨γ, h, he⟩ := factor_upper (δ.val * M) hn (by simp [hM]) hc hd
  exact ⟨δ⁻¹ * γ, h, by
    rw [show (δ⁻¹ * γ).val = (δ⁻¹).val * γ.val from rfl, mul_assoc, ← he, ← mul_assoc, show (δ⁻¹).val * δ.val = (δ⁻¹ * δ).val from rfl, inv_mul_cancel, show (1 : SL(2, ℤ)).val = 1 from rfl, one_mul]⟩

theorem unique (γ : SL(2, ℤ)) {h h' : Hecke n} (he : γ.val * h.mat = h'.mat) :
    h = h' := by
  have h10 : γ 1 0 = 0 := by
    have he' : γ 1 0 * (h.a : ℤ) = 0 := by
      simpa [mul_apply, Fin.sum_univ_two, mat] using congrArg (fun M => M 1 0) he
    exact (mul_eq_zero.mp he').resolve_right (by exact_mod_cast h.a_pos.ne')
  have hd : γ 1 1 * (h.d : ℤ) = h'.d := by
    simpa [mul_apply, Fin.sum_univ_two, mat, h10] using congrArg (fun M => M 1 1) he
  have hdet := γ.det_coe
  rw [det_fin_two, h10, mul_zero, sub_zero] at hdet
  obtain (⟨h00, h11⟩|⟨-, h11⟩) := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet
  · rw [h11, one_mul] at hd
    have hb : (h.b : ℤ) + γ 0 1 * h.d = h'.b := by
      simpa [mul_apply, Fin.sum_univ_two, mat, h00] using congrArg (fun M => M 0 1) he
    have hr := Int.add_mul_emod_self_right (h.b : ℤ) (γ 0 1) h.d
    rw [hb, Int.emod_eq_of_lt (by omega) (hd.symm ▸ by exact_mod_cast h'.b_lt),
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast h.b_lt)] at hr
    exact ext (by omega) (by omega)
  · rw [h11, neg_one_mul] at hd
    have := h.d_pos
    omega

theorem exists_perm (n : ℕ) (γ : SL(2, ℤ)) :
    ∃ e : Equiv.Perm (Hecke n), ∀ h : Hecke n, ∃ δ : SL(2, ℤ),
      h.mat * γ.val = δ.val * (e h).mat := by
  choose δ f he using fun h : Hecke n => factor (h.mat * γ.val) h.pos (by simp [h.det])
  have hi : Function.Injective f := by
    intro h h' hh
    let α := δ h' * (δ h)⁻¹
    have hm : α.val * h.mat * γ.val = h'.mat * γ.val := by
      rw [mul_assoc, he, he, ← mul_assoc, show α.val * (δ h).val = (α * δ h).val from rfl, hh, show α * δ h = δ h' from inv_mul_cancel_right _ _]
    apply unique α
    have hm' := congrArg (· * (γ⁻¹).val) hm
    simp only [mul_assoc, show γ.val * (γ⁻¹).val = (γ * γ⁻¹).val from rfl, mul_inv_cancel, show (1 : SL(2, ℤ)).val = 1 from rfl, mul_one] at hm'
    exact hm'
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hi), fun h => ⟨δ h, he h⟩⟩

/-- Right action by γ on normalized representatives. -/
def perm (n : ℕ) (γ : SL(2, ℤ)) : Equiv.Perm (Hecke n) := (exists_perm n γ).choose

theorem perm_spec (γ : SL(2, ℤ)) (h : Hecke n) :
    ∃ δ : SL(2, ℤ), h.mat * γ.val = δ.val * (perm n γ h).mat :=
  (exists_perm n γ).choose_spec h

end Hecke
end OAI.NumberTheory.Transcendence
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Ramanujan ===
section


/- # Eisenstein series and Ramanujan's differential equations

Connect our ME disk functions to Mathlib modular forms. Prove Ramanujan's equations
by observing that the differences would be level-one cusp forms of small weight.
Also some preliminaries on analytic functions on the upper half-plane expressed via q.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology


/-- The period-one Fourier parameter. -/
def qmap : ℂ → ℂ := Function.Periodic.qParam 1

lemma qmap_apply (z : ℂ) : qmap z = exp ((2 * π * I) * z) := by
  simp [qmap, Function.Periodic.qParam]

lemma norm_qmap_lt (z : ℍ) : ‖qmap z‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one one_pos z.im_pos

lemma exists_qmap {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) : ∃ z : ℍ, qmap z = q :=
  ⟨⟨_, Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩,
    Function.Periodic.qParam_right_inv one_ne_zero hq0⟩

lemma hasDerivAt_qmap (z : ℂ) : HasDerivAt qmap ((2 * π * I) * qmap z) z := by
  rw [funext qmap_apply]
  simpa [mul_comm ((2 * π * I))] using ((hasDerivAt_id' z).const_mul ((2 * π * I))).cexp


lemma tendsto_qmap : Tendsto (fun z : ℍ => qmap z) atImInfty (𝓝 0) :=
  qParam_tendsto_atImInfty one_pos

/-- A function expressed via an analytic disk function. -/
structure InQ (f : ℍ → ℂ) (g : ℂ → ℂ) : Prop where
  an {q : ℂ} : ‖q‖ < 1 → AnalyticAt ℂ g q
  eq (z : ℍ) : f z = g (qmap z)

namespace InQ

variable {f : ℍ → ℂ} {g : ℂ → ℂ}

lemma tendsto (h : InQ f g) : Tendsto f atImInfty (𝓝 (g 0)) := by
  rw [funext h.eq]
  exact (h.an (by simp)).continuousAt.tendsto.comp tendsto_qmap

lemma diff (h : InQ f g) : InQ (D f) (fun q => q * deriv g q) := by
  refine ⟨fun hq => analyticAt_id.mul (h.an hq).deriv, fun z => ?_⟩
  have he : f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] g ∘ qmap := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, h.eq, ofComplex_apply_of_im_pos hw]
    rfl
  rw [normalizedDerivOfComplex, he.deriv_eq,
    ((h.an (norm_qmap_lt z)).differentiableAt.hasDerivAt.comp _ (hasDerivAt_qmap z)).deriv]
  rw [← div_eq_inv_mul, div_eq_iff two_pi_I_ne_zero]
  ring

lemma tendsto_diff (h : InQ f g) : Tendsto (D f) atImInfty (𝓝 0) := by
  simpa only [zero_mul] using h.diff.tendsto

end InQ

lemma inQ_ofHasSum {f : ℍ → ℂ} {a : ℕ → ℂ}
    (h : ∀ z : ℍ, HasSum (fun n => a n * qmap z ^ n) (f z)) :
    InQ f (fun q => ∑' n, a n * q ^ n) := by
  refine ⟨?_, fun z => (h z).tsum_eq.symm⟩
  intro q hq
  simp only [← smul_eq_mul, ← FormalMultilinearSeries.ofScalars_sum_eq]
  apply FormalMultilinearSeries.analyticOnNhd
  obtain ⟨r,hqr,hr⟩ := exists_between hq
  have hr0 : 0 < r := (norm_nonneg q).trans_lt hqr
  obtain ⟨z,hz⟩ := exists_qmap (q := (r : ℂ)) (by simpa [abs_of_pos hr0]) (by exact_mod_cast hr0.ne')
  have hed : edist q 0 < (r.toNNReal : ENNReal) := by
    change edist q 0 < ENNReal.ofReal r
    rwa [edist_dist, dist_zero_right, ENNReal.ofReal_lt_ofReal_iff hr0]
  refine lt_of_lt_of_le hed (FormalMultilinearSeries.le_radius_of_summable _ ?_)
  simpa [hz, norm_mul, abs_of_pos hr0, hr0.le, FormalMultilinearSeries.ofScalars_norm]
    using (h z).summable.norm

lemma sum_E2 (z : ℍ) :
    HasSum (fun n => (eisCoeff 1 (-24) n : ℂ) * qmap z ^ n) (E2 z) := by
  simpa [qmap_apply, eisCoeff] using hasSum_qExpansion_E2 z

lemma sum_modular {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    HasSum (fun n => (qExpansion 1 f).coeff n * qmap z ^ n) (f z) :=
  UpperHalfPlane.hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) z

lemma qexp_E4 (n : ℕ) :
    (qExpansion 1 E₄).coeff n = (eisCoeff 3 240 n : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨2,rfl⟩]
  norm_num [eisCoeff, show bernoulli 4 = -1 / 30 by decide +kernel]

lemma qexp_E6 (n : ℕ) :
    (qExpansion 1 E₆).coeff n = (eisCoeff 5 (-504) n : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨3,rfl⟩]
  norm_num [eisCoeff, show bernoulli 6 = 1 / 42 by decide +kernel]

lemma sum_E4 (z : ℍ) :
    HasSum (fun n => (eisCoeff 3 240 n : ℂ) * qmap z ^ n) (E₄ z) := by
  simpa only [qexp_E4] using sum_modular E₄ z

lemma sum_E6 (z : ℍ) :
    HasSum (fun n => (eisCoeff 5 (-504) n : ℂ) * qmap z ^ n) (E₆ z) := by
  simpa only [qexp_E6] using sum_modular E₆ z

lemma eis_zero (p : ℕ) (c : ℤ) : eis p c 0 = 1 := by
  rw [eis, tsum_eq_single 0 (by intros; rw [zero_pow (by assumption), mul_zero])]
  simp [eisCoeff]

lemma inQ_E2 : InQ E2 eq2 := inQ_ofHasSum sum_E2
lemma tendsto_E2 : Tendsto E2 atImInfty (𝓝 1) := by
  simpa only [eq2, eis_zero] using inQ_E2.tendsto

lemma inQ_E4 : InQ E₄ eq4 := inQ_ofHasSum sum_E4
lemma tendsto_E4 : Tendsto E₄ atImInfty (𝓝 1) := by
  simpa only [eq4, eis_zero] using inQ_E4.tendsto

lemma inQ_E6 : InQ E₆ eq6 := inQ_ofHasSum sum_E6
lemma tendsto_E6 : Tendsto E₆ atImInfty (𝓝 1) := by
  simpa only [eq6, eis_zero] using inQ_E6.tendsto

lemma modular_slash {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2,ℤ)) :
    ⇑f ∣[k] γ = ⇑f :=
  SlashInvariantForm.slash_action_eqn f _ ⟨γ,rfl⟩

lemma sub_slash (k : ℤ) (γ : SL(2,ℤ)) (f g : ℍ → ℂ) :
    (f - g) ∣[k] γ = f ∣[k] γ - g ∣[k] γ := by
  ext z
  simp [SL_slash_apply, sub_mul]

private lemma low {k : ℤ} (hk : k < 12) {f : ℍ → ℂ} {a : ℂ}
    (g : ModularForm 𝒮ℒ k) (hg : Tendsto g atImInfty (𝓝 1))
    (hf : MDiff f) (hs : ∀ γ : SL(2,ℤ), f ∣[k] γ = f)
    (ha : Tendsto f atImInfty (𝓝 a)) (z : ℍ) : f z = a * g z := by
  have s (γ : SL(2,ℤ)) : (f - a • ⇑g) ∣[k] γ = f - a • ⇑g := by
    rw [sub_slash, hs, SL_smul_slash, modular_slash]
  let F : CuspForm 𝒮ℒ k :=
    { toFun := f - a • ⇑g
      slash_action_eq' := fun _ ⟨γ,hγ⟩ => hγ ▸ s γ
      holo' := hf.sub ((ModularFormClass.holo g).const_smul _)
      zero_at_cusps' := by
        intro _ hc
        apply (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr
        intro γ _
        rw [s]
        change Tendsto _ atImInfty (𝓝 (0 : ℂ))
        simpa using! ha.sub (hg.const_mul a) }
  apply sub_eq_zero.mp
  change F z = 0
  rw [rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk) F]
  rfl

private lemma low_serre {k : ℤ} (hk : k + 2 < 12)
    (f : ModularForm 𝒮ℒ k) (hf : Tendsto f atImInfty (𝓝 1))
    (hf' : Tendsto (D f) atImInfty (𝓝 0))
    (g : ModularForm 𝒮ℒ (k + 2)) (hg : Tendsto g atImInfty (𝓝 1))
    (z : ℍ) :
    serreDerivative k f z = (-(k : ℂ) * 12⁻¹) * g z := by
  have hd := ModularFormClass.holo f
  refine low hk g hg (serreDerivative_mdifferentiable _ hd)
    (fun γ => serreDerivative_slash_invariant hd (modular_slash f γ)) ?_ z
  rw [serreDerivative_eq]
  simpa using hf'.sub ((tendsto_E2.const_mul ((k : ℂ) * 12⁻¹)).mul hf)

theorem diff_E4 (z : ℍ) : D E₄ z = (E2 z * E₄ z - E₆ z) / 3 := by
  have h := low_serre (k := 4) (by decide) E₄ tendsto_E4 inQ_E4.tendsto_diff E₆ tendsto_E6 z
  rw [serreDerivative_apply] at h
  push_cast at h
  linear_combination h

theorem diff_E6 (z : ℍ) : D E₆ z = (E2 z * E₆ z - E₄ z ^ 2) / 2 := by
  have hg : Tendsto (fun z => E₄ z * E₄ z) atImInfty (𝓝 1) := by simpa using tendsto_E4.mul tendsto_E4
  have h := low_serre (k := 6) (by decide) E₆ tendsto_E6 inQ_E6.tendsto_diff (E₄.mul E₄) hg z
  change _ = _ * (E₄ z * E₄ z) at h
  rw [serreDerivative_apply] at h
  push_cast at h
  linear_combination h

lemma denom_SL (γ : SL(2,ℤ)) (z : ℂ) :
    denom γ z = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) := by
  simp [denom]

lemma E2_slash (γ : SL(2,ℤ)) (z : ℍ) :
    (E2 ∣[(2 : ℤ)] γ) z = E2 z + 12 * ((2 * π * I))⁻¹ * ((γ 1 0 : ℂ) / denom γ z) := by
  rw [E2_slash_action, riemannZeta_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [denom_ne_zero, hπ, I_ne_zero]
  ring_nf
  rw [I_sq]
  ring

private lemma diff_E2_slash (γ : SL(2,ℤ)) (z : ℍ) :
    D (E2 ∣[(2 : ℤ)] γ) z = D E2 z - 12 * (((2 * π * I))⁻¹ * ((γ 1 0 : ℂ) / denom γ z)) ^ 2 := by
  have he : (E2 ∣[(2 : ℤ)] γ) ∘ ofComplex =ᶠ[𝓝 (z : ℂ)]
      fun w => (E2 ∘ ofComplex) w + 12 * ((2 * π * I))⁻¹ * ((γ 1 0 : ℂ) / denom γ w) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, E2_slash, Function.comp_apply, ofComplex_apply_of_im_pos hw]
  have hd : HasDerivAt (denom γ) (γ 1 0 : ℂ) z := by
    rw [funext (denom_SL γ)]
    simpa using ((hasDerivAt_id' (z : ℂ)).const_mul (γ 1 0 : ℂ)).add_const (γ 1 1 : ℂ)
  have he2 := (mdifferentiableAt_iff.mp (E2_mdifferentiable z)).hasDerivAt
  rw [normalizedDerivOfComplex, normalizedDerivOfComplex, he.deriv_eq,
    (he2.fun_add (((hasDerivAt_const _ (γ 1 0 : ℂ)).fun_div hd (denom_ne_zero γ z)).const_mul _)).deriv]
  ring

theorem diff_E2 (z : ℍ) : D E2 z = (E2 z ^ 2 - E₄ z) / 12 := by
  have hd := E2_mdifferentiable
  let f := D E2 - ((12 : ℂ)⁻¹) • (E2 * E2)
  have hfd : MDiff f :=
    (normalizedDerivOfComplex_mdifferentiable hd).sub ((hd.mul hd).const_smul _)
  have hs (γ : SL(2,ℤ)) : f ∣[(4 : ℤ)] γ = f := by
    funext w
    have h := diff_E2_slash γ w
    rw [normalizedDerivOfComplex_SL_slash hd, Pi.sub_apply, E2_slash] at h
    push_cast at h
    change (f ∣[(2 + 2 : ℤ)] γ) w = f w
    dsimp only [f]
    rw [sub_slash, SL_smul_slash, mul_slash_SL2]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, E2_slash]
    rw [show (2 + 2 : ℤ) = 4 by decide]
    linear_combination h
  have ht : Tendsto f atImInfty (𝓝 (-(12 : ℂ)⁻¹)) := by
    simpa using! inQ_E2.tendsto_diff.sub ((tendsto_E2.mul tendsto_E2).const_mul (12 : ℂ)⁻¹)
  have h := low (by decide) E₄ tendsto_E4 hfd hs ht z
  change D E2 z - 12⁻¹ * (E2 z * E2 z) = _ at h
  linear_combination h

lemma hasDerivAt_normalized {f : ℍ → ℂ} (hf : MDiff f) (z : ℍ) :
    HasDerivAt (f ∘ ofComplex) ((2 * π * I) * D f z) z := by
  rw [normalizedDerivOfComplex, mul_inv_cancel_left₀ two_pi_I_ne_zero]
  exact (mdifferentiableAt_iff.mp (hf z)).hasDerivAt

theorem hasDerivAt_E2 (z : ℍ) :
    HasDerivAt (E2 ∘ ofComplex) ((2 * π * I) * ((E2 z ^ 2 - E₄ z) / 12)) z := by
  rw [← diff_E2]
  exact hasDerivAt_normalized E2_mdifferentiable _

theorem hasDerivAt_E4 (z : ℍ) :
    HasDerivAt (E₄ ∘ ofComplex) ((2 * π * I) * ((E2 z * E₄ z - E₆ z) / 3)) z := by
  rw [← diff_E4]
  exact hasDerivAt_normalized (ModularFormClass.holo _) _

theorem hasDerivAt_E6 (z : ℍ) :
    HasDerivAt (E₆ ∘ ofComplex) ((2 * π * I) * ((E2 z * E₆ z - E₄ z ^ 2) / 2)) z := by
  rw [← diff_E6]
  exact hasDerivAt_normalized (ModularFormClass.holo _) _

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Order ===
section


/- # Vanishing on the upper half-plane and at infinity

* `ord z f`: ordinary analytic order.
* `LogQ n f`: polynomial in z with analytic coefficients in q vanishing to
  order ≥ n. In particular `LogQ 0` allows log growth. A periodic function
  of this sort descends holomorphically at q = 0 (with the same order bound).
* `Vanish v n f`: a unified notion at places v of ℍ ∪ {∞}. We work with
  scalar-valued functions. Pieces of an automorphic Wronskian can have log
  growth and need not be periodic.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology


/-- Analytic order at an interior point. -/
def ord (z : ℍ) (f : ℍ → ℂ) : ℕ∞ := analyticOrderAt (f ∘ ofComplex) z

section

variable {f g : ℍ → ℂ}

lemma anOn (hf : MDiff f) : AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet

lemma an (hf : MDiff f) (z : ℍ) : AnalyticAt ℂ (f ∘ ofComplex) (z : ℂ) := anOn hf _ z.im_pos

variable {z : ℍ}

lemma ord_eq_zero (hf : MDiff f) : ord z f = 0 ↔ f z ≠ 0 := by
  rw [ord, (an hf z).analyticOrderAt_eq_zero, Function.comp_apply, ofComplex_apply]

lemma ord_zero (z : ℍ) : ord z 0 = ⊤ := analyticOrderAt_eq_top.mpr (.of_forall fun _ => rfl)

lemma ord_eq_top (hf : MDiff f) : ord z f = ⊤ ↔ f = 0 := by
  constructor
  · intro h
    have he := (anOn hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_im_gt 0).isPreconnected z.im_pos (analyticOrderAt_eq_top.mp h)
    funext w
    simpa only [Function.comp_apply, ofComplex_apply, Pi.zero_apply] using he w.im_pos
  · rintro rfl
    exact ord_zero z

lemma le_ord_add : min (ord z f) (ord z g) ≤ ord z (f + g) :=
  le_analyticOrderAt_add

lemma ord_add_of_lt (h : ord z f < ord z g) : ord z (f + g) = ord z f :=
  analyticOrderAt_add_eq_left_of_lt h

lemma ord_mul (hf : MDiff f) (hg : MDiff g) :
    ord z (f * g) = ord z f + ord z g :=
  analyticOrderAt_mul (an hf z) (an hg z)

lemma ord_pow (hf : MDiff f) (n : ℕ) : ord z (f ^ n) = n • ord z f :=
  analyticOrderAt_pow (an hf z) n

lemma D_germ (f : ℍ → ℂ) (z : ℍ) :
    D f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] (fun _ => ((2 * π * I))⁻¹) * deriv (f ∘ ofComplex) := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  rw [Function.comp_apply, normalizedDerivOfComplex, ofComplex_apply_of_im_pos hw]
  rfl

lemma ord_D (hf : MDiff f) (hz : f z = 0) : ord z (D f) + 1 = ord z f := by
  have h₀ : (f ∘ ofComplex) z = 0 := by rw [Function.comp_apply, ofComplex_apply, hz]
  unfold ord
  rw [analyticOrderAt_congr (D_germ f z),
    analyticOrderAt_mul analyticAt_const (an hf z).deriv,
    analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero two_pi_I_ne_zero), zero_add]
  simpa only [h₀, sub_zero] using (an hf z).analyticOrderAt_deriv_add_one

lemma serre_zero (k : ℂ) : serreDerivative k 0 = 0 := by
  rw [serreDerivative_eq,
    show D 0 = 0 from normalizedDerivOfComplex_const 0]
  ext
  simp

lemma serre_as_add (k : ℂ) (f : ℍ → ℂ) :
    serreDerivative k f = D f + ((fun _ => -(k * 12⁻¹)) * E2) * f := by
  ext
  simp [sub_eq_add_neg]

lemma ord_serre (k : ℂ) (hf : MDiff f) (hz : f z = 0) :
    ord z (serreDerivative k f) + 1 = ord z f := by
  have h := ord_D hf hz
  by_cases htop : ord z (D f) = ⊤
  · have h0 : f = 0 := (ord_eq_top (z := z) hf).mp (by rw [← h, htop]; rfl)
    rw [h0, serre_zero, ord_zero]
    rfl
  rw [serre_as_add, ord_add_of_lt, h]
  rw [ord_mul (mdifferentiable_const.mul E2_mdifferentiable) hf, ← h]
  exact ((ENat.lt_add_one_iff htop).mpr le_rfl).trans_le le_add_self

end

namespace InQ

variable {f f' : ℍ → ℂ} {g g' : ℂ → ℂ}

lemma holo (h : InQ f g) : MDiff f := by
  intro z
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  have he : f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] g ∘ qmap := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, h.eq, ofComplex_apply_of_im_pos hw]
    rfl
  exact ((h.an (norm_qmap_lt z)).differentiableAt.comp _
    (hasDerivAt_qmap z).differentiableAt).congr_of_eventuallyEq he

lemma const (c : ℂ) : InQ (fun _ => c) (fun _ => c) :=
  ⟨fun _ => analyticAt_const, fun _ => rfl⟩

lemma add (h : InQ f g) (h' : InQ f' g') : InQ (f + f') (g + g') :=
  ⟨fun hq => (h.an hq).add (h'.an hq), fun z => congrArg₂ (· + ·) (h.eq z) (h'.eq z)⟩

lemma mul (h : InQ f g) (h' : InQ f' g') : InQ (f * f') (g * g') :=
  ⟨fun hq => (h.an hq).mul (h'.an hq), fun z => congrArg₂ (· * ·) (h.eq z) (h'.eq z)⟩

lemma pow (h : InQ f g) (n : ℕ) : InQ (f ^ n) (g ^ n) :=
  ⟨fun hq => (h.an hq).pow n, fun z => congrArg (· ^ n) (h.eq z)⟩

end InQ


lemma D_coe : D (UpperHalfPlane.coe) = fun _ => ((2 * π * I))⁻¹ := by
  ext z
  have he : (UpperHalfPlane.coe) ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] id := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    rfl
  rw [normalizedDerivOfComplex, he.deriv_eq, deriv_id, mul_one]

/-- Generated from disk functions of order ≥ n by addition and
multiplication by z (or, equivalently, by the universal-cover log q). -/
inductive LogQ (n : ℕ) : (ℍ → ℂ) → Prop
| base {f : ℍ → ℂ} {g : ℂ → ℂ} (h : InQ f g) (ho : n ≤ analyticOrderAt g 0) : LogQ n f
| add {f g : ℍ → ℂ} (hf : LogQ n f) (hg : LogQ n g) : LogQ n (f + g)
| logMul {f : ℍ → ℂ} (hf : LogQ n f) : LogQ n ((UpperHalfPlane.coe) * f)

namespace LogQ

variable {f g : ℍ → ℂ} {m n : ℕ}

lemma holo (h : LogQ n f) : MDiff f := by
  induction h with
  | base h _ => exact h.holo
  | add _ _ ih ih' => exact ih.add ih'
  | logMul _ ih => exact mdifferentiable_coe.mul ih

lemma of_le (hmn : m ≤ n) (h : LogQ n f) : LogQ m f := by
  induction h with
  | base h ho => exact .base h (le_trans (by exact_mod_cast hmn) ho)
  | add _ _ ih ih' => exact ih.add ih'
  | logMul _ ih => exact ih.logMul

lemma of_inQ {a : ℂ → ℂ} (h : InQ f a) : LogQ 0 f := .base h (by simp)

lemma const (c : ℂ) : LogQ 0 (fun _ => c) := of_inQ (.const c)

lemma coe : LogQ 0 (UpperHalfPlane.coe) := by
  simpa only [mul_one] using (show LogQ 0 ((UpperHalfPlane.coe) * 1) from (const 1).logMul)

lemma zero : LogQ n 0 :=
  .base (.const 0) (by rw [analyticOrderAt_eq_top.mpr (.of_forall fun _ => rfl)]; exact le_top)

lemma mul (h : LogQ m f) (h' : LogQ n g) : LogQ (m + n) (f * g) := by
  induction h with
  | base h ho =>
    induction h' with
    | base h' ho' =>
      refine .base (h.mul h') ?_
      rw [analyticOrderAt_mul (h.an (by simp)) (h'.an (by simp)), Nat.cast_add]
      exact add_le_add ho ho'
    | add _ _ ih ih' => rw [mul_add]; exact ih.add ih'
    | logMul _ ih => rw [mul_left_comm]; exact ih.logMul
  | add _ _ ih ih' => rw [add_mul]; exact ih.add ih'
  | logMul _ ih => rw [mul_assoc]; exact ih.logMul

lemma mul' (h : LogQ 0 f) (h' : LogQ n g) : LogQ n (f * g) := by
  simpa only [zero_add] using h.mul h'

lemma diff (h : LogQ n f) : LogQ n (D f) := by
  induction h with
  | @base f a h ho =>
    refine .base h.diff ?_
    change _ ≤ analyticOrderAt (id * deriv a) 0
    have ha := h.an (by simp : ‖(0 : ℂ)‖ < 1)
    rw [analyticOrderAt_mul analyticAt_id ha.deriv, analyticOrderAt_id]
    apply le_trans ho
    by_cases haz : a 0 = 0
    · rw [add_comm, ha.analyticOrderAt_deriv_add_one]
      simp [haz]
    · rw [ha.analyticOrderAt_eq_zero.mpr haz]
      exact zero_le
  | add hf hg ih ih' =>
    rw [normalizedDerivOfComplex_add _ _ hf.holo hg.holo]
    exact ih.add ih'
  | logMul hf ih =>
    rw [normalizedDerivOfComplex_mul _ _ mdifferentiable_coe hf.holo, D_coe]
    exact ((const _).mul' hf).add ih.logMul

lemma serre (k : ℂ) (h : LogQ n f) : LogQ n (serreDerivative k f) := by
  rw [serre_as_add]
  exact h.diff.add (((const _).mul (of_inQ inQ_E2)).mul' h)

open Polynomial

/-- On each fibre we can interpolate a polynomial; its value at 0 remains analytic in q. -/
private lemma fiber (h : LogQ n f) :
    ∃ a : ℂ → ℂ, (∀ {q}, ‖q‖ < 1 → AnalyticAt ℂ a q) ∧ n ≤ analyticOrderAt a 0 ∧
      ∀ q, ∃ p : Polynomial ℂ, p.eval 0 = a q ∧ ∀ z : ℍ, qmap z = q → f z = p.eval (z : ℂ) := by
  induction h with
  | @base f a h ho =>
    refine ⟨a, fun hq => h.an hq, ho, fun q =>
      ⟨C (a q), eval_C, fun z hz => ?_⟩⟩
    rw [h.eq, hz, eval_C]
  | add _ _ ih ih' =>
    obtain ⟨a, ha, hao, hh⟩ := ih
    obtain ⟨b, hb, hbo, hh'⟩ := ih'
    refine ⟨a + b, fun hq => (ha hq).add (hb hq),
      (le_min hao hbo).trans le_analyticOrderAt_add, fun q => ?_⟩
    obtain ⟨p, hp, hpz⟩ := hh q
    obtain ⟨r, hr, hrz⟩ := hh' q
    exact ⟨p + r, by rw [eval_add, hp, hr, Pi.add_apply],
      fun z hz => by rw [eval_add, Pi.add_apply, hpz z hz, hrz z hz]⟩
  | logMul _ ih =>
    obtain ⟨_, _, _, hh⟩ := ih
    refine ⟨fun _ => 0, fun _ => analyticAt_const, ?_, fun q => ?_⟩
    · rw [analyticOrderAt_eq_top.mpr (.of_forall fun _ => rfl)]
      exact le_top
    · obtain ⟨p, _, hp⟩ := hh q
      exact ⟨X * p, by simp, fun z hz => by rw [Pi.mul_apply, hp z hz, eval_mul, eval_X]⟩

lemma descend (h : LogQ n f) (hp : Function.Periodic (f ∘ ofComplex) 1) :
    ∃ a, InQ f a ∧ n ≤ analyticOrderAt a 0 := by
  have hq : Function.Periodic qmap 1 := by
    intro z
    rw [qmap_apply, qmap_apply, mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one]
  obtain ⟨a, ha, hao, hh⟩ := h.fiber
  refine ⟨a, ⟨fun hq => ha hq, fun z => ?_⟩, hao⟩
  obtain ⟨p, hp0, he⟩ := hh (qmap z)
  suffices p = C (f z) by rw [← hp0, this, eval_C]
  refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
    (f := fun k : ℕ => (z : ℂ) + k)
    (fun _ _ he => by exact_mod_cast add_left_cancel he)).mono ?_)
  rintro _ ⟨k, rfl⟩
  change p.eval _ = (C _).eval _
  let w : ℍ := ⟨(z : ℂ) + k, by simpa using z.im_pos⟩
  have hw : qmap w = qmap z := by simpa using hq.nat_mul k z
  change p.eval (w : ℂ) = _
  rw [eval_C, ← he w hw]
  have hpe : (f ∘ ofComplex) w = (f ∘ ofComplex) z := by
    simpa only [mul_one] using hp.nat_mul k z
  simpa only [Function.comp_apply, ofComplex_apply] using hpe

end LogQ

/-- Vanishing of holomorphic functions. `none` stands for the cusp. -/
def Vanish (v : Option ℍ) (n : ℕ) (f : ℍ → ℂ) : Prop :=
  match v with
  | none => LogQ n f
  | some z => MDiff f ∧ n ≤ ord z f

namespace Vanish

variable {v : Option ℍ} {m n : ℕ} {f g : ℍ → ℂ}

lemma of_le (hmn : m ≤ n) (h : Vanish v n f) : Vanish v m f := by
  cases v with
  | none => exact LogQ.of_le hmn h
  | some _ => exact ⟨h.1, le_trans (by exact_mod_cast hmn) h.2⟩

lemma of_log (v : Option ℍ) (h : LogQ 0 f) : Vanish v 0 f := by
  cases v
  · exact h
  · exact ⟨h.holo, by simp⟩

lemma const (c : ℂ) : Vanish v 0 (fun _ => c) := of_log _ (.const _)

lemma zero : Vanish v n 0 := by
  cases v
  · exact LogQ.zero
  · exact ⟨mdifferentiable_const, by rw [ord_zero]; exact le_top⟩

lemma add (h : Vanish v n f) (h' : Vanish v n g) : Vanish v n (f + g) := by
  cases v
  · exact LogQ.add h h'
  · exact ⟨h.1.add h'.1, (le_min h.2 h'.2).trans le_ord_add⟩

lemma mul (h : Vanish v m f) (h' : Vanish v n g) : Vanish v (m + n) (f * g) := by
  cases v
  · exact LogQ.mul h h'
  · refine ⟨h.1.mul h'.1, ?_⟩
    rw [ord_mul h.1 h'.1, Nat.cast_add]
    exact add_le_add h.2 h'.2

lemma smul (c : ℂ) (h : Vanish v n f) : Vanish v n (c • f) := by
  simpa only [zero_add] using! (const c).mul h

lemma pow (h : Vanish v n f) (k : ℕ) : Vanish v (n * k) (f ^ k) := by
  induction k with
  | zero => rw [mul_zero, pow_zero]; exact const 1
  | succ k ih => rw [Nat.mul_succ, pow_succ]; exact ih.mul h

lemma serre (k : ℂ) (h : Vanish v n f) : Vanish v (n - 1) (serreDerivative k f) := by
  cases v with
  | none => exact LogQ.of_le (Nat.sub_le ..) (LogQ.serre k h)
  | some z =>
    refine ⟨serreDerivative_mdifferentiable _ h.1, ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      have hpos : 0 < ord z f := lt_of_lt_of_le (by simp) h.2
      have h0 : f z = 0 := by
        by_contra he
        exact hpos.ne' ((ord_eq_zero h.1).mpr he)
      have hh := h.2
      rw [← ord_serre k h.1 h0, Nat.cast_add, Nat.cast_one] at hh
      exact (WithTop.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hh

variable {α : Type*}

lemma sum (s : Finset α) (F : α → ℍ → ℂ) (h : ∀ i, Vanish v n (F i)) :
    Vanish v n (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (v := v) (n := n))
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

lemma prod (s : Finset α) (F : α → ℍ → ℂ) (N : α → ℕ)
    (h : ∀ i, Vanish v (N i) (F i)) :
    Vanish v (∑ i ∈ s, N i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact const 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

lemma det [DecidableEq α] [Fintype α] (M : Matrix α α (ℍ → ℂ)) (N : α → ℕ)
    (h : ∀ i j, Vanish v (N j) (M i j)) :
    Vanish v (∑ j, N j) M.det := by
  rw [Matrix.det_apply']
  refine sum _ _ fun σ => ?_
  have hp := prod Finset.univ (fun j => M (σ j) j) N (fun j => h _ j)
  let a : ℤ := (Equiv.Perm.sign σ : ℤ)
  have ha : Vanish v 0 (a : ℍ → ℂ) := by
    simpa only [Pi.intCast_def] using (const (v := v) (a : ℂ))
  simpa only [zero_add] using ha.mul hp

end Vanish

section LevelOne

lemma periodic_one {f : ℍ → ℂ} {k : ℤ} (hs : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) :
    Function.Periodic (f ∘ ofComplex) 1 := by
  let F : SlashInvariantForm 𝒮ℒ k := ⟨f, fun _ ⟨γ, hγ⟩ => hγ ▸ hs γ⟩
  simpa only [ofReal_one] using!
    SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL

def ofBounded (f : ℍ → ℂ) {k : ℤ} (hf : MDiff f) (hb : IsBoundedAtImInfty f)
    (hs : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) : ModularForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' := fun _ ⟨γ, hγ⟩ => hγ ▸ hs γ
  holo' := hf
  bdd_at_cusps' hc := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ => by rwa [hs]

def ofLogQ (f : ℍ → ℂ) {k : ℤ} (h : LogQ 0 f)
    (hs : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) : ModularForm 𝒮ℒ k :=
  ofBounded f h.holo
    (by
      obtain ⟨_, ha, _⟩ := h.descend (periodic_one hs)
      exact ha.tendsto.isBigO_one ℝ)
    hs

lemma InQ.an_zero {f : ℍ → ℂ} {g : ℂ → ℂ} (h : InQ f g) :
    AnalyticAt ℂ g 0 := h.an (by simp)

lemma InQ.unique {f : ℍ → ℂ} {g g' : ℂ → ℂ}
    (h : InQ f g) (h' : InQ f g') : g =ᶠ[𝓝 0] g' := by
  apply (h.an_zero.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    h'.an_zero.continuousAt).mp
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hq'
  obtain ⟨z, rfl⟩ := exists_qmap (mem_ball_zero_iff.mp hq') hq
  rw [← h.eq, ← h'.eq]

lemma inQ_cuspFunction {k : ℤ} (F : ModularForm 𝒮ℒ k) :
    InQ F (cuspFunction 1 F) := by
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL
  exact
    { an := fun hq =>
        (differentiableOn_cuspFunction_ball one_pos hp
            (ModularFormClass.holo F) (ModularFormClass.bdd_at_infty F)).analyticOnNhd
          Metric.isOpen_ball _ (mem_ball_zero_iff.mpr hq)
      eq := fun z => (eq_cuspFunction z one_ne_zero hp).symm }

lemma order_le {k : ℤ} (F : ModularForm 𝒮ℒ k) (hne : F ≠ 0)
    {n : ℕ} (h : LogQ n F) : n ≤ k.toNat / 12 := by
  obtain ⟨a, ha, hao⟩ := h.descend (periodic_one (modular_slash F))
  have hc := inQ_cuspFunction F
  rw [analyticOrderAt_congr (ha.unique hc),
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hc.an_zero] at hao
  have ho : n ≤ (qExpansion 1 F).order := by
    refine PowerSeries.le_order _ _ fun i hi => ?_
    rw [qExpansion_coeff, hao i (by exact_mod_cast hi), mul_zero]
  by_contra! hn
  exact hne (sturm_bound_levelOne (lt_of_lt_of_le (by exact_mod_cast hn) ho))

end LevelOne

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Test ===
section


/- # Modular columns at arbitrary frames

Use weight −1 for X = s + 2πizt and weight 1 for B = E₂ X + 12t.
The level-one slash action transforms these functions linearly through (s, t).
Evaluating all the ME modular columns at a common nonzero (s, t)
gives a linearly independent family of functions on ℍ.

For independence we use:
* Zariski-density of the orbit (proved by shears);
* distinct fibre degrees for distinct frequencies;
* infinitely many values of E₆²/E₄³.

Main definitions: `columns` (linear map), `testFn`. In particular `testFn`
in the Tate frame has ordinary q-expansion from `testCusp`.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology


/-- Frame parameter (s, t). -/
abbrev Frame := ℂ × ℂ

def xFn (v : Frame) (z : ℍ) := v.1 + (2 * π * I) * z * v.2

def bFn (v : Frame) (z : ℍ) := E2 z * xFn v z + 12 * v.2

variable {k d L : ℕ}

/-- One modular column as a function on ℍ. -/
def column (c : Col k d) (v : Frame) : ℍ → ℂ :=
  c.val (E₄ : ℍ → ℂ) E₆ (xFn v) (bFn v)

lemma column_apply (c : Col k d) (v : Frame) (z : ℍ) :
    column c v z = c.val (E₄ z) (E₆ z) (xFn v z) (bFn v z) := rfl

lemma log_xFn (v : Frame) : LogQ 0 (xFn v) :=
  (LogQ.const _).add (((LogQ.const _).mul LogQ.coe).mul (LogQ.const _))

lemma log_bFn (v : Frame) : LogQ 0 (bFn v) :=
  ((LogQ.of_inQ inQ_E2).mul (log_xFn v)).add (LogQ.const _)

lemma LogQ.pow {f : ℍ → ℂ} (hf : LogQ 0 f) (n : ℕ) : LogQ 0 (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .const 1
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma log_column (c : Col k d) (v : Frame) : LogQ 0 (column c v) :=
  ((((LogQ.of_inQ inQ_E4).pow _).mul ((LogQ.of_inQ inQ_E6).pow _)).mul ((log_xFn v).pow _)).mul
    ((log_bFn v).pow _)

abbrev Coeff (k d : ℕ) := Col k d → ℂ

/-- Linear combination of columns. -/
def columns (v : Frame) : Coeff k d →ₗ[ℂ] ℍ → ℂ where
  toFun a := ∑ c, a c • column c v
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum, smul_smul]

lemma columns_eq (v : Frame) (a : Coeff k d) :
    columns v a = ∑ c, a c • column c v := rfl

lemma columns_apply (v : Frame) (a : Coeff k d) (z : ℍ) :
    columns v a z = ∑ c, a c * column c v z := by
  rw [columns_eq, Finset.sum_apply]; rfl

lemma log_columns (v : Frame) (a : Coeff k d) : LogQ 0 (columns v a) := by
  change Vanish none 0 _
  rw [columns_eq]
  exact Vanish.sum _ _ (fun c => Vanish.smul _ (log_column c v))

def testVec (P : ArrayCoeff k d L) (r : ℕ) : Coeff k d := fun c => (P.test r c : ℂ)

/-- One test combination in frame v. -/
def testFn (P : ArrayCoeff k d L) (r : ℕ) (v : Frame) : ℍ → ℂ :=
  columns v (testVec P r)

lemma testFn_apply (P : ArrayCoeff k d L) (r : ℕ) (v : Frame) (z : ℍ) :
    testFn P r v z = P.testCusp r (qmap z) (xFn v z) v.2 := by
  rw [testFn, columns_apply]
  simp only [column_apply, bFn, inQ_E2.eq, inQ_E4.eq, inQ_E6.eq]
  rfl

lemma inQ_testFn (P : ArrayCoeff k d L) (r : ℕ) :
    InQ (testFn P r (1, 0)) (fun q => P.testCusp r q 1 0) where
  an hq := by
    unfold ArrayCoeff.testCusp Col.cusp Col.val
    refine Finset.analyticAt_fun_sum _ (fun c _ => analyticAt_const.mul ?_)
    exact ((((inQ_E4.an hq).pow _).mul ((inQ_E6.an hq).pow _)).mul analyticAt_const).mul
      ((((inQ_E2.an hq).mul analyticAt_const).add analyticAt_const).pow _)
  eq z := by rw [testFn_apply]; simp [xFn]

lemma slash_eq_iff {w : ℤ} (γ : SL(2, ℤ)) (f g : ℍ → ℂ) :
    (f ∣[w] γ = g) ↔ (∀ z, f (γ • z) = denom γ z ^ w * g z) := by
  simp only [funext_iff, SL_slash_apply, zpow_neg, ← div_eq_mul_inv,
    div_eq_iff (zpow_ne_zero _ (denom_ne_zero γ _)), mul_comm _ (denom γ _ ^ w)]

lemma modular_transform {w : ℕ} (f : ModularForm 𝒮ℒ (w : ℤ)) (γ : SL(2, ℤ)) (z : ℍ) :
    f (γ • z) = denom γ z ^ w * f z := by
  rw [(slash_eq_iff γ _ _).mp (modular_slash f γ) z, zpow_natCast]

lemma transform_E4 (γ : SL(2, ℤ)) (z : ℍ) : E₄ (γ • z) = denom γ z ^ 4 * E₄ z :=
  modular_transform E₄ γ z

lemma transform_E6 (γ : SL(2, ℤ)) (z : ℍ) : E₆ (γ • z) = denom γ z ^ 6 * E₆ z :=
  modular_transform E₆ γ z

lemma transform_E2 (γ : SL(2, ℤ)) (z : ℍ) :
    E2 (γ • z) = denom γ z ^ 2 * E2 z + 12 * ((2 * π * I))⁻¹ * (γ 1 0 : ℂ) * denom γ z := by
  have h := E2_slash γ z
  rw [SL_slash_apply, zpow_neg, zpow_ofNat, ← div_eq_mul_inv,
    div_eq_iff (pow_ne_zero _ (denom_ne_zero γ z))] at h
  rw [h]
  field_simp [two_pi_I_ne_zero, denom_ne_zero]

lemma coe_smul_SL (γ : SL(2, ℤ)) (z : ℍ) :
    ↑(γ • z) = ((γ 0 0 : ℂ) * z + γ 0 1) / denom γ z := by
  change (↑((γ : GL (Fin 2) ℝ) • z) : ℂ) = _
  rw [coe_smul_of_det_pos (by simp)]
  simp [num]

lemma det_SL (γ : SL(2, ℤ)) :
    (γ 0 0 : ℂ) * γ 1 1 - (γ 0 1 : ℂ) * γ 1 0 = 1 := by
  have := γ.det_coe
  rw [Matrix.det_fin_two] at this
  exact_mod_cast this

/-- Frame after slash action. -/
def twist (γ : SL(2, ℤ)) (v : Frame) : Frame :=
  ((γ 1 1 : ℂ) * v.1 + γ 0 1 * ((2 * π * I)) * v.2, (γ 1 0 : ℂ) / ((2 * π * I)) * v.1 + γ 0 0 * v.2)

lemma transform_x (γ : SL(2, ℤ)) (v : Frame) (z : ℍ) :
    xFn v (γ • z) = (denom γ z)⁻¹ * xFn (twist γ v) z := by
  simp only [xFn, twist, coe_smul_SL]
  field_simp [denom_ne_zero, two_pi_I_ne_zero]
  rw [denom_SL]
  ring

lemma transform_b (γ : SL(2, ℤ)) (v : Frame) (z : ℍ) :
    bFn v (γ • z) = denom γ z * bFn (twist γ v) z := by
  have h : v.2 = denom γ z * (twist γ v).2 - ((2 * π * I))⁻¹ * (γ 1 0 : ℂ) * xFn (twist γ v) z := by
    rw [denom_SL]
    simp only [xFn, twist]
    generalize hξ : (2 * π * I) = ξ
    have hξn : ξ ≠ 0 := hξ ▸ two_pi_I_ne_zero
    field_simp
    linear_combination -v.2 * ξ * det_SL γ
  unfold bFn
  rw [transform_E2, transform_x, h]
  field_simp [denom_ne_zero, two_pi_I_ne_zero]
  ring

lemma val_scale (c : Col k d) (E4 E6 X B t : ℂ) (ht : t ≠ 0) :
    c.val (t ^ 4 * E4) (t ^ 6 * E6) (t⁻¹ * X) (t * B) = t ^ (12*k) * c.val E4 E6 X B := by
  have h : t ^ (12*k) = t ^ (4 * c.b + 6 * c.a + c.e) * (t ^ c.x)⁻¹ := by
    rw [c.weight, pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ ht)]
  simp only [Col.val, mul_pow, ← pow_mul, inv_pow, h, pow_add]
  ring

lemma transform_columns (γ : SL(2, ℤ)) (v : Frame) (a : Coeff k d) (z : ℍ) :
    columns v a (γ • z) = denom γ z ^ (12*k) * columns (twist γ v) a z := by
  rw [columns_apply, columns_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [column_apply, column_apply, transform_E4, transform_E6, transform_x, transform_b,
    val_scale _ _ _ _ _ _ (denom_ne_zero γ z), mul_left_comm]

lemma slash_columns (γ : SL(2, ℤ)) (v : Frame) (a : Coeff k d) :
    (columns v a) ∣[(12 * k : ℤ)] γ = columns (twist γ v) a := by
  rw [slash_eq_iff]
  intro z
  rw [transform_columns, show (12 * k : ℤ) = ↑(12*k : ℕ) by push_cast; rfl, zpow_natCast]

open ModularGroup in
lemma inversion_test (P : ArrayCoeff k d L) (r : ℕ) (z : ℍ) :
    P.testCusp r (qmap (-1 / z)) 1 0 =
      z ^ (12 * k) * P.testCusp r (qmap z) z (1 / ((2 * π * I))) := by
  have hS : (↑(S • z) : ℂ) = -1 / z := by rw [coe_smul_SL, denom_SL]; simp [S]
  rw [← hS, ← (inQ_testFn P r).eq (S • z)]
  have hv : twist S (1, 0) = (0, 1/((2 * π * I))) := by simp [twist, S]
  have hx : xFn (0, 1/((2 * π * I))) z = z := by
    simp only [xFn, zero_add]
    field_simp [two_pi_I_ne_zero]
  rw [testFn, transform_columns, hv, ← testFn, testFn_apply, hx, denom_SL]
  simp [S]

lemma exists_frame (z : ℍ) (X B : ℂ) : ∃ v : Frame, xFn v z = X ∧ bFn v z = B := by
  let t := (B - E2 z * X) / 12
  exact ⟨(X - (2 * π * I) * z * t, t), by dsimp [xFn]; ring, by dsimp [bFn, xFn, t]; ring⟩

lemma x_line (v w : Frame) (t : ℂ) (z : ℍ) :
    xFn (v + t • w) z = xFn v z + t * xFn w z := by
  simp [xFn]; ring

lemma b_line (v w : Frame) (t : ℂ) (z : ℍ) :
    bFn (v + t • w) z = bFn v z + t * bFn w z := by
  simp [bFn, x_line]; ring

lemma x_zero (z : ℍ) : xFn 0 z = 0 := by simp [xFn]
lemma b_zero (z : ℍ) : bFn 0 z = 0 := by simp [bFn, x_zero]

lemma column_scale (c : Col k d) (v : Frame) (t : ℂ) (z : ℍ) :
    column c (t • v) z = t ^ fiberDegree c.1 * column c v z := by
  rw [column_apply, ← zero_add (t • v), x_line, b_line, x_zero, b_zero, column_apply,
    ← c.fiber_degree, pow_add]
  simp only [Col.val, zero_add, mul_pow]
  ring

open Polynomial

lemma column_poly (c : Col k d) (v w : Frame) (z : ℍ) :
    ∃ p : ℂ[X], p.natDegree < total d ∧ ∀ t : ℂ, column c (v + t • w) z = p.eval t := by
  let l (a b : ℂ) := C a + X * C b
  refine ⟨C (E₄ z ^ c.b * E₆ z ^ c.a) *
    l (xFn v z) (xFn w z) ^ c.x * l (bFn v z) (bFn w z) ^ c.e, ?_, fun t => ?_⟩
  · apply lt_of_le_of_lt (b := 0 + c.x * 1 + c.e * 1)
    · unfold l
      compute_degree!
    · rw [zero_add, mul_one, mul_one, c.fiber_degree]
      unfold total fiberDegree
      omega
  · simp only [column_apply, Col.val, x_line, b_line, l, eval_mul, eval_C, eval_pow, eval_add, eval_X]

lemma columns_poly (a : Coeff k d) (v w : Frame) (z : ℍ) :
    ∃ p : ℂ[X], p.degree < total d ∧ ∀ t : ℂ, columns (v + t • w) a z = p.eval t := by
  choose p hp he using fun c : Col k d => column_poly c v w z
  refine ⟨∑ c, C (a c) * p c, ?_, fun t => ?_⟩
  · rw [degree_lt_iff_coeff_zero]
    intro n hn
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun c _ => by
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt ((hp c).trans_le hn), mul_zero]
  · simp only [columns_apply, he, eval_finsetSum, eval_mul, eval_C]

section Density

variable (a : Coeff k d)

private lemma zero_twist {v : Frame} (h : columns v a = 0) (γ : SL(2, ℤ)) :
    columns (twist γ v) a = 0 := by
  rw [← slash_columns, h]; ext; simp [SL_slash_apply]

private lemma zero_line (v w : Frame)
    (h : Set.Infinite {t : ℂ | columns (v + t • w) a = 0}) (t : ℂ) :
    columns (v + t • w) a = 0 := by
  ext z
  obtain ⟨p, -, he⟩ := columns_poly a v w z
  have hp := p.eq_zero_of_infinite_isRoot (h.mono fun t ht => (he t).symm.trans (congrFun ht z))
  rw [he, hp, eval_zero, Pi.zero_apply]

private lemma zero_swap {x y : ℂ} (h : columns (x, y) a = 0) :
    columns (-((2 * π * I)) * y, x / ((2 * π * I))) a = 0 := by
  have he : twist ModularGroup.S (x, y) = (-((2 * π * I)) * y, x / ((2 * π * I))) := by
    simp [twist, ModularGroup.S, div_eq_mul_inv]; ring
  rw [← he]; exact zero_twist a h _

/-- Extend integer upper shears to complex shears. -/
private lemma zero_shear {x y : ℂ} (hy : y ≠ 0) (h : columns (x, y) a = 0) (u : ℂ) :
    columns (u, y) a = 0 := by
  have hh : Set.Infinite {t : ℂ | columns ((x, y) + t • ((2 * π * I) * y, 0)) a = 0} := by
    refine (Set.infinite_range_of_injective (Int.cast_injective (α := ℂ))).mono ?_
    rintro _ ⟨n, rfl⟩
    let γ : SL(2, ℤ) := ⟨!![1, n; 0, 1], by simp [Matrix.det_fin_two]⟩
    have he : (x, y) + (n : ℂ) • ((2 * π * I) * y, 0) = twist γ (x, y) := by
      ext <;> simp [twist, γ, mul_assoc]
    exact show columns _ a = 0 by rw [he]; exact zero_twist a h _
  have he : (u, y) = (x, y) + ((u-x)/((2 * π * I) * y)) • ((2 * π * I) * y, 0) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul,
        div_mul_cancel₀ _ (mul_ne_zero two_pi_I_ne_zero hy)]
      abel
    · simp
  rw [he]
  exact zero_line a _ _ hh _

lemma zero_all_frames {v : Frame} (hv : v ≠ 0) (h : columns v a = 0) (w : Frame) :
    columns w a = 0 := by
  obtain ⟨x, y, hy, hxy⟩ : ∃ x y, y ≠ 0 ∧ columns (x, y) a = 0 := by
    rcases v with ⟨x, y⟩
    by_cases hy : y = 0
    · have hx : x ≠ 0 := fun he => hv (Prod.ext he hy)
      exact ⟨_, _, div_ne_zero hx two_pi_I_ne_zero, zero_swap a h⟩
    · exact ⟨x, y, hy, h⟩
  rcases w with ⟨s, t⟩
  have he (u : ℂ) : (s, (0 : ℂ)) + u • ((0 : ℂ), (1 : ℂ)) = (s, u) := by ext <;> simp
  rw [← he]
  apply zero_line
  refine (Set.finite_singleton (0 : ℂ)).infinite_compl.mono ?_
  intro u hu
  change columns _ a = 0
  rw [he]
  have hh := zero_swap a (zero_shear a hy hxy (u * ((2 * π * I))))
  rw [mul_div_cancel_right₀ _ two_pi_I_ne_zero] at hh
  exact zero_shear a hu hh s

end Density

section Extraction

private lemma extract {ι : Type} [Fintype ι] (n : ι → ℕ) (hinj : Function.Injective n)
    (b : ι → ℂ) (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∑ i, b i * x ^ n i = 0) (i : ι) :
    b i = 0 := by
  classical
  have he : ∑ j, C (b j) * X ^ n j = 0 := by
    apply eq_zero_of_infinite_isRoot
    exact hs.mono fun x hx => by
      simpa only [Set.mem_ofPred_eq, IsRoot, eval_finsetSum, eval_mul, eval_C,
        eval_pow, eval_X] using h x hx
  have hz := congrArg (fun p => coeff p (n i)) he
  simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, hinj.eq_iff] using hz

private lemma extract_modular_part (a : Coeff k d) (h : ∀ v, columns v a = 0)
    (z : ℍ) (j e : Fin d) :
    ∑ n : Fin k, a (j, e, n) * (E₄ z ^ Col.b (j, e, n) * E₆ z ^ Col.a (j, e, n)) = 0 := by
  let b (c : Col k d) := a c * (E₄ z ^ c.b * E₆ z ^ c.a)
  apply extract (fun e : Fin d => 2 * e.val) _ (fun e => ∑ n, b (j, e, n)) _ Set.infinite_univ _ e
  · intro e e' he
    dsimp at he
    exact Fin.ext (by omega)
  intro u _
  apply extract fiberDegree _ (fun j => ∑ e, (∑ n, b (j, e, n)) * u ^ (2 * e.val))
    _ Set.infinite_univ _ j
  · intro i i' he
    unfold fiberDegree at he
    exact Fin.ext (by omega)
  intro t _
  obtain ⟨v, hx, hb⟩ := exists_frame z t (t*u)
  have hv : columns v a z = 0 := congrFun (h v) z
  rw [← hv, columns_apply, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun n _ => ?_
  let c : Col k d := (j, e, n)
  change b c * u ^ c.e * t ^ fiberDegree c.1 = a c * column c v z
  rw [column_apply, hx, hb, ← c.fiber_degree, pow_add, Col.val, mul_pow]
  dsimp only [b]
  ring

lemma infinite_values :
    ((fun z => E₆ z ^ 2 / E₄ z ^ 3) '' {z | E₄ z ≠ 0}).Infinite := by
  have ht : Tendsto (fun z => E₆ z ^ 2 / E₄ z ^ 3) atImInfty (𝓝 1) := by
    simpa using! (tendsto_E6.pow 2).div (tendsto_E4.pow 3) (by simp)
  intro h
  obtain ⟨z, hz, he⟩ := h.isClosed.mem_of_tendsto ht ((tendsto_E4.eventually_ne one_ne_zero).mono
    fun z hz => ⟨z, hz, rfl⟩)
  change E₆ z ^ 2 / E₄ z ^ 3 = 1 at he
  rw [div_eq_one_iff_eq (pow_ne_zero _ hz)] at he
  exact discriminant_ne_zero z (by rw [discriminant_eq_E₄_cube_sub_E₆_sq, he, sub_self, zero_div])

end Extraction

/-- Injectivity at every nonzero frame. -/
theorem columns_injective {v : Frame} (hv : v ≠ 0) :
    Function.Injective (columns (k := k) (d := d) v) := by
  rw [injective_iff_map_eq_zero]
  intro a h
  funext ⟨j, e, n⟩
  refine extract Fin.val Fin.val_injective (fun n => a (j, e, n)) _ infinite_values ?_ n
  rintro _ ⟨z, hz, rfl⟩
  change E₄ z ≠ 0 at hz
  let m := 3 * k + (d + j.val - e.val)
  apply (mul_eq_zero.mp (show _ * E₄ z ^ m = 0 from ?_)).resolve_right (pow_ne_zero _ hz)
  rw [Finset.sum_mul, ← extract_modular_part a (zero_all_frames a hv h) z j e]
  refine Finset.sum_congr rfl fun n _ => ?_
  let c : Col k d := (j, e, n)
  have hm : m = c.b + 3 * n.val := by dsimp [c, m, Col.b]; omega
  change a c * (E₆ z ^ 2 / E₄ z ^ 3) ^ n.val * E₄ z ^ m =
    a c * (E₄ z ^ c.b * E₆ z ^ (2 * n.val))
  rw [hm, pow_add, pow_mul, pow_mul, div_pow]
  field_simp

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Point ===
section


/- # Scaled points and Hecke tuples

Evaluate modular forms at a pair (τ, s), meaning the value at τ scaled by
s^weight. The action of a positive determinant matrix uses
s ↦ s det(M)/(cτ+d); for a Hecke representative s ↦ sa.

Three scaled coordinates A (E₄), B (E₆), C (completed E₂) are invariant
under SL(2, ℤ). For each Hecke representative we use the tuple
  (A', B', C' - n C)
where n is the determinant, primes indicate the new scaled point. This
subtraction makes the third coordinate holomorphic (completion terms cancel).
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology


def corr (z : ℍ) : ℂ := (12 * ((2 * π * I))⁻¹) / (2 * I * z.im)

/-- Completed E₂. -/
def starE (z : ℍ) : ℂ := E2 z + corr z

lemma im_smul_SL (γ : SL(2, ℤ)) (z : ℍ) :
    (γ • z).im = z.im / normSq (denom γ z) := by
  simpa using z.im_smul_eq_div_normSq (γ : GL (Fin 2) ℝ)

lemma transform_starE (γ : SL(2, ℤ)) (z : ℍ) :
    starE (γ • z) = denom γ z ^ 2 * starE z := by
  have hc : (starRingEnd ℂ) (denom γ z) =
      denom γ z - (γ 1 0 : ℂ) * (2 * I * z.im) := by
    have h := Complex.sub_conj (z : ℂ)
    push_cast at h
    rw [denom_SL, map_add, map_mul, map_intCast, map_intCast]
    change _ = (γ 1 0 : ℂ) * z + γ 1 1 - γ 1 0 * (2 * I * (z : ℂ).im)
    linear_combination -(γ 1 0 : ℂ) * h
  have hz : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr z.im_ne_zero
  rw [starE, starE, transform_E2, corr, corr, im_smul_SL, ofReal_div,
    ← mul_conj, hc, ← mul_div_assoc, div_div_eq_mul_div]
  field_simp [two_pi_I_ne_zero, I_ne_zero]
  ring


private lemma det_castMatrix (M : (Matrix (Fin 2) (Fin 2) ℤ)) :
    (M.map (Int.castRingHom ℝ)).det = (M.det : ℝ) :=
  ((Int.castRingHom ℝ).map_det M).symm

def realGL (M : (Matrix (Fin 2) (Fin 2) ℤ)) (hM : 0 < M.det) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (M.map (Int.castRingHom ℝ))
    (by rw [det_castMatrix]; exact_mod_cast hM.ne')

section

variable (M : (Matrix (Fin 2) (Fin 2) ℤ)) (hM : 0 < M.det)

lemma realGL_val :
    (realGL M hM).val = M.map (Int.castRingHom ℝ) := rfl

lemma realGL_pos : 0 < (realGL M hM).det.val := by
  change 0 < (realGL M hM).val.det
  rw [realGL_val, det_castMatrix]
  exact_mod_cast hM

lemma denom_realGL (z : ℂ) :
    denom (realGL M hM) z = (M 1 0 : ℂ) * z + M 1 1 := by
  simp [denom, realGL_val]

lemma coe_smul_realGL (z : ℍ) :
    ↑(realGL M hM • z) =
      ((M 0 0 : ℂ) * z + M 0 1) / ((M 1 0 : ℂ) * z + M 1 1) := by
  rw [coe_smul_of_det_pos (realGL_pos M hM), denom_realGL]
  simp [num, realGL_val]

end

lemma realGL_mul {M N : (Matrix (Fin 2) (Fin 2) ℤ)} (hM : 0 < M.det) (hN : 0 < N.det)
    (h : 0 < (M * N).det) : realGL (M * N) h = realGL M hM * realGL N hN :=
  Units.ext Matrix.map_mul

/-- A scaled point. -/
structure Point where
  z : ℍ
  s : ℂ
lemma Point.ext {a b : Point} (hz : a.z = b.z) (hs : a.s = b.s) : a = b := by cases a; cases b; cases hz; cases hs; rfl

namespace Point

variable (P : Point)

/-- Scaled values of E₄, E₆ and completed E₂. -/
def A := P.s ^ 4 * E₄ P.z
def B := P.s ^ 6 * E₆ P.z
def C := P.s ^ 2 * starE P.z

def move (M : (Matrix (Fin 2) (Fin 2) ℤ)) (hM : 0 < M.det) : Point :=
  ⟨realGL M hM • P.z, P.s * M.det / denom (realGL M hM) P.z⟩

lemma move_mul {M N : (Matrix (Fin 2) (Fin 2) ℤ)} (hM : 0 < M.det) (hN : 0 < N.det)
    (h : 0 < (M * N).det) :
    P.move (M * N) h = (P.move N hN).move M hM := by
  have hd : denom (realGL M hM * realGL N hN) P.z =
      denom (realGL M hM) (realGL N hN • P.z : ℍ) * denom (realGL N hN) P.z := by
    rw [denom_cocycle _ _ P.z.im_ne_zero, coe_smul_of_det_pos (realGL_pos N hN)]
  unfold move
  rw [realGL_mul hM hN, mul_smul, hd, Matrix.det_mul, Int.cast_mul]
  congr 1
  ring

def slash (γ : SL(2, ℤ)) := P.move γ.val (by simp)

lemma slash_z (γ : SL(2, ℤ)) : (P.slash γ).z = γ • P.z := rfl

lemma slash_s (γ : SL(2, ℤ)) : (P.slash γ).s = P.s / denom γ P.z := by
  change P.s * γ.val.det / denom γ P.z = _
  rw [γ.det_coe, Int.cast_one, mul_one]

lemma slash_A (γ : SL(2, ℤ)) : (P.slash γ).A = P.A := by
  rw [A, slash_z, slash_s, transform_E4, A]
  field_simp [denom_ne_zero]

lemma slash_B (γ : SL(2, ℤ)) : (P.slash γ).B = P.B := by
  rw [B, slash_z, slash_s, transform_E6, B]
  field_simp [denom_ne_zero]

lemma slash_C (γ : SL(2, ℤ)) : (P.slash γ).C = P.C := by
  rw [C, slash_z, slash_s, transform_starE, C]
  field_simp [denom_ne_zero]

end Point

variable {n : ℕ}

lemma mat_pos (h : Hecke n) : 0 < h.mat.det := by rw [h.det]; exact_mod_cast h.pos

/-- Hecke neighbor on ℍ. -/
def heckeZ (h : Hecke n) (z : ℍ) := realGL h.mat (mat_pos h) • z

lemma coe_heckeZ (h : Hecke n) (z : ℍ) :
    (heckeZ h z : ℂ) = ((h.a : ℂ) * z + h.b) / h.d := by
  rw [heckeZ, coe_smul_realGL]
  simp [Hecke.mat]

lemma im_heckeZ (h : Hecke n) (z : ℍ) :
    (heckeZ h z).im = h.a * z.im / h.d := by
  rw [← coe_im, coe_heckeZ]
  simp

lemma coe_high (hn : 0 < n) (z : ℍ) :
    (heckeZ (Hecke.high hn) z : ℂ) = n * z := by
  simp [coe_heckeZ, Hecke.high_a, Hecke.high_b, Hecke.high_d]

lemma im_high (hn : 0 < n) (z : ℍ) :
    (heckeZ (Hecke.high hn) z).im = n * z.im := by
  simp [im_heckeZ, Hecke.high_a, Hecke.high_d]

lemma holo_heckeZ (h : Hecke n) : MDiff (heckeZ h) :=
  mdifferentiable_smul (realGL_pos _ _)

abbrev Tuple := Fin 3 → ℂ

namespace Point

variable (P : Point)

def step (h : Hecke n) := P.move h.mat (mat_pos h)

lemma step_z (h : Hecke n) : (P.step h).z = heckeZ h P.z := rfl

lemma step_s (h : Hecke n) : (P.step h).s = h.a * P.s := by
  have hd : denom (realGL h.mat (mat_pos h)) P.z = h.d := by
    rw [denom_realGL]; simp [Hecke.mat]
  have he : (n : ℂ) = h.a * (h.d : ℂ) := by exact_mod_cast h.ad.symm
  dsimp only [step, move]
  rw [hd, h.det, Int.cast_natCast, he, div_eq_iff (by exact_mod_cast h.d_pos.ne')]
  ring

/-- Hecke tuple. -/
def tup (h : Hecke n) : Tuple := ![(P.step h).A, (P.step h).B, (P.step h).C - n * P.C]

lemma slash_tup (γ : SL(2, ℤ)) (h : Hecke n) :
    (P.slash γ).tup h = P.tup (Hecke.perm n γ h) := by
  let h' := Hecke.perm n γ h
  obtain ⟨δ, hδ⟩ := Hecke.perm_spec γ h
  have he : (P.slash γ).step h = (P.step h').slash δ := by
    unfold step slash
    rw [← move_mul _ _ _ (by simpa using mat_pos h),
      ← move_mul _ _ _ (by simpa using mat_pos h')]
    congr 1
  rw [tup, he, slash_A, slash_B, slash_C, slash_C]
  rfl

lemma tup_zero (h : Hecke n) : P.tup h 0 = (P.step h).A := rfl

lemma tup_one (h : Hecke n) : P.tup h 1 = (P.step h).B := rfl

lemma tup_two (h : Hecke n) : P.tup h 2 = (P.step h).C - n * P.C := rfl

lemma corr_step (h : Hecke n) :
    (P.step h).s ^ 2 * corr (P.step h).z = n * (P.s ^ 2 * corr P.z) := by
  rw [step_z, step_s, corr, im_heckeZ, corr]
  have ha : (h.a : ℂ) ≠ 0 := by exact_mod_cast h.a_pos.ne'
  have he : (n : ℂ) = h.a * (h.d : ℂ) := by exact_mod_cast h.ad.symm
  push_cast
  rw [he]
  field_simp

/-- Cancellation of completions. -/
lemma tup_two_holo (h : Hecke n) :
    P.tup h 2 = (P.step h).s ^ 2 * E2 (P.step h).z - n * (P.s ^ 2 * E2 P.z) := by
  rw [tup_two, C, C, starE, starE]
  linear_combination P.corr_step h

def rescale (c : ℂ) : Point := ⟨P.z, c * P.s⟩

lemma rescale_A (c : ℂ) : (P.rescale c).A = c ^ 4 * P.A := by
  simp [A, rescale, mul_pow, mul_assoc]
lemma rescale_B (c : ℂ) : (P.rescale c).B = c ^ 6 * P.B := by
  simp [B, rescale, mul_pow, mul_assoc]
lemma rescale_C (c : ℂ) : (P.rescale c).C = c ^ 2 * P.C := by
  simp [C, rescale, mul_pow, mul_assoc]

lemma rescale_step (c : ℂ) (h : Hecke n) :
    (P.rescale c).step h = (P.step h).rescale c := by
  refine Point.ext (by rw [step_z]; simp [rescale, step_z]) ?_
  simp only [step_s, rescale]
  exact mul_left_comm _ _ _

/-- An arbitrary positive determinant matrix gives one of the same tuples. -/
lemma move_eq_slash_step (M : (Matrix (Fin 2) (Fin 2) ℤ)) (hM : 0 < M.det) (he : M.det = n) :
    ∃ (h : Hecke n) (γ : SL(2, ℤ)), P.move M hM = (P.step h).slash γ := by
  have hn : 0 < n := by omega
  obtain ⟨γ, h, rfl⟩ := Hecke.factor M hn he
  exact ⟨h, γ, move_mul ..⟩

end Point
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.QOver ===
section


/- # q-expansions over a subring

`QOver R f` means f (not necessarily modular) on ℍ admits a convergent
level-one q-expansion over R. For modular forms we give both directions
relating this to Mathlib's q-expansion. We also show the discriminant
has integer coefficients, by elementary congruences in its formula
in terms of E₄ and E₆.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

/-- Admitting a q-expansion over R. -/
def QOver (R : Subring ℂ) (f : ℍ → ℂ) : Prop :=
  ∃ a : ℕ → ℂ, (∀ n, a n ∈ R) ∧
    ∀ z : ℍ, HasSum (fun n => a n * qmap z ^ n) (f z)

namespace QOver

variable {R : Subring ℂ} {f g : ℍ → ℂ}

lemma iff_coeff {w : ℤ} (F : ModularForm 𝒮ℒ w) :
    QOver R F ↔ ∀ n, (qExpansion 1 F).coeff n ∈ R := by
  constructor
  · rintro ⟨a, ha, h⟩ n
    rw [← ModularFormClass.qExpansion_coeff_unique (f := F)
      one_pos one_mem_strictPeriods_SL h]
    exact ha _
  · exact fun h => ⟨_, h, sum_modular F⟩

lemma log (hf : QOver R f) : LogQ 0 f := by
  obtain ⟨_, _, h⟩ := hf
  exact LogQ.of_inQ (inQ_ofHasSum h)

private lemma const_sum (c : ℂ) (z : ℍ) :
    HasSum (fun n : ℕ => (if n = 0 then c else 0) * qmap z ^ n) c := by
  simpa using hasSum_single (f := fun n : ℕ => (if n = 0 then c else 0) * qmap z ^ n)
    0 (by simp +contextual)

lemma const {c : ℂ} (hc : c ∈ R) : QOver R (fun _ => c) :=
  ⟨_, (fun _ => by split; exact hc; exact R.zero_mem), const_sum c⟩

lemma add (hf : QOver R f) (hg : QOver R g) : QOver R (f + g) := by
  obtain ⟨a, ha, h⟩ := hf
  obtain ⟨b, hb, h'⟩ := hg
  refine ⟨fun n => a n + b n, (fun n => R.add_mem (ha n) (hb n)), fun z => ?_⟩
  simp_rw [add_mul]
  exact (h z).add (h' z)

lemma mul (hf : QOver R f) (hg : QOver R g) : QOver R (f * g) := by
  obtain ⟨a, ha, h⟩ := hf
  obtain ⟨b, hb, h'⟩ := hg
  refine ⟨fun n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2,
    (fun _ => R.sum_mem fun _ _ => R.mul_mem (ha _) (hb _)), fun z => ?_⟩
  have hs := (h z).summable.norm
  have hs' := (h' z).summable.norm
  rw [Pi.mul_apply, ← (h z).tsum_eq, ← (h' z).tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs']
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hs hs').of_norm.hasSum.congr_fun
    (fun n => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
  ring

lemma smul {c : ℂ} (hc : c ∈ R) (hf : QOver R f) : QOver R (c • f) :=
  (const hc).mul hf

lemma sub (hf : QOver R f) (hg : QOver R g) : QOver R (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ]
  exact hf.add (hg.smul (R.neg_mem R.one_mem))

lemma pow (hf : QOver R f) (n : ℕ) : QOver R (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact const R.one_mem
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma sum {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ) (h : ∀ i, QOver R (f i)) :
    QOver R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact const R.zero_mem
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

variable (R)

lemma eisen2 : QOver R E2 := ⟨_, (fun _ => intCast_mem R _), sum_E2⟩
lemma eisen4 : QOver R E₄ := ⟨_, (fun _ => intCast_mem R _), sum_E4⟩
lemma eisen6 : QOver R E₆ := ⟨_, (fun _ => intCast_mem R _), sum_E6⟩

open ArithmeticFunction

private lemma sum_sigma (p : ℕ) (c : ℤ) (hc : c ≠ 0) (z : ℍ) (E : ℂ)
    (h : HasSum (fun n => (eisCoeff p c n : ℂ) * qmap z ^ n) E) :
    HasSum (fun n => (sigma p n : ℂ) * qmap z ^ n) ((E - 1) / c) := by
  refine ((h.sub (const_sum 1 z)).div_const (c : ℂ)).congr_fun fun n => ?_
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  by_cases hn : n = 0
  · simp [hn, eisCoeff]
  · simp [hn, eisCoeff, mul_assoc, hc']

private lemma sigma_div (n : ℕ) : 12 ∣ 5 * sigma 3 n + 7 * sigma 5 n := by
  rw [sigma_apply, sigma_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.dvd_sum fun d _ => Nat.modEq_zero_iff_dvd.mp ?_
  have h := (Nat.mod_modEq d 12).symm
  refine (((h.pow 3).mul_left 5).add ((h.pow 5).mul_left 7)).trans ?_
  exact (by decide : ∀ i : Fin 12, 5 * (i : ℕ)^3 + 7 * (i : ℕ)^5 ≡ 0 [MOD 12])
    ⟨d % 12, Nat.mod_lt _ (by decide)⟩

/-- The normalized discriminant has integral q-expansion. -/
lemma discr : QOver R discriminant := by
  let a (z : ℍ) := (E₄ z - 1) / 240
  let b (z : ℍ) := (E₆ z - 1) / (-504)
  let c (z : ℍ) := (5 * a z + 7 * b z) / 12
  have ha (z : ℍ) : HasSum (fun n => (sigma 3 n : ℂ) * qmap z ^ n) (a z) := by
    simpa using sum_sigma _ _ (by decide : (240 : ℤ) ≠ 0) z _ (sum_E4 z)
  have hb (z : ℍ) : HasSum (fun n => (sigma 5 n : ℂ) * qmap z ^ n) (b z) := by
    simpa using sum_sigma _ _ (by decide : (-504 : ℤ) ≠ 0) z _ (sum_E6 z)

  have hqa : QOver R a := ⟨_, (fun _ => natCast_mem _ _), ha⟩
  have hqb : QOver R b := ⟨_, (fun _ => natCast_mem _ _), hb⟩
  have hqc : QOver R c := by
    choose k hk using sigma_div
    refine ⟨fun n => k n, (fun _ => natCast_mem _ _), fun z => ?_⟩
    refine ((((ha z).mul_left 5).add ((hb z).mul_left 7)).div_const 12).congr_fun fun n => ?_
    have h : 5 * (sigma 3 n : ℂ) + 7 * (sigma 5 n : ℂ) = 12 * k n := by exact_mod_cast hk n
    simp only [← mul_assoc, ← add_mul, h]
    ring
  have he : discriminant =
      c + (100 : ℂ) • a ^ 2 + (8000 : ℂ) • a ^ 3 - (147 : ℂ) • b ^ 2 := by
    ext z
    simp only [discriminant_eq_E₄_cube_sub_E₆_sq, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, Pi.pow_apply, smul_eq_mul, c, a, b]
    ring
  rw [he]
  refine ((hqc.add ((hqa.pow 2).smul ?_)).add ((hqa.pow 3).smul ?_)).sub
    ((hqb.pow 2).smul ?_)
  all_goals exact ofNat_mem _ _

end QOver
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Level ===
section


/- # Level one forms with coefficients in a subring

Give the structure theorem over any subring R of ℂ: if the q-expansion
has coefficients in R, the form is a linear combination over R of
monomials in E₄, E₆ (exponent 0 or 1), and the discriminant.
Use Mathlib's level-one theory, and integrality of Δ from QOver.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

/-- Linear combination of monomials of weight w. -/
inductive LevelPoly (R : Subring ℂ) (w : ℤ) : (ℍ → ℂ) → Prop
| zero : LevelPoly R w 0
| add {f g : ℍ → ℂ} (hf : LevelPoly R w f) (hg : LevelPoly R w g) :
    LevelPoly R w (f + g)
| term (a b c : ℕ) (hb : b ≤ 1) (hw : w = 4 * a + 6 * b + 12 * c)
    (t : ℂ) (ht : t ∈ R) : LevelPoly R w
      (fun z => t * E₄ z ^ a * E₆ z ^ b * discriminant z ^ c)

variable {R : Subring ℂ} {w : ℤ}

lemma LevelPoly.raise {f : ℍ → ℂ} (hf : LevelPoly R (w - 12) f) :
    LevelPoly R w (discriminant * f) := by
  induction hf with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ ih ih' => rw [mul_add]; exact ih.add ih'
  | term a b c hb hw t ht =>
    convert LevelPoly.term (w := w) a b (c+1) hb (by omega) t ht using 1
    ext
    simp only [Pi.mul_apply, pow_succ]
    ring

open PowerSeries

private lemma divide (a b : PowerSeries ℂ)
    (h0 : a.coeff 0 = 0) (h1 : a.coeff 1 = 1)
    (ha : ∀ n, a.coeff n ∈ R) (hab : ∀ n, (a*b).coeff n ∈ R)
    (n : ℕ) : b.coeff n ∈ R := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hm : (1, n) ∈ Finset.HasAntidiagonal.antidiagonal (1+n) := Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    specialize hab (1+n)
    rw [coeff_mul, ← Finset.sum_erase_add _ _ hm] at hab
    dsimp only at hab
    rw [h1, one_mul] at hab
    have hh {x y : ℂ} (h : x + y ∈ R) (hx : x ∈ R) : y ∈ R := by simpa using R.sub_mem h hx
    apply hh hab
    refine R.sum_mem ?_
    rintro ⟨i, j⟩ hij
    obtain ⟨hne, he⟩ := Finset.mem_erase.mp hij
    have : i + j = 1 + n := Finset.HasAntidiagonal.mem_antidiagonal.mp he
    cases i with
    | zero => simp only [h0, zero_mul]; exact R.zero_mem
    | succ i =>
      simp only [Ne, Prod.mk.injEq] at hne
      exact R.mul_mem (ha _) (ih j (by omega))

private lemma divide_delta (F : ModularForm 𝒮ℒ w)
    (h0 : (qExpansion 1 F).coeff 0 = 0) (hF : QOver R F) :
    QOver R (CuspForm.discriminantEquiv (toCuspForm F h0)) := by
  rw [QOver.iff_coeff]
  rw [QOver.iff_coeff, qExpansion_eq_qExpansion_discriminant_mul F h0] at hF
  refine divide _ _ (CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL) discriminant_qExpansion_coeff_one ?_ hF
  exact (QOver.iff_coeff (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).mp (QOver.discr R)

private lemma decompose_weight (F : ModularForm 𝒮ℒ w) (hF : F ≠ 0) :
    ∃ a b : ℕ, b ≤ 1 ∧ w = a * 4 + b * 6 := by
  have hw : 0 ≤ w := by
    by_contra! hw
    exact hF (rank_zero_iff_forall_zero.mp (levelOne_neg_weight_rank_zero hw) F)
  have hne : w ≠ 2 := by
    rintro rfl
    exact hF (rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero F)
  rcases Int.even_or_odd w with ⟨u, hu⟩|ho
  · by_cases h : w % 4 = 0
    · exact ⟨(w/4).toNat, 0, by omega⟩
    · exact ⟨((w-6)/4).toNat, 1, by omega⟩
  · exact (hF (levelOne_odd_weight_eq_zero ho F)).elim

private lemma lead_form (a b : ℕ) (hb : b ≤ 1) (hw : w = a * 4 + b * 6)
    (t : ℂ) (ht : t ∈ R) :
    ∃ G : ModularForm 𝒮ℒ w, LevelPoly R w G ∧ QOver R G ∧ (qExpansion 1 G).coeff 0 = t := by
  subst w
  refine ⟨t • ((E₄.pow a).mul (E₆.pow b)), ?_, ?_, ?_⟩
  · rw [FunLike.coe_smul, ModularForm.coe_mul, ModularForm.coe_pow, ModularForm.coe_pow]
    convert LevelPoly.term (w := a * 4 + b * 6) a b 0 hb (by omega) t ht using 1
    ext z
    change t * (E₄ z ^ a * E₆ z ^ b) = _
    ring
  · rw [FunLike.coe_smul, ModularForm.coe_mul, ModularForm.coe_pow, ModularForm.coe_pow]
    exact (((QOver.eisen4 R).pow a).mul ((QOver.eisen6 R).pow b)).smul ht
  · rw [FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, coeff_zero_eq_constantCoeff, map_mul, map_pow, map_pow,
      ← coeff_zero_eq_constantCoeff, qexp_E4, qexp_E6]
    simp [eisCoeff]

theorem level_poly (F : ModularForm 𝒮ℒ w) (hF : QOver R F) : LevelPoly R w F := by
  induction hn : (w + 1).toNat using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases h : F = 0
    · rw [h]; exact .zero
    obtain ⟨a, b, hb, hw⟩ := decompose_weight F h
    obtain ⟨G, hPG, hG, hg⟩ := lead_form a b hb hw _ ((QOver.iff_coeff F).mp hF 0)
    have hz : (qExpansion 1 ⇑(F - G)).coeff 0 = 0 := by
      rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
        map_sub, hg, sub_self]
    have hdiv := divide_delta (F - G) hz (hF.sub hG)
    have hd := ih (w - 12 + 1).toNat (by omega) _ hdiv rfl
    have hp : LevelPoly R w (⇑F - ⇑G) := by
      change LevelPoly R w ⇑(toCuspForm (F - G) hz)
      rw [← discriminant_mul_discriminantEquiv]
      exact hd.raise
    simpa using hp.add hPG

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Moment ===
section


/- # Hecke tuple moments

The power sums (including mixed moments) are scaled values of level-one
modular forms with integral q-expansion:

* Homogeneity under scalar rescaling determines the weight.
* SL(2, ℤ)-invariance follows since slash permutes the tuples.
* The third tuple coordinate is a difference of two terms involving E₂,
  so is well behaved at infinity. Integrality follows since summing
  over b at fixed d kills fractional q powers and their root-of-unity
  phases together.

Thus all moments are integral polynomial expressions in scaled values
of E₄, E₆ and Δ.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology


section Shift

private lemma phase_sum {d m : ℕ} (hd : 0 < d) (hm : ¬ d ∣ m) (x : ℂ) :
    ∑ b : Fin d, qmap ((x + b.val) / d) ^ m = 0 := by
  let ζ := exp ((2 * π * I) / d)
  have he (b : ℕ) : qmap ((x + b) / d) ^ m = qmap (x/d) ^ m * (ζ ^ m) ^ b := by
    have h : (2 * π * I) * ((x + b) / d) = (2 * π * I) * (x/d) + b * ((2 * π * I) / d) := by ring
    rw [qmap_apply, qmap_apply, h, exp_add, exp_nat_mul, mul_pow, pow_right_comm]
  have hζ : IsPrimitiveRoot ζ d := isPrimitiveRoot_exp d hd.ne'
  have hz : ζ ^ m ≠ 1 := fun h => hm (hζ.dvd_of_pow_eq_one _ h)
  simp_rw [he]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun b => (ζ ^ m)^b),
    geom_sum_eq hz, pow_right_comm ζ, hζ.pow_eq_one, one_pow, sub_self, zero_div, mul_zero]

private lemma phase_pow {d : ℕ} (hd : 0 < d) (x : ℂ) (b : ℕ) :
    qmap ((x + b) / d) ^ d = qmap x := by
  have h : (d : ℂ) * ((2 * π * I) * ((x + b) / d)) = (2 * π * I) * x + b * ((2 * π * I)) := by
    rw [mul_left_comm, mul_div_cancel₀ _ (by exact_mod_cast hd.ne'), mul_add, mul_comm _ (b : ℂ)]
  rw [qmap_apply, qmap_apply, ← exp_nat_mul, h, exp_add, exp_nat_mul,
    exp_two_pi_mul_I, one_pow, mul_one]

/-- Summation formula for a fixed denominator d. -/
lemma sum_shift (a d : ℕ) (ha : 0 < a) (hd : 0 < d) (z : ℂ)
    (c : ℕ → ℂ) (v : Fin d → ℂ)
    (h : ∀ b : Fin d, HasSum (fun m => c m * qmap ((a*z+b.val) / d) ^ m) (v b)) :
    HasSum (fun m => (if a ∣ m then (d : ℂ) * c (d * (m / a)) else 0) * qmap z ^ m)
      (∑ b, v b) := by
  have hi (s : ℕ) (hs : 0 < s) : Function.Injective (fun m => s * m) :=
    fun _ _ he => Nat.mul_left_cancel hs he
  have hnd (s m : ℕ) (hm : m ∉ Set.range (fun i => s * i)) : ¬ s ∣ m :=
    fun ⟨i, hi⟩ => hm ⟨i, hi.symm⟩
  have ht := hasSum_sum (s := Finset.univ) (fun b _ => h b)
  have ht' := ((hi d hd).hasSum_iff (by
    intro m hm
    rw [← Finset.mul_sum, phase_sum hd (hnd d m hm), mul_zero])).mpr ht
  apply ((hi a ha).hasSum_iff (by intro m hm; rw [if_neg (hnd a m hm), zero_mul])).mp
  apply ht'.congr_fun
  intro m
  have he : qmap (a * z) = qmap z ^ a := by
    rw [qmap_apply, qmap_apply, mul_left_comm, exp_nat_mul]
  simp only [Function.comp_apply, pow_mul, phase_pow hd, he]
  rw [if_pos (dvd_mul_right ..), Nat.mul_div_cancel_left _ ha]
  simp [mul_assoc]

lemma QOver.shift {R : Subring ℂ} {f : ℍ → ℂ} (hf : QOver R f)
    {n : ℕ} (d : ↥n.divisors) :
    QOver R (fun z => ∑ b : Fin d.val, f (heckeZ (n := n) ⟨d, b⟩ z)) := by
  have hd : 0 < d.val := Nat.pos_of_mem_divisors d.property
  have ha : 0 < n / d.val := Hecke.a_pos (n := n) ⟨d, ⟨0, hd⟩⟩
  obtain ⟨c, hc, h⟩ := hf
  refine ⟨_, ?_, fun z => sum_shift _ _ ha hd z c _ (fun b => ?_)⟩
  · intro m
    split
    · exact R.mul_mem (natCast_mem _ _) (hc _)
    · exact R.zero_mem
  · simpa only [coe_heckeZ] using! h (heckeZ (n := n) ⟨d, b⟩ z)

private lemma mixed_shift {R : Subring ℂ} {n : ℕ} (d : ↥n.divisors)
    {f g h : ℍ → ℂ} (hf : QOver R f) (hg : QOver R g) (hh : QOver R h) (k : ℕ) :
    QOver R (fun z => ∑ b : Fin d.val, f (heckeZ (n := n) ⟨d, b⟩ z) *
      (g (heckeZ (n := n) ⟨d, b⟩ z) - h z) ^ k) := by
  induction k generalizing f with
  | zero => simpa using hf.shift d
  | succ k ih =>
    convert (ih (hf.mul hg)).sub ((ih hf).mul hh) using 1
    ext z
    rw [Pi.sub_apply, Pi.mul_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Pi.mul_apply, pow_succ]
    ring

end Shift

namespace Point

/-- The tuple moment indexed by exponents m. -/
def moment (P : Point) (n : ℕ) (m : Fin 3 → ℕ) : ℂ :=
  ∑ h : Hecke n, ∏ i, (P.tup h i) ^ (m i)

def weight (m : Fin 3 → ℕ) : ℕ := 4 * m 0 + 6 * m 1 + 2 * m 2

lemma moment_invariant (P : Point) (n : ℕ) (m : Fin 3 → ℕ) (γ : SL(2, ℤ)) :
    (P.slash γ).moment n m = P.moment n m := by
  unfold moment
  simp_rw [slash_tup]
  exact Equiv.sum_comp (Hecke.perm n γ) (fun h => ∏ i, (P.tup h i) ^ (m i))

lemma moment_scale (P : Point) (n : ℕ) (m : Fin 3 → ℕ) (c : ℂ) :
    (P.rescale c).moment n m = c ^ weight m * P.moment n m := by
  rw [moment, moment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Fin.prod_univ_three, tup_zero, tup_one, tup_two, rescale_step, rescale_A,
    rescale_B, rescale_C]
  rw [mul_left_comm (n : ℂ) (c ^ 2), ← mul_sub]
  simp only [mul_pow, weight, pow_add, pow_mul]
  ring

def unscaled (z : ℍ) : Point := ⟨z, 1⟩

lemma scaled (P : Point) : (unscaled P.z).rescale P.s = P := by cases P; simp [rescale, unscaled]

def momentFn (n : ℕ) (m : Fin 3 → ℕ) (z : ℍ) := (unscaled z).moment n m

variable (n : ℕ) (m : Fin 3 → ℕ)

lemma moment_eq (P : Point) :
    P.moment n m = P.s ^ weight m * momentFn n m P.z := by
  rw [momentFn, ← moment_scale, scaled]

lemma moment_slash (γ : SL(2, ℤ)) :
    momentFn n m ∣[(weight m : ℤ)] γ = momentFn n m := by
  rw [slash_eq_iff]
  intro z
  let P : Point := ⟨z, denom γ z⟩
  have he : unscaled (γ • z) = P.slash γ :=
    Point.ext (by rw [slash_z]; rfl) (by rw [slash_s]; exact (div_self (denom_ne_zero γ z)).symm)
  rw [momentFn, he, moment_invariant, zpow_natCast]
  exact P.moment_eq n m

lemma moment_qOver (R : Subring ℂ) : QOver R (momentFn n m) := by
  unfold momentFn moment
  simp_rw [Fintype.sum_sigma]
  rw [← Finset.sum_fn]
  refine QOver.sum _ _ fun d => ?_
  let a : ℂ := (n / d.val : ℕ)
  have ha : a ∈ R := natCast_mem R _
  let f (z : ℍ) := (a ^ 4 * E₄ z) ^ (m 0) * (a ^ 6 * E₆ z) ^ (m 1)
  let g (z : ℍ) := a ^ 2 * E2 z
  let h (z : ℍ) := n * E2 z
  have hf : QOver R f := (((QOver.eisen4 R).smul (R.pow_mem ha 4)).pow _).mul
    (((QOver.eisen6 R).smul (R.pow_mem ha 6)).pow _)
  have hg : QOver R g := (QOver.eisen2 R).smul (R.pow_mem ha 2)
  have hh : QOver R h := (QOver.eisen2 R).smul (natCast_mem R n)

  simpa only [Fin.prod_univ_three, tup_zero, tup_one, tup_two_holo, A, B, step_z, step_s,
    unscaled, mul_one, one_pow, one_mul] using! mixed_shift d hf hg hh (m 2)

theorem moment_poly : LevelPoly ⊥ (weight m : ℤ) (momentFn n m) := by
  have h := moment_qOver n m ⊥
  exact level_poly (ofLogQ _ h.log (moment_slash n m)) h

end Point

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Conjugate ===
section


/- # Consequences of the moment identities

* At a point where the three scaled generators E₄, E₆, Δ are algebraic
  integers, every Hecke tuple coordinate is an algebraic integer.
* Under field conjugation, matching scaled E₄, E₆ at two points
  implies a match of the finite sets of Hecke tuples as well.

Both follow from moments using finite set interpolation. For integrality
we show all powers are contained in a fixed finite ℤ-module.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

namespace Moments

variable {ι α : Type*}

/-- Isolate one point by multiplying by affine factors. -/
private lemma isolate (Good : ((ι → ℂ) → ℂ) → Prop)
    (h : Good (fun _ => 1))
    (step : ∀ f, Good f → ∀ i c d, Good (fun y => f y * (c * y i + d)))
    (x : ι → ℂ) (s : Finset (ι → ℂ)) :
    ∃ f, Good f ∧ f x = 1 ∧ ∀ y ∈ s, y ≠ x → f y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, h, rfl, by simp⟩
  | insert y s _ ih =>
    obtain ⟨f, hf, hx, hz⟩ := ih
    by_cases he : y = x
    · exact ⟨f, hf, hx, by
        intro w hw hne
        exact hz _ ((Finset.mem_insert.mp hw).resolve_left (he.symm ▸ hne)) hne⟩

    obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm he)
    let c := (x i - y i)⁻¹
    refine ⟨_, step f hf i c (-(c * y i)), ?_, ?_⟩
    · rw [hx, one_mul, ← sub_eq_add_neg, ← mul_sub]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hi)
    · intro w hw hne
      rcases Finset.mem_insert.mp hw with rfl|hw
      · simp
      · rw [hz w hw hne, zero_mul]

variable [Fintype ι] [Fintype α]

private def mono (x : ι → ℂ) (m : ι → ℕ) := ∏ i, x i ^ m i

private def aggregate (X : α → ι → ℂ) (f : (ι → ℂ) → ℂ) (m : ι → ℕ) :=
  ∑ a, f (X a) * mono (X a) m

private lemma mono_single [DecidableEq ι] (x : ι → ℂ) (i : ι) (n : ℕ) :
    mono x (Pi.single i n) = x i ^ n := by
  simp [mono, Pi.single_apply]

private lemma change_aggregate [DecidableEq ι] (X : α → ι → ℂ)
    (f : (ι → ℂ) → ℂ) (i : ι) (c d : ℂ) (m : ι → ℕ) :
    aggregate X (fun y => f y * (c * y i + d)) m =
      c * aggregate X f (m + Pi.single i 1) + d * aggregate X f m := by
  unfold aggregate
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_

  have he : mono (X a) (m + Pi.single i 1) = mono (X a) m * mono (X a) (Pi.single i 1) := by
    simp [mono, pow_add, Finset.prod_mul_distrib]
  rw [he, mono_single]
  ring

private lemma aggregate_isolated (X : α → ι → ℂ) (f : (ι → ℂ) → ℂ) (a : α)
    (ha : f (X a) = 1) (hz : ∀ b, X b ≠ X a → f (X b) = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ m, aggregate X f m = c * mono (X a) m := by
  classical
  let s := Finset.univ.filter fun b => X b = X a
  have hs : 0 < s.card := Finset.card_pos.mpr ⟨a, by simp [s]⟩
  refine ⟨s.card, by exact_mod_cast hs.ne', fun m => ?_⟩
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  split
  · rename_i h; rw [h, ha, one_mul]
  · rename_i h; rw [hz _ h, zero_mul]

lemma transfer {β : Type*} [Fintype β] (X : α → ι → ℂ) (Y : β → ι → ℂ)
    (h : ∀ m : ι → ℕ, ∑ a, ∏ i, X a i ^ m i = ∑ b, ∏ i, Y b i ^ m i)
    (a : α) : ∃ b, X a = Y b := by
  classical
  let s := Finset.univ.image X ∪ Finset.univ.image Y
  obtain ⟨f, hf, hx, hz⟩ := isolate (fun f => ∀ m, aggregate X f m = aggregate Y f m)
    (by simpa [aggregate, mono])
    (fun f hf i c d m => by rw [change_aggregate, change_aggregate, hf, hf])
    (X a) s

  obtain ⟨c, hc, he⟩ := aggregate_isolated X f a hx (fun b =>
    hz _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))))
  by_contra! hn
  have h0 : aggregate Y f 0 = 0 := Finset.sum_eq_zero fun b _ => by
    rw [hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
      (Ne.symm (hn b)), zero_mul]
  rw [← hf, he] at h0
  exact hc (by simpa [mono] using h0)

lemma integral_of_pow_mem {M : Submodule ℤ ℂ} (hM : M.FG) {x : ℂ}
    (hx : ∀ n : ℕ, x ^ n ∈ M) : IsIntegral ℤ x := by
  let S := (Polynomial.aeval (R := ℤ) x).range
  have hs : S.toSubmodule ≤ M := by
    rintro _ ⟨p, rfl⟩
    change (Polynomial.aeval x p) ∈ M
    rw [Polynomial.aeval_eq_sum_range]
    exact M.sum_mem (fun i _ => M.smul_mem _ (hx i))
  let : Module.Finite ℤ S := Module.Finite.iff_fg.mpr (hM.of_le hs)
  let y : S := ⟨x, Polynomial.X, Polynomial.aeval_X x⟩
  exact (IsIntegral.of_finite ℤ y).map S.val

lemma integral (X : α → ι → ℂ) {M : Submodule ℤ ℂ} (hM : M.FG)
    (h : ∀ m : ι → ℕ, ∑ a, ∏ i, X a i ^ m i ∈ M)
    (a : α) (i : ι) : IsIntegral ℤ (X a i) := by
  classical
  let Good f := ∃ N : Submodule ℤ ℂ, N.FG ∧ ∀ m, aggregate X f m ∈ N
  have h1 : Good (fun _ => 1) := ⟨M, hM, by simpa [aggregate, mono]⟩
  have step f (hf : Good f) (j c d) : Good (fun y => f y * (c * y j + d)) := by
    obtain ⟨N, hn, hh⟩ := hf
    refine ⟨_, (hn.map (LinearMap.mulLeft ℤ c)).sup (hn.map (LinearMap.mulLeft ℤ d)), fun m => ?_⟩
    rw [change_aggregate]
    exact Submodule.add_mem_sup ⟨_, hh _, rfl⟩ ⟨_, hh _, rfl⟩

  obtain ⟨f, ⟨N, hn, hh⟩, hx, hz⟩ := isolate Good h1 step (X a) (Finset.univ.image X)
  obtain ⟨c, hc, he⟩ := aggregate_isolated X f a hx (fun b =>
    hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  refine integral_of_pow_mem (hn.map (LinearMap.mulLeft ℤ c⁻¹)) fun n => ?_
  refine ⟨_, hh (Pi.single i n), ?_⟩
  rw [he, mono_single]
  exact inv_mul_cancel_left₀ hc _

end Moments

namespace Point

/-- Scaled value of Δ. -/
def disc (P : Point) := P.s ^ 12 * discriminant P.z

lemma disc_eq (P : Point) : P.disc = (P.A ^ 3 - P.B ^ 2) / 1728 := by
  rw [disc, discriminant_eq_E₄_cube_sub_E₆_sq, A, B]
  ring

lemma disc_ne {P : Point} (hs : P.s ≠ 0) : P.disc ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hs) (discriminant_ne_zero _)

lemma rescale_disc (P : Point) (c : ℂ) : (P.rescale c).disc = c ^ 12 * P.disc := by
  simp [disc, rescale, mul_pow, mul_assoc]

/-- Points where the scaled generator values are algebraic integers. -/
structure Integral (P : Point) : Prop where
  A : IsIntegral ℤ P.A
  B : IsIntegral ℤ P.B
  disc : IsIntegral ℤ P.disc

variable {w : ℕ} {f : ℍ → ℂ}

private lemma simp_term (P : Point) (a b c : ℕ)
    (h : (w : ℤ) = 4 * a + 6 * b + 12 * c) (t : ℂ) :
    P.s ^ w * (t * E₄ P.z ^ a * E₆ P.z ^ b * discriminant P.z ^ c)
      = t * P.A ^ a * P.B ^ b * P.disc ^ c := by
  rw [show w = 4 * a + 6 * b + 12 * c by exact_mod_cast h, A, B, disc]
  simp only [pow_add, pow_mul, mul_pow]
  ring

lemma level_mem (hf : LevelPoly ⊥ w f) (P : Point) (R : Subring ℂ)
    (ha : P.A ∈ R) (hb : P.B ∈ R) (hd : P.disc ∈ R) :
    P.s ^ w * f P.z ∈ R := by
  induction hf with
  | zero => simp
  | add _ _ ih ih' => rw [Pi.add_apply, mul_add]; exact R.add_mem ih ih'
  | term a b c _ hw t ht =>
    rw [simp_term _ _ _ _ hw]
    exact R.mul_mem (R.mul_mem (R.mul_mem (bot_le (a := R) ht) (R.pow_mem ha _))
      (R.pow_mem hb _)) (R.pow_mem hd _)

theorem Integral.tuple {P : Point} (hp : P.Integral)
    {n : ℕ} (h : Hecke n) (i : Fin 3) : IsIntegral ℤ (P.tup h i) := by
  let s : Set ℂ := {P.A, P.B, P.disc}
  let S := Algebra.adjoin ℤ s
  have hs : S.toSubmodule.FG := fg_adjoin_of_finite (by simp [s])
    (by simpa [s] using And.intro hp.A (And.intro hp.B hp.disc))
  refine Moments.integral P.tup hs (fun m => ?_) h i
  change P.moment n m ∈ S
  rw [moment_eq]
  refine level_mem (moment_poly n m) P S.toSubring ?_ ?_ ?_
  all_goals change _ ∈ Algebra.adjoin ℤ s; apply Algebra.subset_adjoin; simp [s]

variable {P Q : Point}

/-- σ takes scaled values A, B of P to those of Q. -/
structure Matches (σ : ℂ ≃ₐ[ℚ] ℂ) (P Q : Point) : Prop where
  A : σ P.A = Q.A
  B : σ P.B = Q.B

variable {σ : ℂ ≃ₐ[ℚ] ℂ}

lemma Matches.disc (h : Matches σ P Q) : σ P.disc = Q.disc := by
  rw [disc_eq, map_div₀, map_sub, map_pow, map_pow, h.A, h.B, map_ofNat, disc_eq]

lemma Matches.level (h : Matches σ P Q) (hf : LevelPoly ⊥ w f) :
    σ (P.s ^ w * f P.z) = Q.s ^ w * f Q.z := by
  induction hf with
  | zero => simp
  | add _ _ ih ih' => simp only [Pi.add_apply, mul_add, map_add, ih, ih']
  | term a b c _ hw t ht =>
    obtain ⟨n, rfl⟩ := Subring.mem_bot.mp ht
    simp only [simp_term _ _ _ _ hw, map_mul, map_pow, map_intCast, h.A, h.B, h.disc]

theorem Matches.tuple (h : Matches σ P Q) {n : ℕ} (g : Hecke n) :
    ∃ g' : Hecke n, ∀ i, σ (P.tup g i) = Q.tup g' i := by
  have he (m : Fin 3 → ℕ) : σ (P.moment n m) = Q.moment n m := by
    rw [moment_eq, moment_eq]
    exact h.level (moment_poly n m)
  simp only [moment, map_sum, map_prod, map_pow] at he
  obtain ⟨g', hg'⟩ := Moments.transfer (fun g i => σ (P.tup g i)) Q.tup he g
  exact ⟨g', fun i => congrFun hg' i⟩

end Point
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Seed ===
section


/- # Algebraic initial data

A `Seed` is our arithmetic starting point: a high scaled point (z,s) with
integral values (E₄,E₆,Δ), and algebraic x,y exhibiting the target ratio θ
through E₂. We construct such seeds under the CM hypothesis, for both
period ratios needed.

This includes algebraicity of scaled completed E₂ at such a CM point,
deduced from our Hecke tuple theorem by using a trace-zero endomorphism
of the CM lattice.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology


/-- Arithmetic starting data for a target ratio θ. -/
structure Seed (θ : ℂ) where
  base : Point
  int : base.Integral
  hs : base.s ≠ 0
  tall : 1 < base.z.im
  x : ℂ
  y : ℂ
  x_alg : x ∈ qbar
  y_alg : y ∈ qbar
  rel : y = base.s ^ 2 * E2 base.z * x + 12 * base.s * θ

variable {θ x y : ℂ} {P : Point}

lemma int_alg (hx : IsIntegral ℤ x) : x ∈ qbar :=
  mem_algebraicClosure_iff.mpr hx.tower_top.isAlgebraic

lemma int_dvd {a b : ℕ} (h : a ∣ b) (hx : IsIntegral ℤ (a * x)) : IsIntegral ℤ (b * x) := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm a, Nat.cast_mul, mul_assoc]
  exact (isIntegral_natCast c).mul hx

lemma common_den (s : Finset ℂ) (h : ∀ x ∈ s, x ∈ qbar) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ s, IsIntegral ℤ (N * x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert x s _ ih =>
    simp only [Finset.forall_mem_insert] at h ⊢
    obtain ⟨N, hN, hs⟩ := ih h.2
    have hx := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr (mem_algebraicClosure_iff.mp h.1)
    obtain ⟨d, hd, hx⟩ := hx.exists_integral_multiple
    refine ⟨d.natAbs * N, mul_pos (Int.natAbs_pos.mpr hd) hN,
      int_dvd (dvd_mul_right ..) ?_, fun x hx => int_dvd (dvd_mul_left ..) (hs x hx)⟩
    rcases d.eq_nat_or_neg with ⟨n,rfl|rfl⟩
    · simpa using hx
    · simpa using hx.neg

lemma scale_integral (ha : P.A ∈ qbar) (hb : P.B ∈ qbar) :
    ∃ N : ℕ, (N : ℂ) ≠ 0 ∧ (P.rescale N).Integral := by
  classical
  have hd : P.disc ∈ qbar := by
    rw [Point.disc_eq]
    exact div_mem (sub_mem (pow_mem ha _) (pow_mem hb _)) (ofNat_mem ..)
  obtain ⟨N, hN, hi⟩ := common_den {P.A, P.B, P.disc} (by simp [ha, hb, hd])
  refine ⟨N, by exact_mod_cast hN.ne', ⟨?_, ?_, ?_⟩⟩
  all_goals
    simp only [Point.rescale_A, Point.rescale_B, Point.rescale_disc, ← Nat.cast_pow]
    exact int_dvd (dvd_pow_self _ (by decide)) (hi _ (by simp))

lemma step_rel (rel : y = P.s ^ 2 * E2 P.z * x + 12 * P.s * θ) {n : ℕ} (g : Hecke n) :
    P.tup g 2 * x + n * y =
      (P.step g).s ^ 2 * E2 (P.step g).z * x + 12 * (P.step g).s * (g.d * θ) := by
  have hn : (n : ℂ) = (g.a : ℂ) * g.d := by exact_mod_cast g.ad.symm
  rw [P.tup_two_holo, P.step_s, rel, hn]
  ring

private lemma seed_tall (ht : 1 < P.z.im) (hs : P.s ≠ 0)
    (ha : P.A ∈ qbar) (hb : P.B ∈ qbar) (hx : x ∈ qbar) (hy : y ∈ qbar)
    (rel : y = P.s ^ 2 * E2 P.z * x + 12 * P.s * θ) : Nonempty (Seed θ) := by
  obtain ⟨N, hN, hi⟩ := scale_integral ha hb
  refine ⟨_, hi, mul_ne_zero hN hs, ht, x/N, N*y,
    div_mem hx (natCast_mem ..), mul_mem (natCast_mem ..) hy, ?_⟩
  dsimp only [Point.rescale]
  rw [rel]
  field_simp

lemma seed_nonempty (hp : P.Integral) (hs : P.s ≠ 0)
    (hx : x ∈ qbar) (hy : y ∈ qbar)
    (rel : y = P.s ^ 2 * E2 P.z * x + 12 * P.s * θ) : Nonempty (Seed θ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / P.z.im)
  have hn' : 0 < n := by exact_mod_cast (lt_trans (a := 0) (by positivity) hn)
  let g := Hecke.high hn'
  have rel' := step_rel rel g
  rw [Hecke.high_d, Nat.cast_one, one_mul] at rel'
  refine seed_tall ?_ ?_ (int_alg (hp.tuple g 0)) (int_alg (hp.tuple g 1)) hx
    (add_mem (mul_mem (int_alg (hp.tuple g 2)) hx) (mul_mem (natCast_mem ..) hy)) rel'
  · rw [Point.step_z, im_high]
    exact (div_lt_iff₀ P.z.im_pos).mp hn
  · rw [Point.step_s]
    exact mul_ne_zero (by exact_mod_cast g.a_pos.ne') hs

variable {z : ℍ}

open Polynomial

lemma quadratic_int (hz : (minpoly ℚ (z : ℂ)).natDegree = 2) :
    ∃ a b c : ℤ, a ≠ 0 ∧ a * (z : ℂ)^2 + b * (z : ℂ) + c = 0 := by
  let q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ (z : ℂ))
  have hd : q.natDegree = 2 := by
    obtain ⟨d, hd, he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ)
      (minpoly ℚ (z : ℂ))
    rw [← natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ),
      he, natDegree_smul _ (nonZeroDivisors.ne_zero hd), hz]
  have he : aeval (z : ℂ) q = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ..)
  refine ⟨q.coeff 2, q.coeff 1, q.coeff 0, ?_, ?_⟩
  · rw [← hd, coeff_natDegree, leadingCoeff_ne_zero]
    intro h; simp [h] at hd
  · simpa [aeval_eq_sum_range, hd, Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]
      using he

lemma im_alg (hz : (minpoly ℚ (z : ℂ)).natDegree = 2) :
    2 * I * z.im ∈ qbar := by
  have ha : IsAlgebraic ℚ (z : ℂ) :=
    ⟨_, fun h => by simp [h] at hz, minpoly.aeval ..⟩
  have he : 2 * I * z.im = z - starRingEnd ℂ z := by
    rw [sub_conj, UpperHalfPlane.coe_im]
    push_cast
    ring
  rw [he]
  exact mem_algebraicClosure_iff.mpr (ha.sub (ha.isIntegral.map conjAe).isAlgebraic)

private lemma pos_from_sq {t : ℂ} (ht : t.im ≠ 0) {n : ℤ}
    (hs : t^2 = -(n : ℂ)) : 0 < n := by
  have hr := congrArg Complex.re hs
  have hi := congrArg Complex.im hs
  simp [pow_two] at hr hi
  have he : t.re * t.im = 0 := by linarith
  rw [(mul_eq_zero.mp he).resolve_right ht] at hr
  have : 0 < (n : ℝ) := by nlinarith [sq_pos_of_ne_zero ht]
  exact_mod_cast this

lemma cm_move (hz : (minpoly ℚ (z : ℂ)).natDegree = 2) :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : 0 < M.det),
      realGL M hM • z = z ∧ denom (realGL M hM) z ^ 2 = -(M.det : ℂ) := by
  obtain ⟨a, b, c, ha, he⟩ := quadratic_int hz
  let M := !![-b, -2*c; 2*a, b]
  let t := (M 1 0 : ℂ) * z + M 1 1
  have ht : t.im ≠ 0 := by simp [t, M, ha, z.im_ne_zero]
  have hs : t^2 = -(M.det : ℂ) := by
    simp [t, M, Matrix.det_fin_two]
    linear_combination 4 * (a:ℂ) * he
  have hM := pos_from_sq ht hs
  refine ⟨M, hM, UpperHalfPlane.ext ?_, by rw [denom_realGL]; exact hs⟩
  rw [coe_smul_realGL, ← denom_realGL M hM, div_eq_iff (denom_ne_zero _ _), denom_realGL]
  simp [M]
  linear_combination -2 * he

/-- Algebraicity of scaled completed E₂ under CM. -/
lemma cm_alg (hp : P.Integral) (hz : (minpoly ℚ (P.z : ℂ)).natDegree = 2) :
    P.C ∈ qbar := by
  obtain ⟨M, hM, hm, hs⟩ := cm_move hz
  have hC : (P.move M hM).C = -(M.det : ℂ) * P.C := by
    have hn : (M.det : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    dsimp only [Point.C, Point.move]
    rw [hm, div_pow, hs]
    field_simp
  obtain ⟨n, he⟩ : ∃ n : ℕ, M.det = n := ⟨_, (Int.toNat_of_nonneg hM.le).symm⟩
  obtain ⟨g, γ, hg⟩ := P.move_eq_slash_step M hM he
  rw [hg, Point.slash_C, he, Int.cast_natCast] at hC
  have eq : P.C = P.tup g 2 / (-(2 * (n : ℂ))) := by
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast g.pos.ne'
    rw [P.tup_two, hC]
    field_simp
    ring
  rw [eq]
  exact div_mem (int_alg (hp.tuple g 2)) (neg_mem (mul_mem (ofNat_mem ..) (natCast_mem ..)))

theorem seed_cm (hz : (minpoly ℚ (z : ℂ)).natDegree = 2) {Ω : ℂ} (hΩ : Ω ≠ 0)
    (h4 : E₄ z / (Ω / ((2 * π * I))) ^ 4 ∈ qbar) (h6 : E₆ z / (Ω / ((2 * π * I))) ^ 6 ∈ qbar) :
    Nonempty (Seed (1/Ω)) ∧ Nonempty (Seed (Ω / ((2 * π * I)))) := by
  have hw := two_pi_I_ne_zero
  let P : Point := ⟨z, (2 * π * I) / Ω⟩
  rw [div_eq_mul_inv, ← inv_pow, inv_div, mul_comm] at h4 h6
  have ha : P.A ∈ qbar := h4
  have hb : P.B ∈ qbar := h6
  obtain ⟨N, hN, hi⟩ := scale_integral ha hb
  have hs := mul_ne_zero hN (div_ne_zero hw hΩ)
  have hx := div_mem (im_alg hz) (natCast_mem qbar N)
  constructor
  · refine seed_nonempty hi hs hx (mul_mem (cm_alg hi hz) hx) ?_
    dsimp only [Point.C, Point.rescale, starE, corr, P]
    have hz' : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_ne_zero
    field_simp [I_ne_zero, Real.pi_ne_zero]
  · refine seed_nonempty hi hs (zero_mem _) (mul_mem (ofNat_mem _ 12) (natCast_mem _ N)) ?_
    rw [mul_zero, zero_add]
    dsimp only [Point.rescale, P]
    field_simp [I_ne_zero, Real.pi_ne_zero]

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.MixedTate.Elliptic.J ===
section


/-
# The modular j function

The normalization used here is the modular invariant with Fourier expansion
`q⁻¹ + 744 + ...`, not `j/1728`. Derivatives use the upper half-plane coordinate:
ordinary `d/dτ`, not divided by `2πi`.

`JTheory` exposes the basic uniformizing properties, for use e.g. in
constructing modular curves.
-/

open UpperHalfPlane ModularForm MatrixGroups


namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- Klein's modular invariant. -/
def j (τ : ℍ) : ℂ :=
  E₄ τ ^ 3 / ModularForm.discriminant τ

def j' (τ : ℍ) : ℂ := deriv (j ∘ ofComplex) τ
def j'' (τ : ℍ) : ℂ := deriv (j' ∘ ofComplex) τ

open scoped Manifold in
/-- Basic uniformization properties. -/
class JTheory : Prop where
  holomorphic : MDiff j
  eq_iff {τ τ' : ℍ} : j τ = j τ' ↔ ∃ γ : SL(2, ℤ), γ • τ = τ'
  surjective : Function.Surjective j

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end


-- === OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weierstrass ===
section



/-
# Elliptic function uniqueness; ℘ uniformization

We build on Mathlib's `PeriodPair` and Weierstrass functions, writing
`℘[L]` for the function and `℘'[L]` for its derivative.
Away from the lattice these give a point on the nonsingular cubic with
coefficients `L.g₂` and `L.g₃`. Here we show that all finite points occur
(`cubic_surj`), uniquely modulo the lattice (`cubic_inj`), and that
the coefficients recover the lattice (`lattice_ext`). We also give the
homothety formulas.

For this and later use we give a convenient form of the elliptic Liouville
principle, tolerant of junk values at removable singularities.
-/


namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Filter Topology PeriodPair

variable {f g : ℂ → ℂ} {x y z : ℂ} {L M : PeriodPair}

/-- Extends holomorphically across `x`. -/
def ExtHol (f : ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ g, AnalyticAt ℂ g x ∧ f =ᶠ[𝓝[≠] x] g

def fill (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  limUnder (𝓝[≠] x) f

lemma fill_of_eq (hg : ContinuousAt g x) (h : f =ᶠ[𝓝[≠] x] g) :
    fill f x = g x :=
  ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm).limUnder_eq

lemma fill_apply (h : ContinuousAt f x) : fill f x = f x :=
  fill_of_eq h .rfl

namespace ExtHol

lemma analytic (h : AnalyticAt ℂ f x) : ExtHol f x := ⟨_, h, .rfl⟩

lemma congr (hf : ExtHol f x) (h : f =ᶠ[𝓝[≠] x] g) : ExtHol g x :=
  let ⟨_, ha, he⟩ := hf; ⟨_, ha, h.symm.trans he⟩

lemma fill_eq (hf : ExtHol f x) : fill f =ᶠ[𝓝[≠] x] f := by
  obtain ⟨g, hg, e⟩ := hf
  filter_upwards [eventually_nhdsNE_eventually_nhds_iff.mpr e, e,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with y ey hy hay
  rw [hy]
  exact fill_of_eq hay.continuousAt (ey.filter_mono nhdsWithin_le_nhds)

lemma hol (hf : ExtHol f x) : AnalyticAt ℂ (fill f) x := by
  obtain ⟨g, hg, e⟩ := id hf
  exact hg.congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE (hf.fill_eq.trans e)
    (fill_of_eq hg.continuousAt e)).symm

lemma add (hf : ExtHol f x) (hg : ExtHol g x) : ExtHol (fun t => f t + g t) x :=
  ⟨_, hf.hol.add hg.hol, hf.fill_eq.symm.add hg.fill_eq.symm⟩

lemma sub (hf : ExtHol f x) (hg : ExtHol g x) : ExtHol (fun t => f t - g t) x :=
  ⟨_, hf.hol.sub hg.hol, hf.fill_eq.symm.sub hg.fill_eq.symm⟩

lemma mul (hf : ExtHol f x) (hg : ExtHol g x) : ExtHol (fun t => f t * g t) x :=
  ⟨_, hf.hol.mul hg.hol, hf.fill_eq.symm.mul hg.fill_eq.symm⟩

lemma comp (hf : ExtHol f (g x)) (hg : AnalyticAt ℂ g x)
    (h : Tendsto g (𝓝[≠] x) (𝓝[≠] g x)) :
    ExtHol (fun t => f (g t)) x :=
  ⟨_, hf.hol.comp hg, hf.fill_eq.symm.comp_tendsto h⟩

end ExtHol

lemma punct_inj (hf : ContinuousAt f x) (hi : Function.Injective f) :
    Tendsto f (𝓝[≠] x) (𝓝[≠] f x) :=
  hf.continuousWithinAt.tendsto_nhdsWithin fun _ h => hi.ne h

lemma punct_add (x y : ℂ) : Tendsto (· + y) (𝓝[≠] x) (𝓝[≠] (x+y)) :=
  punct_inj (by fun_prop) (add_left_injective y)

lemma punct_sub (x y : ℂ) : Tendsto (· - y) (𝓝[≠] x) (𝓝[≠] (x-y)) :=
  punct_add x (-y)

/-- Period equation holds up to discrete failures. -/
def Per (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∀ x, (fun y => f (y + z)) =ᶠ[𝓝[≠] x] f

namespace Per

lemma of_periodic (h : Function.Periodic f z) : Per f z := fun _ => .of_forall h

lemma add (hx : Per f x) (hy : Per f y) : Per f (x+y) := by
  intro t
  simp_rw [← add_assoc]
  exact ((hy _).comp_tendsto (punct_add t x)).trans (hx t)

lemma neg (hz : Per f z) : Per f (-z) := by
  intro t
  filter_upwards [(punct_add t (-z)).eventually (hz _)] with u hu
  simpa using hu.symm

lemma lattice (h₁ : Per f L.ω₁) (h₂ : Per f L.ω₂) {w} (hw : w ∈ L.lattice) : Per f w :=
  let S : AddSubgroup ℂ := {
    carrier := {w | Per f w}
    zero_mem' := of_periodic (by simp [Function.Periodic])
    add_mem' := add
    neg_mem' := neg
  }
  have h : L.lattice ≤ S.toIntSubmodule :=
    Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨h₁,h₂⟩)
  h hw

lemma translate (h : Per f z) (hx : ExtHol f (x+z)) : ExtHol f x :=
  (hx.comp (g := (· + z)) (by fun_prop) (punct_add x z)).congr (h x)

lemma fill_periodic (h : Per f z) (hf : ∀ x, ExtHol f x) : Function.Periodic (fill f) z :=
  fun t => (fill_of_eq ((hf _).hol.continuousAt.comp (by fun_prop))
    ((h t).symm.trans ((hf _).fill_eq.symm.comp_tendsto (punct_add t z)))).symm

end Per

/-- An entire elliptic function is constant (removable singularities allowed). -/
lemma elliptic_const (L : PeriodPair) (h₁ : Per f L.ω₁) (h₂ : Per f L.ω₂)
    (hf : ∀ x, ExtHol f x) (x y) : fill f x = fill f y := by
  have hd : Differentiable ℂ (fill f) := fun z => (hf z).hol.differentiableAt
  exact hd.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice _ hd.continuous fun t _ hz =>
      (Per.lattice h₁ h₂ hz).fill_periodic hf t).isBounded x y

lemma ext_lattice (h₁ : Per f L.ω₁) (h₂ : Per f L.ω₂) (h0 : ExtHol f 0)
    (h : ∀ x, x ∉ L.lattice → ExtHol f x) (x) : ExtHol f x := by
  by_cases hx : x ∈ L.lattice
  · exact (Per.lattice h₁ h₂ hx).neg.translate (by simpa using h0)
  · exact h x hx

/- ### The Weierstrass function -/

lemma off_lat (h : x ∉ L.lattice) : ∀ᶠ t in 𝓝 x, t ∉ L.lattice :=
  L.isClosed_lattice.isOpen_compl.mem_nhds h

lemma punct_off (L : PeriodPair) (x : ℂ) : ∀ᶠ t in 𝓝[≠] x, t ∉ L.lattice := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds x] with y hy hne hmem
  exact hy ⟨hmem,hne⟩

lemma ana_X (h : x ∉ L.lattice) : AnalyticAt ℂ ℘[L] x :=
  L.analyticOnNhd_weierstrassP x h

lemma ana_Y (h : x ∉ L.lattice) : AnalyticAt ℂ ℘'[L] x :=
  L.analyticOnNhd_derivWeierstrassP x h

lemma deriv_X (h : x ∉ L.lattice) : HasDerivAt ℘[L] (℘'[L] x) x := by
  simpa using (ana_X h).differentiableAt.hasDerivAt

lemma expand_X (L : PeriodPair) (z : ℂ) : ℘[L] z = L.weierstrassPExcept 0 z + 1 / z^2 := by
  simpa using (L.weierstrassPExcept_add 0 z).symm

lemma expand_Y (L : PeriodPair) (z : ℂ) : ℘'[L] z = L.derivWeierstrassPExcept 0 z - 2 / z^3 := by
  simpa using (L.derivWeierstrassPExcept_sub 0 z).symm

lemma per_X (h : z ∈ L.lattice) : Function.Periodic ℘[L] z :=
  L.periodic_weierstrassP ⟨_, h⟩

lemma per_Y (h : z ∈ L.lattice) : Function.Periodic ℘'[L] z :=
  L.periodic_derivWeierstrassP ⟨_, h⟩

lemma meromorphic_id (hf : Meromorphic f) (hg : Meromorphic g)
    (h : f =ᶠ[𝓝[≠] x] g) (z) : f =ᶠ[𝓝[≠] z] g := by
  rw [eventuallyEq_iff_sub] at h ⊢
  have h := (meromorphicOrderAt_eq_top_iff (f := f - g)).mpr h
  exact (meromorphicOrderAt_eq_top_iff (f := f - g)).mp <|
    not_not.mp fun hn => (hf.sub hg).meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ z) (Set.mem_univ x) hn h

lemma pole_X (h : x ∈ L.lattice) : ¬ ExtHol ℘[L] x := by
  rintro ⟨g,hg,e⟩
  have : 0 ≤ meromorphicOrderAt ℘[L] x := by
    rw [meromorphicOrderAt_congr e]
    exact hg.meromorphicOrderAt_nonneg
  rw [L.order_weierstrassP x h] at this
  exact (by decide : ¬ (0 : WithTop ℤ) ≤ -2) this

lemma surj_X (L : PeriodPair) (c : ℂ) : ∃ z, z ∉ L.lattice ∧ ℘[L] z = c := by
  by_contra! h
  let f z := 1 / (℘[L] z - c)
  have hp z (hz : z ∈ L.lattice) : Per f z :=
    .of_periodic fun t => by simp only [f, per_X hz t]
  have h₁ := hp _ L.ω₁_mem_lattice
  have h₂ := hp _ L.ω₂_mem_lattice
  have hf z (hz : z ∉ L.lattice) : AnalyticAt ℂ f z :=
    analyticAt_const.div ((ana_X hz).sub analyticAt_const) (sub_ne_zero.mpr (h z hz))
  let g z := z^2 / (1 + z^2 * (L.weierstrassPExcept 0 z - c))
  have hg : AnalyticAt ℂ g 0 := by
    unfold g
    have := L.analyticAt_weierstrassPExcept 0
    fun_prop (disch := simp)
  have e : f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    change z ≠ 0 at hz
    have he : 1 + z^2 * (L.weierstrassPExcept 0 z - c) = z^2 * (℘[L] z - c) := by
      rw [expand_X]; field_simp; ring
    rw [show f z = 1 / (℘[L] z - c) from rfl,
      ← mul_div_mul_left _ _ (pow_ne_zero 2 hz), ← he, mul_one]
  obtain ⟨z,hz⟩ := (punct_off L 0).exists
  have he := elliptic_const L h₁ h₂
    (ext_lattice (L:=L) h₁ h₂ ⟨g,hg,e⟩ fun t ht => .analytic (hf t ht)) z 0
  rw [fill_of_eq hg.continuousAt e, fill_apply (hf z hz).continuousAt] at he
  simp [f,g,sub_ne_zero.mpr (h z hz)] at he

lemma cubic_surj (L : PeriodPair) (h : y^2 = 4*x^3 - L.g₂*x - L.g₃) :
    ∃ z, z ∉ L.lattice ∧ ℘[L] z = x ∧ ℘'[L] z = y := by
  obtain ⟨z,hz,rfl⟩ := surj_X L x
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((L.derivWeierstrassP_sq z hz).trans h.symm)
      with he | he
  · exact ⟨z, hz, rfl, he⟩
  · exact ⟨-z, by simpa, L.weierstrassP_neg z, by rw [derivWeierstrassP_neg, he, neg_neg]⟩

lemma punct_Y (L : PeriodPair) (x : ℂ) : ∀ᶠ t in 𝓝[≠] x, ℘'[L] t ≠ 0 := by
  refine (L.meromorphic_derivWeierstrassP x).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro h
  have hc c : 0 = 4*c^3 - L.g₂*c - L.g₃ := by
    obtain ⟨z,hz,rfl⟩ := surj_X L c
    rw [← L.derivWeierstrassP_sq z hz, ← fill_apply (ana_Y hz).continuousAt]
    have e := meromorphic_id L.meromorphic_derivWeierstrassP
      (hg := show Meromorphic (fun _ => (0 : ℂ)) from fun _ => analyticAt_const.meromorphicAt) h z
    rw [fill_of_eq continuousAt_const e]; norm_num
  have : (0 : ℂ) = 24 := by linear_combination hc 2 - 2 * hc 1 + hc 0
  norm_num at this

lemma deriv_Y (h : x ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] x ^ 2 - L.g₂ / 2) x := by
  suffices e : deriv ℘'[L] x = 6 * ℘[L] x ^ 2 - L.g₂ / 2 by
    rw [← e]
    exact (ana_Y h).differentiableAt.hasDerivAt
  rw [← fill_apply (ana_Y h).deriv.continuousAt]
  refine fill_of_eq (g := fun z => 6 * ℘[L] z ^ 2 - L.g₂ / 2) ?_ ?_
  · have := (ana_X h).continuousAt; fun_prop
  filter_upwards [punct_off L x, punct_Y L x] with z hz hn
  have dx := deriv_X hz
  have hc := (((dx.pow 3).const_mul 4).sub (dx.const_mul L.g₂)).sub_const L.g₃
  have e := ((ana_Y hz).differentiableAt.hasDerivAt.pow 2).unique
    (hc.congr_of_eventuallyEq ((off_lat hz).mono (fun t ht => L.derivWeierstrassP_sq t ht)))
  norm_num at e
  apply mul_left_cancel₀ hn
  linear_combination e / 2

private lemma linear_ode {h : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hh : AnalyticAt ℂ h x) (ef : f x = 0) (eg : g x = 0)
    (hd : ∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t ∧ HasDerivAt g (f t * h t) t) :
    f =ᶠ[𝓝 x] 0 := by
  have df : deriv f =ᶠ[𝓝 x] g := hd.mono fun _ ht => ht.1.deriv
  have dg : deriv g =ᶠ[𝓝 x] f * h := hd.mono fun _ ht => ht.2.deriv
  have af := hf.analyticOrderAt_deriv_add_one
  have ag := hg.analyticOrderAt_deriv_add_one
  simp only [ef, eg, sub_zero] at af ag
  rw [analyticOrderAt_congr df] at af
  rw [analyticOrderAt_congr dg, analyticOrderAt_mul hf hh] at ag
  have e : analyticOrderAt f x + (analyticOrderAt h x + 1 + 1) =
      analyticOrderAt f x + 0 := by rw [← add_assoc, ← add_assoc, ag, af, add_zero]
  apply analyticOrderAt_eq_top.mp
  by_contra hn
  have := ENat.add_right_injective_of_ne_top hn e
  simp at this

private lemma compare_lat (he : L.g₂ = M.g₂) (hx : x ∉ L.lattice) (hy : y ∉ M.lattice)
    (e : ℘[L] x = ℘[M] y) (d : ℘'[L] x = ℘'[M] y)
    (hz : z ∈ L.lattice) : z + (y-x) ∈ M.lattice := by
  obtain ⟨a,rfl⟩ : ∃ a, y = x+a := ⟨y-x, by abel⟩
  rw [add_sub_cancel_left]
  have add (t : ℂ) : AnalyticAt ℂ (· + a) t := by fun_prop
  have eq : ℘[L] =ᶠ[𝓝 x] fun t => ℘[M] (t+a) := by
    rw [eventuallyEq_iff_sub]
    have h := (ana_X hy).fun_comp (f := (· + a)) (add x)
    refine linear_ode ((ana_X hx).sub h)
      ((ana_Y hx).sub ((ana_Y hy).fun_comp (f := (· + a)) (add x)))
      (((ana_X hx).add h).mul (analyticAt_const (v := (6 : ℂ))))
      (sub_eq_zero.mpr e) (sub_eq_zero.mpr d) ?_
    filter_upwards [off_lat hx, (add x).continuousAt.eventually (off_lat hy)] with t ht ha
    refine ⟨(deriv_X ht).sub ((deriv_X ha).comp_add_const t a), ?_⟩
    convert! (deriv_Y ht).sub ((deriv_Y ha).comp_add_const t a) using 1
    simp [he]
    ring
  have hm : Meromorphic (fun t => ℘[M] (t+a)) :=
    fun _ => (M.meromorphic_weierstrassP _).comp_analyticAt (add _)
  by_contra hn
  exact pole_X hz ⟨_, (ana_X hn).fun_comp (f := (· + a)) (add z),
    meromorphic_id L.meromorphic_weierstrassP hm (eq.filter_mono nhdsWithin_le_nhds) z⟩

lemma lattice_ext (he : L.g₂ = M.g₂) (hd : L.g₃ = M.g₃) : L.lattice = M.lattice := by
  suffices ∀ {L M : PeriodPair}, L.g₂ = M.g₂ → L.g₃ = M.g₃ → L.lattice ≤ M.lattice from
    le_antisymm (this he hd) (this he.symm hd.symm)
  intro L M he hd z hz
  obtain ⟨x,hx⟩ := (punct_off L 0).exists
  have h := L.derivWeierstrassP_sq _ hx
  rw [he, hd] at h
  obtain ⟨y,hy,e,d⟩ := cubic_surj M h
  simpa using M.lattice.sub_mem (compare_lat he hx hy e.symm d.symm hz)
    (compare_lat he hx hy e.symm d.symm L.lattice.zero_mem)

lemma cubic_inj (hx : x ∉ L.lattice) (hy : y ∉ L.lattice)
    (e : ℘[L] x = ℘[L] y) (d : ℘'[L] x = ℘'[L] y) :
    x - y ∈ L.lattice := by
  simpa using compare_lat rfl hy hx e.symm d.symm L.lattice.zero_mem

lemma X_eq (h : x-y ∈ L.lattice) : ℘[L] x = ℘[L] y := by
  simpa using (per_X h).sub_eq x |>.symm

lemma Y_eq (h : x-y ∈ L.lattice) : ℘'[L] x = ℘'[L] y := by
  simpa using (per_Y h).sub_eq x |>.symm

lemma X_eq_iff (hx : x ∉ L.lattice) (hy : y ∉ L.lattice) :
    ℘[L] x = ℘[L] y ↔ x-y ∈ L.lattice ∨ x+y ∈ L.lattice := by
  refine ⟨fun e => ?_, ?_⟩
  · have he : ℘'[L] x ^ 2 = ℘'[L] y ^ 2 := by
      rw [L.derivWeierstrassP_sq _ hx, L.derivWeierstrassP_sq _ hy, e]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with d | d
    · exact .inl (cubic_inj hx hy e d)
    · right
      rw [← sub_neg_eq_add]
      exact cubic_inj hx (by simpa) (by rw [L.weierstrassP_neg, e])
        (by rw [L.derivWeierstrassP_neg, d])
  · rintro (h | h)
    · exact X_eq h
    · rw [← L.weierstrassP_neg y]
      exact X_eq (by simpa)

lemma Y_zero (L : PeriodPair) (z : ℂ) : ℘'[L] z = 0 ↔ 2*z ∈ L.lattice := by
  rw [two_mul, ← sub_neg_eq_add, ← CharZero.eq_neg_self_iff, ← L.derivWeierstrassP_neg]
  refine ⟨fun d => ?_, Y_eq⟩
  by_cases h : z ∈ L.lattice
  · exact sub_mem h (neg_mem h)
  · exact cubic_inj h (by simpa) (L.weierstrassP_neg z).symm d

/- ### Scaling lattices -/

/-- Multiplication by `a` identifies the lattices of `L` and `M`. -/
structure LatticeScale (L M : PeriodPair) (a : ℂ) : Prop where
  ne : a ≠ 0
  mem (z : ℂ) : a*z ∈ M.lattice ↔ z ∈ L.lattice

variable {a : ℂ}

def scalePair (L : PeriodPair) (a : ℂ) (ha : a ≠ 0) : PeriodPair where
  ω₁ := a*L.ω₁
  ω₂ := a*L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro r s h
    refine LinearIndependent.pair_iff.mp L.indep r s ?_
    simp only [Complex.real_smul] at h ⊢
    apply mul_left_cancel₀ ha
    linear_combination h

lemma scalePair_scale (L : PeriodPair) (a : ℂ) (ha : a ≠ 0) :
    LatticeScale L (scalePair L a ha) a where
  ne := ha
  mem z := by
    rw [mem_lattice, mem_lattice]
    refine exists_congr fun m => exists_congr fun n => ?_
    simpa only [scalePair, mul_add, mul_left_comm a] using
      (mul_right_inj' ha (b := (m:ℂ)*L.ω₁ + n*L.ω₂) (c := z))

namespace LatticeScale

lemma of_eq (h : L.lattice = M.lattice) : LatticeScale L M 1 :=
  ⟨one_ne_zero, fun _ => by rw [one_mul,h]⟩

lemma inv (s : LatticeScale L M a) : LatticeScale M L a⁻¹ :=
  ⟨inv_ne_zero s.ne, fun z => by rw [← s.mem, mul_inv_cancel_left₀ s.ne]⟩

lemma trans {N b} (s : LatticeScale L M a) (t : LatticeScale M N b) :
    LatticeScale L N (b*a) :=
  ⟨mul_ne_zero t.ne s.ne, fun z => by rw [mul_assoc, t.mem, s.mem]⟩

def equiv (s : LatticeScale L M a) : L.lattice ≃ M.lattice :=
  (Equiv.mulLeft₀ a s.ne).subtypeEquiv (fun z => (s.mem z).symm)

lemma equiv_coe (s : LatticeScale L M a) (z : L.lattice) :
    (s.equiv z : ℂ) = a*z := rfl

lemma X (s : LatticeScale L M a) (z : ℂ) : ℘[M] (a*z) = ℘[L] z / a^2 := by
  unfold weierstrassP
  rw [← s.equiv.tsum_eq, ← tsum_div_const]
  refine tsum_congr fun w => ?_
  rw [s.equiv_coe, ← mul_sub]
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

lemma Y (s : LatticeScale L M a) (z : ℂ) : ℘'[M] (a*z) = ℘'[L] z / a^3 := by
  unfold derivWeierstrassP
  rw [← s.equiv.tsum_eq, neg_div, ← tsum_div_const]
  refine congrArg Neg.neg (tsum_congr fun w => ?_)
  rw [s.equiv_coe, ← mul_sub, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

lemma G (s : LatticeScale L M a) (n : ℕ) : M.G n = L.G n / a^n := by
  unfold PeriodPair.G
  rw [← s.equiv.tsum_eq, ← tsum_div_const]
  refine tsum_congr fun w => ?_
  rw [s.equiv_coe, mul_pow, mul_inv_rev, div_eq_mul_inv]

lemma g₂ (s : LatticeScale L M a) : M.g₂ = L.g₂ / a^4 := by
  rw [PeriodPair.g₂, s.G, PeriodPair.g₂, mul_div_assoc]

lemma g₃ (s : LatticeScale L M a) : M.g₃ = L.g₃ / a^6 := by
  rw [PeriodPair.g₃, s.G, PeriodPair.g₃, mul_div_assoc]

lemma of_coeffs (ha : a ≠ 0) (h₂ : M.g₂ = L.g₂ / a^4) (h₃ : M.g₃ = L.g₃ / a^6) :
    LatticeScale L M a := by
  have s := scalePair_scale L a ha
  simpa using s.trans (of_eq (lattice_ext (s.g₂.trans h₂.symm) (s.g₃.trans h₃.symm)))

end LatticeScale

/- ### Discriminant and invariant -/

variable {K : Type*} [Field K]

/-- Discriminant in (g₂,g₃) coordinates. -/
def disc (p q : K) : K := p^3 - 27*q^2

def invariant (p q : K) : K := 1728 * p^3 / disc p q

def pairJ (L : PeriodPair) : ℂ := invariant L.g₂ L.g₃

variable {p q r s : K}

lemma disc_scale (t : K) : disc (p / t^4) (q / t^6) = disc p q / t^12 := by
  unfold disc; ring

lemma invariant_scale {t : K} (ht : t ≠ 0) :
    invariant (p / t^4) (q / t^6) = invariant p q := by
  rw [invariant, disc_scale, invariant, div_pow, ← pow_mul, ← mul_div_assoc]
  exact div_div_div_cancel_right₀ (pow_ne_zero 12 ht) _ _

variable [CharZero K]

lemma nonsingular (h : disc p q ≠ 0) {u : K} (hu : 4*u^3 - p*u - q = 0) :
    6*u^2 - p / 2 ≠ 0 := by
  intro e
  have hp : p = 12*u^2 := by linear_combination -2*e
  rw [hp] at h hu
  have hq : q = -8*u^3 := by linear_combination -hu
  exact h (by rw [hq, disc]; ring)

lemma singular (h : disc p q = 0) :
    ∃ u : K, 4*u^3 - p*u - q = 0 ∧ 6*u^2 - p / 2 = 0 := by
  unfold disc at h
  by_cases hp : p = 0
  · simp [hp] at h
    exact ⟨0, by simp [h], by simp [hp]⟩
  let u := -(3*q)/(2*p)
  have hu : (2*p)*u = -(3*q) := by unfold u; field_simp
  have e : 6*u^2 - p / 2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp)
    linear_combination 3/2 * (2*p*u - 3*q) * hu - h/2
  refine ⟨u, ?_, e⟩
  linear_combination (2*u/3)*e - hu/3

lemma disc_ne (L : PeriodPair) : disc L.g₂ L.g₃ ≠ 0 := by
  intro h
  obtain ⟨u, hu,e⟩ := singular h
  obtain ⟨z,hz,rfl,d⟩ := cubic_surj L (x := u) (y := 0) (by rw [hu]; norm_num)
  have he : ℘[L] =ᶠ[𝓝 z] fun _ => ℘[L] z := by
    rw [eventuallyEq_iff_sub]
    refine linear_ode ((ana_X hz).sub analyticAt_const) (ana_Y hz)
      (((ana_X hz).add (analyticAt_const (v := ℘[L] z))).mul
        (analyticAt_const (v := (6 : ℂ)))) (sub_self _) d ?_
    filter_upwards [off_lat hz] with t ht
    refine ⟨(deriv_X ht).sub_const _, ?_⟩
    convert! deriv_Y ht using 1
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
    linear_combination -e
  exact pole_X L.lattice.zero_mem ⟨_, analyticAt_const,
    meromorphic_id L.meromorphic_weierstrassP (fun _ => analyticAt_const.meromorphicAt)
      (he.filter_mono nhdsWithin_le_nhds) 0⟩

lemma invariant_zero (h : disc p q ≠ 0) : invariant p q = 0 ↔ p = 0 := by
  simp [invariant, h]

lemma invariant_special (h : disc p q ≠ 0) : invariant p q = 1728 ↔ q = 0 := by
  rw [invariant, div_eq_iff h, mul_right_inj' (by norm_num : (1728:K) ≠ 0)]
  simp [disc, sub_eq_add_neg]

lemma inv_inj_right (hp : p ≠ 0) (h : invariant p q = invariant p s) : q^2 = s^2 := by
  have hd : disc p q = disc p s := by
    rw [invariant, invariant, div_eq_mul_inv, div_eq_mul_inv] at h
    exact inv_injective (mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 3 hp)) h)
  rw [disc, disc] at hd
  linear_combination -hd/27

variable [IsAlgClosed K]

lemma invariant_surj (c : K) : ∃ p q, disc p q ≠ 0 ∧ invariant p q = c := by
  obtain ⟨p,hp⟩ := IsAlgClosed.exists_pow_nat_eq (c / 1728) (by decide : 0 < 3)
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq ((p^3-1) / 27) (by decide : 0 < 2)
  have h : disc p q = 1 := by rw [disc,hq]; ring
  exact ⟨p,q,by rw [h]; simp,by rw [invariant,h,hp]; ring⟩

lemma scale_of_invariant (hpq : disc p q ≠ 0) (hrs : disc r s ≠ 0)
    (h : invariant p q = invariant r s) :
    ∃ t : K, t ≠ 0 ∧ r = p / t^4 ∧ s = q / t^6 := by
  have step {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) {n : ℕ} (hn : 0 < n) :
      ∃ t, t ≠ 0 ∧ y = x / t^n := by
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (x / y) hn
    refine ⟨t,fun e => div_ne_zero hx hy ?_, ?_⟩
    · rw [← ht, e, zero_pow hn.ne']
    · rw [ht]; field_simp
  have iff : p = 0 ↔ r = 0 := by rw [← invariant_zero hpq, h, invariant_zero hrs]
  by_cases hp : p = 0
  · subst p
    obtain rfl := iff.mp rfl
    simp [disc] at hpq hrs
    obtain ⟨t,ht,e⟩ := step hpq hrs (by decide : 0 < 6)
    exact ⟨t,ht,by simp,e⟩
  have hr := iff.not.mp hp
  obtain ⟨t,ht,rfl⟩ := step hp hr (by decide : 0 < 4)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (inv_inj_right hr
    (h.symm.trans (invariant_scale ht).symm)) with e | e
  · exact ⟨t,ht,rfl,e⟩
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  have i4 : i^4 = 1 := by rw [show 4 = 2*2 from rfl, pow_mul, hi]; ring
  have i6 : i^6 = -1 := by rw [show 6 = 4+2 from rfl, pow_add, i4, hi, one_mul]
  exact ⟨t*i, mul_ne_zero ht (by rintro rfl; simp at i4),
    by rw [mul_pow, i4, mul_one], by rw [mul_pow, i6, mul_neg_one, div_neg, ← e]⟩

lemma LatticeScale.pairJ_eq (s : LatticeScale L M a) : pairJ M = pairJ L := by
  rw [pairJ, s.g₂, s.g₃, invariant_scale s.ne, pairJ]

lemma pairJ_eq : pairJ L = pairJ M ↔ ∃ a, LatticeScale L M a := by
  refine ⟨fun e => ?_, fun ⟨_,s⟩ => s.pairJ_eq.symm⟩
  obtain ⟨a,ha,hp,hq⟩ := scale_of_invariant (disc_ne L) (disc_ne M) e
  exact ⟨a,.of_coeffs ha hp hq⟩

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end


-- === OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Upper ===
section


/-
# Lattices on the upper half-plane; j uniformization

We relate homothety of the standard lattices to SL₂(ℤ) equivalence,
compute their invariants as modular forms, and deduce `JTheory`.
In particular every nonsingular complex short cubic is uniformized by ℘.
-/


open UpperHalfPlane MatrixGroups PeriodPair Filter Topology

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic


variable {τ τ' : ℍ} {z t : ℂ}

lemma indep_real (τ : ℍ) {a b c d : ℝ}
    (e : a*(τ:ℂ) + b = c*(τ:ℂ) + d) : a = c ∧ b = d := by
  have e₁ := congrArg Complex.im e
  simp [τ.im_ne_zero] at e₁
  subst c
  simpa using e

def stdPair (τ : ℍ) : PeriodPair where
  ω₁ := τ
  ω₂ := 1
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b e
    exact indep_real τ (by simpa [Complex.real_smul] using e)

@[simp] lemma std_fst (τ : ℍ) : (stdPair τ).ω₁ = τ := rfl
@[simp] lemma std_snd (τ : ℍ) : (stdPair τ).ω₂ = 1 := rfl

/-- Standard lattice. -/
abbrev lat (τ : ℍ) : Submodule ℤ ℂ := (stdPair τ).lattice

lemma mem_lat : z ∈ lat τ ↔ ∃ a b : ℤ, a*(τ:ℂ) + b = z := by
  simp [lat, mem_lattice]

lemma tau_mem (τ : ℍ) : (τ : ℂ) ∈ lat τ := (stdPair τ).ω₁_mem_lattice

lemma one_lat (τ : ℍ) : (1 : ℂ) ∈ lat τ := (stdPair τ).ω₂_mem_lattice

lemma indep_int (τ : ℍ) {a b c d : ℤ}
    (e : a*(τ:ℂ) + b = c*(τ:ℂ) + d) : a = c ∧ b = d := by
  have h : (a : ℝ) = c ∧ (b : ℝ) = d := indep_real τ (by simpa)
  exact_mod_cast h

lemma indep_rat (τ : ℍ) {a b c d : ℚ}
    (e : a*(τ:ℂ) + b = c*(τ:ℂ) + d) : a = c ∧ b = d := by
  have h : (a : ℝ) = c ∧ (b : ℝ) = d := indep_real τ (by simpa)
  exact_mod_cast h

def latEquiv (τ : ℍ) : (Fin 2 → ℤ) ≃ lat τ :=
  (finTwoArrowEquiv ℤ).trans (stdPair τ).latticeEquivProd.symm.toEquiv

lemma latEquiv_apply (τ : ℍ) (v : Fin 2 → ℤ) :
    (latEquiv τ v : ℂ) = v 0 * (τ:ℂ) + v 1 := by
  simpa using! (stdPair τ).latticeEquiv_symm_apply (v 0, v 1)

lemma tors_mem (τ : ℍ) (a b n : ℤ) (hn : n ≠ 0) :
    (a*(τ:ℂ) + b) / n ∈ lat τ ↔ n ∣ a ∧ n ∣ b := by
  have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [mem_lat]
  constructor
  · rintro ⟨u,v,e⟩
    have : a = n*u ∧ b = n*v := by
      apply indep_int τ
      push_cast
      linear_combination (div_eq_iff h).mp e.symm
    exact ⟨⟨_,this.1⟩,⟨_,this.2⟩⟩
  · rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
    exact ⟨u,v,(eq_div_iff h).mpr (by push_cast; ring)⟩

variable (γ : SL(2, ℤ))

lemma denom_SL (τ : ℍ) : denom γ τ = (γ 1 0 : ℂ)*τ + γ 1 1 := by
  simpa using ModularGroup.denom_apply γ τ

lemma denom_mul (τ : ℍ) :
    denom γ τ * ((γ • τ : ℍ):ℂ) = (γ 0 0 : ℂ)*τ + γ 0 1 := by
  rw [coe_specialLinearGroup_apply]
  have e : _ := mul_div_cancel₀ ((γ 0 0 : ℂ)*τ + γ 0 1) (denom_ne_zero γ τ)
  simpa [denom_SL] using e

open Matrix in
lemma denom_linv (τ : ℍ) (v : Fin 2 → ℤ) :
    denom γ τ * (v 0 * ((γ • τ : ℍ):ℂ) + v 1) =
      (v ᵥ* γ.val) 0 * (τ:ℂ) + (v ᵥ* γ.val) 1 := by
  rw [mul_add, mul_left_comm _ (v 0 : ℂ), denom_mul, denom_SL]
  simp only [vecMul, dotProduct, Fin.sum_univ_two]
  push_cast
  ring

open Matrix in
lemma denom_latEquiv (τ : ℍ) (v : Fin 2 → ℤ) :
    denom γ τ * (latEquiv (γ • τ) v : ℂ) = (latEquiv τ (v ᵥ* γ.val) : ℂ) := by
  rw [latEquiv_apply, denom_linv, latEquiv_apply]

open Matrix in
lemma std_scale (τ : ℍ) :
    LatticeScale (stdPair (γ • τ)) (stdPair τ) (denom γ τ) where
  ne := denom_ne_zero _ _
  mem z := by
    constructor
    · intro h
      obtain ⟨v,hv⟩ := (latEquiv τ).surjective ⟨_,h⟩
      have e : (latEquiv (γ • τ) (v ᵥ* γ⁻¹.val) : ℂ) = z := by
        apply mul_left_cancel₀ (denom_ne_zero γ τ)
        rw [denom_latEquiv, vecMul_vecMul]
        have hi : γ⁻¹.val * γ.val = 1 :=
          congrArg (fun δ : SL(2, ℤ) => δ.val) (inv_mul_cancel γ)
        rw [hi, vecMul_one, hv]
      exact e ▸ (latEquiv _ _).property
    · intro h
      obtain ⟨v,hv⟩ := (latEquiv (γ • τ)).surjective ⟨_,h⟩
      have e : (latEquiv (γ • τ) v : ℂ) = z := congrArg Subtype.val hv
      rw [← e, denom_latEquiv]
      exact (latEquiv _ _).property

private lemma det_scale {a b c d : ℤ}
    (h : a*(τ:ℂ) + b = t*τ') (j : c*(τ:ℂ) + d = t) :
    ((a*d - b*c : ℤ):ℝ) * τ.im = Complex.normSq t * τ'.im := by
  have e : (a*(τ:ℂ) + b) * starRingEnd ℂ (c*(τ:ℂ) + d) =
      (Complex.normSq t:ℂ) * τ' := by
    rw [h, j, mul_right_comm, Complex.mul_conj]
  have g := congrArg Complex.im e
  simp [-map_add, -map_mul] at g
  push_cast
  linear_combination g

private lemma scale_im_le (s : LatticeScale (stdPair τ') (stdPair τ) t) :
    τ.im ≤ Complex.normSq t * τ'.im := by
  obtain ⟨a,b,h⟩ := mem_lat.mp ((s.mem _).mpr (tau_mem τ'))
  obtain ⟨c,d,j⟩ := mem_lat.mp ((s.mem _).mpr (one_lat τ'))
  rw [mul_one] at j
  have e := det_scale h j
  have hpos : 0 < ((a*d - b*c : ℤ):ℝ) :=
    pos_of_mul_pos_left (e.symm ▸ mul_pos (Complex.normSq_pos.mpr s.ne) τ'.im_pos)
      τ.im_pos.le
  have hp : 0 < a*d - b*c := by exact_mod_cast hpos
  rw [← e]
  exact le_mul_of_one_le_left τ.im_pos.le (by exact_mod_cast (show 1 ≤ a*d - b*c by omega))

lemma LatticeScale.im_eq (s : LatticeScale (stdPair τ') (stdPair τ) t) :
    τ.im = Complex.normSq t * τ'.im := by
  refine le_antisymm (scale_im_le s) ?_
  have h := scale_im_le s.inv
  rwa [map_inv₀, le_inv_mul_iff₀ (Complex.normSq_pos.mpr s.ne)] at h

lemma LatticeScale.modular (s : LatticeScale (stdPair τ') (stdPair τ) t) :
    ∃ γ : SL(2, ℤ), γ • τ = τ' ∧ denom γ τ = t := by
  obtain ⟨a,b,h⟩ := mem_lat.mp ((s.mem _).mpr (tau_mem τ'))
  obtain ⟨c,d,j⟩ := mem_lat.mp ((s.mem _).mpr (one_lat τ'))
  rw [mul_one] at j
  have e := det_scale h j
  have ed : ((a*d - b*c : ℤ):ℝ) = 1 :=
    mul_right_cancel₀ τ.im_ne_zero (by rw [e, one_mul, ← s.im_eq])
  have ed' : a*d - b*c = 1 := by exact_mod_cast ed
  let γ : SL(2, ℤ) := ⟨!![a,b;c,d], by simpa [Matrix.det_fin_two]⟩
  have hd : denom γ τ = t := by rw [denom_SL]; exact j
  refine ⟨γ, UpperHalfPlane.ext (mul_left_cancel₀ (denom_ne_zero γ τ) ?_), hd⟩
  rw [denom_mul, hd]
  exact h

/- ### Eisenstein series and j -/

open ModularForm EisensteinSeries

lemma std_G (τ : ℍ) {k : ℕ} (hk : 3 ≤ k) :
    (stdPair τ).G k = 2 * riemannZeta k * E hk τ := by
  calc
    _ = ∑' v, eisSummand k v τ := by
      unfold PeriodPair.G
      rw [← (latEquiv τ).tsum_eq]
      refine tsum_congr fun v => ?_
      rw [latEquiv_apply, eisSummand, zpow_neg, zpow_natCast]
    _ = _ := by
      rw [tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk,
        show E hk τ = 1/2 * eisensteinSeries (N:=1) 0 k τ from rfl]
      ring

lemma tate_sq : (tatePeriod)^2 = -4*(Real.pi:ℂ)^2 := by
  rw [tatePeriod, mul_pow, Complex.I_sq]
  ring

lemma std_g₂ (τ : ℍ) : (stdPair τ).g₂ = (tatePeriod)^4 * E₄ τ / 12 := by
  rw [g₂, std_G τ (by decide), show (tatePeriod)^4 = ((tatePeriod)^2)^2 from by ring, tate_sq]
  norm_num [riemannZeta_four, E₄]; ring

lemma zeta_six : riemannZeta 6 = (Real.pi:ℂ)^6 / 945 := by
  have h := riemannZeta_two_mul_nat (by decide : 3 ≠ 0)
  norm_num [show bernoulli 6 = 1/42 by decide +kernel] at h
  rw [h]; ring

lemma std_g₃ (τ : ℍ) : (stdPair τ).g₃ = -((tatePeriod)^6) * E₆ τ / 216 := by
  rw [g₃, std_G τ (by decide), show (tatePeriod)^6 = ((tatePeriod)^2)^3 from by ring, tate_sq]
  norm_num [zeta_six, E₆]; ring

lemma std_disc (τ : ℍ) :
    disc (stdPair τ).g₂ (stdPair τ).g₃ = (tatePeriod)^12 * ModularForm.discriminant τ := by
  rw [disc, std_g₂, std_g₃, discriminant_eq_E₄_cube_sub_E₆_sq]; ring

lemma j_pairJ (τ : ℍ) : j τ = pairJ (stdPair τ) := by
  rw [j, pairJ, invariant, std_disc, std_g₂,
    show 1728 * ((tatePeriod)^4 * E₄ τ / 12)^3 = (tatePeriod)^12 * (E₄ τ)^3 by ring,
    mul_div_mul_left _ _ (pow_ne_zero 12 tatePeriod_ne_zero)]

lemma j_eq_iff : j τ = j τ' ↔ ∃ γ : SL(2, ℤ), γ • τ = τ' := by
  rw [j_pairJ, j_pairJ, eq_comm, pairJ_eq]
  constructor
  · rintro ⟨_,s⟩; obtain ⟨g,h,_⟩ := s.modular; exact ⟨g,h⟩
  · rintro ⟨g,rfl⟩; exact ⟨_,std_scale g τ⟩

lemma j_smul (τ : ℍ) : j (γ • τ) = j τ := (j_eq_iff.mpr ⟨γ,rfl⟩).symm

open scoped Manifold

lemma holo_j : MDiff j :=
  (E₄.holo'.pow _).div CuspForm.discriminant.holo' discriminant_ne_zero

lemma limit_q {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F Γ k] (f : F) {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) :
    Tendsto (⇑f) atImInfty (𝓝 ((qExpansion h f).coeff 0)) := by
  simpa [qExpansion_coeff] using
    (((ModularFormClass.analyticAt_cuspFunction_zero f hh hΓ).continuousAt.tendsto.comp
      (qParam_tendsto_atImInfty hh)).congr
        (fun z => SlashInvariantFormClass.eq_cuspFunction f z hΓ hh.ne'))

lemma limit_E₄ : Tendsto (⇑E₄) atImInfty (𝓝 1) := by
  simpa only [E₄, E_qExpansion_coeff_zero _ (by decide : Even 4)] using
    limit_q E₄ one_pos one_mem_strictPeriods_SL

lemma limit_E₆ : Tendsto (⇑E₆) atImInfty (𝓝 1) := by
  simpa only [E₆, E_qExpansion_coeff_zero _ (by decide : Even 6)] using
    limit_q E₆ one_pos one_mem_strictPeriods_SL


lemma limit_j_inv (c : ℂ) : Tendsto (fun z => 1 / (j z - c)) atImInfty (𝓝 0) := by
  have d : Tendsto (ModularForm.discriminant) atImInfty (𝓝 0) := discriminant_isZeroAtImInfty
  have h : Tendsto (fun z => (ModularForm.discriminant) z / (E₄ z ^ 3 - c * (ModularForm.discriminant) z)) atImInfty (𝓝 0) := by
    simpa using! d.div ((limit_E₄.pow 3).sub (d.const_mul c)) (by simp)
  refine h.congr fun z => ?_
  rw [j, div_sub' (discriminant_ne_zero z), mul_comm c]
  simp

open scoped ModularForm

lemma surj_j : Function.Surjective j := by
  intro c
  by_contra! h
  let f z := 1 / (j z - c)
  have hs (γ : SL(2, ℤ)) : f ∣[(0 : ℤ)] γ = f := by
    funext z
    rw [SL_slash_apply, show f (γ • z) = f z by simp only [f,j_smul]]
    simp
  let F : CuspForm 𝒮ℒ 0 := {
    toFun := f
    holo' := mdifferentiable_const.div (holo_j.sub mdifferentiable_const)
      (fun z => sub_ne_zero.mpr (h z))
    slash_action_eq' := by rintro _ ⟨γ,rfl⟩; exact hs γ
    zero_at_cusps' := by
      intro c' hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
      intro γ _
      change IsZeroAtImInfty (f ∣[(0:ℤ)] γ)
      rw [hs]
      exact limit_j_inv c
  }
  obtain ⟨a,ha⟩ := ModularFormClass.levelOne_weight_zero_const F
  change f = _ at ha
  have : a = 0 := tendsto_nhds_unique (show Tendsto f atImInfty (𝓝 a) by
    rw [ha]; exact tendsto_const_nhds) (limit_j_inv c)
  exact div_ne_zero one_ne_zero (sub_ne_zero.mpr (h UpperHalfPlane.I))
    ((congrFun ha _).trans this)

theorem JTheory.assemblyStep : JTheory := ⟨holo_j, j_eq_iff, surj_j⟩

lemma exists_scale_of_j {L : PeriodPair} (h : j τ = pairJ L) :
    ∃ a, LatticeScale (stdPair τ) L a :=
  pairJ_eq.mp ((j_pairJ _).symm.trans h)

lemma exists_scale_std (L : PeriodPair) : ∃ τ a, LatticeScale (stdPair τ) L a := by
  obtain ⟨τ,h⟩ := surj_j (pairJ L)
  exact ⟨τ,exists_scale_of_j h⟩

lemma uniformizing_pair (p q : ℂ) (h : disc p q ≠ 0) :
    ∃ L : PeriodPair, L.g₂ = p ∧ L.g₃ = q := by
  obtain ⟨τ,hτ⟩ := surj_j (invariant p q)
  rw [j_pairJ] at hτ
  obtain ⟨t,ht,hp,hq⟩ := scale_of_invariant (disc_ne _) h hτ
  have s := scalePair_scale (stdPair τ) t ht
  exact ⟨_,s.g₂.trans hp.symm,s.g₃.trans hq.symm⟩

/- ### Exponential notation -/

def ex (z : ℂ) : ℂ := Complex.exp ((tatePeriod)*z)

lemma ex_add (z t : ℂ) : ex (z+t) = ex z * ex t := by
  rw [ex, mul_add, Complex.exp_add]; rfl

lemma ex_sub (z t : ℂ) : ex (z-t) = ex z / ex t := by
  rw [ex, mul_sub, Complex.exp_sub]; rfl

@[simp] lemma ex_neg (z : ℂ) : ex (-z) = (ex z)⁻¹ := by simp [ex, Complex.exp_neg]
@[simp] lemma ex_zero : ex 0 = 1 := by simp [ex]
@[simp] lemma ex_one : ex 1 = 1 := by simp [ex]
@[simp] lemma ex_ne (z : ℂ) : ex z ≠ 0 := Complex.exp_ne_zero _

lemma ex_nat (n : ℕ) (z : ℂ) : ex (n*z) = ex z ^ n := by
  simp [ex, mul_left_comm (tatePeriod), Complex.exp_nat_mul]

lemma ex_int (n : ℤ) (z : ℂ) : ex (n*z) = ex z ^ n := by
  simp [ex, mul_left_comm (tatePeriod), Complex.exp_int_mul]

@[simp] lemma ex_ic (n : ℤ) : ex n = 1 := by simpa using ex_int n 1
@[simp] lemma ex_nc (n : ℕ) : ex n = 1 := by simpa using ex_nat n 1

lemma ex_eq_one : ex z = 1 ↔ ∃ n : ℤ, z = n := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ?_
  rw [mul_comm (tatePeriod)]
  exact mul_left_inj' tatePeriod_ne_zero

lemma ex_half : ex (1/2) = -1 := by
  rw [ex, tatePeriod, show 2*(Real.pi:ℂ)*Complex.I*(1/2)=Real.pi*Complex.I by ring,
    Complex.exp_pi_mul_I]

lemma ex_q (h : ℝ) (z : ℂ) : ex (z/h) = Function.Periodic.qParam h z := by
  rw [ex, tatePeriod, Function.Periodic.qParam, ← mul_div_assoc]

lemma ex_lt (τ : ℍ) : ‖ex τ‖ < 1 := norm_exp_two_pi_I_lt_one τ

lemma ex_lt' (h : 0 < z.im) : ‖ex z‖ < 1 := ex_lt ⟨_,h⟩

lemma ex_deriv (z : ℂ) : HasDerivAt ex ((tatePeriod) * ex z) z := by
  rw [mul_comm]
  simpa [ex] using! ((hasDerivAt_id' z).const_mul (tatePeriod)).cexp

lemma ex_ana (z : ℂ) : AnalyticAt ℂ ex z := by unfold ex; fun_prop

lemma ex_ana_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x} (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun t => ex (f t)) x := (ex_ana _).comp h

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Geometry ===
section


/- # Geometry of the j-map and high Hecke neighbors

We use:
* Every conjugate AB-pair can be realized (by surjectivity of j).
* If im(z)>1, the "high" Hecke neighbor nz has unique j-value among
  Hecke representatives of determinant up to n.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology


open OAI.NumberTheory.Transcendence.MixedTate Elliptic

namespace Point

lemma realized (a b : ℂ) (h : (a^3 - b^2) / 1728 ≠ 0) : ∃ P : Point, a = P.A ∧ b = P.B := by
  obtain ⟨τ, he⟩ := surj_j (invariant (a/12) (-b/216))
  rw [j_pairJ, pairJ] at he
  have hn : Elliptic.disc (a/12) (-b/216) ≠ 0 := by
    convert! h using 1
    unfold Elliptic.disc
    ring
  obtain ⟨t, -, ha, hb⟩ := scale_of_invariant (Elliptic.disc_ne _) hn he
  rw [std_g₂] at ha
  rw [std_g₃] at hb
  refine ⟨⟨τ, tatePeriod/t⟩, ?_, ?_⟩
  · dsimp only [A]
    linear_combination 12 * ha
  · dsimp only [B]
    linear_combination -216 * hb

variable {P : Point} {n : ℕ}

lemma conjugate (hs : P.s ≠ 0) (σ : ℂ ≃ₐ[ℚ] ℂ) : ∃ Q, Matches σ P Q := by
  have hd : σ P.disc ≠ 0 := (map_ne_zero σ).mpr (disc_ne hs)
  rw [disc_eq, map_div₀, map_sub, map_pow, map_pow, map_ofNat] at hd
  obtain ⟨Q, ha, hb⟩ := realized _ _ hd
  exact ⟨_, ha, hb⟩

lemma step_ne (hs : P.s ≠ 0) (g : Hecke n) : (P.step g).s ≠ 0 := by
  rw [step_s]
  exact mul_ne_zero (by exact_mod_cast g.a_pos.ne') hs

def tupleJ (X : Tuple) : ℂ := (X 0)^3 / (((X 0)^3 - (X 1)^2) / 1728)

lemma map_tupleJ (σ : ℂ ≃ₐ[ℚ] ℂ) (X : Tuple) :
    σ (tupleJ X) = tupleJ (σ ∘ X) := by
  simp [tupleJ, map_ofNat]

lemma j_eq (hs : P.s ≠ 0) : j P.z = P.A ^ 3 / P.disc := by
  rw [j, disc, A, mul_pow, ← pow_mul, show 4 * 3 = 12 from rfl,
    mul_div_mul_left _ _ (pow_ne_zero _ hs)]

lemma step_j (hs : P.s ≠ 0) (g : Hecke n) :
    j (P.step g).z = tupleJ (P.tup g) := by
  rw [j_eq (step_ne hs g), disc_eq, tupleJ, tup_zero, tup_one]

end Point

-- As in ModularGroup.exists_bound_of_invariant_of_isBigO.
lemma im_bound_SL (γ : SL(2, ℤ)) (z : ℍ) :
    (γ • z).im ≤ z.im ∨ (γ • z).im ≤ 1 / z.im := by
  have one {d : ℤ} (h : d ≠ 0) : (1 : ℝ) ≤ (d : ℝ)^2 := by
    rw [one_le_sq_iff_one_le_abs]
    exact_mod_cast Int.one_le_abs h

  rw [im_smul_SL]
  by_cases hc : γ 1 0 = 0
  · left
    refine div_le_self z.im_pos.le ?_
    have hd : γ 1 1 ≠ 0 := by
      intro he
      have := γ.det_coe
      rw [Matrix.det_fin_two, hc, he] at this
      simp at this
    simpa [denom_SL, hc, pow_two] using one hd
  right
  rw [div_le_div_iff₀ (normSq_denom_pos _ z.im_ne_zero) z.im_pos, one_mul, ← pow_two]
  calc
    _ ≤ (γ 1 0 : ℝ)^2 * z.im^2 :=
      le_mul_of_one_le_left (sq_nonneg _) (one hc)
    _ ≤ _ := by rw [← mul_pow]; exact c_mul_im_sq_le_normSq_denom γ z

variable {m n : ℕ}

lemma le_im_heckeZ (h : Hecke m) (z : ℍ) : z.im / m ≤ (heckeZ h z).im := by
  rw [im_heckeZ h]
  have hd : (0 : ℝ) < h.d := by exact_mod_cast h.d_pos
  exact div_le_div₀ (mul_nonneg (by positivity) z.im_pos.le)
    (le_mul_of_one_le_left z.im_pos.le (by exact_mod_cast h.a_pos)) hd
    (by exact_mod_cast h.d_le)

lemma high_unique {z : ℍ} (hz : 1 < z.im) (hn : 0 < n) (hm : m ≤ n)
    (h : Hecke m) (he : j (heckeZ h z) = j (heckeZ (Hecke.high hn) z)) :
    m = n ∧ h = Hecke.high h.pos := by
  obtain ⟨γ, hγ⟩ := j_eq_iff.mp he
  have ht := im_bound_SL γ (heckeZ h z)
  rw [hγ, im_high] at ht
  have hm' : (0 : ℝ) < m := by exact_mod_cast h.pos

  rcases ht with ht|ht
  · rw [im_heckeZ] at ht
    replace ht := ht.trans (div_le_self (by positivity) (by exact_mod_cast h.d_pos))
    have ht' : n ≤ h.a := by exact_mod_cast (le_of_mul_le_mul_right ht z.im_pos)
    have ha := h.a_le
    refine ⟨by omega, Hecke.of_d_one ?_⟩
    exact Nat.eq_of_mul_eq_mul_left h.a_pos (by rw [h.ad, mul_one]; omega)

  refine False.elim (ht.not_gt ?_)
  calc
    _ ≤ 1 / (z.im / m) := one_div_le_one_div_of_le (by positivity) (le_im_heckeZ h z)
    _ ≤ (m : ℝ) := by rw [one_div_div]; exact div_le_self hm'.le hz.le
    _ < m * z.im := lt_mul_of_one_lt_right hm' hz
    _ ≤ _ := by gcongr

lemma good_atIm : ∀ᶠ z in atImInfty, E₄ z ≠ 0 ∧ E₆ z ≠ 0 ∧ ‖E₄ z‖ ≤ 2 :=
  (limit_E₄.eventually_ne one_ne_zero).and ((limit_E₆.eventually_ne one_ne_zero).and
    (limit_E₄.norm.eventually (ge_mem_nhds (by norm_num))))

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Orbit ===
section


/- # Galois orbit of a high Hecke neighbor

For a seed and a positive n, consider the Galois orbit of the Hecke
tuple at the high neighbor, over the (fixed) field of definition of
the seed data. Here "Galois" can simply use all automorphisms of ℂ.

Orbit elements are realized by other Hecke neighbors. Crucially, distinct
orbit elements, even across varying n, always have distinct j-values.
We will not need any lower bound on orbit size.

Also gives a Liouville inequality (with degree bounded by a constant
times orbit size), to apply later to suitably normalized Taylor jets.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology


variable {x : ℂ}


open Set

lemma finite_gal (hx : x ∈ qbar) : (range fun σ : (ℂ ≃ₐ[ℚ] ℂ) => σ x).Finite :=
  ((minpoly ℚ x).rootSet_finite ℂ).subset (by
    rintro _ ⟨σ, rfl⟩
    exact Polynomial.mem_rootSet.mpr
      ⟨minpoly.ne_zero (mem_algebraicClosure_iff.mp hx).isIntegral,
        minpoly.aeval_algHom ℚ σ.toAlgHom x⟩)

private lemma fixed_int (hx : x ≠ 0) (hi : IsIntegral ℤ x)
    (h : ∀ σ : (ℂ ≃ₐ[ℚ] ℂ), σ x = x) : 1 ≤ ‖x‖ := by
  obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp ((Fields.fixed_iff ℚ x).mp h)
  have hr : IsIntegral ℤ r :=
    (isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℚ ℂ)).mp hi
  obtain ⟨n, hn_eq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr
  rw [← hn_eq] at hx ⊢
  have hn : n ≠ 0 := by rintro rfl; simp at hx
  simp
  exact_mod_cast Int.one_le_abs hn

lemma product_bound (hx : x ≠ 0) (hi : IsIntegral ℤ x)
    {s : Finset ℂ} (hs : ∀ σ : (ℂ ≃ₐ[ℚ] ℂ), σ x ∈ s)
    {B : ℝ} (hB : 1 ≤ B) (h : ∀ σ : (ℂ ≃ₐ[ℚ] ℂ), ‖σ x‖ ≤ B) :
    1 ≤ ‖x‖ * B ^ s.card := by
  classical
  let t := (finite_gal (int_alg hi)).toFinset
  have mem {y} : y ∈ t ↔ ∃ σ : (ℂ ≃ₐ[ℚ] ℂ), σ x = y := Set.Finite.mem_toFinset _
  have stable (σ : (ℂ ≃ₐ[ℚ] ℂ)) y (hy : y ∈ t) : σ y ∈ t := by
    obtain ⟨τ, rfl⟩ := mem.mp hy
    exact mem.mpr ⟨σ * τ, rfl⟩

  have hlow : 1 ≤ ‖∏ y ∈ t, y‖ := by
    refine fixed_int (Finset.prod_ne_zero_iff.mpr ?_) ?_ (fun σ => ?_)
    · intro y hy
      obtain ⟨σ, rfl⟩ := mem.mp hy
      exact (map_ne_zero σ).mpr hx
    · change _ ∈ integralClosure ℤ ℂ
      apply prod_mem
      intro y hy
      obtain ⟨σ, rfl⟩ := mem.mp hy
      exact hi.map σ
    · rw [map_prod]
      exact Finset.prod_bij' (fun y _ => σ y) (fun y _ => σ.symm y)
        (stable σ) (stable σ.symm) (by simp) (by simp) (fun _ _ => rfl)

  refine hlow.trans ?_
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (mem.mpr ⟨1, rfl⟩)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg x)
  calc
    _ ≤ ∏ _y ∈ t.erase x, B := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (by
      intro y hy
      obtain ⟨σ, rfl⟩ := mem.mp (Finset.mem_of_mem_erase hy)
      exact h σ)
    _ ≤ _ := by
      rw [Finset.prod_const]
      refine pow_le_pow_right₀ hB (Finset.card_le_card ?_)
      intro y hy
      obtain ⟨σ, rfl⟩ := mem.mp (Finset.mem_of_mem_erase hy)
      exact hs σ

namespace Seed

variable {θ : ℂ} (S : Seed θ)

structure Fixes (σ : (ℂ ≃ₐ[ℚ] ℂ)) : Prop where
  base : Point.Matches σ S.base S.base
  x : σ S.x = S.x
  y : σ S.y = S.y

lemma fixes_one : S.Fixes 1 := ⟨⟨rfl, rfl⟩, rfl, rfl⟩

lemma Fixes.symm {S : Seed θ} {σ : (ℂ ≃ₐ[ℚ] ℂ)} (h : S.Fixes σ) : S.Fixes σ.symm :=
  ⟨⟨(σ.symm_apply_eq.mpr h.base.A.symm), (σ.symm_apply_eq.mpr h.base.B.symm)⟩,
    σ.symm_apply_eq.mpr h.x.symm, σ.symm_apply_eq.mpr h.y.symm⟩

lemma exists_reps : ∃ s : Finset ((ℂ ≃ₐ[ℚ] ℂ)), ∀ σ : (ℂ ≃ₐ[ℚ] ℂ), ∃ τ ∈ s, S.Fixes (τ.symm * σ) := by
  let f (σ : (ℂ ≃ₐ[ℚ] ℂ)) := (σ S.base.A, σ S.base.B, σ S.x, σ S.y)
  have hf : (range f).Finite :=
    ((finite_gal (int_alg S.int.A)).prod
      ((finite_gal (int_alg S.int.B)).prod ((finite_gal S.x_alg).prod
        (finite_gal S.y_alg)))).subset (by
          rintro _ ⟨σ,rfl⟩
          exact ⟨⟨σ, rfl⟩, ⟨σ, rfl⟩, ⟨σ, rfl⟩, ⟨σ, rfl⟩⟩)
  let g := Function.invFun f
  refine ⟨(hf.image g).toFinset, fun σ => ⟨g (f σ), by simp, ?_⟩⟩
  set τ := g (f σ)
  have he : f σ = f τ := (Function.invFun_eq (f := f) ⟨σ, rfl⟩).symm
  simp only [f, Prod.mk.injEq] at he
  exact ⟨⟨τ.symm_apply_eq.mpr he.1, τ.symm_apply_eq.mpr he.2.1⟩,
    τ.symm_apply_eq.mpr he.2.2.1, τ.symm_apply_eq.mpr he.2.2.2⟩

def reps := S.exists_reps.choose

lemma reps_spec (σ : (ℂ ≃ₐ[ℚ] ℂ)) : ∃ τ ∈ S.reps, S.Fixes (τ.symm * σ) :=
  S.exists_reps.choose_spec σ

variable {n : ℕ}

def highTuple (hn : 0 < n) := S.base.tup (Hecke.high hn)

def set (hn : 0 < n) : Set Tuple := { X | ∃ σ : (ℂ ≃ₐ[ℚ] ℂ), S.Fixes σ ∧ σ ∘ S.highTuple hn = X }

lemma sub (hn : 0 < n) : S.set hn ⊆ range (fun g : Hecke n => S.base.tup g) := by
  rintro X ⟨σ, hσ, rfl⟩
  obtain ⟨g, hg⟩ := hσ.base.tuple (Hecke.high hn)
  exact ⟨g, (funext hg).symm⟩

/-- Galois orbit of the high Hecke tuple, fixing seed data. -/
def orbit (hn : 0 < n) : Finset Tuple :=
  ((finite_range _).subset (S.sub hn)).toFinset

lemma mem_orbit {hn : 0 < n} {X : Tuple} :
    X ∈ S.orbit hn ↔ ∃ σ : (ℂ ≃ₐ[ℚ] ℂ), S.Fixes σ ∧ σ ∘ S.highTuple hn = X :=
  Set.Finite.mem_toFinset _

lemma orbit_realized {hn : 0 < n} {X : Tuple} (hx : X ∈ S.orbit hn) :
    ∃ g : Hecke n, S.base.tup g = X :=
  S.sub hn (S.mem_orbit.mp hx)

def count (hn : 0 < n) := (S.orbit hn).card

lemma count_pos (hn : 0 < n) : 0 < S.count hn :=
  Finset.card_pos.mpr ⟨S.highTuple hn, S.mem_orbit.mpr ⟨1, S.fixes_one, rfl⟩⟩

lemma count_le (hn : 0 < n) : S.count hn ≤ Fintype.card (Hecke n) := by
  classical
  have : S.orbit hn ⊆ Finset.univ.image (fun g : Hecke n => S.base.tup g) := by
    intro X hx
    simpa using S.orbit_realized hx
  exact (Finset.card_le_card this).trans Finset.card_image_le

open Point

variable {m : ℕ} {hm : 0 < m} {hn : 0 < n} {X Y : Tuple}

private lemma orbit_unique_aux (hx : X ∈ S.orbit hm) (hy : Y ∈ S.orbit hn) (hle : m ≤ n)
    (he : tupleJ X = tupleJ Y) : m = n ∧ X = Y := by
  obtain ⟨σ, hσ, hy⟩ := S.mem_orbit.mp hy
  have hy' : σ.symm ∘ Y = S.highTuple hn := by rw [← hy]; ext i; simp
  obtain ⟨g, hg⟩ := S.orbit_realized hx
  obtain ⟨g', hg'⟩ := hσ.symm.base.tuple g
  have hx' : σ.symm ∘ X = S.base.tup g' := by rw [← hg]; exact funext hg'

  have he' := congrArg σ.symm he
  rw [map_tupleJ, map_tupleJ, hy', hx', highTuple,
    ← step_j S.hs, ← step_j S.hs, step_z, step_z] at he'
  obtain ⟨rfl, heq⟩ := high_unique S.tall hn hle g' he'
  rw [heq] at hx'
  exact ⟨rfl, funext fun i => σ.symm.injective (congrFun (hx'.trans hy'.symm) i)⟩

theorem orbit_unique (hx : X ∈ S.orbit hm) (hy : Y ∈ S.orbit hn)
    (he : tupleJ X = tupleJ Y) : m = n ∧ X = Y := by
  rcases le_total m n with h|h
  · exact S.orbit_unique_aux hx hy h he
  obtain ⟨rfl, rfl⟩ := S.orbit_unique_aux hy hx h he.symm
  exact ⟨rfl, rfl⟩

theorem orbit_product (hn : 0 < n) (f : Tuple → ℂ)
    (hf : ∀ σ : (ℂ ≃ₐ[ℚ] ℂ), S.Fixes σ → ∀ X, σ (f X) = f (σ ∘ X))
    (hi : IsIntegral ℤ (f (S.highTuple hn))) (hne : f (S.highTuple hn) ≠ 0)
    {B : ℝ} (hB : 1 ≤ B) (h : ∀ σ : (ℂ ≃ₐ[ℚ] ℂ), ‖σ (f (S.highTuple hn))‖ ≤ B) :
    1 ≤ ‖f (S.highTuple hn)‖ * B ^ (S.reps.card * S.count hn) := by
  classical
  let s := (S.reps ×ˢ S.orbit hn).image (fun p => p.1 (f p.2))
  have hs (σ : (ℂ ≃ₐ[ℚ] ℂ)) : σ (f (S.highTuple hn)) ∈ s := by
    obtain ⟨τ, ht, hf'⟩ := S.reps_spec σ
    refine Finset.mem_image.mpr ⟨(τ, _),
      Finset.mem_product.mpr ⟨ht, S.mem_orbit.mpr ⟨_, hf', rfl⟩⟩, ?_⟩
    exact (congrArg τ (hf _ hf' _).symm).trans (τ.apply_symm_apply _)
  refine (product_bound hne hi hs hB h).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [count, ← Finset.card_product]
  exact pow_le_pow_right₀ hB Finset.card_image_le

end Seed
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.State ===
section


/- # Arithmetic states

The four scaled values serving as input data to compute jets. -/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology


/-- Scaled values E₄,E₆ and frame functions x,b of weights −1,+1. -/
structure FrameState where
  a : ℂ
  b : ℂ
  x : ℂ
  y : ℂ
lemma FrameState.ext {p q : FrameState} (ha : p.a = q.a) (hb : p.b = q.b) (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by cases p; cases q; cases ha; cases hb; cases hx; cases hy; rfl

def FrameState.map (F : FrameState) (σ : ℂ ≃ₐ[ℚ] ℂ) : FrameState :=
  ⟨σ F.a, σ F.b, σ F.x, σ F.y⟩

def Point.state (P : Point) (v : Frame) : FrameState :=
  ⟨P.A, P.B, P.s⁻¹ * xFn v P.z, P.s * bFn v P.z⟩

structure FrameState.Clears (F : FrameState) (m : ℕ) : Prop where
  a : IsIntegral ℤ F.a
  b : IsIntegral ℤ F.b
  x : IsIntegral ℤ (m * F.x)
  y : IsIntegral ℤ (m * F.y)

structure FrameState.Bound (F : FrameState) (M : ℝ) : Prop where
  a : ‖F.a‖ ≤ M
  b : ‖F.b‖ ≤ M
  x : ‖F.x‖ ≤ M
  y : ‖F.y‖ ≤ M

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Growth ===
section


/- # Arithmetic frames at Hecke neighbors

At each Hecke neighbor we equip the scaled point with a frame, and bound
its data (integrality and polynomial growth of all conjugates).
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology


namespace Seed

variable {θ : ℂ} (S : Seed θ) {n : ℕ}

/-- State data on Hecke tuples. -/
def state (n : ℕ) (X : Tuple) : FrameState :=
  ⟨X 0, X 1, S.x, X 2 * S.x + n * S.y⟩

lemma map_state (n : ℕ) (X : Tuple) {σ} (h : S.Fixes σ) :
    (S.state n X).map σ = S.state n (σ ∘ X) := by
  simp [state, FrameState.map, h.x, h.y]

def frame (g : Hecke n) : Frame :=
  let Q := S.base.step g
  (Q.s * S.x - (2 * π * I) * Q.z * (g.d * θ), g.d * θ)

lemma frame_ne (h : θ ≠ 0) (g : Hecke n) : S.frame g ≠ 0 := fun he =>
  mul_ne_zero (by exact_mod_cast g.d_pos.ne') h (congrArg Prod.snd he)

lemma frame_snd (hn : 0 < n) : (S.frame (Hecke.high hn)).2 = θ := by
  simp [frame, Hecke.high_d]

lemma frame_x (g : Hecke n) :
    xFn (S.frame g) (S.base.step g).z = (S.base.step g).s * S.x := by
  simp [frame, xFn]

lemma step_state (g : Hecke n) :
    (S.base.step g).state (S.frame g) = S.state n (S.base.tup g) := by
  unfold state Point.state
  rw [bFn, frame_x, S.base.tup_zero, S.base.tup_one, step_rel S.rel,
    inv_mul_cancel_left₀ (Point.step_ne S.hs g)]
  dsimp only [frame]
  congr 1
  ring

lemma state_clears :
    ∃ m : ℕ, 0 < m ∧ ∀ (n : ℕ) (g : Hecke n), (S.state n (S.base.tup g)).Clears m := by
  classical
  obtain ⟨m, hm, h⟩ := common_den {S.x, S.y} (by simp [S.x_alg, S.y_alg])
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at h
  refine ⟨m, hm, fun n g => ⟨S.int.tuple g 0, S.int.tuple g 1, h.1, ?_⟩⟩
  dsimp only [state]
  rw [mul_add, mul_left_comm, mul_left_comm (m : ℂ)]
  exact ((S.int.tuple g 2).mul h.1).add ((isIntegral_natCast n).mul h.2)

end Seed

lemma eventually_nat (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ n :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)

lemma norm_q (z : ℂ) : ‖qmap z‖ = Real.exp (-(2 * π * z.im)) := by
  rw [qmap, Function.Periodic.norm_qParam]
  congr 1; ring

private lemma exp_bound (z : ℍ) :
    (1 - ‖qmap z‖)⁻¹ ≤ 1 + 1 / z.im := by
  let t := Real.exp (2 * π * z.im)
  have ht : z.im ≤ t - 1 := by
    rw [le_sub_iff_add_le]
    exact le_trans (add_le_add_left (le_mul_of_one_le_left z.im_pos.le
      (show 1 ≤ 2 * π by linarith [Real.two_le_pi])) 1) (Real.add_one_le_exp _)
  rw [norm_q, Real.exp_neg, UpperHalfPlane.coe_im]
  have he : (1 - t⁻¹)⁻¹ = 1 + 1 / (t-1) := by
    have ht' : 0 < t - 1 := z.im_pos.trans_le ht
    rw [show 1 - t⁻¹ = (t-1)/t by rw [sub_div, one_div, div_self (Real.exp_pos _).ne'],
      inv_div]
    field_simp
    ring
  rw [he]
  gcongr

private lemma eis_growth (z : ℍ) (p : ℕ) (hp : p ≤ 5) (c : ℤ) :
    ∀ᶠ n in atTop, ∀ g : Hecke n, ‖eis p c (qmap (heckeZ g z))‖ ≤ (n : ℝ)^15 := by
  filter_upwards [eventually_nat 1, eventually_nat (1 + 1 / z.im),
    eventually_nat ((1 + |(c : ℝ)|) * (p+1).factorial)] with n hn hz hc g

  have hq : (1 - ‖qmap (heckeZ g z)‖)⁻¹ ≤ (n : ℝ)^2 := by
    refine (exp_bound _).trans ?_
    calc
      _ ≤ n + 1 / (z.im / n) := by gcongr; exact le_im_heckeZ _ _
      _ = n * (1 + 1 / z.im) := by rw [one_div_div]; ring
      _ ≤ _ := by rw [pow_two]; gcongr

  refine (norm_eis_le _ _ (norm_qmap_lt _)).trans ?_
  rw [div_eq_mul_inv, ← inv_pow]
  have hp' := sub_nonneg.mpr (norm_qmap_lt (heckeZ g z)).le
  calc
    _ ≤ (n : ℝ) * ((n : ℝ)^2)^(p+2) := by gcongr
    _ ≤ _ := by rw [← pow_mul, ← pow_succ']; exact pow_le_pow_right₀ hn (by omega)

namespace Point

lemma step_growth (P : Point) :
    ∀ᶠ n in atTop, ∀ g : Hecke n, ‖(P.step g).s‖ ≤ (n : ℝ)^2 := by
  filter_upwards [eventually_nat ‖P.s‖] with n hn g
  rw [step_s, norm_mul, norm_natCast, pow_two]
  gcongr
  exact g.a_le

lemma tuple_growth (P : Point) :
    ∀ᶠ n in atTop, ∀ (g : Hecke n) i, ‖P.tup g i‖ ≤ (n : ℝ)^27 := by
  filter_upwards [eventually_nat 2, step_growth P, eis_growth P.z 3 (by decide) 240,
    eis_growth P.z 5 (by decide) (-504), eis_growth P.z 1 (by decide) (-24),
    eventually_nat ‖P.s^2 * E2 P.z‖] with n hn hs h4 h6 h2 hc g i

  have bound (e : ℕ) (x : ℂ) (hx : ‖x‖ ≤ (n : ℝ)^15) :
      ‖(P.step g).s ^ e * x‖ ≤ (n : ℝ)^(2 * e + 15) := by
    rw [norm_mul, norm_pow, pow_add, pow_mul]
    gcongr; exact hs g
  have h1 : (1 : ℝ) ≤ n := by linarith
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · rw [tup_zero, A, step_z, inQ_E4.eq]
    exact (bound _ _ (h4 g)).trans (pow_le_pow_right₀ h1 (by decide))
  · rw [tup_one, B, step_z, inQ_E6.eq]
    exact bound _ _ (h6 g)
  · rw [tup_two_holo, step_z, inQ_E2.eq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul (n : ℂ), norm_natCast]
    calc
      _ ≤ (n : ℝ) ^ 19 + n * (n : ℝ) := add_le_add (bound 2 _ (h2 g))
        (mul_le_mul_of_nonneg_left hc (by positivity))
      _ ≤ (n : ℝ) ^ 19 + (n : ℝ) ^ 19 := by rw [← pow_two]; gcongr; decide
      _ ≤ (n : ℝ) ^ 20 := by rw [← two_mul, pow_succ' _ 19]; gcongr
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)

end Point

namespace Seed

variable {θ : ℂ} (S : Seed θ)

private lemma state_growth_one (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∀ᶠ n in atTop, ∀ g : Hecke n,
      ((S.state n (S.base.tup g)).map σ).Bound ((n : ℝ)^29) := by
  obtain ⟨P, hP⟩ := Point.conjugate S.hs σ
  filter_upwards [P.tuple_growth, eventually_nat ‖σ S.x‖, eventually_nat ‖σ S.y‖,
    eventually_nat 2] with n hb hx hy hn g
  obtain ⟨g', hg⟩ := hP.tuple g
  unfold state FrameState.map
  simp only [map_add, map_mul, map_natCast, hg]
  have h1 : (1 : ℝ) ≤ n := by linarith
  have h27 : (n : ℝ) ^ 27 ≤ (n : ℝ) ^ 29 := pow_le_pow_right₀ h1 (by decide)
  refine ⟨(hb g' 0).trans h27, (hb g' 1).trans h27,
    hx.trans (le_self_pow₀ h1 (by decide)), (norm_add_le _ _).trans ?_⟩
  rw [norm_mul, norm_mul, norm_natCast]
  calc
    _ ≤ (n : ℝ) ^ 27 * n + n * (n : ℝ) := by gcongr; exact hb g' 2
    _ ≤ (n : ℝ) ^ 28 + (n : ℝ) ^ 28 := by rw [← pow_succ, ← pow_two]; gcongr; decide
    _ ≤ _ := by rw [← two_mul, pow_succ' _ 28]; gcongr

theorem state_growth :
    ∀ᶠ n in atTop, ∀ g : Hecke n, ∀ σ : ℂ ≃ₐ[ℚ] ℂ,
      ((S.state n (S.base.tup g)).map σ).Bound ((n : ℝ)^29) := by
  filter_upwards [(eventually_all_finset S.reps).mpr (fun σ _ => S.state_growth_one σ)]
    with n hb g σ
  obtain ⟨τ, hτ, hf⟩ := S.reps_spec σ
  obtain ⟨g', hg⟩ := hf.base.tuple g
  have he : (S.state n (S.base.tup g)).map σ = (S.state n (S.base.tup g')).map τ := by
    have hg' : (τ.symm * σ) ∘ S.base.tup g = S.base.tup g' := funext hg
    rw [← hg', ← S.map_state _ _ hf]
    apply FrameState.ext <;> exact (τ.apply_symm_apply _).symm
  rw [he]
  exact hb τ hτ g'

end Seed
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Jets ===
section


/- # Arithmetic jets

Power series used to expand along normalized arcs.
Defined purely algebraically; in particular compatible with automorphisms of ℂ.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular.FrameState

open PowerSeries

variable (F : FrameState)

/-- Recurrence for frame coefficients. -/
def step (n : ℕ) (w : ℂ × ℂ) : ℂ × ℂ :=
  let x := (6*(n:ℂ)+1) * w.1
  let y := (6*(n:ℂ)-1) * w.2
  let d : ℂ := 6 * (n+1)
  ((-F.b * x - F.a * y) / d, (-(F.a^2) * x - F.b * y) / d)

def pair : ℕ → ℂ × ℂ
  | 0 => (F.x, F.y)
  | n+1 => F.step n (pair n)

def aSeries : PowerSeries ℂ := C F.a
def bSeries : PowerSeries ℂ := C F.b + C (F.b^2 - F.a^3) * X
def xSeries : PowerSeries ℂ := PowerSeries.mk fun n => (F.pair n).1
def ySeries : PowerSeries ℂ := PowerSeries.mk fun n => (F.pair n).2

variable {k d L : ℕ}

def colSeries (c : Col k d) : PowerSeries ℂ :=
  c.val F.aSeries F.bSeries F.xSeries F.ySeries

def testSeries (P : ArrayCoeff k d L) (r : ℕ) : PowerSeries ℂ :=
  ∑ c, C (P.test r c : ℂ) * F.colSeries c

variable (σ : ℂ ≃ₐ[ℚ] ℂ)

lemma map_pair (n : ℕ) :
    (F.map σ).pair n = (σ (F.pair n).1, σ (F.pair n).2) := by
  induction n with
  | zero => simp [pair, map]
  | succ n ih =>
    rw [pair, pair, ih]
    simp [step, map, map_ofNat]


lemma map_colSeries (c : Col k d) : (PowerSeries.map (σ : ℂ →+* ℂ)) (F.colSeries c) = (F.map σ).colSeries c := by
  have hx : (PowerSeries.map (σ : ℂ →+* ℂ)) F.xSeries = (F.map σ).xSeries := by
    ext; simp [xSeries, coeff_map, map_pair]
  have hy : (PowerSeries.map (σ : ℂ →+* ℂ)) F.ySeries = (F.map σ).ySeries := by
    ext; simp [ySeries, coeff_map, map_pair]
  unfold colSeries Col.val
  simp only [map_mul, map_pow, hx, hy]
  simp [aSeries, bSeries, map]

lemma map_testSeries (P : ArrayCoeff k d L) (r : ℕ) :
    (PowerSeries.map (σ : ℂ →+* ℂ)) (F.testSeries P r) = (F.map σ).testSeries P r := by
  simp [testSeries, map_colSeries]

lemma map_coeff_testSeries (P : ArrayCoeff k d L) (r n : ℕ) :
    σ (coeff n (F.testSeries P r)) = coeff n ((F.map σ).testSeries P r) := by
  rw [← map_testSeries, coeff_map]
  rfl

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular.FrameState
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.LocalArc ===
section


/- # Local arc for jets

At any scaled point with A (scaled E₄) nonzero, we use the following
analytic local parametrization. Vary z and s so that A stays constant,
B (scaled E₆) moves as
  B + (B²−A³)t.
Then the frame equations have a particularly simple Fuchsian form
(matrix pencil at the derivative term).
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology


namespace Point

variable {p : ℂ → Point} {t : ℂ}

structure Arc (p : ℂ → Point) (t : ℂ) : Prop where
  z : AnalyticAt ℂ (fun w => ((p w).z : ℂ)) t
  s : AnalyticAt ℂ (fun w => (p w).s) t
  ne : (p t).s ≠ 0

namespace Arc

variable (hp : Arc p t)
include hp

lemma eventually : ∀ᶠ w in 𝓝 t, Arc p w := by
  filter_upwards [hp.z.eventually_analyticAt, hp.s.eventually_analyticAt,
    hp.s.continuousAt.eventually_ne hp.ne] with _ h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

lemma holo {f : ℍ → ℂ} (hf : MDiff f) :
    AnalyticAt ℂ (fun w => f (p w).z) t := by
  simpa [Function.comp_def] using (an hf (p t).z).comp (f := fun w => ((p w).z : ℂ)) hp.z

lemma analytic_A : AnalyticAt ℂ (fun w => (p w).A) t :=
  (hp.s.pow _).mul (hp.holo (ModularFormClass.holo E₄))

lemma analytic_B : AnalyticAt ℂ (fun w => (p w).B) t :=
  (hp.s.pow _).mul (hp.holo (ModularFormClass.holo E₆))

lemma analytic_x (v : Frame) : AnalyticAt ℂ (fun w => ((p w).state v).x) t :=
  (hp.s.inv hp.ne).mul (hp.holo (log_xFn v).holo)

lemma analytic_y (v : Frame) : AnalyticAt ℂ (fun w => ((p w).state v).y) t :=
  hp.s.mul (hp.holo (log_bFn v).holo)

private def dz (p : ℂ → Point) (t : ℂ) := deriv (fun w => ((p w).z : ℂ)) t

private lemma chain {f : ℍ → ℂ} {d} (hf : HasDerivAt (f ∘ ofComplex) d (p t).z) :
    HasDerivAt (fun w => f (p w).z) (d * dz p t) t := by
  simpa [Function.comp_def] using! hf.comp t hp.z.differentiableAt.hasDerivAt

private def ds (p : ℂ → Point) (t : ℂ) := deriv (fun w => (p w).s) t

private def U (p : ℂ → Point) (t : ℂ) :=
  ds p t / (p t).s + (2 * π * I) / 12 * E2 (p t).z * dz p t

private def V (p : ℂ → Point) (t : ℂ) := (2 * π * I) / 12 * dz p t / (p t).s ^ 2

private lemma hasDerivAt_s : HasDerivAt (fun w => (p w).s) (ds p t) t :=
  hp.s.differentiableAt.hasDerivAt

private lemma deriv_A :
    deriv (fun w => (p w).A) t = 4 * (U p t * (p t).A - V p t * (p t).B) := by
  unfold A B U V
  rw [((hp.hasDerivAt_s.fun_pow 4).fun_mul (hp.chain (hasDerivAt_E4 _))).deriv]
  field_simp [hp.ne]
  ring

private lemma deriv_B :
    deriv (fun w => (p w).B) t = 6 * (U p t * (p t).B - V p t * (p t).A^2) := by
  unfold A B U V
  rw [((hp.hasDerivAt_s.fun_pow 6).fun_mul (hp.chain (hasDerivAt_E6 _))).deriv]
  field_simp [hp.ne]
  ring

private lemma hasDerivAt_xFn (v : Frame) :
    HasDerivAt (fun w => xFn v (p w).z) ((2 * π * I) * dz p t * v.2) t :=
  ((hp.z.differentiableAt.hasDerivAt.const_mul ((2 * π * I))).mul_const v.2).const_add v.1

private lemma deriv_x (v : Frame) :
    deriv (fun w => ((p w).state v).x) t =
      -(U p t) * ((p t).state v).x + V p t * ((p t).state v).y := by
  dsimp only [state, U, V, bFn]
  rw [((hp.hasDerivAt_s.fun_inv hp.ne).fun_mul (hp.hasDerivAt_xFn v)).deriv]
  field_simp [hp.ne]
  ring

private lemma deriv_y (v : Frame) :
    deriv (fun w => ((p w).state v).y) t =
      U p t * ((p t).state v).y - V p t * (p t).A * ((p t).state v).x := by
  dsimp only [state, U, V, bFn, A]
  rw [(hp.hasDerivAt_s.fun_mul (((hp.chain (hasDerivAt_E2 _)).fun_mul
    (hp.hasDerivAt_xFn v)).add_const _)).deriv]
  field_simp [hp.ne]
  ring

end Arc

def K (P : Point) := P.B^2 - P.A^3

lemma K_ne {P : Point} (hs : P.s ≠ 0) : P.K ≠ 0 := by
  have : P.K = P.s^12 * (-1728) * discriminant P.z := by
    rw [K, B, A, discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  rw [this]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hs) (by norm_num)) (discriminant_ne_zero _)

namespace Arc

lemma jac (hp : Arc p t) (ha : deriv (fun w => (p w).A) t = 0) :
    (2 * (p t).s^2 * (p t).A) * deriv (fun w => (p w).B) t =
      (p t).K * ((2 * π * I)) * deriv (fun w => ((p w).z : ℂ)) t := by
  have eq : (p t).A * deriv (fun w => (p w).B) t = 6 * V p t * (p t).K := by
    rw [hp.deriv_A] at ha
    rw [hp.deriv_B, K]
    linear_combination (3/2 * (p t).B) * ha
  rw [mul_assoc, eq, V, dz]
  field_simp [hp.ne]
  ring

lemma system (hp : Arc p t) (ha : deriv (fun w => (p w).A) t = 0) (v : Frame) :
    let x w := ((p w).state v).x
    let y w := ((p w).state v).y
    let b' := deriv (fun w => (p w).B) t
    (p t).B * deriv x t - (p t).A * deriv y t = -b'/6 * x t ∧
    (p t).B * deriv y t - (p t).A^2 * deriv x t = b'/6 * y t := by
  dsimp only
  rw [hp.deriv_A] at ha
  rw [hp.deriv_B, hp.deriv_x, hp.deriv_y]
  constructor
  · linear_combination -(((p t).state v).y / 4) * ha
  · linear_combination (p t).A * ((p t).state v).x / 4 * ha

lemma comp {f : ℂ → ℂ} (hp : Arc p (f t)) (hf : AnalyticAt ℂ f t) : Arc (p ∘ f) t :=
  ⟨hp.z.comp hf, hp.s.comp hf, hp.ne⟩

end Arc

/-- Normalized arc based at P. -/
structure LocalArc (p : ℂ → Point) (P : Point) : Prop extends Arc p 0 where
  zero : p 0 = P
  a : (fun t => (p t).A) =ᶠ[𝓝 0] fun _ => P.A
  b : (fun t => (p t).B) =ᶠ[𝓝 0] fun t => P.B + P.K * t

private lemma solve {f g : ℂ → ℂ} {x t : ℂ}
    (hf : AnalyticAt ℂ f x) (hne : deriv f x ≠ 0)
    (hg : AnalyticAt ℂ g t) (he : g t = f x) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h t ∧ h t = x ∧ (f ∘ h) =ᶠ[𝓝 t] g := by
  let r := hf.hasStrictDerivAt.localInverse _ _ _ hne
  refine ⟨r ∘ g, (show AnalyticAt ℂ r (g t) by rw [he]; exact hf.analyticAt_localInverse hne).comp hg,
    ?_, ?_⟩
  · rw [Function.comp_apply, he]
    exact HasStrictFDerivAt.localInverse_apply_image ..
  · have ht : Tendsto g (𝓝 t) (𝓝 (f x)) := he ▸ hg.continuousAt.tendsto
    exact ht.eventually (hf.hasStrictDerivAt.eventually_right_inverse hne)

variable {P : Point}

lemma exists_arc (hs : P.s ≠ 0) (ha : E₄ P.z ≠ 0) : ∃ p, LocalArc p P := by
  -- First vary z, adjusting scale by the inverse function theorem to keep A fixed.
  have f4 := an (ModularFormClass.holo E₄) P.z
  have h4 : (E₄ ∘ ofComplex) P.z ≠ 0 := by simpa
  obtain ⟨s, abs_s, s0, seq⟩ :=
    solve (f := fun s => s^4) (x := P.s) (by fun_prop)
      (by simp [hs]) (analyticAt_const (v := P.A) |>.div f4 h4)
      (by simpa [A] using mul_div_cancel_right₀ (P.s^4) ha)
  let q (w : ℂ) : Point := ⟨ofComplex w, s w⟩
  have q0 : q P.z = P := Point.ext (ofComplex_apply _) s0
  have qz : (fun w => ((q w).z : ℂ)) =ᶠ[𝓝 (P.z : ℂ)] id := by
    filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds P.z.im_pos)] with w hw
    change (ofComplex w : ℂ) = w
    rw [ofComplex_apply_of_im_pos hw]
  have arc : Arc q P.z :=
    ⟨analyticAt_id.congr qz.symm, abs_s, by rw [q0]; exact hs⟩
  have qa : (fun w => (q w).A) =ᶠ[𝓝 (P.z : ℂ)] fun _ => P.A := by
    filter_upwards [f4.continuousAt.eventually_ne h4, seq] with w hw he
    exact (eq_div_iff hw).mp he

  -- Then B has nonzero derivative, so we reparametrize.
  have ne : deriv (fun w => (q w).B) P.z ≠ 0 := by
    intro he
    have h := arc.jac (by rw [qa.deriv_eq]; simp)
    rw [he, mul_zero, qz.deriv_eq, deriv_id, q0, mul_one] at h
    exact mul_ne_zero (K_ne hs) two_pi_I_ne_zero h.symm
  obtain ⟨f, hf, f0, feq⟩ := solve (g := fun t => P.B + P.K * t) (t := 0)
    arc.analytic_B ne (by fun_prop) (by simp [q0])
  rw [← f0] at arc qa q0
  exact ⟨q ∘ f, arc.comp hf, q0, qa.comp_tendsto hf.continuousAt.tendsto, feq⟩

lemma LocalArc.deriv_z (hp : LocalArc p P) :
    deriv (fun w => ((p w).z : ℂ)) 0 = 2 * P.s^2 * P.A / ((2 * π * I)) := by
  have h := hp.jac (by rw [hp.a.deriv_eq]; simp)
  have hd : deriv (fun w => (p w).B) 0 = P.K := by rw [hp.b.deriv_eq]; simp
  rw [hd, hp.zero] at h
  rw [eq_div_iff two_pi_I_ne_zero]
  apply mul_left_cancel₀ (K_ne (hp.zero ▸ hp.ne))
  linear_combination -h

lemma LocalArc.equation (hp : LocalArc p P) (v : Frame) :
    let x w := ((p w).state v).x
    let y w := ((p w).state v).y
    ∀ᶠ t in 𝓝 (0 : ℂ),
      (P.B + P.K * t) * deriv x t - P.A * deriv y t = -P.K/6 * x t ∧
      (P.B + P.K * t) * deriv y t - P.A^2 * deriv x t = P.K/6 * y t := by
  dsimp only
  filter_upwards [hp.eventually, hp.a, hp.b, hp.a.deriv, hp.b.deriv]
    with t ht ha hb ha' hb'
  have da : deriv (fun w => (p w).A) t = 0 := by rw [ha']; simp
  have db : deriv (fun w => (p w).B) t = P.K := by rw [hb']; simp
  simpa only [ha, hb, db] using ht.system da v

end Point
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.JetFormula ===
section


/- # Jet formula at a point

Compute Taylor coefficients along normalized arcs. These are exactly the
arithmetic jets defined from scaled values.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Filter PowerSeries
open scoped Topology

namespace Point.LocalArc

variable {p : ℂ → Point} {P : Point}

private lemma line (a b : ℂ) :
    taylorSeries 0 (fun t => a + b*t) = PowerSeries.C a + PowerSeries.C b * X := by
  rw [taylorSeries_fun_add analyticAt_const (show AnalyticAt ℂ (fun t => b*t) 0 by fun_prop),
    taylorSeries_const_mul, taylorSeries_const, taylorSeries_fun_id, map_zero, add_zero]

private lemma euler (n : ℕ) (f : PowerSeries ℂ) :
    coeff n (X * PowerSeries.derivative ℂ f) = coeff n f * n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]

private def coef (f : ℂ → ℂ) (n : ℕ) := coeff n (taylorSeries 0 f)

private lemma ode {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {a b k d : ℂ} (h : ∀ᶠ t in 𝓝 (0 : ℂ),
      (b + k*t) * deriv f t - a * deriv g t = d * f t) (n : ℕ) :
    b * (coef f (n+1) * (n+1)) + k * (coef f n * n) - a * (coef g (n+1) * (n+1)) = d * coef f n := by
  have h₁ : AnalyticAt ℂ (fun t => b+k*t) 0 := by fun_prop
  have he := taylorSeries_congr h
  rw [taylorSeries_fun_sub (h₁.fun_mul hf.deriv) (analyticAt_const.fun_mul hg.deriv),
    taylorSeries_fun_mul h₁ hf.deriv, line, add_mul, mul_assoc,
    taylorSeries_const_mul, taylorSeries_const_mul, taylorSeries_deriv, taylorSeries_deriv] at he
  simpa only [map_sub, map_add, coeff_C_mul, coeff_derivative, euler, coef]
    using congrArg (coeff n) he

private lemma pair_eq (hp : LocalArc p P) (v : Frame) (n : ℕ) :
    (coef (fun t => ((p t).state v).x) n, coef (fun t => ((p t).state v).y) n)
      = (P.state v).pair n := by
  induction n with
  | zero => simp [coef, hp.zero, FrameState.pair]
  | succ n ih =>
    have eq := hp.equation v
    dsimp only at eq
    have hx := ode (hp.analytic_x v) (hp.analytic_y v) (eq.mono fun _ e => e.1) n
    have hy := ode (hp.analytic_y v) (hp.analytic_x v) (eq.mono fun _ e => e.2) n
    rw [FrameState.pair, ← ih]
    simp only [FrameState.step, show (P.state v).a = P.A from rfl,
      show (P.state v).b = P.B from rfl]
    have hk := K_ne (hp.zero ▸ hp.ne)
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply Prod.ext <;> dsimp only <;> rw [eq_div_iff (mul_ne_zero (by norm_num) hn)] <;>
      apply mul_left_cancel₀ hk <;> unfold K at *
    · linear_combination 6*P.B * hx + 6*P.A * hy
    · linear_combination 6*P.A^2 * hx + 6*P.B * hy

variable {k d L : ℕ}

private lemma factor (hs : P.s ≠ 0) (v : Frame) (c : Col k d) :
    P.s^(12*k) * column c v P.z =
      c.val P.A P.B (P.state v).x (P.state v).y := by
  rw [column_apply]
  dsimp only [Col.val, A, B, state]
  simp only [mul_pow, inv_pow]
  have he : P.s^(12*k) * P.s^c.x = (P.s^4)^c.b * (P.s^6)^c.a * P.s^c.e := by
    rw [← pow_add, ← c.weight, pow_add, pow_add, pow_mul, pow_mul]
  rw [← eq_div_iff (pow_ne_zero _ hs)] at he
  rw [he]
  ring

lemma col_eq (hp : LocalArc p P) (v : Frame) (c : Col k d) :
    taylorSeries 0 (fun t => (p t).s^(12*k) * column c v (p t).z) = (P.state v).colSeries c := by
  have hx : taylorSeries 0 (fun t => ((p t).state v).x) = (P.state v).xSeries := by
    ext n; rw [FrameState.xSeries, PowerSeries.coeff_mk]
    exact congrArg Prod.fst (hp.pair_eq v n)
  have hy : taylorSeries 0 (fun t => ((p t).state v).y) = (P.state v).ySeries := by
    ext n; rw [FrameState.ySeries, PowerSeries.coeff_mk]
    exact congrArg Prod.snd (hp.pair_eq v n)
  rw [taylorSeries_congr (hp.eventually.mono (fun t ht => factor ht.ne v c))]
  have ha := hp.analytic_A.fun_pow c.b
  have hb := hp.analytic_B.fun_pow c.a
  have h1 := (hp.analytic_x v).fun_pow c.x
  have h2 := (hp.analytic_y v).fun_pow c.e
  unfold Col.val
  rw [taylorSeries_fun_mul ((ha.fun_mul hb).fun_mul h1) h2,
    taylorSeries_fun_mul (ha.fun_mul hb) h1, taylorSeries_fun_mul ha hb,
    taylorSeries_fun_pow hp.analytic_A, taylorSeries_fun_pow hp.analytic_B,
    taylorSeries_fun_pow (hp.analytic_x v), taylorSeries_fun_pow (hp.analytic_y v),
    taylorSeries_congr hp.a, taylorSeries_congr hp.b,
    taylorSeries_const, line, hx, hy]
  rfl

/-- Jet formula. -/
theorem test_eq (hp : LocalArc p P) (v : Frame) (Q : ArrayCoeff k d L) (r : ℕ) :
    taylorSeries 0 (fun t => (p t).s^(12*k) * testFn Q r v (p t).z) =
      (P.state v).testSeries Q r := by
  have he (t : ℂ) : (p t).s^(12*k) * testFn Q r v (p t).z =
      ∑ c, (Q.test r c : ℂ) * ((p t).s^(12*k) * column c v (p t).z) := by
    rw [testFn, columns_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _
  have ha (c : Col k d) : AnalyticAt ℂ
      (fun t => (Q.test r c : ℂ) * ((p t).s^(12*k) * column c v (p t).z)) 0 :=
    analyticAt_const.mul ((hp.s.pow _).mul (hp.holo (log_column c v).holo))
  rw [funext he, taylorSeries_fun_sum (fun c _ => ha c), FrameState.testSeries]
  exact Finset.sum_congr rfl fun c _ => by rw [taylorSeries_const_mul, hp.col_eq]

end Point.LocalArc

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.JetOrder ===
section


/- # Jets and analytic order

At regular points the arithmetic jets detect the order of vanishing.
Also relate leading Taylor coefficient and leading arithmetic jet;
this lets us estimate jets from smallness without bounds on the
coordinate change itself.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology


open PowerSeries

private lemma shift (n : ℕ) (p : PowerSeries ℂ) :
    coeff n (X^n * p) = constantCoeff p := by
  simpa using coeff_X_pow_mul p n 0

private lemma factor (n : ℕ) (p : PowerSeries ℂ) {z : PowerSeries ℂ}
    (h : constantCoeff z = 0) :
    coeff n (z^n * p) = coeff 1 z ^ n * constantCoeff p := by
  obtain ⟨q, rfl⟩ := X_dvd_iff.mpr h
  rw [mul_pow, mul_assoc, shift, map_mul, map_pow, coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff]

lemma leading_change {f g m : ℂ → ℂ} {x : ℂ} {n : ℕ}
    (hf : AnalyticAt ℂ f (g x)) (hg : AnalyticAt ℂ g x) (hm : AnalyticAt ℂ m x)
    (ho : (n : ℕ∞) ≤ analyticOrderAt f (g x)) :
    coeff n (taylorSeries x (m * (f ∘ g))) =
      m x * deriv g x ^ n * coeff n (taylorSeries (g x) f) := by
  obtain ⟨q, hq, eq⟩ := (natCast_le_analyticOrderAt hf).mp ho
  have eq' : (m * (f ∘ g)) =ᶠ[𝓝 x] (fun t => (g t - g x)^n * ((m * (q ∘ g)) t)) := by
    filter_upwards [hg.continuousAt.eventually eq] with t ht
    simp only [Pi.mul_apply, Function.comp_apply, ht, smul_eq_mul, mul_left_comm]
  simp only [smul_eq_mul] at eq
  rw [taylorSeries_congr eq, taylorSeries_congr eq']
  have h₁ : AnalyticAt ℂ (fun y => y - g x) (g x) := by fun_prop
  have h₂ : AnalyticAt ℂ (fun t => g t - g x) x := by fun_prop
  rw [taylorSeries_fun_mul (h₁.fun_pow n) hq, taylorSeries_fun_pow h₁,
    taylorSeries_fun_mul (h₂.fun_pow n) (hm.mul (hq.comp hg)), taylorSeries_fun_pow h₂,
    factor _ _ (by simp), taylorSeries_fun_sub_center, shift]
  simp [mul_comm, mul_left_comm, mul_assoc]

variable {k d L : ℕ}

open Point

private lemma arc_test {p : ℂ → Point} {P : Point} (hp : LocalArc p P)
    (v : Frame) (Q : ArrayCoeff k d L) (r : ℕ) :
    (P.state v).testSeries Q r = taylorSeries 0 ((fun t => (p t).s^(12*k)) *
      ((testFn Q r v ∘ ofComplex) ∘ fun t => ((p t).z : ℂ))) := by
  rw [← hp.test_eq]
  congr 1
  ext t
  simp

lemma holo_testFn (Q : ArrayCoeff k d L) (r : ℕ) (v : Frame) :
    MDiff (testFn Q r v) := (log_columns _ _).holo

variable {P : Point}

theorem ord_iff_jet (hs : P.s ≠ 0) (ha : E₄ P.z ≠ 0)
    (v : Frame) (Q : ArrayCoeff k d L) (r n : ℕ) :
    (n : ℕ∞) ≤ ord P.z (testFn Q r v) ↔
      ∀ i < n, coeff i ((P.state v).testSeries Q r) = 0 := by
  obtain ⟨p, hp⟩ := exists_arc hs ha
  have dz : deriv (fun t => ((p t).z : ℂ)) 0 ≠ 0 := by
    rw [hp.deriv_z, Point.A]
    exact div_ne_zero (by simp [ha, hs]) two_pi_I_ne_zero
  have hg := (an (holo_testFn Q r v) (p 0).z).comp
    (f := fun t => ((p t).z : ℂ)) hp.z
  have hm := hp.s.fun_pow (12*k)
  rw [arc_test hp, ← natCast_le_analyticOrderAt_iff_coeff_taylorSeries (hm.mul hg),
    analyticOrderAt_mul hm hg, analyticOrderAt_comp_of_deriv_ne_zero hp.z dz,
    hm.analyticOrderAt_eq_zero.mpr (pow_ne_zero _ hp.ne), zero_add, hp.zero, ord]

theorem coeff_jet (hs : P.s ≠ 0) (ha : E₄ P.z ≠ 0)
    (v : Frame) (Q : ArrayCoeff k d L) (r n : ℕ)
    (ho : (n : ℕ∞) ≤ ord P.z (testFn Q r v)) :
    coeff n ((P.state v).testSeries Q r) =
      P.s^(12*k) * (2 * P.s^2 * P.A / ((2 * π * I)))^n *
      coeff n (taylorSeries (P.z : ℂ) (testFn Q r v ∘ ofComplex)) := by
  obtain ⟨p, hp⟩ := exists_arc hs ha
  rw [arc_test hp, leading_change _ hp.z (hp.s.fun_pow _), hp.deriv_z, hp.zero]
  · rw [hp.zero]
    exact ho
  · exact an (holo_testFn Q r v) _

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.JetGrowth ===
section


/- # Archimedean growth of jets

From the defining recurrences and convolution. -/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular.FrameState

open PowerSeries Complex

variable {F : FrameState} {M : ℝ}

private lemma row_bound {n : ℕ} {x y a b : ℂ} {R T : ℝ}
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hx : ‖x‖ ≤ T) (hy : ‖y‖ ≤ T) :
    ‖(-a * ((6*n+1)*x) - b * ((6*(n:ℂ)-1)*y)) / (6*(n+1))‖ ≤ 2 * R * T := by
  have hr := (norm_nonneg _).trans ha
  have ht := (norm_nonneg _).trans hx
  have hd : ‖(6:ℂ) * (n+1)‖ = 6 * ((n:ℝ)+1) := by
    exact_mod_cast Complex.norm_natCast (6*(n+1))
  rw [norm_div, hd, div_le_iff₀ (by positivity)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_neg, norm_mul, norm_mul, norm_mul,
    show 2 * R * T * (6 * ((n:ℝ)+1)) = 2 * (R * (6 * ((n:ℝ)+1) * T)) by ring, two_mul]
  gcongr
  · refine (norm_add_le _ _).trans ?_
    simp; linarith
  · refine (norm_sub_le _ _).trans ?_
    simp; linarith

lemma pair_bound (hM : 2 ≤ M) (hb : F.Bound M) (n : ℕ) :
    ‖(F.pair n).1‖ ≤ M^(3*n+1) ∧ ‖(F.pair n).2‖ ≤ M^(3*n+1) := by
  have h1 : 1 ≤ M := by linarith
  have h2 := le_self_pow₀ h1 (by decide : 2 ≠ 0)
  induction n with
  | zero => simpa [pair] using And.intro hb.x hb.y
  | succ n ih =>
    have he : 2 * M^2 * M^(3*n+1) ≤ M^(3*(n+1)+1) := by
      rw [show 3*(n+1)+1 = 3+(3*n+1) by omega, pow_add M 3, pow_succ' _ 2]
      gcongr
    have ha : ‖F.a^2‖ ≤ M^2 := by rw [norm_pow]; gcongr; exact hb.a
    rw [pair]
    exact ⟨(row_bound (hb.b.trans h2) (hb.a.trans h2) ih.1 ih.2).trans he,
      (row_bound ha (hb.b.trans h2) ih.1 ih.2).trans he⟩

/-- Coefficient bound for a generator. -/
private def Tight (M : ℝ) (p : PowerSeries ℂ) := ∀ n, ‖coeff n p‖ ≤ M^(3*n+1)

/-- With a little slack in growth rate. -/
private def Loose (M : ℝ) (e : ℕ) (p : PowerSeries ℂ) := ∀ n, ‖coeff n p‖ ≤ M^(4*n+e)

private lemma loose_mul (hM : 2 ≤ M) {e} {p q : PowerSeries ℂ}
    (hp : Loose M e p) (hq : Tight M q) : Loose M (e+2) (p*q) := by
  intro n
  have hg : ∑ i ∈ Finset.range (n+1), M^i ≤ M^(n+1) := by
    refine (le_mul_of_one_le_right (by positivity) (show 1 ≤ M-1 by linarith)).trans ?_
    rw [geom_sum_mul]; linarith
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), M^i * M^(3*n+e+1) := by
      refine norm_sum_le_of_le _ fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [norm_mul, ← pow_add,
        show i+(3*n+e+1) = (4*i+e) + (3*(n-i)+1) by omega, pow_add]
      exact mul_le_mul (hp _) (hq _) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul, show 4*n+(e+2) = n+1+(3*n+e+1) by omega,
        pow_add M (n+1)]
      gcongr

private lemma loose_pow (hM : 2 ≤ M) {e} {p q : PowerSeries ℂ}
    (hp : Loose M e p) (hq : Tight M q) (r : ℕ) : Loose M (e+2*r) (p*q^r) := by
  induction r with
  | zero => simpa
  | succ r ih => rw [pow_succ, ← mul_assoc, Nat.mul_succ, ← add_assoc]; exact loose_mul hM ih hq

variable {k d L : ℕ}

lemma col_bound (hM : 2 ≤ M) (hb : F.Bound M) (c : Col k d) (n : ℕ) :
    ‖coeff n (F.colSeries c)‖ ≤ M^(4*n+20*(k+d)) := by
  have h1 : 1 ≤ M := by linarith
  have hx : Tight M F.xSeries := fun i => by
    rw [xSeries, coeff_mk]; exact (pair_bound hM hb i).1
  have hy : Tight M F.ySeries := fun i => by
    rw [ySeries, coeff_mk]; exact (pair_bound hM hb i).2
  have ha : Tight M F.aSeries := by
    intro i
    cases i with
    | zero => simpa [aSeries] using hb.a
    | succ i => simp [aSeries]; positivity
  have hb' : Tight M F.bSeries := by
    intro i
    rw [bSeries]
    match i with
    | 0 => simpa using hb.b
    | 1 =>
      rw [map_add, coeff_succ_mul_X]
      simp
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_pow]
      calc
        _ ≤ M^2 + M^3 := by gcongr; exact hb.b; exact hb.a
        _ ≤ M^3 + M^3 := by gcongr; decide
        _ ≤ _ := by rw [← two_mul, pow_succ' M 3]; gcongr
    | i+2 =>
      rw [map_add, coeff_succ_mul_X]
      rw [coeff_C, if_neg (by omega), coeff_C, if_neg (by omega)]
      rw [add_zero, norm_zero]
      positivity

  have h0 : Loose M 0 1 := by
    intro i
    cases i with
    | zero => simp
    | succ i =>
      rw [coeff_one, if_neg (by omega), norm_zero]
      positivity
  have h := loose_pow hM (loose_pow hM (loose_pow hM (loose_pow hM h0 ha c.b) hb' c.a)
    hx c.x) hy c.e n
  rw [one_mul] at h
  refine h.trans (pow_le_pow_right₀ h1 ?_)
  have hw := c.weight
  have hf := c.fiber_degree
  unfold fiberDegree at hf
  omega

theorem test_bound (hM : 2 ≤ M) (hb : F.Bound M)
    (Q : ArrayCoeff k d L) (r n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c, |(Q.test r c : ℝ)| ≤ B) :
    ‖coeff n (F.testSeries Q r)‖ ≤ B * M^(4*n+22*(k+d)) := by
  have low (a : ℕ) : (a : ℝ) ≤ M^a :=
    le_trans (show (a : ℝ) ≤ 2^a by exact_mod_cast (Nat.lt_two_pow_self (n := a)).le)
      (pow_le_pow_left₀ (by norm_num) hM _)
  rw [testSeries, map_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => B * M^(4*n+20*(k+d))) (fun c _ => ?_)).trans ?_
  · rw [coeff_C_mul, norm_mul, Complex.norm_intCast]
    exact mul_le_mul (h c) (col_bound hM hb c n) (norm_nonneg _) hB
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    rw [mul_left_comm _ B]
    apply mul_le_mul_of_nonneg_left _ hB
    calc
      _ ≤ M^d * (M^d * M^k) * M^(4*n+20*(k+d)) := by gcongr <;> exact low _
      _ ≤ _ := by
        simp only [← pow_add]
        exact pow_le_pow_right₀ (by linarith) (by omega)

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular.FrameState
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.HighJet ===
section


/- # Estimates at the high neighbor

Here we use the depth hypothesis: it gives smallness on an analytic
disk of fixed radius about the high point. By Cauchy the leading
Taylor jet is then correspondingly small.

We also prepare transferring a vanishing statement throughout
the orbit.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology


open PowerSeries

def sizeBound (n : ℕ) := (n : ℝ)^29

namespace Seed

variable {θ : ℂ} (S : Seed θ) {n : ℕ}

def high (hn : 0 < n) : Point := S.base.step (Hecke.high hn)
def highFrame (hn : 0 < n) := S.frame (Hecke.high hn)
def highState (hn : 0 < n) := S.state n (S.highTuple hn)

lemma high_state (hn : 0 < n) :
    (S.high hn).state (S.highFrame hn) = S.highState hn := S.step_state _

lemma high_s_ne (hn : 0 < n) : (S.high hn).s ≠ 0 :=
  Point.step_ne S.hs _

lemma high_im (hn : 0 < n) : n ≤ (S.high hn).z.im := by
  rw [high, Point.step_z, im_high]
  exact le_mul_of_one_le_right (by positivity) S.tall.le

structure Good {n : ℕ} (hn : 0 < n) : Prop where
  two : (2 : ℝ) ≤ n
  h4 : E₄ (S.high hn).z ≠ 0
  h6 : E₆ (S.high hn).z ≠ 0
  scale : ‖(S.high hn).s‖ ≤ sizeBound n
  bound (σ : ℂ ≃ₐ[ℚ] ℂ) : ((S.highState hn).map σ).Bound (sizeBound n)

lemma eventually_good : ∀ᶠ n in atTop, ∀ hn : 0 < n, S.Good hn := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (eventually_comap.mp good_atIm)
  filter_upwards [eventually_nat 2, eventually_nat a, S.base.step_growth, S.state_growth]
    with n h2 han hs hb hn
  have he := ha _ (han.trans (S.high_im hn)) _ rfl
  exact ⟨h2, he.1, he.2.1, (hs _).trans
    (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 29)), hb _⟩

variable {S} {hn : 0 < n}

lemma Good.size (h : S.Good hn) : 2 ≤ sizeBound n :=
  h.two.trans (le_self_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans h.two) (by decide))

lemma Good.bound' (h : S.Good hn) : (S.highState hn).Bound (sizeBound n) :=
  h.bound 1

def V (S : Seed θ) (Z : ℕ) : ℝ :=
  sizeBound (2 * Z^40) * ‖S.x‖ + ‖(2 * π * I)‖ * ‖θ‖

open Metric

private lemma disk_im (h : S.Good hn) {z : ℂ}
    (hz : z ∈ closedBall ((S.high hn).z : ℂ) 1) : (n : ℝ) / 2 ≤ z.im := by
  have ht : (S.high hn).z.im - z.im ≤ 1 := by
    rw [← coe_im, ← sub_im]
    exact (im_le_norm _).trans (by rwa [← dist_eq_norm, dist_comm])
  linarith [S.high_im hn, h.two]

private lemma disk_frame (h : S.Good hn) {Z : ℕ} (hn' : n ≤ 2 * Z^40) (z : ℍ)
    (hz : ‖(z : ℂ) - (S.high hn).z‖ ≤ 1) :
    ‖xFn (S.highFrame hn) z‖ ≤ S.V Z := by
  have he : xFn (S.highFrame hn) z =
      (S.high hn).s * S.x + (2 * π * I) * ((z : ℂ) - (S.high hn).z) * θ := by
    rw [high, ← S.frame_x, highFrame, xFn, xFn, S.frame_snd]
    ring
  rw [he, V]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul]
  gcongr
  · refine h.scale.trans ?_
    unfold sizeBound
    gcongr
  · exact mul_le_of_le_one_right (norm_nonneg _) hz

section

variable (h : S.Good hn) {p : Param} {Q : p.ArrayCoeff}
    (hd : p.Deep 1 (S.V p.1) θ Q) {r : ℕ} (hr : r < p.tests)

include h hd hr

private lemma taylor_bound (hl : p.depth ≤ n) (hu : n ≤ 2 * p.depth) (l : ℕ) :
    ‖coeff l (taylorSeries ((S.high hn).z : ℂ) (testFn Q r (S.highFrame hn) ∘ ofComplex))‖ ≤
      Real.exp (-((p.1:ℝ)^43 * p.k)) := by
  have pos {z : ℂ} (hz : z ∈ closedBall ((S.high hn).z : ℂ) 1) : 0 < z.im :=
    lt_of_lt_of_le (by positivity) (disk_im h hz)
  refine (norm_coeff_taylorSeries_le (C₀ := Real.exp (-((p.1:ℝ)^43 * p.k)))
    one_pos ?_ ?_ l).trans (by simp)
  · refine DifferentiableOn.diffContOnCl fun z hz => DifferentiableAt.differentiableWithinAt ?_
    exact (an (holo_testFn _ _ _) ⟨z, pos (closure_ball_subset_closedBall hz)⟩).differentiableAt
  intro z hz
  have hz' := sphere_subset_closedBall hz
  rw [Function.comp_apply, testFn_apply, highFrame, S.frame_snd]
  apply hd.small _ hr
  · rw [norm_q, Real.exp_le_exp, ofComplex_apply_of_im_pos (pos hz')]
    have : (p.depth : ℝ) ≤ (n : ℝ) := by exact_mod_cast hl
    nlinarith [disk_im h hz', Real.two_le_pi, pos hz']
  · exact disk_frame h hu _ (by rw [ofComplex_apply_of_im_pos (pos hz'), ← dist_eq_norm]; exact hz')

lemma jet_small (hl : p.depth ≤ n) (hu : n ≤ 2 * p.depth) (l : ℕ)
    (ho : l ≤ ord (S.high hn).z (testFn Q r (S.highFrame hn))) :
    ‖coeff l ((S.highState hn).testSeries Q r)‖ ≤
      Real.exp (-((p.1:ℝ)^43 * p.k)) * sizeBound n ^ (4*l+22*(p.k+p.d)) := by
  have hm : 1 ≤ sizeBound n := le_trans (by norm_num) h.size
  have hw : 1 ≤ ‖(2 * π * I)‖ := by simp [abs_of_pos Real.pi_pos]; linarith [Real.two_le_pi]
  have ha := h.bound'.a
  rw [← high_state] at ha
  have ht : ‖2 * (S.high hn).s^2 * (S.high hn).A / ((2 * π * I))‖ ≤ sizeBound n ^ 4 := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    refine (div_le_self (by positivity) hw).trans ?_
    rw [pow_succ _ 3, pow_succ' _ 2]
    gcongr
    · exact h.size
    · exact h.scale
    · exact ha
  rw [← high_state, coeff_jet (S.high_s_ne hn) h.h4 _ _ _ _ ho, norm_mul, mul_comm]
  refine mul_le_mul (taylor_bound h hd hr hl hu l) ?_ (norm_nonneg _) (by positivity)
  rw [norm_mul, mul_comm, norm_pow, norm_pow, pow_add (sizeBound n), pow_mul (sizeBound n) 4]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht _)
    ((pow_le_pow_left₀ (norm_nonneg _) h.scale _).trans (pow_le_pow_right₀ hm (by omega)))
    (by positivity) (by positivity)

lemma jet_bound (l : ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ‖σ (coeff l ((S.highState hn).testSeries Q r))‖ ≤
      Real.exp ((p.1:ℝ)^2 * p.k) * sizeBound n ^ (4*l+22*(p.k+p.d)) := by
  rw [FrameState.map_coeff_testSeries]
  exact FrameState.test_bound h.size (h.bound σ) Q r l (Real.exp_pos _).le
    (hd.coefficients r hr)

end

variable {k d L : ℕ}

lemma high_order_iff (h : S.Good hn) (Q : ArrayCoeff k d L) (r N : ℕ) :
    N ≤ ord (S.high hn).z (testFn Q r (S.highFrame hn)) ↔
      ∀ i < N, coeff i ((S.highState hn).testSeries Q r) = 0 := by
  rw [ord_iff_jet (S.high_s_ne hn) h.h4, high_state]

lemma orbit_regular (h : S.Good hn) {g : Hecke n} (hg : S.base.tup g ∈ S.orbit hn) :
    E₄ (S.base.step g).z ≠ 0 ∧ E₆ (S.base.step g).z ≠ 0 := by
  obtain ⟨σ, -, he⟩ := S.mem_orbit.mp hg
  have transfer (i) (hne : S.highTuple hn i ≠ 0) : S.base.tup g i ≠ 0 := by
    rw [← he]
    exact (map_ne_zero σ).mpr hne
  exact ⟨right_ne_zero_of_mul (show (S.base.step g).A ≠ 0 from transfer 0
      (mul_ne_zero (pow_ne_zero _ (S.high_s_ne hn)) h.h4)),
    right_ne_zero_of_mul (show (S.base.step g).B ≠ 0 from transfer 1
      (mul_ne_zero (pow_ne_zero _ (S.high_s_ne hn)) h.h6))⟩

lemma orbit_order (h : S.Good hn) {g : Hecke n} (hg : S.base.tup g ∈ S.orbit hn)
    (Q : ArrayCoeff k d L) (r N : ℕ)
    (ho : N ≤ ord (S.high hn).z (testFn Q r (S.highFrame hn))) :
    N ≤ ord (S.base.step g).z (testFn Q r (S.frame g)) := by
  rw [high_order_iff h, highState] at ho
  obtain ⟨σ, hσ, he⟩ := S.mem_orbit.mp hg
  rw [ord_iff_jet (Point.step_ne S.hs g) (orbit_regular h hg).1, step_state,
    ← he, ← S.map_state _ _ hσ]
  intro i hi
  rw [← FrameState.map_coeff_testSeries, ho i hi, map_zero]

end Seed
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Costs ===
section


/- # Parameter budgeting

A convenient common allowance for each jet-height cost is
exp(Z²(k+l)), for jet order l and Z the slow parameter p.1.

Here `DenOK` records that for certain inputs the jet denominator is
bounded by this allowance. We'll deduce propagation when this is
available; its proof is separate.

We also check that even after multiplying logarithmic costs by the
size of our Galois orbit, the smallness achieved via Cauchy is
strong enough.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Real Filter PowerSeries

def cost (p : Param) (l : ℕ) : ℝ :=
  (p.1 : ℝ)^2 * ((p.k : ℝ)+l)

lemma cost_nonneg (p : Param) (l : ℕ) : 0 ≤ cost p l := by unfold cost; positivity

def DenOK (m : ℕ) (p : Param) : Prop :=
  ∀ (F : FrameState), F.Clears m → ∀ (Q : p.ArrayCoeff) (r l : ℕ),
    ∃ d : ℕ, 0 < d ∧ d ≤ exp (cost p l) ∧ IsIntegral ℤ (d * coeff l (F.testSeries Q r))

lemma slow : Tendsto (fun p : Param => p.1) large atTop :=
  tendsto_fst.mono_left curry_le_prod

lemma depth_large : Tendsto Param.depth large atTop :=
  (tendsto_pow_atTop (by decide : 40 ≠ 0)).comp slow

lemma log_large (a b : ℝ) :
    ∀ᶠ p : Param in large, a + b * log p.1 ≤ p.1 := by
  have h0 : Tendsto (fun p : Param => (p.1 : ℝ)) large atTop :=
    tendsto_natCast_atTop_atTop.comp slow
  filter_upwards [h0.eventually ((isLittleO_log_id_atTop.const_mul_left b).bound
    (by norm_num : (0:ℝ) < 1/2)), h0.eventually (eventually_ge_atTop (2*a))]
    with p hp ha
  rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg (by positivity), abs_le] at hp
  linarith

lemma eventual_shape : ∀ᶠ p : Param in large, 2 ≤ p.1 ∧ p.d ≤ p.k ∧ 0 < p.k := by
  rw [eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with Z hZ
  filter_upwards [eventually_ge_atTop (Z^53), eventually_ge_atTop 1] with t ht h1
  change 2 ≤ Z ∧ Z^53 ≤ t*2^t ∧ 0 < t*2^t
  exact ⟨hZ, ht.trans (Nat.le_mul_of_pos_right _ (by positivity)),
    Nat.mul_pos h1 (by positivity)⟩

lemma log_window {p : Param} (hp : 2 ≤ p.1) {n : ℕ} (hn : 0 < n) (hu : n ≤ 2*p.depth) :
    log n ≤ 41 * log p.1 := by
  have ht : n ≤ p.1^41 := hu.trans (by
    rw [Param.depth, pow_succ' _ 40]; gcongr)
  have h := Real.log_le_log (by positivity)
    (show (n : ℝ) ≤ (p.1 : ℝ)^41 by exact_mod_cast ht)
  rwa [Real.log_pow, Nat.cast_ofNat] at h

lemma eventual_arch : ∀ᶠ p : Param in large,
    ∀ n : ℕ, 0 < n → n ≤ 2*p.depth → ∀ l : ℕ,
      sizeBound n ^ (4*l + 22*(p.k+p.d)) ≤ exp (cost p l) := by
  filter_upwards [eventual_shape, log_large 0 (44 * 29 * 41)]
    with p hp hlog n hn hu l
  have ht := log_window hp.1 hn hu
  have hw : 4*l + 22*(p.k+p.d) ≤ 44*(p.k+l) := by omega
  rw [sizeBound, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow,
    Real.log_pow, Nat.cast_ofNat]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hz : (2 : ℝ) ≤ p.1 := by exact_mod_cast hp.1
  calc
    _ ≤ (44 * (p.k + (l:ℝ))) * (29 * log n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw)
        (mul_nonneg (by norm_num) (Real.log_nonneg h1))
    _ = 44 * (29 * log n) * (p.k + (l:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

lemma hecke_count {n : ℕ} (hn : 0 < n) :
    (Fintype.card (Hecke n) : ℝ) ≤ n * (1 + log n) := by
  rw [Hecke.card, Nat.cast_sum, ← Nat.sum_div_divisors n (fun d => (d : ℝ))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by positivity))
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
  push_cast
  calc
    _ = ∑ d ∈ n.divisors, (n : ℝ) * (d : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Nat.cast_div (Nat.mem_divisors.mp hd).1
        (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'), div_eq_mul_inv]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun d hd => Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1⟩)
      (fun _ _ _ => by positivity)

lemma eventual_count (R : ℕ) :
    ∀ᶠ p : Param in large, ∀ n : ℕ, 0 < n → n ≤ 2*p.depth →
      R * Fintype.card (Hecke n) ≤ p.1 * p.depth := by
  filter_upwards [eventual_shape, log_large (R*2) (R*2*41)]
    with p hp hlog n hn hu
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (Fintype.card (Hecke n) : ℝ) ≤ 2*p.depth * (1 + 41 * log p.1) :=
    (hecke_count hn).trans (mul_le_mul (by exact_mod_cast hu)
      (by linarith [log_window hp.1 hn hu])
      (by linarith [Real.log_nonneg h1]) (by positivity))
  have : (R : ℝ) * Fintype.card (Hecke n) ≤ (p.1 : ℝ) * p.depth :=
    (mul_le_mul_of_nonneg_left h (by positivity)).trans (by
      convert! mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg' (α := ℝ) p.depth) using 1
      ring)
  exact_mod_cast this

private lemma budget_aux {R Z Y k e l : ℕ} (he : 0 < e) (hl : e*l < k*Y)
    (hz : 6*(R+1) ≤ Z) (hc : 6*(R+1)*e ≤ Z*Y) :
    (1+R*e)*3*(k+l) < Z*Y*k := by
  refine lt_of_mul_lt_mul_left (a := 2) ?_ (by decide)
  calc
    _ = 6 * (1+R*e) * (k+l) := by ring
    _ ≤ 6 * (e+R*e) * (k+l) := by gcongr; exact he
    _ = 6*(R+1)*e * k + 6*(R+1)*(e*l) := by ring
    _ < Z*Y*k + Z*(k*Y) :=
      add_lt_add_of_le_of_lt (by gcongr)
        ((Nat.mul_lt_mul_of_pos_left hl (by positivity)).trans_le (by gcongr))
    _ = _ := by ring

lemma eventual_budget (R : ℕ) :
    ∀ᶠ p : Param in large, ∀ n : ℕ, 0 < n → n ≤ 2*p.depth →
      ∀ e : ℕ, 0 < e → e ≤ Fintype.card (Hecke n) →
        ∀ l, e*l < p.k*p.depth →
          (1+R*(e:ℝ)) * (3 * cost p l) < (p.1:ℝ)^43 * p.k := by
  filter_upwards [slow.eventually (eventually_ge_atTop (6*(R+1))),
    eventual_count (6*(R+1))] with p hz hc n hn hu e he he' l hl
  have aux := budget_aux he hl hz
    ((Nat.mul_le_mul_left _ he').trans (hc n hn hu))
  have hz' : 0 < p.1 := by omega
  have ha : (1+R*(e:ℝ))*3*(p.k+(l:ℝ)) < p.1 * (p.1:ℝ)^40 * p.k := by
    unfold Param.depth at aux
    exact_mod_cast aux
  unfold cost
  convert! mul_lt_mul_of_pos_left ha (pow_pos (by exact_mod_cast hz' : (0:ℝ) < p.1) 2)
    using 1 <;> ring

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Propagate ===
section


/- # Arithmetic propagation

Given the denominator bound, the jets vanish to high order at the
high point, hence throughout the Galois orbit. The target order is

  ceil(k * depth / orbit size)

so we get the same total amount of vanishing regardless of orbit size.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Real Filter PowerSeries

/-- Denominator bound statement (proved separately). -/
def DenTheorem := ∀ m : ℕ, 0 < m → ∀ᶠ p in large, DenOK m p

namespace Seed

variable {θ : ℂ} (S : Seed θ) (p : Param) {n : ℕ}

structure Ready (hn : 0 < n) : Prop where
  low : p.depth ≤ n
  high : n ≤ 2*p.depth
  good : S.Good hn
  den : ∃ m, (S.highState hn).Clears m ∧ DenOK m p
  count : S.count hn ≤ p.depth^2
  arch (l : ℕ) : sizeBound n ^ (4*l+22*(p.k+p.d)) ≤ exp (cost p l)
  budget (l : ℕ) (h : S.count hn * l < p.k*p.depth) :
    (1 + S.reps.card * (S.count hn:ℝ)) * (3 * cost p l) < (p.1:ℝ)^43 * p.k

lemma eventual_ready (D : DenTheorem) :
    ∀ᶠ p in large, ∀ n : ℕ, p.depth ≤ n → n ≤ 2*p.depth → ∀ hn : 0 < n, S.Ready p hn := by
  obtain ⟨m, hm, hc⟩ := S.state_clears
  obtain ⟨a, ha⟩ := eventually_atTop.mp S.eventually_good
  filter_upwards [depth_large.eventually (eventually_ge_atTop a), D m hm, eventual_count 1,
    eventual_shape, eventual_arch, eventual_budget S.reps.card]
      with p hp hd hcount hshape harch hbudget n hl hu hn
  refine ⟨hl, hu, ha n (hp.trans hl) hn, ⟨m, hc n (Hecke.high hn), hd⟩, ?_, harch n hn hu,
    hbudget n hn hu _ (S.count_pos hn) (S.count_le hn)⟩
  have h : p.1 ≤ p.depth :=
    le_self_pow₀ ((show 1 ≤ (2:ℕ) by decide).trans hshape.1) (by decide)
  have ht := hcount n hn hu
  rw [one_mul] at ht
  rw [pow_two]
  exact (S.count_le hn).trans (ht.trans (Nat.mul_le_mul_right _ h))

variable {S p} {hn : 0 < n}

private lemma vanishing {Q : p.ArrayCoeff} (ready : S.Ready p hn)
    (hd : p.Deep 1 (S.V p.1) θ Q) {r} (hr : r < p.tests) {l : ℕ}
    (hl : S.count hn*l < p.k*p.depth)
    (ho : l ≤ ord (S.high hn).z (testFn Q r (S.highFrame hn))) :
    coeff l ((S.highState hn).testSeries Q r) = 0 := by
  obtain ⟨m, clears, ok⟩ := ready.den
  obtain ⟨d, dpos, dbd, hint⟩ := ok _ clears Q r l
  by_contra hne

  let f (X : Tuple) := d * coeff l ((S.state n X).testSeries Q r)
  have hf (σ) (h : S.Fixes σ) (X) : σ (f X) = f (σ ∘ X) := by
    unfold f; rw [map_mul, map_natCast, FrameState.map_coeff_testSeries,
      S.map_state _ _ h]

  have bound (σ : ℂ ≃ₐ[ℚ] ℂ) : ‖σ (f (S.highTuple hn))‖ ≤ exp (3 * cost p l) := by
    unfold f
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    have he := jet_bound ready.good hd hr l σ
    refine (mul_le_mul dbd (he.trans (mul_le_mul_of_nonneg_left (ready.arch l)
      (exp_pos _).le)) (norm_nonneg _) (exp_pos _).le).trans ?_
    have : (p.1:ℝ)^2 * p.k ≤ cost p l := by unfold cost; gcongr; simp
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith

  have small : ‖f (S.highTuple hn)‖ ≤ exp (3 * cost p l - (p.1:ℝ)^43 * p.k) := by
    unfold f
    rw [norm_mul, Complex.norm_natCast]
    have he := jet_small ready.good hd hr ready.low ready.high l ho
    refine (mul_le_mul dbd (he.trans (mul_le_mul_of_nonneg_left (ready.arch l)
      (exp_pos _).le)) (norm_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith [cost_nonneg p l]

  have product := S.orbit_product hn f hf hint
    (mul_ne_zero (by exact_mod_cast dpos.ne') hne)
    (one_le_exp (mul_nonneg (by norm_num) (cost_nonneg p l))) bound
  refine product.not_gt ((mul_le_mul_of_nonneg_right small
    (pow_nonneg (exp_pos _).le _)).trans_lt ?_)
  rw [← exp_nat_mul, ← exp_add, exp_lt_one_iff, Nat.cast_mul]
  linarith [ready.budget l hl]

def target (S : Seed θ) (p : Param) (hn : 0 < n) := (p.k * p.depth) ⌈/⌉ S.count hn

lemma target_total (S : Seed θ) (p : Param) (hn : 0 < n) :
    p.k*p.depth ≤ S.count hn * S.target p hn :=
  (gc_mul_ceilDiv (S.count_pos hn)).le_u_l _

lemma Ready.large (ready : S.Ready p hn) : p.k ≤ S.target p hn * p.depth^2 := by
  have h1 : 0 < p.depth := by have := ready.high; omega
  calc
    _ ≤ p.k*p.depth := Nat.le_mul_of_pos_right _ h1
    _ ≤ _ := (S.target_total p hn).trans (by rw [mul_comm]; gcongr; exact ready.count)

theorem high_vanish (ready : S.Ready p hn)
    {Q : p.ArrayCoeff} (hd : p.Deep 1 (S.V p.1) θ Q) {r} (hr : r < p.tests) :
    S.target p hn ≤ ord (S.high hn).z (testFn Q r (S.highFrame hn)) := by
  rw [high_order_iff ready.good]
  intro l hl
  induction l using Nat.strong_induction_on with
  | h l ih =>
    refine vanishing ready hd hr ?_ ?_
    · exact lt_of_not_ge ((gc_mul_ceilDiv (S.count_pos hn) _ _).not.mp hl.not_ge)
    · rw [high_order_iff ready.good]
      exact fun i hi => ih i hi (hi.trans hl)

end Seed
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Hermite ===
section


/- # Hermite interpolation in characteristic zero

The confluent Vandermonde system has independent rows and columns:
a polynomial of degree less than the number of jet conditions
is uniquely determined by the data and any data is realized.
-/


namespace OAI.NumberTheory.Transcendence.Hermite

open Polynomial

variable {K ι : Type*} [Field K] [Fintype ι]

theorem sum_multiplicity_le (p : K[X]) {x : ι → K} (hx : Function.Injective x) :
    ∑ i, p.rootMultiplicity (x i) ≤ p.natDegree := by
  classical
  rw [← Finset.sum_image (f := fun a => p.rootMultiplicity a) hx.injOn]
  let s := Finset.univ.image x
  calc
    _ ≤ ∑ a ∈ s ∪ p.roots.toFinset, p.rootMultiplicity a :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => Nat.zero_le _)
    _ = Multiset.card p.roots := by
      simp_rw [← count_roots]
      exact Multiset.sum_count_eq_card
        (fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := card_roots' _

variable {x : ι → K} {m : ι → ℕ}

theorem zero_of_high_multiplicity [CharZero K] (hx : Function.Injective x)
    (p : K[X]) (hd : p.degree < ↑(∑ i, m i : ℕ))
    (h : ∀ i n, n < m i → (derivative^[n] p).eval (x i) = 0) :
    p = 0 := by
  by_contra hp
  rw [degree_eq_natDegree hp, Nat.cast_lt] at hd
  refine (lt_of_le_of_lt (sum_multiplicity_le p hx) hd).not_ge
    (Finset.sum_le_sum fun i _ => ?_)
  by_contra! hi
  exact (lt_rootMultiplicity_of_isRoot_iterate_derivative hp
    (fun n hn => h i n (hn.trans_lt hi))).false

variable (x m) (N : ℕ)

/-- Confluent Vandermonde system. Input: polynomial coefficients on [0,N).
Output: first mᵢ derivatives at xᵢ. -/
def jets : (Fin N → K) →ₗ[K] (i : ι) → Fin (m i) → K where
  toFun a i n := ∑ r : Fin N, a r *
    (r.val.descFactorial n.val * x i ^ (r.val - n.val))
  map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_assoc, Finset.mul_sum]

variable {x m N} [CharZero K]

theorem jets_injective (hx : Function.Injective x) (hm : N ≤ ∑ i, m i) :
    Function.Injective (jets x m N) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h : ∑ r : Fin N, C (a r) * X ^ r.val = 0 := by
    refine zero_of_high_multiplicity (m := m) hx _ ?_ ?_
    · rw [degree_lt_iff_coeff_zero]
      intro n hn
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [coeff_C_mul, coeff_X_pow, if_neg (r.isLt.trans_le (hm.trans hn)).ne', mul_zero]
    · intro i n hn
      simp only [iterate_derivative_sum, iterate_derivative_C_mul,
        iterate_derivative_X_pow_eq_C_mul, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      exact congrFun (congrFun ha i) ⟨n, hn⟩
  funext r
  have := congrArg (fun p => coeff p r.val) h
  simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_injective.eq_iff] using this

theorem jets_bijective (hx : Function.Injective x) (hm : N = ∑ i, m i) :
    Function.Bijective (jets x m N) := by
  have h := jets_injective hx hm.le
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype, hm])).mp h⟩

end OAI.NumberTheory.Transcendence.Hermite
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Invariant ===
section


/- # j-invariant, differentiation and valence bound

The sum of orders of a level-one form of weight 12w is at most w at
points of ℍ having distinct j-values and away from j=0, 1728.
Use the level-one structure theorem to write as a polynomial in j
times Δ^w, and Ramanujan's equations to show j is a local parameter
at such points.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology


open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

lemma holo_discr : MDiff discriminant := ModularFormClass.holo CuspForm.discriminant

lemma holo_j : MDiff j :=
  ((ModularFormClass.holo E₄).pow _).div holo_discr discriminant_ne_zero

lemma j_sub (z : ℍ) : j z - 1728 = E₆ z ^ 2 / discriminant z := by
  rw [j]
  field_simp [discriminant_ne_zero]
  rw [discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

lemma hasDerivAt_discr (z : ℍ) :
    HasDerivAt (discriminant ∘ ofComplex) ((2 * π * I) * E2 z * discriminant z) z := by
  have he : discriminant ∘ ofComplex = fun w =>
      ((E₄ ∘ ofComplex) w ^ 3 - (E₆ ∘ ofComplex) w ^ 2) / 1728 :=
    funext fun w => discriminant_eq_E₄_cube_sub_E₆_sq _
  rw [he, discriminant_eq_E₄_cube_sub_E₆_sq]
  convert! (((hasDerivAt_E4 z).pow 3).sub ((hasDerivAt_E6 z).pow 2)).div_const 1728 using 1
  simp only [Function.comp_apply, ofComplex_apply]
  ring

lemma hasDerivAt_j (z : ℍ) :
    HasDerivAt (j ∘ ofComplex) (-((2 * π * I)) * E₄ z ^ 2 * E₆ z / discriminant z) z := by
  convert! ((hasDerivAt_E4 z).pow 3).div (hasDerivAt_discr z)
      (discriminant_ne_zero _) using 1
  simp only [Pi.pow_apply, Function.comp_apply, ofComplex_apply]
  field_simp [discriminant_ne_zero]
  ring

lemma j'_eq (z : ℍ) : j' z = -((2 * π * I)) * E₄ z ^ 2 * E₆ z / discriminant z :=
  (hasDerivAt_j z).deriv

lemma j'_ne {z : ℍ} (ha : E₄ z ≠ 0) (hb : E₆ z ≠ 0) : j' z ≠ 0 := by
  rw [j'_eq]
  exact div_ne_zero (mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr two_pi_I_ne_zero) (pow_ne_zero _ ha)) hb)
    (discriminant_ne_zero _)

open Polynomial

lemma polynomial_order {p : ℂ[X]} (hp : p ≠ 0) (z : ℂ) :
    analyticOrderAt (fun x => p.eval x) z = p.rootMultiplicity z := by
  obtain ⟨q, hq, hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp z
  rw [(p.differentiable.analyticAt z).analyticOrderAt_eq_natCast]
  refine ⟨_, q.differentiable.analyticAt z, (dvd_iff_isRoot.not.mp hn),
    Eventually.of_forall fun x => ?_⟩
  simpa using congrArg (eval x) hq

variable {w : ℕ}

private lemma as_poly_j_aux {f : ℍ → ℂ} (hf : LevelPoly ⊤ (12 * w) f) :
    ∃ p : ℂ[X], p.natDegree ≤ w ∧ ∀ z, f z = discriminant z ^ w * p.eval (j z) := by
  induction hf with
  | zero => exact ⟨0, by simp⟩
  | add _ _ ih ih' =>
    obtain ⟨p, hp, he⟩ := ih
    obtain ⟨q, hq, he'⟩ := ih'
    exact ⟨p+q, (natDegree_add_le _ _).trans (max_le hp hq), fun z =>
      by rw [Pi.add_apply, he, he', eval_add, mul_add]⟩
  | term a b c hb hw t _ =>
    obtain rfl : b = 0 := by omega
    obtain ⟨m, rfl, rfl⟩ : ∃ m : ℕ, a = 3 * m ∧ w = m+c := ⟨a/3, by omega⟩
    refine ⟨C t * X ^ m, ?_, fun z => ?_⟩
    · compute_degree!
    · dsimp only
      rw [pow_mul, pow_zero, mul_one, eval_mul, eval_pow, eval_X, eval_C,
        j, div_pow, pow_add]
      field_simp [discriminant_ne_zero]

lemma as_poly_j (F : ModularForm 𝒮ℒ (12 * w)) :
    ∃ p : ℂ[X], p.natDegree ≤ w ∧ ∀ z, F z = discriminant z ^ w * p.eval (j z) :=
  as_poly_j_aux (level_poly F ((QOver.iff_coeff F).mpr fun _ => trivial))

/-- Valence bound at points with nonzero E₄ and E₆. -/
theorem sum_orders_le {ι : Type*} [Fintype ι] (F : ModularForm 𝒮ℒ (12 * w)) (hF : F ≠ 0)
    (z : ι → ℍ) (hinj : Function.Injective (j ∘ z))
    (hz : ∀ i, E₄ (z i) ≠ 0 ∧ E₆ (z i) ≠ 0)
    (N : ι → ℕ) (h : ∀ i, N i ≤ ord (z i) F) :
    ∑ i, N i ≤ w := by
  obtain ⟨p, hp, he⟩ := as_poly_j F
  have hn : p ≠ 0 := by
    rintro rfl
    exact hF (DFunLike.ext _ _ (fun x => by rw [he, eval_zero, mul_zero]; rfl))
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) ((Hermite.sum_multiplicity_le p hinj).trans hp)
  specialize h i
  have ha := (an holo_discr (z i)).pow w
  have hb := an holo_j (z i)
  rw [funext he, ord] at h
  change ↑(N i) ≤ analyticOrderAt
    ((discriminant ∘ ofComplex) ^ w * ((fun x => p.eval x) ∘ (j ∘ ofComplex))) _ at h

  rw [analyticOrderAt_mul ha ((p.differentiable.analyticAt _).comp hb),
    ha.analyticOrderAt_eq_zero.mpr (pow_ne_zero _ (discriminant_ne_zero _)),
    zero_add, analyticOrderAt_comp_of_deriv_ne_zero hb (j'_ne (hz i).1 (hz i).2),
    polynomial_order hn, Function.comp_apply, ofComplex_apply] at h
  simpa using h

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Dimension ===
section


/- # Compression of the automorphic test space

Let R be the rank of the formal coefficient vectors of the tests; equivalently
the rank at a *single* nonzero frame, by independence. Let H be the automorphic
space they generate, allowing *all* frames. We bound dim H in terms of R.

At first sight interpolation in the two frame variables of degree <8d
would suggest O(d² R). The gain here is a factor depth Y:

* Restrict the coefficient vectors to columns in a block of Y frequencies.
* This projected span (dim ≤ R) is stable under multiplying coefficients
  by arbitrary frequency-dependent scalars. Indeed, the exponential-polynomial
  jet tests (first YL derivative tests) span, after projection on this block,
  all combinations coming from arbitrary jet data by Hermite interpolation.
* So in this block one need only sample frames up to scalar, at 8d+1 points
  on the projective line, by homogeneity.
* Taking all d/Y blocks gives dim H ≤ (d/Y)(8d+1) R.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

open Module

variable {p : Param} (P : p.ArrayCoeff)

/-- Formal span of the tests. -/
def testSpace : Submodule ℂ (Coeff p.k p.d) :=
  Submodule.span ℂ (Set.range (fun r : Fin p.tests => testVec P r))

/-- Rank of the tests. -/
def testRank := finrank ℂ (testSpace P)

/-- Full automorphic span. -/
def testHull : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ (Set.range (fun i : Frame × Fin p.tests => testFn P i.2 i.1))

lemma test_mem (r : Fin p.tests) : testVec P r ∈ testSpace P :=
  Submodule.subset_span ⟨r, rfl⟩

lemma testRank_le : testRank P ≤ p.tests :=
  (finrank_range_le_card (fun r : Fin p.tests => testVec P r)).trans (by simp)

lemma columns_mem (v : Frame) {a : Coeff p.k p.d} (ha : a ∈ testSpace P) :
    columns v a ∈ testHull P := by
  have h : testSpace P ≤ (testHull P).comap (columns v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    exact Submodule.subset_span ⟨(v, r), rfl⟩
  exact h ha

lemma log_testHull (f : ℍ → ℂ) (hf : f ∈ testHull P) : LogQ 0 f := by
  change Vanish none 0 f
  induction hf using Submodule.span_induction with
  | mem _ h => obtain ⟨⟨v, r⟩, rfl⟩ := h; exact log_columns v _
  | zero => exact .zero
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul _ _ _ hx => exact hx.smul _

lemma slash_testHull (f : ℍ → ℂ) (hf : f ∈ testHull P) (γ : SL(2, ℤ)) :
    f ∣[(12 * p.k : ℤ)] γ ∈ testHull P := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨v, r⟩, rfl⟩ := h
    change (testFn P r v) ∣[_] _ ∈ _
    rw [testFn, slash_columns]
    exact columns_mem P _ (test_mem P r)
  | zero => rw [SlashAction.zero_slash]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [SlashAction.add_slash]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [SL_smul_slash]; exact Submodule.smul_mem _ _ hx

/-- Number of blocks. -/
def blocks (p : Param) := p.1 ^ 13

private def splitBlocks (p : Param) : Fin p.d ≃ Fin (blocks p) × Fin p.depth :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    exact pow_add p.1 13 40)

private def block (j : Fin p.d) := (splitBlocks p j).1

private lemma realize (b : Fin (blocks p)) (data : Fin p.d → Fin p.L → ℂ) :
    ∃ a ∈ testSpace P, ∀ c : Col p.k p.d, block c.1 = b →
      a c = ∑ i, (P (c, i) : ℂ) * data c.1 i := by
  let e (j : Fin p.depth) := (splitBlocks p).symm (b, j)
  let x (j : Fin p.depth) : ℂ := frequency (e j)
  have hinj : Function.Injective x := by
    intro i j hij
    have he := frequency_injective (Nat.cast_injective hij)
    exact congrArg Prod.snd ((splitBlocks p).symm.injective he)
  obtain ⟨u, hu⟩ := (Hermite.jets_bijective hinj (m := fun _ => p.L) (N := p.tests)
    (by simp [Param.tests])).surjective (fun j => data (e j))
  refine ⟨∑ r : Fin p.tests, u r • testVec P r,
    Submodule.sum_mem _ (fun r _ => Submodule.smul_mem _ _ (test_mem P r)), ?_⟩
  intro c hc
  obtain ⟨j, hj⟩ : ∃ j, e j = c.1 := by
    refine ⟨(splitBlocks p c.1).2, (splitBlocks p).symm_apply_eq.mpr ?_⟩
    exact Prod.ext hc.symm rfl

  have hd (i : Fin p.L) :
      data c.1 i = ∑ r : Fin p.tests, u r * (jet r (frequency c.1) i : ℂ) := by
    rw [← hj]
    unfold jet
    push_cast
    exact (congrFun (congrFun hu j) i).symm
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, testVec, ArrayCoeff.test,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast, hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma testRank_pos (hP : P ≠ 0) : 0 < testRank P := by
  obtain ⟨⟨c, i⟩, hi⟩ := Function.ne_iff.mp hP
  obtain ⟨a, ha, he⟩ := realize P (block c.1) fun _ j => if j = i then 1 else 0
  have h : Nontrivial (testSpace P) := by
    refine ⟨⟨⟨a, ha⟩, 0, fun e => hi ?_⟩⟩
    have hz : a c = 0 := congrFun (congrArg Subtype.val e) c
    simpa [he c rfl] using hz
  exact finrank_pos

private def cut (b : Fin (blocks p)) : Coeff p.k p.d →ₗ[ℂ] Coeff p.k p.d where
  toFun a c := if block c.1 = b then a c else 0
  map_add' := by intros; funext c; simp; split <;> simp
  map_smul' := by intros; funext c; simp

/-- Absorb frame scaling into coefficients, block by block. -/
private lemma decompose (v : Frame) (t : ℂ) (r : ℕ) :
    ∃ a : Fin (blocks p) → Coeff p.k p.d, (∀ b, a b ∈ testSpace P) ∧
      testFn P r (t • v) = ∑ b, columns v (cut b (a b)) := by
  choose a ha he using fun b => realize P b (fun j i =>
    (jet r (frequency j) i : ℂ) * t ^ fiberDegree j)
  refine ⟨a, ha, ?_⟩
  rw [testFn, ← map_sum]
  ext z
  rw [columns_apply, columns_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc : (∑ b, cut b (a b)) c = a (block c.1) c := by
    simp [Finset.sum_apply, cut]
  rw [hc, he _ c rfl, column_scale]
  simp only [testVec, ArrayCoeff.test, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    ← mul_assoc, ← Finset.sum_mul]

private def sample {n : ℕ} : Option (Fin n) → Frame
| none => (0, 1)
| some i => (1, (i.val : ℂ))

open Polynomial in
private lemma interpolate {k d : ℕ} (W : Submodule ℂ (ℍ → ℂ)) (a : Coeff k d)
    (h : ∀ i : Option (Fin (total d)), columns (sample i) a ∈ W)
    (v : Frame) (hv : v = (0, 1) ∨ v.1 = 1) : columns v a ∈ W := by
  rcases hv with rfl|hv
  · exact h none
  rcases v with ⟨s, t⟩
  change s = 1 at hv
  subst s
  let x (i : Fin (total d)) : ℂ := i.val
  have hx : Function.Injective x := fun _ _ he => Fin.ext (Nat.cast_injective he)
  suffices columns (1, t) a = ∑ i, (Lagrange.basis Finset.univ x i).eval t • columns (1, x i) a by
    rw [this]
    exact W.sum_mem (fun i _ => W.smul_mem _ (h (some i)))
  ext z
  obtain ⟨f, hd, he⟩ := columns_poly a (1, 0) (0, 1) z
  have he' (u : ℂ) : columns (1, u) a z = f.eval u := by
    have hpair : ((1, 0):Frame) + u • ((0, 1):Frame) = (1, u) := by ext <;> simp
    rw [← he, hpair]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he']
  have hf := Lagrange.eq_interpolate (f := f) (s := Finset.univ) hx.injOn (by simpa)
  rw [Lagrange.interpolate_apply] at hf
  nth_rw 1 [hf]
  simp only [eval_finsetSum, eval_mul, eval_C]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

private lemma normalize (v : Frame) :
    ∃ (t : ℂ) (w : Frame), (w = (0, 1) ∨ w.1 = 1) ∧ v = t • w := by
  rcases v with ⟨x, y⟩
  by_cases hx : x = 0
  · exact ⟨y, (0, 1), Or.inl rfl, by ext <;> simp [hx]⟩
  · exact ⟨x, (1, y/x), Or.inr rfl, by ext <;> simp; field_simp⟩

private def generators
    (g : Fin (blocks p) × Option (Fin (total p.d)) × Fin (testRank P)) : ℍ → ℂ :=
  columns (sample g.2.1) (cut g.1 (finBasis ℂ (testSpace P) g.2.2))

private lemma hull_le :
    testHull P ≤ Submodule.span ℂ (Set.range (generators P)) := by
  let W := Submodule.span ℂ (Set.range (generators P))
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨v, r⟩, rfl⟩
  obtain ⟨t, w, hw, rfl⟩ := normalize v
  change testFn P r (t • w) ∈ W
  obtain ⟨a, ha, he⟩ := decompose P w t r
  rw [he]
  refine W.sum_mem fun b _ => interpolate W _ (fun i => ?_) _ hw

  let g := (columns (sample i)).comp ((cut b).comp (testSpace P).subtype)
  change g ⟨a b, ha b⟩ ∈ W
  rw [← (finBasis ℂ (testSpace P)).sum_repr ⟨a b, ha b⟩, map_sum]
  refine W.sum_mem fun j _ => ?_
  rw [map_smul]
  exact W.smul_mem _ (Submodule.subset_span ⟨(b, i, j), rfl⟩)

instance finiteDimensional_testHull : FiniteDimensional ℂ (testHull P) :=
  letI := FiniteDimensional.span_of_finite ℂ (Set.finite_range (generators P))
  Submodule.finiteDimensional_of_le (hull_le P)

/-- Gain of one depth through the block decomposition. -/
theorem finrank_testHull :
    finrank ℂ (testHull P) ≤ blocks p * (total p.d + 1) * testRank P :=
  letI := FiniteDimensional.span_of_finite ℂ (Set.finite_range (generators P))
  (Submodule.finrank_mono (hull_le P)).trans
    ((finrank_range_le_card _).trans (by simp [mul_assoc]))

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Wronskian ===
section


/- # An automorphic Wronskian with order bounds

Let H be a finite-dimensional ℂ-space of functions, holomorphic on ℍ,
stable under level-one slash of a fixed weight k. Assume log-q growth
(in the precise sense of `LogQ`). Such spaces can be used, instead of
connection ranks on the modular curve, to obstruct simultaneous vanishing.

We get a nonzero modular form: the 12th power of the Wronskian of any
basis of H. At any place where an r-dimensional subspace vanishes
through many orders, so does each of r columns of the determinant
(in an adapted basis), hence we gain a factor r in the vanishing
of the form. This works also at the cusp.

Main output here: `exists_automorphic_wronskian`.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

open Module

section Iteration

variable (k : ℤ)

/-- Weight after i Serre differentiations. -/
def iterWeight (i : ℕ) : ℤ := k + 2 * i

/-- Iterated Serre derivative. -/
def iter : ℕ → (ℍ → ℂ) → (ℍ → ℂ)
| 0 => id
| i+1 => fun f => serreDerivative (iterWeight k i) (iter i f)

lemma iter_zero (f : ℍ → ℂ) : iter k 0 f = f := rfl

lemma iter_succ (i : ℕ) (f : ℍ → ℂ) :
    iter k (i+1) f = serreDerivative (iterWeight k i) (iter k i f) := rfl

variable {f g : ℍ → ℂ}

lemma holo_iter (hf : MDiff f) (i : ℕ) : MDiff (iter k i f) := by
  induction i with
  | zero => exact hf
  | succ i ih => exact serreDerivative_mdifferentiable _ ih

lemma iter_add (hf : MDiff f) (hg : MDiff g) (i : ℕ) :
    iter k i (f + g) = iter k i f + iter k i g := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iter_succ, ih, serreDerivative_add _ _ _ (holo_iter k hf i) (holo_iter k hg i)]
    rfl

lemma iter_smul (c : ℂ) (hf : MDiff f) (i : ℕ) :
    iter k i (c • f) = c • iter k i f := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iter_succ, ih, serreDerivative_smul _ _ _ (holo_iter k hf i)]
    rfl

lemma vanish_iter {v : Option ℍ} {N : ℕ} (hf : Vanish v N f) (i : ℕ) :
    Vanish v (N-i) (iter k i f) := by
  induction i with
  | zero => exact hf
  | succ i ih => rw [iter_succ, ← Nat.sub_sub]; exact ih.serre _

lemma iter_sum {ι : Type} (s : Finset ι) (F : ι → ℍ → ℂ) (hF : ∀ j, MDiff (F j)) (i : ℕ) :
    iter k i (∑ j ∈ s, F j) = ∑ j ∈ s, iter k i (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using iter_smul k 0 (f := 0) mdifferentiable_const i
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, iter_add _ (hF a) (.sum (fun j _ => hF j)), ih, Finset.sum_insert ha]

lemma iter_sum_smul {ι : Type} [Fintype ι] (F : ι → ℍ → ℂ) (hF : ∀ j, MDiff (F j)) (x : ι → ℂ) (i : ℕ) :
    iter k i (∑ j, x j • F j) = ∑ j, x j • iter k i (F j) := by
  rw [iter_sum _ _ _ (fun j => (hF j).const_smul _)]
  exact Finset.sum_congr rfl fun j _ => iter_smul _ _ (hF j) _

lemma slash_iter (hf : MDiff f) (γ : SL(2, ℤ)) (i : ℕ) :
    iter k i f ∣[iterWeight k i] γ = iter k i (f ∣[k] γ) := by
  induction i with
  | zero => simp only [iter_zero, iterWeight, Nat.cast_zero, mul_zero, add_zero]
  | succ i ih =>
    rw [iter_succ, show iterWeight k (i+1) = iterWeight k i + 2 by simp [iterWeight]; ring,
      serreDerivative_slash_equivariant (holo_iter k hf i), ih, iter_succ]

end Iteration

section Nonvanishing

variable (k : ℤ) {n : ℕ}

/-- Uniqueness for an order-n equation written in Serre derivatives.
If the first n iterates vanish at a regular point they successively
vanish to arbitrarily high order there. -/
private lemma ode_zero (a : Fin (n + 1) → ℍ → ℂ) (ha : ∀ i, MDiff (a i)) (z : ℍ)
    (hz : a (Fin.last n) z ≠ 0) (f : ℍ → ℂ) (hf : MDiff f)
    (he : ∑ i : Fin (n + 1), a i * iter k i f = 0)
    (hini : ∀ i : Fin n, iter k i.castSucc f z = 0) :
    f = 0 := by
  suffices hh : ∀ r : ℕ, ∀ i : Fin (n + 1), r ≤ ord z (iter k i f) from
    (ord_eq_top hf).mp (ENat.eq_top_iff_forall_ge.mpr fun r => hh r 0)
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    have hlo (j : Fin n) : (r.succ : ℕ∞) ≤ ord z (iter k j.castSucc f) := by
      rw [← ord_serre (iterWeight k j.castSucc) (holo_iter k hf _) (hini _), Nat.cast_succ]
      exact add_le_add (ih j.succ) le_rfl
    have hsum : Vanish (some z) r.succ (∑ j : Fin n, a j.castSucc * iter k j.castSucc f) := by
      refine .sum _ _ (fun j => ⟨(ha _).mul (holo_iter k hf _), ?_⟩)
      rw [ord_mul (ha _) (holo_iter k hf _)]
      exact (hlo j).trans le_add_self
    intro i
    refine Fin.lastCases ?_ hlo i
    rw [Fin.sum_univ_castSucc, ← neg_eq_iff_add_eq_zero] at he
    have hv := hsum.smul (-1)
    rw [neg_one_smul, he] at hv
    have hv' := hv.2
    rw [ord_mul (ha _) (holo_iter k hf _), (ord_eq_zero (ha _)).mpr hz, zero_add] at hv'
    exact hv'

/-- Rows: successive Serre derivatives (in weights k + 2i).
Columns: functions fⱼ. -/
def wrMat (f : Fin n → ℍ → ℂ) : Matrix (Fin n) (Fin n) (ℍ → ℂ) :=
  Matrix.of fun i j => iter k i (f j)

/-- Wronskian in starting weight k. -/
def wr (f : Fin n → ℍ → ℂ) : ℍ → ℂ := (wrMat k f).det

lemma wr_apply (f : Fin n → ℍ → ℂ) (z : ℍ) :
    wr k f z = (Matrix.of fun i j : Fin n => iter k i (f j) z).det :=
  (Pi.evalRingHom (fun _ => ℂ) z).map_det (wrMat k f)

private lemma wr_adjugate_holo (f : Fin (n + 1) → ℍ → ℂ) (hf : ∀ i, MDiff (f i))
    (i j : Fin (n + 1)) : MDiff ((wrMat k f).adjugate i j) := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  let M := (wrMat k f).submatrix j.succAbove i.succAbove
  have hM (i j : Fin n) : Vanish (some UpperHalfPlane.I) 0 (M i j) :=
    ⟨holo_iter k (hf _) _, by simp⟩
  have hneg : MDiff (-1 : ℍ → ℂ) := (show MDiff (1 : ℍ → ℂ) from mdifferentiable_const).neg
  exact (hneg.pow _).mul (Vanish.det M (fun _ => 0) hM).1

private lemma wr_adjugate_eq (f : Fin n → ℍ → ℂ) (hf : ∀ i, MDiff (f i))
    (hw : wr k f = 0) (x : Fin n → ℂ) (j : Fin n) :
    ∑ i : Fin n, (wrMat k f).adjugate j i * iter k i (∑ a, x a • f a) = 0 := by
  let M := wrMat k f
  let y : Fin n → ℍ → ℂ := fun a _ => x a
  have hcomb (i : Fin n) : iter k i (∑ a, x a • f a) = M.mulVec y i := by
    rw [iter_sum_smul k f hf]
    exact Finset.sum_congr rfl (fun a _ => mul_comm (y a) (M i a))
  simp_rw [hcomb]
  change M.adjugate.mulVec (M.mulVec y) j = 0
  change M.det = 0 at hw
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hw, zero_smul, Matrix.zero_mulVec]
  rfl

/-- Nonvanishing criterion. If the Wronskian vanishes, take an ordinary
point of a shorter Wronskian. The adjugate supplies an ODE regular there;
a kernel vector at the point conflicts with uniqueness. -/
theorem wr_ne_zero (f : Fin n → ℍ → ℂ) (hf : ∀ i, MDiff (f i))
    (hli : LinearIndependent ℂ f) : wr k f ≠ 0 := by
  induction n with
  | zero => simp [wr]
  | succ n ih =>
    intro hw
    let a := (wrMat k f).adjugate (Fin.last n)
    have ha : a (Fin.last n) ≠ 0 := by
      dsimp only [a]
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last,
        (show Even (_ + _) from ⟨_, rfl⟩).neg_one_pow, one_mul]
      exact ih (f ∘ Fin.castSucc) (fun i => hf _) (hli.comp _ (Fin.castSucc_injective n))
    obtain ⟨z, hz⟩ : ∃ z, a (Fin.last n) z ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    have hwz : wr k f z = 0 := congrFun hw z
    rw [wr_apply] at hwz
    obtain ⟨x, hx, hxz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hwz
    apply hx
    refine funext (Fintype.linearIndependent_iff.mp hli x ?_)
    refine ode_zero k a (wr_adjugate_holo k f hf _) z hz _
      (.sum (fun j _ => (hf j).const_smul _)) (wr_adjugate_eq k f hf hw _ _) (fun i => ?_)
    rw [iter_sum_smul _ _ hf, Finset.sum_apply]
    refine Eq.trans ?_ (congrFun hxz i.castSucc)
    exact Finset.sum_congr rfl (fun j _ => mul_comm (x j) _)

end Nonvanishing

section Covariance

variable (k : ℤ) {n : ℕ}

/-- Weight of the Wronskian of n functions in weight k:
`k n + n(n-1)`. -/
def wrWeight (n : ℕ) : ℤ := ∑ i : Fin n, iterWeight k i

lemma wrWeight_eq (n : ℕ) : wrWeight k n = (k + n - 1) * n := by
  induction n with
  | zero => simp [wrWeight]
  | succ n ih =>
    rw [wrWeight, Fin.sum_univ_castSucc]
    change wrWeight k n + iterWeight k n = _
    rw [ih, iterWeight, Nat.cast_succ]
    ring

lemma slash_wr (f : Fin n → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (γ : SL(2, ℤ)) :
    wr k f ∣[wrWeight k n] γ = wr k (fun j => f j ∣[k] γ) := by
  ext z
  let v (i : Fin n) := denom γ z ^ (-iterWeight k i)
  have hp (s : Finset (Fin n)) :
      ∏ i ∈ s, v i = denom γ z ^ (-∑ i ∈ s, iterWeight k i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, neg_add, zpow_add₀ (denom_ne_zero γ z), ih]
  rw [SL_slash_apply, wrWeight, ← hp, wr_apply, wr_apply, mul_comm, ← Matrix.det_mul_column]
  congr 1
  ext i j
  change denom γ z ^ (-iterWeight k i) * iter k i (f j) (γ • z) = iter k i (f j ∣[k] γ) z
  rw [mul_comm, ← SL_slash_apply, slash_iter _ (hf j)]

variable {H : Submodule ℂ (ℍ → ℂ)}

lemma wr_basis (b : Basis (Fin n) ℂ H) (hb : ∀ i, MDiff (b i).val)
    (f : Fin n → ℍ → ℂ) (hf : ∀ i, f i ∈ H) :
    ∃ c : ℂ, wr k f = c • wr k (fun j => b j) := by
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => b.repr ⟨f j, hf j⟩ i
  have hj (j : Fin n) : f j = ∑ a, M a j • (b a).val := by
    have hh := congrArg H.subtype (b.sum_repr ⟨f j, hf j⟩)
    rw [map_sum] at hh
    exact hh.symm
  refine ⟨M.det, ?_⟩
  ext z
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, wr_apply, wr_apply, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.mul_apply, hj j, iter_sum_smul _ _ hb, Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm (M a j) _

end Covariance

section Character

lemma slash_pow (f : ℍ → ℂ) (w : ℤ) (n : ℕ) (γ : SL(2, ℤ)) :
    (f ^ n) ∣[(n : ℤ) * w] γ = (f ∣[w] γ) ^ n := by
  ext z
  rw [SL_slash_apply, Pi.pow_apply, Pi.pow_apply, SL_slash_apply, mul_pow,
    mul_comm (n : ℤ), ← neg_mul, zpow_mul, zpow_natCast]

open ModularGroup

/-- Remove a slash eigencharacter by taking a 12th power. -/
lemma kill_character (f : ℍ → ℂ) (w : ℤ) (hf : f ≠ 0)
    (he : ∀ γ : SL(2, ℤ), ∃ c : ℂ, f ∣[w] γ = c • f) :
    ∀ γ : SL(2, ℤ), (f ^ 12) ∣[12 * w] γ = f ^ 12 := by
  have aux (γ : SL(2, ℤ)) (hγ : γ ^ 12 = 1) :
      (f ^ 12) ∣[12 * w] γ = f ^ 12 := by
    obtain ⟨c, hc⟩ := he γ
    have hc' (i : ℕ) : f ∣[w] (γ ^ i) = (c ^ i) • f := by
      induction i with
      | zero => rw [pow_zero, pow_zero, SlashAction.slash_one, one_smul]
      | succ i ih => rw [pow_succ, SlashAction.slash_mul, ih, SL_smul_slash, hc,
                          pow_succ, smul_smul]
    have hc12 : c ^ 12 = 1 :=
      smul_left_injective ℂ hf (by
        change (c ^ 12) • f = (1 : ℂ) • f
        rw [← hc', hγ, SlashAction.slash_one, one_smul])
    change (f ^ 12) ∣[((12 : ℕ) : ℤ) * w] γ = _
    rw [slash_pow, hc]
    ext z
    rw [Pi.pow_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul, mul_pow, hc12, one_mul]
  have hs := aux S (by
    rw [show 12 = 4 * 3 from rfl, pow_mul, show S ^ 4 = 1 by decide +kernel, one_pow])
  have hst := aux (S*T) (by
    rw [show 12 = 6 * 2 from rfl, pow_mul, show (S*T)^6 = 1 by decide +kernel, one_pow])
  rw [SlashAction.slash_mul, hs] at hst
  exact SlashInvariantForm.slash_action_generators_SL2Z hs hst

end Character

section Multiplicity

/-- Extend a linearly independent family and reindex the extension by
the old basis index type. -/
private lemma adapted_basis {V α β : Type} [AddCommGroup V] [Module ℂ V]
    (b : Basis α ℂ V) (x : β → V) (hli : LinearIndependent ℂ x) :
    ∃ (b' : Basis α ℂ V) (j : β ↪ α), ∀ i, b' (j i) = x i := by
  let ext := Basis.extend hli.linearIndepOn_id
  let e := ext.indexEquiv b
  let J (i : β) : ↥(hli.linearIndepOn_id.extend (Set.subset_univ _)) :=
    ⟨x i, hli.linearIndepOn_id.subset_extend _ ⟨i, rfl⟩⟩
  have hinj : Function.Injective J := fun _ _ h => hli.injective (congrArg Subtype.val h)
  refine ⟨ext.reindex e, ⟨e ∘ J, e.injective.comp hinj⟩, fun i => ?_⟩
  change (ext.reindex e) (e (J i)) = _
  rw [Basis.reindex_apply, e.symm_apply_apply]
  exact Basis.extend_apply_self _ _

variable {H : Submodule ℂ (ℍ → ℂ)}

lemma LogQ.wr (k : ℤ) {n : ℕ} (f : Fin n → ℍ → ℂ) (h : ∀ j, LogQ 0 (f j)) :
    LogQ 0 (wr k f) := by
  have he := Vanish.det (v := none) (wrMat k f) (fun _ => 0) (fun i j => by
    have h0 : Vanish none 0 (f j) := h j
    simpa only [Nat.zero_sub] using! vanish_iter k h0 i)
  rw [Finset.sum_const_zero] at he
  exact he

lemma vanish_wr (k : ℤ) (h : ∀ f ∈ H, LogQ 0 f)
    {n : ℕ} (b : Basis (Fin n) ℂ H)
    (v : Option ℍ) (N r : ℕ) (x : Fin r → H) (hli : LinearIndependent ℂ x)
    (hv : ∀ i, Vanish v N (x i)) :
    Vanish v (r * (N - n)) (wr k (fun i => b i)) := by
  obtain ⟨b', j, he⟩ := adapted_basis b x hli
  obtain ⟨c, hc⟩ := wr_basis k b' (fun i => (h _ (b' i).property).holo)
    (fun i => b i) (fun i => (b i).property)
  rw [hc]
  apply Vanish.smul
  let s := Finset.univ.map j
  let d (a : Fin n) := if a ∈ s then N - n else 0
  have hs : s.card = r := by rw [show s = Finset.univ.map j from rfl, Finset.card_map]; simp
  have hd : ∑ a, d a = r * (N - n) := by simp [d, hs]
  rw [← hd]
  refine Vanish.det (wrMat k (fun i => b' i)) d ?_
  intro i a
  change Vanish v (if a ∈ s then N - n else 0) (iter k i (b' a))
  split
  · rename_i ha
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp ha
    rw [he]
    exact (vanish_iter k (hv u) i).of_le (Nat.sub_le_sub_left i.isLt.le _)
  · exact (vanish_iter k (.of_log v (h _ (b' a).property)) i).of_le (Nat.zero_le _)

end Multiplicity

/-- Wronskian construction including all multiplicity bounds. -/
theorem exists_automorphic_wronskian (k : ℤ)
    (H : Submodule ℂ (ℍ → ℂ)) [FiniteDimensional ℂ H]
    (h : ∀ f ∈ H, LogQ 0 f)
    (hs : ∀ f ∈ H, ∀ γ : SL(2, ℤ), f ∣[k] γ ∈ H) :
    ∃ F : ModularForm 𝒮ℒ (12 * wrWeight k (finrank ℂ H)), F ≠ 0 ∧
      ∀ (v : Option ℍ) (N r : ℕ) (x : Fin r → H), LinearIndependent ℂ x →
        (∀ i, Vanish v N (x i)) → Vanish v (12 * (r * (N - finrank ℂ H))) F := by
  let b := finBasis ℂ H
  let f := fun i => (b i).val
  have hf (i) : MDiff (f i) := (h _ (b i).property).holo
  have hn := wr_ne_zero k f hf (b.linearIndependent.map' H.subtype H.ker_subtype)
  have hslash := kill_character (wr k f) (wrWeight k (finrank ℂ H)) hn (fun γ => by
    rw [slash_wr k f hf]
    exact wr_basis k b hf _ (fun i => hs _ (b i).property γ))
  have hlog : Vanish none 0 (wr k f) := LogQ.wr k f (fun i => h _ (b i).property)
  refine ⟨ofLogQ ((wr k f) ^ 12) (hlog.pow 12) hslash, ?_, ?_⟩
  · intro he
    exact (pow_ne_zero_iff (by decide : (12 : ℕ) ≠ 0)).mpr hn (congrArg DFunLike.coe he)
  · intro v N r x hli hv
    rw [mul_comm]
    exact (vanish_wr k h b v N r x hli hv).pow 12

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.RankProof ===
section


/- # Rank-sensitive zero estimate

Combine the test space dimension bound with the automorphic Wronskian.
For all large parameters a nonzero certificate would give a nonzero
modular form whose orders capture, up to a rank factor, high simultaneous
test vanishings (at any place and frame). Its weight is controlled with
the same rank factor thanks to the block argument.

The application at the cusp gives the Rank node for Tate separation.
The same weight and order bounds will be key in CM separation.
-/



namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

open Module

variable {p : Param}

private lemma system (P : p.ArrayCoeff) (v : Frame) (hv : v ≠ 0)
    (z : Option ℍ) (N : ℕ)
    (ht : ∀ r : ℕ, r < p.tests → Vanish z N (testFn P r v)) :
    ∃ x : Fin (testRank P) → testHull P, LinearIndependent ℂ x ∧
      ∀ i, Vanish z N (x i) := by
  let g : testSpace P →ₗ[ℂ] testHull P := (columns v).restrict (fun _ => columns_mem P v)
  have hg : Function.Injective g := fun _ _ he =>
    Subtype.ext (columns_injective hv (congrArg Subtype.val he))
  have hw (a) (ha : a ∈ testSpace P) : Vanish z N (columns v a) := by
    induction ha using Submodule.span_induction with
    | mem _ h => obtain ⟨r, rfl⟩ := h; exact ht r r.isLt
    | zero => rw [map_zero]; exact .zero
    | add _ _ _ _ hx hy => rw [map_add]; exact hx.add hy
    | smul _ _ _ hx => rw [map_smul]; exact hx.smul _
  let b := finBasis ℂ (testSpace P)
  exact ⟨g ∘ b, b.linearIndependent.map' g (LinearMap.ker_eq_bot.mpr hg),
    fun i => hw _ (b i).property⟩

lemma large_depth : ∀ᶠ p : Param in large, 0 < p.depth := by
  rw [eventually_curry_iff]
  filter_upwards [eventually_gt_atTop 0] with n hn using
    Eventually.of_forall fun _ => pow_pos hn _

private lemma large_weight :
    ∀ᶠ p : Param in large,
      0 < p.k ∧
      2 * (blocks p * (total p.d + 1) * p.tests) * p.depth ^ 2 ≤ p.k ∧
      13 * (blocks p * (total p.d + 1)) < p.depth ^ 2 := by
  rw [eventually_curry_iff]
  filter_upwards [eventually_gt_atTop 117] with n hn
  have hn0 : 0 < n := by omega
  filter_upwards [eventually_gt_atTop (2 * (n ^ 13 * (8 * n ^ 53 + 1)) * (n ^ 40)^3)] with m hm
  dsimp [blocks, Param.k, Param.tests, total, Param.d, Param.depth, Param.L]
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hm
  refine ⟨by positivity, ?_, ?_⟩
  · apply le_trans _ (Nat.mul_le_mul_right _ hm.le)
    exact le_of_eq (by ring)
  · have h : 8 * n ^ 53 + 1 ≤ 9 * n ^ 53 := by
      have := pow_pos hn0 53
      omega
    calc
      _ ≤ 13 * (n ^ 13 * (9 * n ^ 53)) := by gcongr
      _ = 117 * n ^ 66 := by ring
      _ < n * n ^ 66 := by gcongr

      _ ≤ _ := by rw [← pow_mul, ← pow_succ']; exact Nat.pow_le_pow_right hn0 (by decide)

/-- Rank-sensitive order certificate. `R` is the rank of the tests; it
appears on both sides (weight upper bound and vanishing lower bound). -/
theorem order_certificate :
    ∀ᶠ p : Param in large, ∀ P : p.ArrayCoeff, P ≠ 0 →
      ∃ (R w : ℕ) (F : ModularForm 𝒮ℒ (12 * w)),
        w < R * (p.depth ^ 2 * p.k) ∧ F ≠ 0 ∧
        ∀ (v : Frame), v ≠ 0 → ∀ (z : Option ℍ) (N : ℕ), p.k ≤ N * p.depth ^ 2 →
          (∀ r : ℕ, r < p.tests → Vanish z N (testFn P r v)) → Vanish z (R * N) F := by
  filter_upwards [large_depth, large_weight] with p hy hp
  obtain ⟨hk, hsmall, hbound⟩ := hp
  intro P hP
  let n := finrank ℂ (testHull P)
  let R := testRank P
  have hR : 0 < R := testRank_pos P hP
  have hns : 2 * n * p.depth ^ 2 ≤ p.k := by
    apply le_trans _ hsmall
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      ((finrank_testHull P).trans (Nat.mul_le_mul_left _ (testRank_le P))))
  have hnk : n ≤ p.k := by
    exact le_trans (by
      simpa using Nat.mul_le_mul (show n ≤ 2 * n by omega)
        (show 1 ≤ p.depth ^ 2 from pow_pos hy _)) hns
  let w := (12 * p.k + n - 1) * n
  have he : wrWeight (12 * p.k) (finrank ℂ (testHull P)) = w := by
    unfold w
    rw [wrWeight_eq, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    rfl

  have hj := exists_automorphic_wronskian (12 * p.k) (testHull P) (log_testHull P)
    (slash_testHull P)
  rw [he] at hj
  obtain ⟨F, hF, ho⟩ := hj
  refine ⟨R, w, F, ?_, hF, ?_⟩
  · calc
      w ≤ (13 * p.k) * (blocks p * (total p.d + 1) * R) :=
        Nat.mul_le_mul (by omega) (finrank_testHull P)
      _ = R * ((13 * (blocks p * (total p.d + 1))) * p.k) := by ring
      _ < _ := by gcongr
  · intro v hv z N hN ht
    obtain ⟨x, hx, hxv⟩ := system P v hv z N ht
    apply (ho z N R x hx hxv).of_le
    rw [mul_left_comm 12]
    apply Nat.mul_le_mul_left
    have : 2 * n ≤ N := Nat.le_of_mul_le_mul_right (hns.trans hN) (pow_pos hy _)
    change N ≤ 12 * (N - n)
    omega

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open _root_.OAI.NumberTheory.Transcendence.Exponential.ME.Modular

theorem Rank.assemblyStep : Rank where
  vanishing := by
    filter_upwards [order_certificate, large_depth] with p hp hy
    intro P ht
    by_contra hP
    obtain ⟨R, w, F, hw, hF, ho⟩ := hp P hP
    have hv : ((1, 0) : Frame) ≠ 0 := fun he => one_ne_zero (congrArg Prod.fst he)
    have hN : p.k ≤ p.depth ^ 2 * p.k * p.depth ^ 2 := by
      have hs : 1 ≤ p.depth ^ 2 := pow_pos hy _
      simpa using Nat.mul_le_mul (Nat.mul_le_mul_right p.k hs) hs
    have h := ho _ hv none _ hN fun r hr => LogQ.base (inQ_testFn P r) (ht r hr)
    have hle := order_le F hF h
    omega
  inversion P r z hz := by
    simpa only [qmap_apply] using! inversion_test P r ⟨z, hz⟩

end OAI.NumberTheory.Transcendence.Exponential.ME
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Obstruction ===
section


/- # Completing the obstruction via the valence bound

Count zeros of the Wronskian across all our Galois orbits. -/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open UpperHalfPlane Filter
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

theorem obstruction (D : DenTheorem) {θ : ℂ} (hθ : θ ≠ 0) (S : Seed θ) :
    Obstruction θ := by
  refine ⟨1, one_pos, S.V, ?_⟩
  filter_upwards [order_certificate, S.eventual_ready D] with p hp ready Q hd
  obtain ⟨R, w, F, hw, hF, ho⟩ := hp Q hd.nz

  let level (i : Fin p.depth) := p.depth + i.val
  have pos i : 0 < level i := by unfold level; omega
  have rd i := ready (level i) (by unfold level; omega) (by unfold level; omega) (pos i)
  let T (i : Fin p.depth) := S.orbit (pos i)
  let N (i : Fin p.depth) := S.target p (pos i)

  choose g hg using fun t : (i : Fin p.depth) × ↥(T i) =>
    S.orbit_realized t.2.property
  let z t := (S.base.step (g t)).z
  have mem t : S.base.tup (g t) ∈ T t.1 := by rw [hg]; exact t.2.property
  have inj : Function.Injective (j ∘ z) := by
    rintro ⟨i,X⟩ ⟨i',X'⟩ e
    dsimp only [Function.comp_apply, z] at e
    rw [Point.step_j S.hs, Point.step_j S.hs, hg, hg] at e
    obtain ⟨he, he'⟩ := S.orbit_unique X.property X'.property e
    obtain rfl : i = i' := Fin.ext (Nat.add_left_cancel he)
    obtain rfl : X = X' := Subtype.ext he'
    rfl

  have count := sum_orders_le F hF z inj
    (fun t => Seed.orbit_regular (rd _).good (mem t)) (fun t => R * N t.1) (by
      intro t
      refine (ho _ (S.frame_ne hθ (g t)) (some (z t)) (N t.1) (rd _).large fun r hr => ?_).2
      refine ⟨holo_testFn _ _ _, ?_⟩
      exact Seed.orbit_order (rd _).good (mem t) Q r (N t.1)
        (Seed.high_vanish (rd _) hd hr))
  rw [Fintype.sum_sigma] at count
  refine hw.not_ge (le_trans ?_ count)
  calc
    _ = ∑ _i : Fin p.depth, R*(p.k*p.depth) := by simp; ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp only
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      exact Nat.mul_le_mul_left _ (S.target_total p (pos i))

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.PairDen ===
section


/- # Frame jet denominators

Use the block divisibility in the recurrence to clear the framed
coefficients by the proposed universal denominator.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den

private lemma global (z : ℂ)
    (h : ∀ p : ℕ, p.Prime → ∃ m : ℕ, ¬ p ∣ m ∧ IsIntegral ℤ (m*z)) :
    IsIntegral ℤ z := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ IsIntegral ℤ (m*z) := by
    obtain ⟨m,hm,hi⟩ := h 2 Nat.prime_two
    exact ⟨m, Nat.pos_of_ne_zero (fun e => hm (e ▸ dvd_zero _)), hi⟩
  let m := Nat.find hex
  obtain ⟨hm,hi⟩ : 0 < m ∧ IsIntegral ℤ (m*z) := Nat.find_spec hex
  by_cases he : m = 1
  · simpa [he] using hi
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
  obtain ⟨k,hk,hj⟩ := h p hp
  have hpos : 0 < k%m :=
    Nat.pos_of_ne_zero fun e => hk (hd.trans (Nat.dvd_of_mod_eq_zero e))
  refine False.elim ((Nat.mod_lt k hm).not_ge (Nat.find_min' hex ⟨hpos, ?_⟩))
  have e : (↑(k%m) : ℂ) = k - m * ↑(k/m) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast Nat.mod_add_div k m
  rw [e, sub_mul, mul_comm (m:ℂ), mul_assoc]
  exact hj.sub ((isIntegral_natCast _).mul hi)

private lemma clear (m n : ℕ) (z : ℂ)
    (h : ∀ p : ℕ, p.Prime → ∃ y : ℂ, IsIntegral ℤ y ∧
      m * 6^n * n.factorial * z = (p:ℂ)^gain p n * y) :
    IsIntegral ℤ (den m 1 n * z) := by
  refine global _ fun p hp => ?_
  let : Fact p.Prime := ⟨hp⟩
  let v := padicValNat p n.factorial
  obtain ⟨k, hk⟩ : p^v ∣ n.factorial := pow_padicValNat_dvd
  refine ⟨k, fun hd => pow_succ_padicValNat_not_dvd (p := p)
    (Nat.factorial_ne_zero n) ?_, ?_⟩
  · change p^(v+1) ∣ _
    rw [hk, pow_succ]; exact mul_dvd_mul_left _ hd
  obtain ⟨y,hi,hy⟩ := h p hp
  have cover : p^v ∣ bill 1 n * p^gain p n := by
    refine dvd_trans (pow_dvd_pow p (covers hp n)) ?_
    rw [pow_add]
    exact mul_dvd_mul_right (fee_dvd hp 1 n) _
  obtain ⟨t,ht⟩ := cover
  have hc : (bill 1 n : ℂ) * (p:ℂ)^gain p n = (p:ℂ)^v * t := by exact_mod_cast ht
  have hz : (k:ℂ) * (den m 1 n * z) = t * y := by
    have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ (pow_ne_zero v hp')
    rw [← mul_assoc _ (t:ℂ), ← hc, mul_assoc _ ((p:ℂ)^gain p n), ← hy]
    rw [den, hk]
    push_cast
    ring
  rw [hz]
  exact (isIntegral_natCast _).mul hi

private lemma unnormalized (F : FrameState) (m n : ℕ) :
    (m * 6^n * (n.factorial:ℂ)) • F.pair n =
      evolve F.a F.b 0 (m * F.x, m * F.y) n := by
  induction n with
  | zero => simp [FrameState.pair, evolve]
  | succ n ih =>
    have hn : 6*((n:ℂ)+1) ≠ 0 := by
      exact_mod_cast (by positivity : 6*(n+1) ≠ 0)
    have recu : (6*((n:ℂ)+1)) • F.pair (n+1) =
        mat F.a F.b n (F.pair n) := by
      rw [FrameState.pair]
      ext <;> simp [FrameState.step, mat, mul_div_cancel₀ _ hn]
    rw [evolve, zero_add, ← ih, mat_smul, ← recu, ← mul_smul]
    congr 1
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    ring

lemma pair_clear {F : FrameState} {m : ℕ} (h : F.Clears m) (n : ℕ) :
    IsIntegral ℤ (den m 1 n * (F.pair n).1) ∧
    IsIntegral ℤ (den m 1 n * (F.pair n).2) := by
  let R := integralClosure ℤ ℂ
  let a : R := ⟨F.a,h.a⟩
  let b : R := ⟨F.b,h.b⟩
  let w : R × R := (⟨m * F.x,h.x⟩, ⟨m * F.y,h.y⟩)
  let f : R →+* ℂ := R.val.toRingHom
  have step (p : ℕ) (hp : p.Prime) : ∃ v : R × R,
      (m * 6^n * (n.factorial:ℂ)) • F.pair n =
        (p:ℂ)^gain p n • Prod.map f f v := by
    obtain ⟨v,hv⟩ := gain_evolve a b hp w n
    refine ⟨v, ?_⟩
    rw [unnormalized]
    change evolve (f a) (f b) 0 (Prod.map f f w) n = _
    rw [← map_zero f, ← evolve_map, hv]
    ext <;> simp
  constructor
  · refine clear _ _ _ fun p hp => ?_
    obtain ⟨v,e⟩ := step p hp
    exact ⟨v.1, v.1.property, congrArg Prod.fst e⟩
  · refine clear _ _ _ fun p hp => ?_
    obtain ⟨v,e⟩ := step p hp
    exact ⟨v.2, v.2.property, congrArg Prod.snd e⟩

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.TestDen ===
section


/- # Denominators for test jets

Multiply the frame series, applying our compatible schedule.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den

open PowerSeries

private lemma upgrade {a b : ℕ} {z : ℂ} (d : a ∣ b)
    (h : IsIntegral ℤ (a*z)) : IsIntegral ℤ (b*z) := by
  obtain ⟨k,rfl⟩ := d
  rw [mul_comm a, Nat.cast_mul, mul_assoc]
  exact (isIntegral_natCast _).mul h

def Good (m r : ℕ) (f : PowerSeries ℂ) :=
  ∀ n, IsIntegral ℤ (den m r n * coeff n f)

variable {m r s : ℕ} {f g : PowerSeries ℂ}

lemma Good.mono (hf : Good m r f) (h : r ≤ s) : Good m s f :=
  fun n => upgrade (den_mono h) (hf n)

lemma Good.add (hf : Good m r f) (hg : Good m r g) : Good m r (f+g) := by
  intro n
  rw [map_add, mul_add]
  exact (hf n).add (hg n)

lemma Good.mul (hf : Good m r f) (hg : Good m s g) : Good m (r+s) (f*g) := by
  intro n
  rw [coeff_mul, Finset.mul_sum]
  refine IsIntegral.sum _ fun p hp => ?_
  have hadd : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← hadd]
  refine upgrade (den_add ..) ?_
  rw [Nat.cast_mul, mul_mul_mul_comm]
  exact (hf _).mul (hg _)

lemma goodC (m : ℕ) {z : ℂ} (hz : IsIntegral ℤ z) : Good m 0 (C z) := by
  intro n
  refine (isIntegral_natCast _).mul ?_
  rw [coeff_C]
  exact iteInduction (fun _ => hz) (fun _ => isIntegral_zero)

lemma goodX (m : ℕ) : Good m 0 X := by
  intro n
  refine (isIntegral_natCast _).mul ?_
  rw [coeff_X]
  exact iteInduction (fun _ => isIntegral_one) (fun _ => isIntegral_zero)

lemma Good.pow (hf : Good m r f) (k : ℕ) : Good m (k*r) (f^k) := by
  induction k with
  | zero => simpa using goodC m isIntegral_one
  | succ n ih =>
    rw [Nat.succ_mul, pow_succ]
    exact ih.mul hf

open FrameState

lemma columns {F : FrameState} (h : F.Clears m) {k d : ℕ} (c : Col k d) :
    Good m (8*d) (F.colSeries c) := by
  have ha : Good m 0 F.aSeries := by rw [aSeries]; exact goodC m h.a
  have hb : Good m 0 F.bSeries := by
    rw [bSeries]
    have t := (goodC m ((h.b.pow 2).sub (h.a.pow 3))).mul (goodX m)
    rw [zero_add] at t
    exact (goodC m h.b).add t
  have hx : Good m 1 F.xSeries := by
    intro n; rw [xSeries, coeff_mk]; exact (pair_clear h n).1
  have hy : Good m 1 F.ySeries := by
    intro n; rw [ySeries, coeff_mk]; exact (pair_clear h n).2
  rw [colSeries, Col.val]
  refine ((((ha.pow c.b).mul (hb.pow c.a)).mul (hx.pow c.x)).mul (hy.pow c.e)).mono ?_
  simpa [c.fiber_degree] using
    (show fiberDegree c.1 ≤ 8*d by unfold fiberDegree; omega)

theorem tests {F : FrameState} (h : F.Clears m) {k d L : ℕ}
    (Q : ArrayCoeff k d L) (r : ℕ) :
    Good m (8*d) (F.testSeries Q r) := by
  intro n
  rw [testSeries, map_sum, Finset.mul_sum]
  refine IsIntegral.sum _ fun c _ => ?_
  have h' := (goodC m (isIntegral_intCast (Q.test r c))).mul (columns h c)
  rw [zero_add] at h'
  exact h' n

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.CM ===
section


/- # CM separation, via the auxiliary-function input

Complete the denominator checks. This yields the obstruction
needed to apply the auxiliary-function result in both CM modes.
-/

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open _root_.OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Real in
private theorem den_thm : DenTheorem := by
  intro m hm
  obtain ⟨C,hC⟩ := Den.log_den hm
  filter_upwards [eventual_shape, log_large (8 * log m) 0,
    log_large (C + log 4 * log 8) (53 * log 4)] with p hp h₁ h₂ F h Q r n
  have pos := Den.den_pos hm (8*p.d) n
  refine ⟨_, pos, ?_, Den.tests h Q r n⟩
  rw [← Real.log_le_iff_le_exp (by exact_mod_cast pos)]
  refine (hC _ _).trans ?_
  have hz : (2:ℝ) ≤ p.1 := by exact_mod_cast hp.1
  have hzz : (p.1:ℝ) ≤ (p.1:ℝ)^2 := by nlinarith
  rw [cost, mul_comm ((p.1:ℝ)^2), add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · push_cast
    rw [mul_comm (8:ℝ), mul_assoc]
    exact mul_le_mul (by exact_mod_cast hp.2.1) (by linarith)
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)) (by positivity)
  · unfold Param.d
    push_cast
    have hpos : 0 < (p.1:ℝ) := by linarith
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
    linarith

theorem CMSeparation.assemblyStep : Auxiliary → CMSeparation := by
  intro aux τ Ω hΩ hτ h4 h6 α
  obtain ⟨⟨s⟩,⟨t⟩⟩ := seed_cm hτ hΩ h4 h6
  have use_seed {θ : ℂ} (u : Seed θ) (hθ : θ ≠ 0) :
      Separated (θ⁻¹ * Complex.exp α) := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact aux _ hθ (obstruction den_thm hθ u) α
  constructor
  · simpa using use_seed s (one_div_ne_zero hΩ)
  · simpa only [inv_div] using use_seed t (div_ne_zero hΩ Complex.two_pi_I_ne_zero)

end OAI.NumberTheory.Transcendence.Exponential.ME
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Transfer ===
section


/- # Analytic transfer

This is the source-to-endpoint transfer in ME, for Tate as well as CM targets.

Conceptually one wants to move exponential-polynomial jets from the source
point α to the endpoint 0, compensating for the factor exp(α). Fourier
coefficients at the source can be imposed arithmetically under the binomial
hypothesis; Taylor extrapolation makes the endpoint tests tiny beside a cusp.

Here we dualize the transfer: rather than translating a function in the
time variable explicitly, approximate the test monomial at the endpoint
by a short linear combination of source tests. The error is estimated by
Taylor's series of an exponential (one variable); to get smallness of
the resulting combination we then just use high-order Schwarz in q.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME

open PowerSeries Complex Metric

variable {R : Type*} [CommSemiring R]

def sourceJet (a : R) (s n i : ℕ) : R :=
  ∑ j ∈ Finset.range (i+1), (i.choose j : R) * jet s n j * a ^ (i-j)

lemma map_sourceJet {S : Type*} [CommSemiring S] (f : R →+* S) (a : R) (s n i : ℕ) :
    f (sourceJet a s n i) = sourceJet (f a) s n i := by
  simp [sourceJet]

lemma deriv_pow_cexp (a : ℂ) (s n i : ℕ) :
    iteratedDeriv i (fun z => z ^ s * exp (a*z)) n =
      exp a ^ n * sourceJet a s n i := by
  rw [iteratedDeriv_fun_mul (by fun_prop) (by fun_prop), sourceJet, Finset.mul_sum]
  simp_rw [iteratedDeriv_pow, iteratedDeriv_cexp_const_mul, mul_comm a (n : ℂ),
    exp_nat_mul, jet, Nat.cast_mul, Nat.cast_pow]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Jet transported from source via truncated Taylor series.
`b` should be (or approximate) `exp a`. -/
def twistJet (a b : ℂ) (H r n i : ℕ) : ℂ :=
  ∑ h ∈ Finset.range H, ((-a) ^ h / h.factorial) * (b ^ n * sourceJet a (r+h) n i)

lemma twistJet_eq (a b : ℂ) (H r n i : ℕ) :
    twistJet a b H r n i =
      iteratedDeriv i (fun z =>
        (b / exp a)^n * (z^r * exp (a*z) *
          ∑ h ∈ Finset.range H, (-a*z)^h / h.factorial)) n := by
  rw [iteratedDeriv_const_mul_field]
  simp_rw [Finset.mul_sum]
  rw [iteratedDeriv_fun_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun h _ => ?_
    simp_rw [show ∀ z, z^r * exp (a*z) * ((-a*z)^h / h.factorial) =
      ((-a)^h / h.factorial) * (z^(r+h) * exp (a*z)) from fun z => by ring]
    rw [iteratedDeriv_const_mul_field, deriv_pow_cexp, div_pow]
    field_simp
  · intro h _
    fun_prop

private lemma pow_error {u : ℂ} {δ : ℝ} (h : ‖u - 1‖ ≤ δ) (hδ : δ ≤ 1) (n : ℕ) :
    ‖u^n - 1‖ ≤ 2^n * δ := by
  have hu : ‖u‖ ≤ 2 := by linarith [norm_sub_norm_le u 1, norm_one (α := ℂ)]
  have hd : 0 ≤ δ := (norm_nonneg _).trans h
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [show u^(n+1) - 1 = u^n - 1 + u^n * (u-1) by ring]
    grw [norm_add_le, ih, norm_mul, norm_pow, hu, h]
    rw [pow_succ]
    linarith

/-- Effect of the truncation and of using approximate b, before Cauchy. -/
private lemma trunc_error {u w : ℂ} {δ A : ℝ} (h : ‖u - 1‖ ≤ δ) (hδ : δ ≤ 1)
    (hw : ‖w‖ ≤ A) {H : ℕ} (hp : 0 < H) (hH : 2*A ≤ H) (n : ℕ) :
    ‖u^n * (exp w * (∑ j ∈ Finset.range H, (-w)^j / j.factorial)) - 1‖ ≤
      2^n * (δ + Real.exp A * (A^H * (Real.exp H / H^H) * 2)) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hw
  have hu : ‖u‖ ≤ 2 := by linarith [norm_sub_norm_le u 1, norm_one (α := ℂ)]
  have hw' : ‖-w‖ / H.succ ≤ 1/2 := by
    rw [norm_neg, div_le_iff₀ (by positivity), Nat.cast_succ]
    linarith
  have hf : ((H.factorial : ℝ))⁻¹ ≤ Real.exp H / H^H := by
    rw [le_div_iff₀' (by positivity), ← div_eq_mul_inv]
    exact Real.pow_div_factorial_le_exp _ (by positivity) _
  rw [show ∀ z, u^n * (exp w * z) - 1 =
    u^n - 1 - u^n * (exp w * (exp (-w) - z)) from fun z => by
      rw [mul_sub, ← exp_add, add_neg_cancel, exp_zero]; ring]
  grw [norm_sub_le, pow_error h hδ, norm_mul, norm_mul, norm_pow, hu,
    norm_exp_le_exp_norm, exp_bound' hw', norm_neg, hw]
  rw [mul_add, div_eq_mul_inv (‖w‖^H)]
  gcongr

def jetErr (A δ : ℝ) (H D S L : ℕ) : ℝ :=
  (L+1 : ℝ)^L * ((D+1 : ℝ)^S *
    (2^D * (δ + Real.exp A * (A^H * (Real.exp H / H^H) * 2))))

lemma norm_twistJet_sub {H D S L r n i : ℕ} (hr : r ≤ S) (hn : n ≤ D) (hi : i ≤ L)
    {a b : ℂ} {A δ : ℝ} (hA : ‖a‖ * (D+1 : ℝ) ≤ A) (hp : 0 < H) (hH : 2*A ≤ H)
    (h : ‖b / exp a - 1‖ ≤ δ) (hδ : δ ≤ 1) :
    ‖twistJet a b H r n i - jet r n i‖ ≤ jetErr A δ H D S L := by
  let g (z : ℂ) :=
    (b / exp a)^n * (z^r * exp (a*z) * ∑ j ∈ Finset.range H, (-a*z)^j / j.factorial)
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have hz : Differentiable ℂ (fun z : ℂ => z ^ r) := by fun_prop
  have eq : twistJet a b H r n i - jet r n i =
      iteratedDeriv i (fun z => g z - z^r) n := by
    rw [iteratedDeriv_fun_sub hg.contDiff.contDiffAt hz.contDiff.contDiffAt, twistJet_eq,
      iteratedDeriv_pow, jet, Nat.cast_mul, Nat.cast_pow]
  have hf : (i.factorial : ℝ) ≤ (L+1 : ℝ)^L := by
    exact_mod_cast ((Nat.factorial_le_pow i).trans
      ((Nat.pow_le_pow_left (hi.trans (Nat.le_succ L)) _).trans
        (Nat.pow_le_pow_right (by omega) hi)))
  have hA0 : 0 ≤ A := (by positivity : 0 ≤ ‖a‖ * (D+1 : ℝ)).trans hA
  have hδ0 := (norm_nonneg _).trans h
  rw [eq, jetErr]
  grw [← hf]
  conv_rhs => rw [← div_one (_ * _)]; rhs; rw [← one_pow i]
  apply norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i zero_lt_one
    (hg.fun_sub hz).diffContOnCl
  intro z hz
  have hzD : ‖z‖ ≤ (D+1 : ℝ) := by
    rw [mem_sphere, dist_eq_norm] at hz
    have := norm_sub_norm_le z (n : ℂ)
    rw [norm_natCast] at this
    linarith [show (n : ℝ) ≤ D by exact_mod_cast hn]
  have hw : ‖a*z‖ ≤ A := by grw [norm_mul, hzD]; exact hA
  unfold g
  simp_rw [neg_mul]
  rw [show ∀ Z, (b / exp a)^n * (z^r * exp (a*z) * Z) - z^r =
    z^r * ((b / exp a)^n * (exp (a*z) * Z) - 1) from fun Z => by ring,
    norm_mul, norm_pow]
  grw [trunc_error h hδ hw hp hH, hzD]
  gcongr <;> simp

lemma jet_le {r n i S D L : ℕ} (hr : r ≤ S) (hn : n ≤ D) (hi : i ≤ L) :
    jet r n i ≤ (S+1)^L * (D+1)^S := by
  unfold jet
  grw [Nat.descFactorial_le_pow, hn.trans (Nat.le_succ _)]
  have he : r ^ i ≤ (S+1)^L := (Nat.pow_le_pow_left (hr.trans (Nat.le_succ _)) i).trans
    (Nat.pow_le_pow_right (by omega) hi)
  exact Nat.mul_le_mul he (Nat.pow_le_pow_right (by omega) (by omega))

lemma frequency_le {d} (i : Fin d) : frequency i ≤ total d := Nat.sub_le ..

/- ## Source equations -/

namespace Param

variable (p : Param)

def H := p.1^44 * p.L
def M := p.1^4 * p.k
def D := total p.d
def src := p.tests + p.H

def size : ℝ := Real.exp ((p.1 : ℝ) * p.k)
def testSize : ℝ := Real.exp ((p.1 : ℝ)^2 * p.k)

/-- Count of unknown coefficients: d² k L. -/
abbrev Var := Col p.k p.d × Fin p.L

abbrev Row := Fin p.src × Fin p.M × Fin (p.D+1)

def entry {K : Type*} [CommRing K] (a κ : K) (u : p.Row) (v : p.Var) : K :=
  κ ^ frequency v.1.1 * sourceJet a u.1 (frequency v.1.1) v.2 *
    (coeff u.2.1 (v.1.cuspSeries u.2.2.val 1) : ℤ)

lemma map_entry {K K' : Type*} [CommRing K] [CommRing K'] (f : K →+* K')
    (a κ : K) (u : p.Row) (v : p.Var) :
    f (p.entry a κ u v) = p.entry (f a) (f κ) u v := by
  simp [entry, map_sourceJet]

/-- Source conditions: the first src exponential jets, evaluated at
integer interpolation nodes in X, vanish to order M in q. -/
structure Source (a κ : ℂ) (P : p.ArrayCoeff) : Prop where
  nz : P ≠ 0
  size (v) : |(P v : ℝ)| ≤ p.size
  vanishes (u) : ∑ v, p.entry a κ u v * (P v : ℂ) = 0

/-- Cusp test with twisted jets. -/
def twist (P : p.ArrayCoeff) (a κ X θ : ℂ) (r : ℕ) (q : ℂ) : ℂ :=
  ∑ v, (P v : ℂ) * twistJet a (κ * θ) p.H r (frequency v.1.1) v.2 * v.1.cusp q X θ

variable {p} {P : p.ArrayCoeff} {a κ θ : ℂ} {r : ℕ}

lemma analyticAt_twist (P : p.ArrayCoeff) (a κ X θ r) {q : ℂ} (hq : ‖q‖ < 1) :
    AnalyticAt ℂ (p.twist P a κ X θ r) q :=
  Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (Col.analyticAt_cusp _ _ _ hq)

/-- Extend the vanishing from the source conditions to the twists:
frame interpolation and homogeneity supply the factor θ per
frequency; then sum over the Taylor extrapolation variable h. -/
lemma Source.order_twist (src : p.Source a κ P)
    (hθ : θ ≠ 0) (X) (hr : r < p.tests) :
    p.M ≤ analyticOrderAt (p.twist P a κ X θ r) 0 := by
  rw [natCast_le_analyticOrderAt_iff_coeff_taylorSeries (analyticAt_twist P a κ X θ r (by simp))]
  intro m hm
  obtain ⟨w, hw⟩ := exists_coeff_weights p.k p.d X hθ
  unfold twist
  rw [taylorSeries_fun_sum (fun _ _ => analyticAt_const.fun_mul
    (Col.analyticAt_cusp _ _ _ (by simp))), map_sum]
  simp_rw [taylorSeries_const_mul, coeff_C_mul, twistJet, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro h hh
  let u (i : Fin (total p.d + 1)) : p.Row :=
    (⟨r+h, Nat.add_lt_add hr (Finset.mem_range.mp hh)⟩, ⟨m, hm⟩, i)
  calc
    _ = ∑ v, ∑ i, ((-a)^h / h.factorial * w i) * (p.entry a κ (u i) v * (P v : ℂ)) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_pow, show ∀ P A k t s c : ℂ, P * (A * (k * t * s)) * c =
        P * A * k * s * (t * c) from by intros; ring, hw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [entry, u]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, src.vanishes, mul_zero, Finset.sum_const_zero]

/- ## Estimates and transfer conclusion -/

variable (p)

def precision := Real.exp (-((p.1 : ℝ)^44 * p.k))

def goal := Real.exp (-((p.1 : ℝ)^43 * p.k))

def ncol : ℕ := p.d * (p.d * p.k)

def outer (V : ℝ) := (10^6 / (1 - 1/2)^7) ^ (12*p.k + p.D) * V ^ p.D

structure TransferConditions (c V A : ℝ) : Prop where
  coeff :
    p.L * (p.size * ((p.tests + 1 : ℝ)^p.L * (p.D + 1 : ℝ)^p.tests)) ≤ p.testSize
  hp : 0 < p.H
  hH : 2*A ≤ p.H
  error :
    ↑(p.ncol * p.L : ℕ) *
      (p.size * jetErr A p.precision p.H p.D p.tests p.L * p.outer V) ≤ p.goal / 2
  depth : Real.exp (-c*p.depth) ≤ 1/2
  save :
    (p.ncol * (p.testSize * p.outer V) + 1) *
      (Real.exp (-c*p.depth) / (1/2))^p.M ≤ p.goal / 2

variable {p} {c V A : ℝ}

lemma Source.coeff_bound (src : p.Source a κ P) (tc : p.TransferConditions c V A)
    (hr : r < p.tests) (j) : |(P.test r j : ℝ)| ≤ p.testSize := by
  apply le_trans _ tc.coeff
  rw [show (p.L : ℝ) = (Finset.univ : Finset (Fin p.L)).card by simp,
    ← nsmul_eq_mul, ← Finset.sum_const]
  unfold ArrayCoeff.test
  rw [Int.cast_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
  have : 0 ≤ p.size := (Real.exp_pos _).le
  refine mul_le_mul (src.size _) ?_ (by positivity) this
  exact_mod_cast jet_le hr.le (frequency_le _) i.isLt.le

lemma testCusp_eq (P : p.ArrayCoeff) (r) (q X θ : ℂ) :
    P.testCusp r q X θ =
      ∑ v, (P v : ℂ) * jet r (frequency v.1.1) v.2 * v.1.cusp q X θ := by
  rw [Fintype.sum_prod_type]
  simp [ArrayCoeff.testCusp, ArrayCoeff.test, Finset.sum_mul]

lemma Source.error (src : p.Source a κ P) (tc : p.TransferConditions c V A)
    (he : ‖κ * θ / exp a - 1‖ ≤ p.precision) (hr : r < p.tests)
    (hA : ‖a‖ * (p.D+1 : ℝ) ≤ A) (hV : 1 ≤ V)
    {q X : ℂ} (hX : ‖X‖ ≤ V) (hθ : ‖θ‖ ≤ V) (hq : ‖q‖ ≤ 1/2) :
    ‖p.twist P a κ X θ r q - P.testCusp r q X θ‖ ≤ p.goal / 2 := by
  apply le_trans _ tc.error
  rw [twist, testCusp_eq, ← Finset.sum_sub_distrib,
    show p.ncol * p.L = (Finset.univ : Finset p.Var).card from by simp [ncol, Var, Col],
    ← nsmul_eq_mul, ← Finset.sum_const]
  apply norm_sum_le_of_le
  intro v _
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, Complex.norm_intCast]
  have : 0 ≤ p.size := (Real.exp_pos _).le
  have hp : p.precision ≤ 1 := by
    rw [precision, Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hj := norm_twistJet_sub hr.le (frequency_le v.1.1) v.2.isLt.le hA tc.hp tc.hH he hp
  exact mul_le_mul
    (mul_le_mul (src.size _) hj (norm_nonneg _) this)
    (v.1.norm_cusp_le hq (by norm_num) hV hX hθ)
    (norm_nonneg _) (mul_nonneg this ((norm_nonneg _).trans hj))

end Param

lemma schwarz_order {r B : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) {m : ℕ} (hm : m ≤ analyticOrderAt f 0)
    (hB : ∀ z, ‖z‖ = r → ‖f z‖ ≤ B) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ B * (‖z‖ / r)^m := by
  obtain ⟨g, hg, he, -⟩ := exists_div_power hf (mem_closedBall_self hr.le) hm
  rw [he, norm_mul, norm_pow, div_pow, ← mul_div_assoc, mul_comm B, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.differentiableOn.diffContOnCl_ball .rfl) ?_ ?_
  · intro w hw
    have hw' : ‖w‖ = r := by simpa using frontier_ball_subset_sphere hw
    rw [le_div_iff₀' (by positivity)]
    simpa [he, hw'] using hB w hw'
  · simpa [closure_ball _ hr.ne'] using hz

namespace Param

lemma Source.deep {p : Param} {P : p.ArrayCoeff} {a κ θ : ℂ} {c V A : ℝ}
    (src : p.Source a κ P) (tc : p.TransferConditions c V A)
    (he : ‖κ * θ / exp a - 1‖ ≤ p.precision)
    (hA : ‖a‖ * (p.D+1 : ℝ) ≤ A) (hV : 1 ≤ V)
    (hθ : ‖θ‖ ≤ V) (hne : θ ≠ 0) :
    p.Deep c V θ P := by
  refine ⟨src.nz, fun r hr => src.coeff_bound tc hr, fun r hr q X hq hX => ?_⟩
  let f := p.twist P a κ X θ r
  have hf : AnalyticOnNhd ℂ f (closedBall 0 (1/2)) := by
    intro z hz
    exact analyticAt_twist _ _ _ _ _ _ (lt_of_le_of_lt (by simpa using hz) (by norm_num))
  have hb z (hz : ‖z‖ = 1/2) :
      ‖f z‖ ≤ p.ncol * (p.testSize * p.outer V) + 1 := by
    have h1 : ‖P.testCusp r z X θ‖ ≤ p.ncol * (p.testSize * p.outer V) := by
      simpa [ncol, D, outer] using
        P.norm_testCusp_le _ (src.coeff_bound tc hr) hz.le (by norm_num) hV hX hθ
    have h2 : ‖f z - P.testCusp r z X θ‖ ≤ p.goal / 2 :=
      src.error tc he hr hA hV hX hθ hz.le
    have : p.goal ≤ 1 := by rw [goal, Real.exp_le_one_iff, neg_nonpos]; positivity
    linarith [norm_sub_norm_le (f z) (P.testCusp r z X θ)]
  have hq' := hq.trans tc.depth
  have hfq : ‖f q‖ ≤ p.goal / 2 := by
    apply (schwarz_order (by norm_num) hf (src.order_twist hne X hr) hb hq').trans
    apply le_trans _ tc.save
    gcongr
    exact (norm_nonneg _).trans (hb (1/2) (by norm_num))
  have herr : ‖f q - P.testCusp r q X θ‖ ≤ p.goal / 2 :=
    src.error tc he hr hA hV hX hθ hq'
  change _ ≤ p.goal
  rw [norm_sub_rev] at herr
  linarith [norm_sub_norm_le (P.testCusp r q X θ) (f q)]

/- ## Fixed-degree quantification from parameter estimates -/

open Filter

/-- Height budget. -/
def budget (p : Param) := (p.k : ℝ) / (p.1 : ℝ)^54

private lemma exists_k (Z m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 0 ≤ h) :
    ∃ n ≥ m, h ≤ (k (Z,n) : ℝ) ∧ (k (Z,n) : ℝ) ≤ 4*h + k (Z,m) := by
  classical
  have ex : ∃ n ≥ m, h ≤ (k (Z,n) : ℝ) := by
    obtain ⟨l, hl⟩ := exists_nat_gt h
    refine ⟨m+l, by omega, hl.le.trans (Nat.cast_le.mpr ?_)⟩
    exact (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  let n := Nat.find ex
  obtain ⟨hn, hn'⟩ := Nat.find_spec ex
  change m ≤ n at hn
  refine ⟨n, hn, hn', ?_⟩
  rcases hn.eq_or_lt with eq | lt
  · rw [← eq]
    linarith
  · obtain ⟨l, hl⟩ : ∃ l, n = l+1 := ⟨n-1, by omega⟩
    have hlh : (k (Z,l) : ℝ) < h := lt_of_not_ge fun bad =>
      Nat.find_min ex (show l < n by omega) ⟨by omega, bad⟩
    have hstep : k (Z,n) ≤ 4 * k (Z,l) := by
      rw [hl]
      change (l+1) * 2^(l+1) ≤ 4 * (l * 2^l)
      rw [pow_succ]
      grw [show l+1 ≤ 2*l by omega]
      exact le_of_eq (by ring)
    linarith [show (k (Z,n) : ℝ) ≤ 4 * k (Z,l) by exact_mod_cast hstep]

lemma select {Q : Param → Prop} (hq : ∀ᶠ p in large, Q p) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 ≤ h → ∃ p, Q p ∧ h ≤ p.budget ∧
      Real.exp (-C * (1+h)) * B ≤ p.precision := by
  obtain ⟨Z, hq', hz⟩ := ((eventually_curry_iff.mp hq).and (eventually_ge_atTop 1)).exists
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hq'.and (eventually_ge_atTop 1))
  have hz' : 0 < (Z : ℝ) := by exact_mod_cast hz
  refine ⟨(Z:ℝ)^44 * (4*Z^54 + k (Z,m)) + |B|, by positivity, fun h hh => ?_⟩
  obtain ⟨n, hn, hn1, hn2⟩ := exists_k Z m (hm m le_rfl).2 (h * Z^54) (by positivity)
  refine ⟨(Z,n), (hm n hn).1, (le_div_iff₀ (pow_pos hz' _)).mpr hn1, ?_⟩
  have hb : B ≤ Real.exp |B| := (le_abs_self _).trans (Real.add_one_le_exp _ |>.trans' (by linarith))
  apply le_trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
  rw [← Real.exp_add, precision, Real.exp_le_exp]
  dsimp
  have hpos : 0 ≤ (Z : ℝ)^44 * k (Z,m) * h + (Z : ℝ)^98 * 4 + |B| * h := by positivity
  linear_combination (Z : ℝ)^44 * hn2 + hpos

end Param

open Filter

lemma auxiliary_of_source
    (htc : ∀ c : ℝ, 0 < c → ∀ V : ℕ → ℝ, (∀ z, 1 ≤ V z) →
      ∀ a : ℂ, ∀ᶠ p : Param in large, ∃ A, ‖a‖ * (p.D+1 : ℝ) ≤ A ∧
        p.TransferConditions c (V p.1) A)
    (hn : ∀ κ : qbar, 0 ≤ Arith.height κ)
    (hs : ∀ a : qbar, ∀ d : ℕ, ∀ᶠ p : Param in large,
      ∀ κ : qbar, (minpoly ℚ κ).natDegree ≤ d → Arith.height κ ≤ p.budget →
        ∃ P, p.Source a κ P) :
    Auxiliary := by
  intro θ hθ hob a d
  obtain ⟨c, hc, V, hob⟩ := hob
  let V' z := max 1 (max (V z) ‖θ‖)
  have hv' : ∀ z, 1 ≤ V' z := fun _ => le_max_left ..
  obtain ⟨C, hC, sel⟩ := Param.select
    (hob.and ((htc c hc V' hv' a).and (hs a d))) ‖θ / exp a‖
  refine ⟨C, hC, fun κ hd => ?_⟩
  obtain ⟨p, ⟨hob', ⟨A, hA, tc⟩, hs'⟩, hb, hprec⟩ := sel _ (hn κ)
  obtain ⟨P, src⟩ := hs' κ hd hb
  by_contra! hκ
  have he : ‖κ * θ / exp a - 1‖ ≤ p.precision := by
    rw [show (κ:ℂ) * θ / exp a - 1 = (κ - exp a / θ) * (θ / exp a) by field_simp,
      norm_mul, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right hκ.le (norm_nonneg _)).trans hprec
  have hd' := src.deep tc he hA (hv' _) (by simp [V']) hθ
  exact hob' P ⟨hd'.nz, hd'.coefficients, fun r hr q X hq hX =>
    hd'.small r hr q X hq (hX.trans (by simp [V']))⟩

end OAI.NumberTheory.Transcendence.Exponential.ME
end


-- === OAI.NumberTheory.Transcendence.Shared.ConjugateSiegel ===
section


/- # Elementary Siegel lemma using finitely many conjugates

We consider integral linear systems over the algebraic numbers. A simple
count at infinity suffices for a small-integer-solution lemma in the case
of bounded degree. We use the complex absolute value on all conjugates,
and get an integer solution, without needing a fixed number field or a
bound involving a discriminant. The point is to allow varying entries of
controlled complexity.
-/


namespace OAI.NumberTheory.Transcendence.Shared

open Finset

variable {I J : Type*}


lemma exists_galois_list [Fintype I] (x : I → qbar)
    (d : ℕ) (hd : ∏ i, (minpoly ℚ (x i)).natDegree ≤ d) :
    ∃ g : Fin d → GQ, ∀ σ : GQ, ∃ j, ∀ i, σ (x i) = g j (x i) := by
  classical
  let s i := ((minpoly ℚ (x i)).aroots qbar).toFinset
  have hmem (σ : GQ) i : σ (x i) ∈ s i :=
    Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr
      ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),
        minpoly.aeval_algHom ℚ σ.toAlgHom _⟩)
  let f (σ : GQ) (i : I) : ↥(s i) := ⟨σ (x i), hmem _ _⟩
  have hc : Fintype.card ((i : I) → ↥(s i)) ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_pi, Fintype.card_fin]
    refine le_trans (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => ?_) hd
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let y := e ∘ f
  refine ⟨Function.invFun y, fun σ => ⟨y σ, fun i => ?_⟩⟩
  exact congrArg Subtype.val (congrFun (e.injective
    (Function.invFun_eq (f := y) ⟨σ, rfl⟩).symm) i)

lemma finite_galois_range (x : qbar) : (Set.range fun σ : GQ => σ x).Finite := by
  obtain ⟨g,hg⟩ := exists_galois_list (fun _ : Unit => x) _ le_rfl
  refine (Set.finite_range fun i => g i x).subset ?_
  rintro _ ⟨σ, rfl⟩
  obtain ⟨i,h⟩ := hg σ
  exact ⟨i, (h ()).symm⟩

lemma intCast_of_galois_fixed {x : qbar} (hx : IsIntegral ℤ x)
    (hf : ∀ σ : GQ, σ x = x) : ∃ n : ℤ, (n : qbar) = x := by
  obtain ⟨q,rfl⟩ := IntermediateField.mem_bot.mp
    ((InfiniteGalois.mem_bot_iff_fixed x).mpr hf)
  obtain ⟨n,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.tower_bot (algebraMap ℚ qbar).injective hx)
  exact ⟨n, by simp⟩

lemma zero_of_conjugates_small {x : qbar} (hx : IsIntegral ℤ x)
    (h : ∀ σ : GQ, ‖σ x‖ < 1) : x = 0 := by
  let S := (finite_galois_range x).toFinset
  have mem y : y ∈ S ↔ ∃ σ : GQ, σ x = y := (finite_galois_range x).mem_toFinset
  have stable (σ : GQ) (y) (hy : y ∈ S) : σ y ∈ S := by
    obtain ⟨τ, rfl⟩ := (mem y).mp hy
    exact (mem _).mpr ⟨σ * τ, rfl⟩
  by_contra hx0
  have nz y (hy : y ∈ S) : y ≠ 0 := by
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact (map_ne_zero _).mpr hx0
  have hp : IsIntegral ℤ (∏ y ∈ S, y) := IsIntegral.prod _ (by
    intro y hy
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact hx.map σ)
  have hf (σ : GQ) : σ (∏ y ∈ S, y) = ∏ y ∈ S, y := by
    rw [map_prod]
    exact Finset.prod_bij' (fun y _ => σ y) (fun y _ => σ.symm y)
      (stable _) (stable _) (fun _ _ => σ.symm_apply_apply _)
      (fun _ _ => σ.apply_symm_apply _) (fun _ _ => rfl)
  obtain ⟨n, hn⟩ := intCast_of_galois_fixed hp hf
  have hu : ‖(n : qbar)‖ < 1 := by
    rw [hn, norm_prod]
    have hxS : x ∈ S := (mem _).mpr ⟨1, rfl⟩
    rw [← Finset.mul_prod_erase _ _ hxS]
    have hrest : ∏ y ∈ S.erase x, ‖y‖ ≤ 1 := Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun y hy => by
      obtain ⟨σ, rfl⟩ := (mem y).mp (Finset.mem_of_mem_erase hy); exact (h σ).le)
    have h1 : ‖x‖ < 1 := by simpa using h 1
    have h2 : 0 ≤ ∏ y ∈ S.erase x, ‖y‖ := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
    nlinarith [norm_nonneg x]
  change ‖qbar.val (n : qbar)‖ < 1 at hu
  rw [map_intCast, Complex.norm_intCast] at hu
  have : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hu)
  rw [this, Int.cast_zero] at hn
  exact (Finset.prod_ne_zero_iff.mpr nz) hn.symm

private lemma exists_close [Fintype I] [Fintype J] (f : I → J → ℂ)
    {A : ℝ} (hA : 0 ≤ A) (hf : ∀ i j, ‖f i j‖ ≤ A)
    (hc : (4*A+1) ^ (2*Fintype.card J) < (Fintype.card I : ℝ)) :
    ∃ x y, x ≠ y ∧ ∀ j, ‖f x j - f y j‖ < 1 := by
  classical
  let n := ⌊4*A⌋₊ + 1
  let bucket (u : ℝ) (h : |u| ≤ A) : Fin n :=
    ⟨⌊2*(u+A)⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (by linarith [le_abs_self u]))⟩
  have close (u v hu hv) (h : bucket u hu = bucket v hv) : |u-v| < 1/2 := by
    obtain ⟨u1,u2⟩ := abs_le.mp hu
    obtain ⟨v1,v2⟩ := abs_le.mp hv
    have u3 := Nat.floor_le (show 0 ≤ 2*(u+A) by linarith)
    have v3 := Nat.floor_le (show 0 ≤ 2*(v+A) by linarith)
    have u4 := Nat.lt_floor_add_one (2*(u+A))
    have v4 := Nat.lt_floor_add_one (2*(v+A))
    rw [show ⌊2*(u+A)⌋₊ = ⌊2*(v+A)⌋₊ from congrArg Fin.val h] at u3 u4
    rw [abs_lt]
    constructor <;> linarith
  have hr' i j := (Complex.abs_re_le_norm _).trans (hf i j)
  have hi' i j := (Complex.abs_im_le_norm _).trans (hf i j)
  let b i j := (bucket _ (hr' i j), bucket _ (hi' i j))
  have hbc : Fintype.card (J → Fin n × Fin n) < Fintype.card I := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← sq, ← pow_mul,
      ← Nat.cast_lt (α := ℝ), Nat.cast_pow]
    refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) ?_ _) hc
    unfold n
    push_cast
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  obtain ⟨x,y,hne,hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt b hbc
  refine ⟨x,y,hne,fun j => (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  rw [Complex.sub_re, Complex.sub_im]
  obtain ⟨hr,hi⟩ := Prod.mk.inj (congrFun hxy j)
  linarith [close _ _ (hr' x j) (hr' y j) hr, close _ _ (hi' x j) (hi' y j) hi]

/-- An integral Siegel lemma over the algebraic numbers with integer
solution. Each row has at most d conjugates (shown by listing them
with repetition). A bounds the house of all entries, and B
is the desired bound for the integer solution. The numerical
condition is expressed with powers for simplicity. -/
lemma conjugate_siegel [Fintype I] [Fintype J] (a : I → J → qbar)
    (hint : ∀ i j, IsIntegral ℤ (a i j))
    {d : ℕ} (hd : ∀ i, ∃ g : Fin d → GQ,
      ∀ σ : GQ, ∃ l, ∀ j, σ (a i j) = g l (a i j))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ i j (σ : GQ), ‖σ (a i j)‖ ≤ A)
    (hc : (4 * (Fintype.card J * (A * B)) + 1) ^ (2 * (Fintype.card I * d)) <
      B ^ Fintype.card J) :
    ∃ x : J → ℤ, x ≠ 0 ∧ (∀ j, |(x j : ℝ)| ≤ B) ∧ (∀ i, ∑ j, a i j * x j = 0) := by
  classical
  choose g hg using hd
  let n := ⌊B⌋₊ + 1
  have hb (u : Fin n) : (u.val : ℝ) ≤ B :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ u.isLt)).trans (Nat.floor_le hB)
  let f (x : J → Fin n) (r : I × Fin d) : ℂ :=
    ∑ j, qbar.val (g r.1 r.2 (a r.1 j)) * (x j).val
  have hf x r : ‖f x r‖ ≤ Fintype.card J * (A * B) := by
    rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
    apply norm_sum_le_of_le
    intro j _
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul (ha _ _ _) (hb _) (by positivity) hA
  obtain ⟨x, y, hne, hxy⟩ := exists_close f (by positivity) hf (by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    exact hc.trans_le (pow_le_pow_left₀ hB
      (by simpa [n] using (Nat.lt_floor_add_one B).le) _))
  refine ⟨fun j => (x j).val - (y j).val, ?_, ?_, fun i => ?_⟩
  · intro h
    exact hne (funext fun j => Fin.ext (by simpa [sub_eq_zero] using congrFun h j))
  · intro j
    push_cast
    rw [abs_le]
    constructor <;> linarith [hb (x j), hb (y j)]
  · apply zero_of_conjugates_small
    · exact IsIntegral.sum _ (fun j _ => (hint i j).mul (isIntegral_algebraMap))
    · intro σ
      obtain ⟨l, hl⟩ := hg i σ
      change ‖qbar.val (σ _)‖ < 1
      simp only [map_sum, map_mul, Int.cast_sub, Int.cast_natCast, hl, map_sub,
        map_natCast, mul_sub, sum_sub_distrib]
      exact hxy (i,l)

end OAI.NumberTheory.Transcendence.Shared
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Source ===
section


/- # Arithmetic at the source

For fixed a, and candidate algebraic approximation κ to exp(a)/θ
of bounded degree and within-budget height, construct a small integral
solution to the source equations.

The entries are controlled at every conjugate and we exhibit a single
integer denominator for the whole matrix. Hence the elementary Siegel
lemma applies.

This file also connects the implication steps for the Auxiliary and
Tate separation results. The numerical parameter inequalities are
handled separately.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter

/-- Degree, house and denominator bound. -/
structure HouseDen (a : qbar) (d : ℕ) (A : ℝ) : Prop where
  degree : (minpoly ℚ a).natDegree ≤ d
  one_le : 1 ≤ A
  house (σ : GQ) : ‖σ a‖ ≤ A
  den : ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ A ∧ IsIntegral ℤ ((m : qbar) * a)

structure HeightInput : Prop where
  nonneg (a : qbar) : 0 ≤ Arith.height a
  bound (a : qbar) (d : ℕ) (hd : (minpoly ℚ a).natDegree ≤ d)
    (b : ℝ) (hb : Arith.height a ≤ b) : HouseDen a d (Real.exp ((d+1 : ℝ)*b))

lemma HeightInput.fixed (h : HeightInput) (a : qbar) :
    ∃ d : ℕ, 0 < d ∧ ∃ A, HouseDen a d A :=
  ⟨_, Nat.succ_pos _, _, h.bound a _ (Nat.le_succ _) _ le_rfl⟩

lemma integral_power {x : qbar} {m : ℕ} (h : IsIntegral ℤ ((m : qbar) * x))
    {l n : ℕ} (hn : n ≤ l) :
    IsIntegral ℤ ((m : qbar)^l * x^n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, pow_add, mul_assoc, ← mul_pow]
  exact ((isIntegral_natCast m).pow k).mul (h.pow n)

namespace Param

variable (p : Param) {a κ : qbar}

lemma integral_entry (u : p.Row) (v : p.Var) {m n : ℕ}
    (ha : IsIntegral ℤ ((m : qbar) * a)) (hκ : IsIntegral ℤ ((n : qbar) * κ)) :
    IsIntegral ℤ ((n^p.D * (m:qbar)^p.L) * p.entry a κ u v) := by
  unfold entry
  rw [← mul_assoc, mul_mul_mul_comm ((n:qbar)^p.D)]
  apply IsIntegral.mul _ (isIntegral_intCast _)
  apply IsIntegral.mul (integral_power hκ (frequency_le _))
  unfold sourceJet
  rw [Finset.mul_sum]
  apply IsIntegral.sum
  intro j hj
  rw [mul_left_comm]
  exact ((isIntegral_natCast _).mul (isIntegral_natCast _)).mul
    (integral_power ha ((Nat.sub_le _ _).trans v.2.isLt.le))

lemma norm_qbar_intCast (z : ℤ) : ‖(z : qbar)‖ = |(z : ℝ)| := by
  change ‖qbar.val _‖ = _
  rw [map_intCast, Complex.norm_intCast]

lemma norm_qbar_natCast (n : ℕ) : ‖(n : qbar)‖ = (n : ℝ) := by
  change ‖qbar.val _‖ = _
  rw [map_natCast, Complex.norm_natCast]

def jetBound (A : ℝ) : ℝ :=
  p.L * (2^p.L * ((p.src + 1 : ℝ)^p.L * (p.D + 1 : ℝ)^p.src) * A^p.L)

lemma norm_sourceJet_le {A : ℝ} (hA : 1 ≤ A) (ha : ‖a‖ ≤ A)
    {s n i : ℕ} (hs : s < p.src) (hn : n ≤ p.D) (hi : i < p.L) :
    ‖sourceJet a s n i‖ ≤ p.jetBound A := by
  unfold sourceJet jetBound
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show (Finset.range (i+1)).card ≤ p.L from by
      rwa [Finset.card_range])) (by positivity))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply norm_sum_le_of_le
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [norm_mul, norm_mul, norm_qbar_natCast, norm_qbar_natCast, norm_pow]
  grw [ha]
  gcongr
  · exact_mod_cast (Nat.choose_le_two_pow i j).trans (Nat.pow_le_pow_right (by decide) hi.le)
  · exact_mod_cast jet_le hs.le hn (hj'.trans hi.le)
  · omega

def entryBound (A K : ℝ) : ℝ :=
  (K^p.D * A^p.L) *
    (K^p.D * p.jetBound A * (p.outer (p.D+1) * 2^p.M))

lemma norm_entry_le (u : p.Row) (v : p.Var) {m n : ℕ} {A K : ℝ}
    (hA : 1 ≤ A) (hK : 1 ≤ K)
    (hm : (m:ℝ) ≤ A) (hn : (n:ℝ) ≤ K) (ha : ‖a‖ ≤ A) (hκ : ‖κ‖ ≤ K) :
    ‖(n^p.D * (m:qbar)^p.L) * p.entry a κ u v‖ ≤ p.entryBound A K := by
  unfold entry entryBound
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  simp_rw [norm_pow, norm_qbar_natCast, norm_qbar_intCast]
  have hf : frequency v.1.1 ≤ p.D := frequency_le _
  have : 0 ≤ p.jetBound A := by unfold jetBound; positivity
  grw [hκ]
  gcongr
  · exact p.norm_sourceJet_le hA ha u.1.isLt hf v.2.isLt
  · apply (v.1.abs_coeff_cuspSeries_le u.2.2 _).trans
    unfold outer D
    gcongr
    · norm_num
    · exact u.2.1.isLt.le

def nvar := p.ncol * p.L
def nrow := p.src * (p.M * (p.D + 1))

def CountCondition (da dk : ℕ) (A K : ℝ) : Prop :=
  (4 * (p.nvar * (p.entryBound A K * p.size)) + 1) ^ (2 * (p.nrow * (da * dk))) <
    p.size ^ p.nvar

lemma source_exists {A K : ℝ} {da dk : ℕ} (ha : HouseDen a da A) (hκ : HouseDen κ dk K)
    (hc : p.CountCondition da dk A K) :
    ∃ P, p.Source a κ P := by
  obtain ⟨m, hm0, hm, hma⟩ := ha.den
  obtain ⟨n, hn0, hn, hnκ⟩ := hκ.den
  let d : qbar := n^p.D * (m:qbar)^p.L
  have nea : (m:qbar) ≠ 0 := by exact_mod_cast hm0.ne'
  have nek : (n:qbar) ≠ 0 := by exact_mod_cast hn0.ne'
  have dne : d ≠ 0 := mul_ne_zero (pow_ne_zero _ nek) (pow_ne_zero _ nea)
  let F (u : p.Row) (v : p.Var) : qbar := d * p.entry a κ u v
  have mapF (σ : GQ) u v : σ (F u v) = d * p.entry (σ a) (σ κ) u v := by
    have he : σ (p.entry a κ u v) = _ :=
      p.map_entry σ.toAlgHom.toRingHom a κ u v
    unfold F d
    rw [map_mul, he]
    simp
  let x : Bool → qbar := fun b => if b then a else κ
  obtain ⟨g,hg⟩ := Shared.exists_galois_list x (da * dk) (by
    simpa [x] using Nat.mul_le_mul ha.degree hκ.degree)
  have hlist (u : p.Row) : ∃ g : Fin (da*dk) → GQ,
      ∀ σ : GQ, ∃ j, ∀ v, σ (F u v) = g j (F u v) := by
    refine ⟨g, fun σ => ?_⟩
    obtain ⟨j, hj⟩ := hg σ
    refine ⟨j, fun v => ?_⟩
    rw [mapF, mapF, show σ a = g j a from hj true, show σ κ = g j κ from hj false]
  obtain ⟨P, hP, hb, hv⟩ := Shared.conjugate_siegel (A := p.entryBound A K) (B := p.size)
    F (fun u v => p.integral_entry _ _ hma hnκ) hlist (by
      have h1 := ha.one_le
      have h2 := hκ.one_le
      unfold entryBound outer jetBound
      positivity) (Real.exp_pos _).le (fun u v σ => by
        rw [mapF]
        exact p.norm_entry_le u v ha.one_le hκ.one_le hm hn (ha.house σ) (hκ.house σ)) (by
      simpa [CountCondition, Var, Row, Col, nrow, nvar, ncol] using hc)
  refine ⟨P, hP, hb, fun u => ?_⟩
  have h : ∑ v, p.entry a κ u v * P v = 0 := by
    have := hv u
    unfold F at this
    simp_rw [mul_assoc, ← Finset.mul_sum] at this
    exact (mul_eq_zero.mp this).resolve_left dne
  have := congrArg qbar.val.toRingHom h
  simp only [map_sum, map_mul, map_entry, map_intCast, map_zero] at this
  exact this

end Param

/- ## Combination -/

def ArcEstimates : Prop :=
  ∀ᶠ p : Param in large, ∃ G, p.ArcConditions G

structure AuxEstimates : Prop where
  count (da dk : ℕ) (ha : 0 < da) (hk : 0 < dk) (A : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ p : Param in large, p.CountCondition da dk A (Real.exp ((dk+1 : ℝ) * p.budget))
  transfer (c : ℝ) (hc : 0 < c) (V : ℕ → ℝ) (hv : ∀ z, 1 ≤ V z) (a : ℂ) :
    ∀ᶠ p : Param in large, ∃ A, ‖a‖ * (p.D+1 : ℝ) ≤ A ∧ p.TransferConditions c (V p.1) A

theorem Auxiliary.assemblyStep (height : HeightInput) (est : AuxEstimates) : Auxiliary := by
  apply auxiliary_of_source est.transfer height.nonneg
  intro a d
  obtain ⟨da, hda, A, ha⟩ := height.fixed a
  filter_upwards [est.count da (d+1) hda (Nat.succ_pos _) A ha.one_le] with p hc
  intro κ hd hb
  exact p.source_exists ha (height.bound κ (d+1) (hd.trans (Nat.le_succ _)) _ hb) hc

open scoped Real

theorem TateSeparation.assemblyStep (rank : Rank) (est : ArcEstimates) (aux : Auxiliary) :
    TateSeparation := by
  intro a
  have hne : 1/(2*π*Complex.I) ≠ 0 :=
    one_div_ne_zero (by simp [Real.pi_ne_zero])
  rw [mul_comm, ← div_inv_eq_mul, ← one_div]
  exact aux _ hne (obstruction_tate rank est) a

end OAI.NumberTheory.Transcendence.Exponential.ME
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Lindemann ===
section



/- # Hermite argument and Lindemann–Weierstrass

An integral exponential linear form and all its conjugate linear forms
cannot simultaneously be too small.

Use Hermite–Padé approximants to exp obtained from polynomials vanishing
to high order at the exponent nodes. Allowing the polynomial extra degree
less than the number of nodes gives a simple rank property. This avoids
any need for primes.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME

theorem HeightInput.assemblyStep : HeightInput := by
  refine ⟨Arith.height_nonneg, fun a d hd b hb => ?_⟩
  have hn := Arith.height_nonneg a
  have hb0 := hn.trans hb
  have le : Real.exp ((minpoly ℚ a).natDegree * Arith.height a) ≤
      Real.exp ((d + 1 : ℝ) * b) := by
    gcongr
    exact (Nat.cast_le.mpr hd).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨m,h,hle,hi⟩ := Arith.exists_nat_denom_single a
  exact ⟨hd, Real.one_le_exp_iff.mpr (by positivity), fun σ =>
      (Arith.norm_map_le (qbar.val.toRingHom.comp σ.toAlgHom.toRingHom) a).trans le,
    m, h, hle.trans le, hi⟩

end OAI.NumberTheory.Transcendence.Exponential.ME

namespace OAI.NumberTheory.Transcendence.Exponential.ME.LW

open Polynomial Finset Module
open scoped Nat

variable (S : Finset qbar) (D L : ℕ)

def basePoly : qbar[X] := ∏ a ∈ S, (C (D:qbar) * (X - C a)) ^ L

def auxPoly (r : ℕ) : qbar[X] := basePoly S D L * (C (D:qbar) * X) ^ r

variable {S D L}

lemma basePoly_ne (hd : 0 < D) : basePoly S D L ≠ 0 :=
  prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (mul_ne_zero
    (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne')) (X_sub_C_ne_zero a))

lemma basePoly_degree : (basePoly S D L).natDegree ≤ S.card * L := by
  unfold basePoly
  apply (natDegree_prod_le _ _).trans
  apply le_trans _ (show ∑ _a ∈ S, L ≤ S.card * L from by simp)
  refine sum_le_sum fun a _ => ?_
  rw [natDegree_pow]
  refine (Nat.mul_le_mul_left L (natDegree_C_mul_le _ _)).trans ?_
  rw [natDegree_X_sub_C, mul_one]

lemma basePoly_dvd {a : qbar} (ha : a ∈ S) :
    (X - C a)^L ∣ basePoly S D L := by
  unfold basePoly
  apply dvd_trans _ (dvd_prod_of_mem _ ha)
  rw [mul_pow]
  exact dvd_mul_left _ _

lemma rank_bound {P : qbar[X]} (hp : P ≠ 0)
    (hm : ∀ a ∈ S, (X - C a)^L ∣ P)
    (hz : ∀ a ∈ S, (sumIDeriv P).eval a = 0) :
    S.card * (L+1) ≤ P.natDegree := by
  classical
  let U := sumIDeriv P
  have e : derivative U = U - P := by
    exact eq_sub_of_add_eq' (sumIDeriv_eq_self_add P).symm
  have hu : U ≠ 0 := by
    intro h
    rw [h, map_zero, zero_sub] at e
    exact hp (neg_eq_zero.mp e.symm)
  calc
    _ = ∑ _a ∈ S, (L+1) := by simp
    _ ≤ ∑ a ∈ S, U.roots.count a := by
      refine sum_le_sum fun a ha => ?_
      rw [count_roots]
      apply lt_rootMultiplicity_of_isRoot_iterate_derivative hu
      intro n hn
      induction n with
      | zero => exact hz a ha
      | succ n ih =>
        rw [Function.iterate_succ_apply, e, iterate_derivative_sub, IsRoot, eval_sub]
        exact sub_eq_zero.mpr ((ih (Nat.le_of_succ_le hn)).trans
          (isRoot_iterate_derivative_of_lt_rootMultiplicity
            (Nat.lt_of_lt_of_le hn ((le_rootMultiplicity_iff hp).mpr (hm a ha)))).symm)
    _ ≤ U.roots.card := by
      rw [← Multiset.toFinset_sum_count_eq]
      apply sum_le_sum_of_subset
      intro a ha
      exact Multiset.mem_toFinset.mpr ((mem_roots hu).mpr (hz a ha))
    _ ≤ U.natDegree := card_roots' _
    _ ≤ _ := by
      unfold U
      rw [sumIDeriv_apply]
      exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_iterate_derivative _ _).trans (Nat.sub_le _ _)

lemma reach (hd : 0 < D) (v : S → qbar) (L : ℕ) :
    ∃ Q : degreeLT qbar S.card,
      ∀ a : S, (sumIDeriv (basePoly S D L * Q.val)).eval a.val = v a := by
  let f : (degreeLT qbar S.card) →ₗ[qbar] S → qbar :=
    { toFun := fun Q a => (sumIDeriv (basePoly S D L * Q.val)).eval a.val
      map_add' := fun _ _ => by ext; simp [mul_add]
      map_smul' := fun _ _ => by ext; simp }
  suffices Function.Surjective f by
    obtain ⟨Q,h⟩ := this v
    exact ⟨Q, congrFun h⟩
  let e := degreeLTEquiv qbar S.card
  let : FiniteDimensional qbar (degreeLT qbar S.card) :=
    FiniteDimensional.of_injective e.toLinearMap (fun x y h => e.injective h)
  have hdim : finrank qbar (degreeLT qbar S.card) = finrank qbar (S → qbar) := by
    rw [e.finrank_eq, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card,
      Fintype.card_fin, Fintype.card_coe]
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro Q hQ
    apply Subtype.ext
    change Q.val = 0
    by_contra ne
    have a := rank_bound (mul_ne_zero (basePoly_ne hd (L := L)) ne)
      (fun a ha => dvd_mul_of_dvd_left (basePoly_dvd ha) _)
      (S := S) (L := L) (fun a ha => congrFun hQ ⟨a,ha⟩)
    have deg : Q.val.natDegree < S.card := by
      have := mem_degreeLT.mp Q.2
      rwa [degree_eq_natDegree ne, Nat.cast_lt] at this
    rw [mul_add, mul_one] at a
    exact (add_lt_add_of_le_of_lt basePoly_degree deg).not_ge (a.trans natDegree_mul_le)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K := qbar) (V := degreeLT qbar S.card) (V₂ := S → qbar) hdim (f := f)).mp hinj

variable {J : Type} [Fintype J]

lemma nonvanish {μ t : J → qbar} (hs : ∀ j, μ j ∈ S)
    (uniq : ∃ j, t j ≠ 0 ∧ ∀ k, t k ≠ 0 → μ k = μ j → k = j)
    (hd : 0 < D) (L : ℕ) :
    ∃ r < S.card, ∑ j, t j * (sumIDeriv (auxPoly S D L r)).eval (μ j) ≠ 0 := by
  classical
  by_contra! hall
  obtain ⟨j,hj,uniq⟩ := uniq
  obtain ⟨Q,hQ⟩ := reach hd (fun a : S => if a.val = μ j then 1 else 0) L
  have ne : ∑ k, t k * (sumIDeriv (basePoly S D L * Q.val)).eval (μ k) ≠ 0 := by
    rw [sum_eq_single j]
    · rw [hQ ⟨_, hs j⟩]
      simpa
    · intro k _ hk
      rw [hQ ⟨_, hs k⟩]
      by_cases h : t k = 0
      · rw [h, zero_mul]
      · rw [if_neg (mt (uniq k h) hk), mul_zero]
    · simp
  apply ne
  by_cases qz : Q.val = 0
  · simp [qz]
  have deg := mem_degreeLT.mp Q.2
  rw [degree_eq_natDegree qz, Nat.cast_lt] at deg
  rw [Q.val.as_sum_range_C_mul_X_pow' deg, Finset.mul_sum, map_sum]
  simp_rw [eval_finsetSum, Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro r hr
  let c := Q.val.coeff r / D^r
  have e : basePoly S D L * (C (Q.val.coeff r) * X^r) = c • auxPoly S D L r := by
    rw [auxPoly, ← mul_smul_comm, smul_eq_C_mul, mul_pow,
      ← mul_assoc (C c), ← map_pow, ← map_mul, div_mul_cancel₀]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')
  rw [e, map_smul]
  simp_rw [eval_smul, smul_eq_mul, mul_left_comm (t _) c]
  rw [← Finset.mul_sum, hall r (mem_range.mp hr), mul_zero]

lemma integral_coeff (h : ∀ a ∈ S, IsIntegral ℤ ((D:qbar) * a))
    {a : qbar} (ha : a ∈ S) (L r n : ℕ) :
    IsIntegral ℤ ((taylor a (auxPoly S D L r)).coeff n) := by
  let f := (integralClosure ℤ qbar).val.toRingHom
  suffices taylorAlgHom a (auxPoly S D L r) ∈ lifts f by
    obtain ⟨x,hx⟩ := (lifts_iff_coeff_lifts _).mp this n
    change x.val = (taylor a _).coeff n at hx
    rw [← hx]
    exact x.property
  have int {x : qbar} (hx : IsIntegral ℤ x) : C x ∈ lifts f :=
    C'_mem_lifts ⟨⟨x,hx⟩,rfl⟩
  have intx : C (D:qbar) * X ∈ lifts f :=
    mul_mem (int (isIntegral_natCast D)) (X_mem_lifts f)
  rw [auxPoly, basePoly, map_mul, map_pow, map_prod]
  apply mul_mem
  · refine prod_mem fun b hb => ?_
    rw [map_pow]
    apply pow_mem
    change taylor a _ ∈ _
    rw [taylor_mul, taylor_C, map_sub, taylor_X, taylor_C, add_sub_assoc,
      mul_add, mul_sub, ← map_mul, ← map_mul, ← map_sub]
    exact add_mem intx (int ((h _ ha).sub (h _ hb)))
  · apply pow_mem
    change taylor a _ ∈ _
    rw [taylor_mul, taylor_C, taylor_X, mul_add, ← map_mul]
    exact add_mem intx (int (h _ ha))

lemma integral_entry (h : ∀ a ∈ S, IsIntegral ℤ ((D:qbar) * a))
    {a : qbar} (ha : a ∈ S) (L r : ℕ) :
    IsIntegral ℤ ((sumIDeriv (auxPoly S D L r)).eval a / L !) := by
  by_cases hz : auxPoly S D L r = 0
  · rw [hz, map_zero, eval_zero, zero_div]
    exact isIntegral_zero
  rw [sumIDeriv_apply, eval_finsetSum, Finset.sum_div]
  apply IsIntegral.sum
  intro n _
  rcases lt_or_ge n L with hn|hn
  · have hmul : L ≤ rootMultiplicity a (auxPoly S D L r) :=
      (le_rootMultiplicity_iff hz).mpr (dvd_mul_of_dvd_left (basePoly_dvd ha) _)
    have := isRoot_iterate_derivative_of_lt_rootMultiplicity (hn.trans_le hmul)
    unfold IsRoot at this
    rw [this, zero_div]
    exact isIntegral_zero
  · obtain ⟨m,hm⟩ := Nat.factorial_dvd_factorial hn
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, ← taylor_coeff,
      nsmul_eq_mul, hm, Nat.cast_mul, mul_assoc, mul_div_cancel_left₀ _
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L))]
    exact (isIntegral_natCast _).mul (integral_coeff h ha L r n)

lemma norm_at_zero {P : ℂ[X]} {R H : ℝ} (hr : 1 ≤ R)
    (hp : ∀ z : ℂ, ‖z‖ ≤ R → ‖P.eval z‖ ≤ H)
    {M : ℕ} (hM : P.natDegree < M) :
    ‖(sumIDeriv P).eval 0‖ ≤ M * ((M:ℝ)^M * H) := by
  rw [sumIDeriv_apply_of_lt hM, eval_finsetSum]
  apply le_trans (norm_sum_le_of_le _ (n := fun _ => (M:ℝ)^M * H) _) (by simp)
  intro n hn
  have e (k : ℕ) : iteratedDeriv k (fun z => P.eval z) =
      fun z => (derivative^[k] P).eval z := by
    induction k with
    | zero => rw [iteratedDeriv_zero, Function.iterate_zero_apply]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      funext z
      exact (Polynomial.hasDerivAt _ _).deriv
  rw [← congrFun (e n)]
  apply (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n one_pos
    (f := fun z => P.eval z) P.differentiable.diffContOnCl
    (fun z hz => hp z ((show ‖z‖ = 1 from by simpa using hz).le.trans hr))).trans
  rw [one_pow, div_one]
  exact mul_le_mul_of_nonneg_right (by
    exact_mod_cast (Nat.factorial_le (mem_range.mp hn).le).trans (Nat.factorial_le_pow M))
    ((norm_nonneg _).trans (hp 0 (by rw [norm_zero]; exact zero_le_one.trans hr)))

lemma err_at {P : ℂ[X]} {R H : ℝ}
    (hp : ∀ z : ℂ, ‖z‖ ≤ R → ‖P.eval z‖ ≤ H)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(sumIDeriv P).eval z - Complex.exp z * (sumIDeriv P).eval 0‖ ≤
      Real.exp R * R * (Real.exp R * H) := by
  have e : Complex.exp z * (sumIDeriv P).eval 0 - (sumIDeriv P).eval z =
      Complex.exp z * z *
        ∫ x in 0..1, Complex.exp (-(x • z)) * P.eval (x • z) := by
    rw [mul_assoc, _root_.LindemannWeierstrass.integral_exp_mul_eval,
      mul_add, mul_neg, ← mul_assoc, ← Complex.exp_add]
    simp [sub_eq_add_neg, add_comm]
  rw [norm_sub_rev, e, norm_mul, norm_mul, Complex.norm_exp]
  have : 0 ≤ R := (norm_nonneg _).trans hz
  gcongr
  · exact (Complex.re_le_norm _).trans hz
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp R * H) _) (by simp)
  intro x hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  have h : ‖x • z‖ ≤ R := by
    rw [norm_smul, Real.norm_of_nonneg hx.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans hz
  rw [norm_mul, Complex.norm_exp]
  gcongr
  · exact (Complex.re_le_norm _).trans (by rwa [norm_neg])
  · exact hp _ h

/-- Combined size bound for the weighted sum of approximants. -/
def cost (j M : ℕ) (H R T tiny : ℝ) : ℝ :=
  tiny * (M * ((M:ℝ)^M * H)) +
    j * (T * (Real.exp R * R * (Real.exp R * H)))

lemma weighted {P : ℂ[X]} {R H T tiny : ℝ} (hr : 1 ≤ R)
    (hp : ∀ z : ℂ, ‖z‖ ≤ R → ‖P.eval z‖ ≤ H)
    {M : ℕ} (hM : P.natDegree < M) {z t : J → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ R) (ht : ∀ j, ‖t j‖ ≤ T)
    (bad : ‖∑ j, t j * Complex.exp (z j)‖ ≤ tiny) :
    ‖∑ j, t j * (sumIDeriv P).eval (z j)‖ ≤ cost (Fintype.card J) M H R T tiny := by
  apply le_trans (norm_le_insert' _ ((∑ j, t j * Complex.exp (z j)) * (sumIDeriv P).eval 0))
  apply add_le_add
  · rw [norm_mul]
    exact mul_le_mul bad (norm_at_zero hr hp hM) (norm_nonneg _) ((norm_nonneg _).trans bad)
  · rw [Finset.sum_mul, ← sum_sub_distrib, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [mul_assoc, ← mul_sub, norm_mul]
    exact mul_le_mul (ht j) (err_at hp (hz j)) (norm_nonneg _) ((norm_nonneg _).trans (ht j))

lemma auxPoly_norm {R : ℝ} (hr : 1 ≤ R) (hd : 0 < D)
    (f : qbar →+* ℂ) (h : ∀ a ∈ S, ‖f a‖ ≤ R)
    {r M : ℕ} (hm : S.card * L + r ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖((auxPoly S D L r).map f).eval z‖ ≤ (D * (2*R)) ^ M := by
  apply le_trans _ (pow_le_pow_right₀ (by
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd)
      (by linarith)) hm)
  rw [pow_add, mul_comm S.card, pow_mul, ← prod_const]
  unfold auxPoly basePoly
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, map_C,
    Polynomial.map_sub, map_X, eval_mul, eval_prod, eval_pow, eval_C, eval_sub, eval_X,
    norm_mul, norm_prod, norm_pow]
  simp only [map_natCast, Complex.norm_natCast]
  gcongr with a ha
  · exact (norm_sub_le _ _).trans (by linarith [h a ha])
  · linarith

lemma auxPoly_degree (r : ℕ) :
    (auxPoly S D L r).natDegree ≤ S.card * L + r := by
  apply natDegree_mul_le.trans
  apply add_le_add basePoly_degree
  rw [natDegree_pow]
  refine (Nat.mul_le_mul_left r (natDegree_C_mul_le _ _)).trans ?_
  rw [natDegree_X, mul_one]

def Small (j D L : ℕ) (R T tiny : ℝ) : Prop :=
  let M := (j+1)*(L+1)
  cost j M ((D * (2*R))^M) R T tiny < L !

/-- All-conjugates lower bound. -/
lemma absurd_small {R T tiny : ℝ} (hr : 1 ≤ R) (hd : 0 < D)
    (small : Small (Fintype.card J) D L R T tiny)
    (μ t : J → qbar)
    (uniq : ∃ j, t j ≠ 0 ∧ ∀ k, t k ≠ 0 → μ k = μ j → k = j)
    (intμ : ∀ j, IsIntegral ℤ ((D:qbar) * μ j))
    (intt : ∀ j, IsIntegral ℤ (t j))
    (refμ : ∀ σ : GQ, ∀ j, ‖σ (μ j)‖ ≤ R)
    (reft : ∀ σ : GQ, ∀ j, ‖σ (t j)‖ ≤ T)
    (bad : ∀ σ : GQ, ‖∑ j, (σ (t j) : ℂ) * Complex.exp (σ (μ j))‖ ≤ tiny) :
    False := by
  classical
  let S := univ.image μ
  have mem j : μ j ∈ S := mem_image_of_mem _ (mem_univ j)
  have hs : S.card ≤ Fintype.card J := card_image_le.trans card_univ.le
  obtain ⟨r,hrr,ne⟩ := nonvanish mem uniq hd L
  apply div_ne_zero ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L))
  apply Shared.zero_of_conjugates_small
  · rw [Finset.sum_div]
    apply IsIntegral.sum
    intro j _
    rw [mul_div_assoc]
    apply (intt j).mul
    refine integral_entry ?_ (mem j) _ _
    simpa [S] using intμ
  intro σ
  let f := qbar.val.toRingHom.comp σ.toAlgHom.toRingHom
  have hm : S.card * L + r < (Fintype.card J + 1) * (L+1) := by
    rw [mul_add, mul_one]
    exact add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ_of_le hs))
      (hrr.trans_le (Nat.le_succ_of_le hs))
  change ‖f _‖ < 1
  rw [map_div₀, map_natCast, norm_div, Complex.norm_natCast, div_lt_one
    (Nat.cast_pos.mpr (Nat.factorial_pos L)), map_sum]
  simp_rw [map_mul, ← eval_map_apply, ← sumIDeriv_map]
  refine lt_of_le_of_lt (weighted hr (auxPoly_norm hr hd f ?_ hm.le)
    (lt_of_le_of_lt (natDegree_map_le.trans (auxPoly_degree r)) hm)
    (refμ σ) (reft σ) (bad σ)) small
  intro a ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  exact refμ σ j

end OAI.NumberTheory.Transcendence.Exponential.ME.LW
/- # Lindemann–Weierstrass

A fixed-exponent lower bound for linear forms in exponentials with
coefficients of bounded degree, exponential in their log height.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Finset Filter

/-- Quantitative version. -/
def LWSeparation : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → qbar), Function.Injective a → ∀ d : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 ≤ h → ∀ c : I → qbar,
      (∀ i, (minpoly ℚ (c i)).natDegree ≤ d) →
      (∀ i, Arith.height (c i) ≤ h) →
      (∃ i, c i ≠ 0) →
      Real.exp (-C * (1 + h)) ≤ ‖∑ i, (c i : ℂ) * Complex.exp (a i)‖

namespace LW

variable {I : Type} [Fintype I] {K : ℕ}

def node (g : Fin K → GQ) (a : I → qbar) (j : Fin K → I) : qbar :=
  ∑ l, g l (a (j l))

def weight (g : Fin K → GQ) (c : I → qbar) (j : Fin K → I) : qbar :=
  ∏ l, g l (c (j l))

def form (a c : I → qbar) (σ : GQ) : ℂ :=
  ∑ i, (σ (c i) : ℂ) * Complex.exp (σ (a i))

lemma expand (g : Fin K → GQ) (a c : I → qbar) (σ : GQ) :
    form (node g a) (weight g c) σ = ∏ l, form a c (σ * g l) := by
  unfold form
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [weight, node, map_prod, map_sum, IntermediateField.coe_sum,
    IntermediateField.coe_prod, Complex.exp_sum, prod_mul_distrib]
  rfl

lemma unique (g : Fin K → GQ) {a c : I → qbar} (ha : Function.Injective a)
    (hc : ∃ i, c i ≠ 0) :
    ∃ j, weight g c j ≠ 0 ∧
      ∀ k, weight g c k ≠ 0 → node g a k = node g a j → k = j := by
  classical
  let S := univ.filter fun i => c i ≠ 0
  have hs : S.Nonempty := by simpa [S, Finset.Nonempty]
  have wt j : weight g c j ≠ 0 ↔ ∀ l, j l ∈ S := by
    simp [weight, prod_ne_zero_iff, S]
  let f : qbar →+ Lex (ℝ × ℝ) :=
    { toFun := fun z => toLex ((z:ℂ).re, (z:ℂ).im)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Complex.ext (congrArg (Prod.fst ∘ ofLex) h)
      (congrArg (Prod.snd ∘ ofLex) h))
  choose j hj best using fun l => exists_max_image S (fun i => f (g l (a i))) hs
  refine ⟨j, (wt j).mpr hj, fun k hk e => ?_⟩
  replace e := congrArg f e
  rw [node, node, map_sum, map_sum, sum_eq_sum_iff_of_le
    (fun l _ => best l _ ((wt k).mp hk l))] at e
  exact funext fun l => ha ((g l).injective (inj (e l (mem_univ _))))

def crude (i : ℕ) (B T : ℝ) : ℝ := 1 + i * (T * Real.exp B)

lemma symm_bound (g : Fin K → GQ) {a c : I → qbar} {B T ε : ℝ} {D L : ℕ}
    (hb : 1 ≤ B) (ht : 0 ≤ T) (hd : 0 < D)
    (ha : Function.Injective a)
    (inta : ∀ i, IsIntegral ℤ ((D:qbar) * a i))
    (refa : ∀ i, ∀ σ : GQ, ‖σ (a i)‖ ≤ B)
    (intc : ∀ i, IsIntegral ℤ (c i))
    (refc : ∀ i, ∀ σ : GQ, ‖σ (c i)‖ ≤ T)
    (hc : ∃ i, c i ≠ 0)
    (hit : ∀ σ : GQ, ∃ l, ‖form a c (σ * g l)‖ ≤ ε)
    (small : Small ((Fintype.card I)^K) D L (1 + K*B) (T^K)
      (ε * (crude (Fintype.card I) B T)^K)) :
    False := by
  have card : Fintype.card (Fin K → I) = (Fintype.card I)^K := by
    simp
  apply absurd_small (le_add_of_nonneg_right (by positivity)) hd (card.symm ▸ small)
    (node g a) (weight g c) (unique g ha hc)
  · intro j
    rw [node, Finset.mul_sum]
    apply IsIntegral.sum
    intro l _
    exact (by simpa only [map_mul, map_natCast] using (inta (j l)).map (g l))
  · intro j
    exact IsIntegral.prod _ fun l _ => (intc _).map (g l)
  · intro σ j
    rw [node, map_sum]
    apply le_trans (norm_sum_le_of_le _ (n := fun _ => B) _)
    · simp
    · exact fun l _ => refa _ (σ * g l)
  · intro σ j
    rw [weight, map_prod, norm_prod]
    apply le_trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun l _ => refc (j l) (σ * g l)))
    simp
  · intro σ
    change ‖form _ _ _‖ ≤ _
    obtain ⟨l,hl⟩ := hit σ
    rw [expand, norm_prod, ← mul_prod_erase _ _ (mem_univ l)]
    refine mul_le_mul hl ?_ (by positivity) ((norm_nonneg _).trans hl)
    apply le_trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (g := fun _ => crude (Fintype.card I) B T) _)
    · rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (Nat.sub_le _ _)
    · intro k _
      unfold form crude
      apply le_trans (norm_sum_le_of_le _ (n := fun _ => T * Real.exp B) _)
      · simp
      · intro i _
        rw [norm_mul, Complex.norm_exp]
        exact mul_le_mul (refc i _) (Real.exp_le_exp.mpr
          ((Complex.re_le_norm _).trans (refa i _))) (Real.exp_pos _).le ht

lemma joint_den {d : ℕ} {A : ℝ} {a : I → qbar} (h : ∀ i, HouseDen (a i) d A) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) ≤ A^(Fintype.card I) ∧ ∀ i, IsIntegral ℤ ((D:qbar) * a i) := by
  choose m hm hm' hi using fun i => (h i).den
  refine ⟨∏ i, m i, prod_pos (fun i _ => hm i), ?_, fun i => ?_⟩
  · rw [Nat.cast_prod]
    simpa using Finset.prod_le_prod (fun i _ => by positivity) (fun i (_ : i ∈ univ) => hm' i)
  · obtain ⟨n,e⟩ := dvd_prod_of_mem m (mem_univ i)
    rw [e, mul_comm (m i), Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul (hi i)

/-- Package the numerical inequality for general coefficient bound A. -/
def Inequality (i K D L : ℕ) (B A ε : ℝ) : Prop :=
  Small (i^K) D L (1 + K*B) ((A^i * A)^K)
    (A^i * ε * (crude i B (A^i * A))^K)

lemma fixed_bound {a c : I → qbar} {d D L : ℕ} {B A ε : ℝ}
    (hb : 1 ≤ B) (hd : 0 < D)
    (ha : Function.Injective a)
    (ba : ∀ i, HouseDen (a i) d B)
    (inta : ∀ i, IsIntegral ℤ ((D:qbar) * a i))
    (bc : ∀ i, HouseDen (c i) d A)
    (hc : ∃ i, c i ≠ 0)
    (small : Inequality (Fintype.card I)
      (d^(Fintype.card (I ⊕ I))) D L B A ε) :
    ε ≤ ‖∑ i, (c i : ℂ) * Complex.exp (a i)‖ := by
  obtain ⟨g,hg⟩ := Shared.exists_galois_list (Sum.elim a c)
    (d^(Fintype.card (I ⊕ I))) (by
      rw [← card_univ, ← prod_const]
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      rintro (i|i) _
      · exact (ba i).degree
      · exact (bc i).degree)
  obtain ⟨m,hm,bm,int⟩ := joint_den bc
  obtain ⟨i,hi⟩ := hc
  have : 1 ≤ A := (bc i).one_le
  by_contra! bad
  refine symm_bound g hb ?_ hd ha inta (fun i => (ba i).house)
    (c := fun i => m * c i) int ?_ ?_ ?_ small
  · positivity
  · intro j σ
    rw [map_mul, map_natCast, norm_mul, Param.norm_qbar_natCast]
    exact mul_le_mul bm ((bc j).house σ) (norm_nonneg _) (by positivity)
  · exact ⟨i, mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hi⟩
  · intro σ
    obtain ⟨l,hl⟩ := hg σ.symm
    refine ⟨l, ?_⟩
    have fix j : (σ * g l) (Sum.elim a c j) = Sum.elim a c j :=
      (congrArg σ (hl j).symm).trans (σ.apply_symm_apply _)
    have fixa j : (σ * g l) (a j) = a j := fix (.inl j)
    have fixc j : (σ * g l) (c j) = c j := fix (.inr j)
    simp only [form, fixa, map_mul, map_natCast, fixc, IntermediateField.coe_mul,
      show ((m:qbar):ℂ) = m from map_natCast qbar.val _, mul_assoc,
      ← Finset.mul_sum, norm_mul, Complex.norm_natCast]
    exact mul_le_mul bm bad.le (norm_nonneg _) (by positivity)

lemma finite_bounds (a : I → qbar) :
    ∃ d : ℕ, ∃ H : ℝ, 0 ≤ H ∧
      (∀ i, (minpoly ℚ (a i)).natDegree ≤ d) ∧ (∀ i, Arith.height (a i) ≤ H) := by
  obtain ⟨d,hd⟩ := (Set.finite_range fun i => (minpoly ℚ (a i)).natDegree).bddAbove
  obtain ⟨H,hH⟩ := (Set.finite_range fun i => Arith.height (a i)).bddAbove
  exact ⟨d, max H 0, le_max_right .., fun i => hd (Set.mem_range_self i),
    fun i => le_max_of_le_left (hH (Set.mem_range_self i))⟩

end LW

def LWEstimates : Prop :=
  ∀ i K D d : ℕ, 0 < i → 0 < K → 0 < D → 0 < d → ∀ B : ℝ, 1 ≤ B →
    ∀ᶠ p : Param in large, LW.Inequality i K D p.L B
      (Real.exp ((d+1 : ℝ) * p.budget)) p.precision

theorem LWSeparation.assemblyStep (height : HeightInput) (est : LWEstimates) :
    LWSeparation := by
  intro I _ a ha n
  cases isEmpty_or_nonempty I with
  | inl _ => exact ⟨1, one_pos, fun _ _ _ _ _ ⟨i,_⟩ => isEmptyElim i⟩
  | inr _ =>
    obtain ⟨d', H, hH, deg, lev⟩ := LW.finite_bounds a
    let d := d' + n + 1
    have hd : 0 < d := Nat.succ_pos _
    let B := Real.exp ((d+1 : ℝ) * H)
    have hb : 1 ≤ B := Real.one_le_exp_iff.mpr (by positivity)
    have ba i : HouseDen (a i) d B := height.bound _ _ ((deg i).trans (by omega)) _ (lev i)
    obtain ⟨D,hD,_,int⟩ := LW.joint_den ba
    obtain ⟨C,hC,h⟩ := Param.select
      (est (Fintype.card I) (d^(Fintype.card (I ⊕ I))) D d Fintype.card_pos
        (pow_pos hd _) hD hd B hb) 1
    refine ⟨C, hC, fun h' hh c hdeg hlev hc => ?_⟩
    obtain ⟨p, small, lev', le⟩ := h h' hh
    rw [mul_one] at le
    exact le.trans (LW.fixed_bound hb hD ha ba int (fun i =>
      height.bound _ _ ((hdeg i).trans (by omega)) _ ((hlev i).trans lev')) hc small)

theorem LindemannWeierstrass.assemblyStep (sep : LWSeparation) :
    LindemannWeierstrass := by
  apply linearIndependent_iff'.mpr
  intro s g h i hi
  by_contra ne
  obtain ⟨d,H,hH,deg,lev⟩ := LW.finite_bounds (fun j : s => g j)
  obtain ⟨C,_,bound⟩ := sep s Subtype.val Subtype.val_injective d
  have le := bound H hH _ deg lev ⟨⟨i,hi⟩,ne⟩
  rw [← s.sum_attach] at h
  change _ ≤ ‖∑ j ∈ s.attach, g j • Complex.exp (j : qbar)‖ at le
  rw [h, norm_zero] at le
  exact (Real.exp_pos _).not_ge le

theorem ExpSeparation.assemblyStep (height : HeightInput) (sep : LWSeparation) :
    ExpSeparation := by
  intro α hα d
  let a : Bool → qbar := fun b => cond b α 0
  obtain ⟨C,hC,bound⟩ := sep Bool a
    (by rintro (_|_) (_|_) <;> simp [a,hα,Ne.symm hα])
    (max d (minpoly ℚ (-1:qbar)).natDegree)
  have hn := height.nonneg (-1)
  refine ⟨C * (1 + Arith.height (-1:qbar)), by positivity, fun κ hκ => ?_⟩
  have hk := height.nonneg κ
  have le := bound (Arith.height (-1:qbar) + Arith.height κ) (by positivity)
    (fun b => cond b (-1) κ)
    (by rintro (_|_); exact le_max_of_le_left hκ; exact le_max_right ..)
    (by rintro (_|_) <;> simp [hk])
    ⟨true, by simp⟩
  refine le_trans ?_ (le.trans ?_)
  · apply Real.exp_le_exp.mpr
    linear_combination C * Arith.height κ * hn
  · rw [norm_sub_rev]
    simp [a, sub_eq_add_neg, add_comm]

end OAI.NumberTheory.Transcendence.Exponential.ME
end


-- === OAI.NumberTheory.Transcendence.Exponential.ME.Estimates (scl-free) ===
section
namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param

private lemma iterated {P : Param → Prop}
    (h : ∀ᶠ z : ℕ in atTop, ∀ᶠ m : ℕ in atTop, P (z, m)) :
    ∀ᶠ p in large, P p := h

private lemma ev_nat (N : ℕ) : ∀ᶠ n : ℕ in atTop, N ≤ n := eventually_ge_atTop N

private lemma ev_real_ge (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (Nat.ceil C)] with n hn
  exact (Nat.le_ceil C).trans (Nat.cast_le.mpr hn)

private lemma k_cast (z m : ℕ) : (Param.k (z, m) : ℝ) = (m : ℝ) * (2 : ℝ) ^ m := by
  dsimp [k, L]; push_cast; rfl

private lemma L_cast (z m : ℕ) : (Param.L (z, m) : ℝ) = (2 : ℝ) ^ m := by
  dsimp [L]; push_cast; rfl

private lemma ev_const_mul_L_le_k (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, C * (2 : ℝ) ^ m ≤ ε * ((m : ℝ) * (2 : ℝ) ^ m) := by
  filter_upwards [ev_real_ge (C / ε)] with m hm
  have h1 : C ≤ ε * (m : ℝ) := (div_le_iff₀' hε).mp hm
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

private lemma ev_pow_L_le_exp_k (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, B ^ (2 ^ m : ℕ) ≤ Real.exp (ε * ((m : ℝ) * (2 : ℝ) ^ m)) := by
  filter_upwards [ev_const_mul_L_le_k (Real.log B) ε hε] with m hm
  conv_lhs => rw [← Real.exp_log hB]
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  rw [mul_comm]
  exact hm

private lemma ev_mul_k_le_exp_k (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, A * ((m : ℝ) * (2 : ℝ) ^ m) ≤ Real.exp (ε * ((m : ℝ) * (2 : ℝ) ^ m)) := by
  filter_upwards [ev_real_ge (2 * max A 0 / ε ^ 2), ev_nat 1] with m hm hm1
  have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hk_ge_m : (m : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ m := le_mul_of_one_le_right hm0 h2m
  have hk_ge : 2 * max A 0 / ε ^ 2 ≤ (m : ℝ) * (2 : ℝ) ^ m := hm.trans hk_ge_m
  have h1 : 2 * max A 0 ≤ ((m : ℝ) * (2 : ℝ) ^ m) * ε ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hε)).mp hk_ge
  have hk0 : (0 : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ m := by positivity
  have hA : A * ((m : ℝ) * (2 : ℝ) ^ m) ≤ (ε * ((m : ℝ) * (2 : ℝ) ^ m)) ^ 2 / 2 := by
    have hA0 : A ≤ max A 0 := le_max_left _ _
    have h2 : 2 * A ≤ ((m : ℝ) * (2 : ℝ) ^ m) * ε ^ 2 := by linarith
    have h3 : (2 * A) * ((m : ℝ) * (2 : ℝ) ^ m) ≤
        (((m : ℝ) * (2 : ℝ) ^ m) * ε ^ 2) * ((m : ℝ) * (2 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_right h2 hk0
    linarith
  have hsq : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 ≤ Real.exp t := by
    intro t ht
    have h1' := Real.sum_le_exp_of_nonneg ht 3
    simp [Finset.sum_range_succ, Nat.factorial] at h1'
    linarith
  exact hA.trans (hsq _ (by positivity))

private lemma ev_const_le_exp_k (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, C ≤ Real.exp (ε * ((m : ℝ) * (2 : ℝ) ^ m)) := by
  filter_upwards [ev_real_ge (C / ε), ev_nat 1] with m hm hm1
  have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hk_ge_m : (m : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ m := le_mul_of_one_le_right hm0 h2m
  have h1 : C ≤ ε * (m : ℝ) := (div_le_iff₀' hε).mp hm
  have h2 : C ≤ ε * ((m : ℝ) * (2 : ℝ) ^ m) :=
    h1.trans (mul_le_mul_of_nonneg_left hk_ge_m hε.le)
  exact h2.trans (le_trans (by linarith) (Real.add_one_le_exp _))

private lemma L_pow_L_eq (m : ℕ) :
    ((2 : ℝ) ^ m) ^ (2 ^ m : ℕ) = Real.exp (Real.log 2 * ((m : ℝ) * (2 : ℝ) ^ m)) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [← pow_mul]
  conv_lhs => rw [← Real.exp_log h2]
  rw [← Real.exp_nat_mul]
  congr 1; push_cast; ring

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h2 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have h3 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)).mpr h1

private lemma ev_const_mul_log_le_pow (C A : ℝ) (N : ℕ) (hA : 0 < A) (n : ℕ) (hn : 0 < n) :
    ∀ᶠ z : ℕ in atTop, C * Real.log (A * (z : ℝ) ^ N) ≤ (z : ℝ) ^ n := by
  let s : ℝ := (n : ℝ)
  have hs : 0 < s := by dsimp [s]; exact_mod_cast hn
  have hlo : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (s / 2)) :=
    isLittleO_log_rpow_atTop (by positivity)
  have h1 : ∀ᶠ z : ℕ in atTop, Real.log (z : ℝ) ≤ (z : ℝ) ^ (s / 2) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (hlo.bound (by norm_num : (0 : ℝ) < 1)),
      ev_nat 1] with z hz hz1
    have hz0 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    have hlog0 : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg hz0
    have hrp0 : 0 ≤ (z : ℝ) ^ (s / 2) := by positivity
    simpa [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg hrp0] using hz
  have h2 : ∀ᶠ z : ℕ in atTop, (|C| * |Real.log A| + |C| * (N : ℝ) + 1) ≤ (z : ℝ) ^ (s / 2) := by
    have ht : Tendsto (fun z : ℕ => (z : ℝ) ^ (s / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_ge_atTop _)
  filter_upwards [h1, h2, ev_nat 2] with z hz1 hz2 hzge
  have hzpos : (0 : ℝ) < (z : ℝ) := by positivity
  have hlog : Real.log (A * (z : ℝ) ^ N) = Real.log A + (N : ℝ) * Real.log (z : ℝ) := by
    rw [Real.log_mul hA.ne' (pow_pos hzpos N).ne', Real.log_pow]
  have hrp1 : (1 : ℝ) ≤ (z : ℝ) ^ (s / 2) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ z)) (by positivity)
  have hmul : (z : ℝ) ^ (s / 2) * (z : ℝ) ^ (s / 2) = (z : ℝ) ^ s := by
    rw [← Real.rpow_add hzpos]; ring_nf
  have hle1 : C * Real.log (A * (z : ℝ) ^ N) ≤ |C| * |Real.log A| + |C| * (N : ℝ) * Real.log (z : ℝ) := by
    rw [hlog, mul_add]
    have h1' : C * Real.log A ≤ |C| * |Real.log A| := by rw [← abs_mul]; exact le_abs_self _
    have h2' : C * ((N : ℝ) * Real.log (z : ℝ)) ≤ |C| * (N : ℝ) * Real.log (z : ℝ) := by
      have hln : 0 ≤ (N : ℝ) * Real.log (z : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z)))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg _))
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z)))
    linarith
  have hle2 : |C| * |Real.log A| + |C| * (N : ℝ) * Real.log (z : ℝ) ≤
      (|C| * |Real.log A| + |C| * (N : ℝ) + 1) * (z : ℝ) ^ (s / 2) := by
    have ha : |C| * |Real.log A| ≤ |C| * |Real.log A| * (z : ℝ) ^ (s / 2) :=
      le_mul_of_one_le_right (by positivity) hrp1
    have hb : |C| * (N : ℝ) * Real.log (z : ℝ) ≤ |C| * (N : ℝ) * (z : ℝ) ^ (s / 2) :=
      mul_le_mul_of_nonneg_left hz1 (by positivity)
    linarith
  calc C * Real.log (A * (z : ℝ) ^ N)
      ≤ (|C| * |Real.log A| + |C| * (N : ℝ) + 1) * (z : ℝ) ^ (s / 2) := hle1.trans hle2
    _ ≤ (z : ℝ) ^ (s / 2) * (z : ℝ) ^ (s / 2) := by gcongr
    _ = (z : ℝ) ^ s := hmul
    _ = (z : ℝ) ^ n := Real.rpow_natCast (z : ℝ) n

private lemma size_pos' (p : Param) : 0 < p.size := Real.exp_pos _
private lemma testSize_pos' (p : Param) : 0 < p.testSize := Real.exp_pos _
private lemma goal_pos' (p : Param) : 0 < p.goal := Real.exp_pos _
private lemma precision_pos' (p : Param) : 0 < p.precision := Real.exp_pos _

theorem ArcEstimates.assemblyStep : ArcEstimates := by
  apply iterated
  have hlog1 := ev_const_mul_log_le_pow 12 (10 ^ 6) 560 (by norm_num) 2 (by norm_num)
  have hlog2 := ev_const_mul_log_le_pow 12 20 40 (by norm_num) 42 (by norm_num)
  filter_upwards [hlog1, hlog2, ev_nat 2000] with z h1 h2 hz
  have hzpos : (0 : ℝ) < (z : ℝ) := by positivity
  have hz_ge : (2000 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hsqrt_ge : (40 : ℝ) ≤ Real.sqrt (z : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hzpos.le]; linarith
  have hC_pos : (0 : ℝ) < 10 ^ 6 * (z : ℝ) ^ 560 := by positivity
  let A_z : ℝ := (z : ℝ) ^ 106 * (10 ^ 6 * (z : ℝ) ^ 560) ^ (8 * z ^ 53)
  filter_upwards [ev_mul_k_le_exp_k A_z 1 (by norm_num), ev_nat 1] with m hm hm1
  let p : Param := (z, m)
  have hk_eq : (p.k : ℝ) = (m : ℝ) * (2 : ℝ) ^ m := k_cast z m
  have hkpos : (0 : ℝ) < (p.k : ℝ) := by rw [hk_eq]; positivity
  have hy_eq : p.y = ((z : ℝ) ^ 40)⁻¹ := by dsimp only [p, y, depth]; push_cast; rfl
  refine ⟨Real.sqrt z * (z : ℝ) ^ 2 * p.k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hy_eq]; positivity
  · rw [hy_eq, inv_le_comm₀ (by positivity) (by norm_num)]
    have h8 : (1 / 8 : ℝ)⁻¹ ≤ (2 : ℝ) ^ 40 := by
      calc (1 / 8 : ℝ)⁻¹ = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ 40 := pow_le_pow_right₀ (by norm_num) (by omega)
    exact h8.trans (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ (z : ℝ)) 40)
  · positivity
  · dsimp only [p, depth]; rw [hy_eq]; push_cast; rw [hk_eq]
    have hsimp : ((z : ℝ) ^ 40) ^ 2 * ((m : ℝ) * (2 : ℝ) ^ m) * (((z : ℝ) ^ 40)⁻¹) ^ 2 =
        (m : ℝ) * (2 : ℝ) ^ m := by field_simp
    rw [hsimp]
    have hge1 : (1 : ℝ) ≤ Real.sqrt z * (z : ℝ) ^ 2 := by
      have h1' : (1 : ℝ) ≤ (z : ℝ) ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    exact le_mul_of_one_le_left (by positivity) hge1
  · -- outer
    have hbase : (10 ^ 6 : ℝ) / (p.y ^ 2) ^ 7 = 10 ^ 6 * (z : ℝ) ^ 560 := by
      rw [hy_eq]; field_simp
    dsimp only [p, d, total]
    rw [hbase, pow_add]
    have hpow : (10 ^ 6 * (z : ℝ) ^ 560) ^ (12 * p.k) =
        Real.exp (12 * Real.log (10 ^ 6 * (z : ℝ) ^ 560) * (p.k : ℝ)) := by
      conv_lhs => rw [← Real.exp_log hC_pos]
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    change ((z ^ 53 : ℕ) : ℝ) * (((z ^ 53 : ℕ) : ℝ) * (p.k : ℝ)) *
      (Real.exp ((z : ℝ) ^ 2 * (p.k : ℝ)) *
        ((10 ^ 6 * (z : ℝ) ^ 560) ^ (12 * p.k) * (10 ^ 6 * (z : ℝ) ^ 560) ^ (8 * z ^ 53))) ≤
      Real.exp (Real.sqrt z * (z : ℝ) ^ 2 * (p.k : ℝ))
    rw [hpow]
    have hrearr :
        ((z ^ 53 : ℕ) : ℝ) * (((z ^ 53 : ℕ) : ℝ) * (p.k : ℝ)) *
          (Real.exp ((z : ℝ) ^ 2 * (p.k : ℝ)) *
            (Real.exp (12 * Real.log (10 ^ 6 * (z : ℝ) ^ 560) * (p.k : ℝ)) *
              (10 ^ 6 * (z : ℝ) ^ 560) ^ (8 * z ^ 53))) =
        (A_z * (p.k : ℝ)) *
          Real.exp (((z : ℝ) ^ 2 + 12 * Real.log (10 ^ 6 * (z : ℝ) ^ 560)) * (p.k : ℝ)) := by
      dsimp only [A_z]; rw [add_mul, Real.exp_add]; push_cast; ring
    rw [hrearr]
    have hm' : A_z * (p.k : ℝ) ≤ Real.exp (1 * (p.k : ℝ)) := by rw [hk_eq]; exact hm
    calc (A_z * (p.k : ℝ)) *
            Real.exp (((z : ℝ) ^ 2 + 12 * Real.log (10 ^ 6 * (z : ℝ) ^ 560)) * (p.k : ℝ))
        ≤ Real.exp (1 * (p.k : ℝ)) *
            Real.exp (((z : ℝ) ^ 2 + 12 * Real.log (10 ^ 6 * (z : ℝ) ^ 560)) * (p.k : ℝ)) := by gcongr
      _ = Real.exp ((1 + (z : ℝ) ^ 2 + 12 * Real.log (10 ^ 6 * (z : ℝ) ^ 560)) * (p.k : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (Real.sqrt z * (z : ℝ) ^ 2 * (p.k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hz2 : (1 : ℝ) ≤ (z : ℝ) ^ 2 := one_le_pow₀ (by linarith)
          have hcoef : 1 + (z : ℝ) ^ 2 + 12 * Real.log (10 ^ 6 * (z : ℝ) ^ 560) ≤ Real.sqrt z * (z : ℝ) ^ 2 := by
            have h3 : 3 * (z : ℝ) ^ 2 ≤ Real.sqrt z * (z : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            linarith
          exact mul_le_mul_of_nonneg_right hcoef hkpos.le
  · -- inner
    have h20 : (20 : ℝ) / p.y = 20 * (z : ℝ) ^ 40 := by rw [hy_eq]; field_simp
    have hdiv : -32 * (Real.sqrt z * (z : ℝ) ^ 2 * (p.k : ℝ)) / p.y =
        -(32 * Real.sqrt z * (z : ℝ) ^ 42) * (p.k : ℝ) := by rw [hy_eq]; field_simp
    rw [h20, hdiv]
    have h20pos : (0 : ℝ) < 20 * (z : ℝ) ^ 40 := by positivity
    conv_lhs => rw [← Real.exp_log h20pos]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hpow43 : (z : ℝ) ^ 43 = (z : ℝ) * (z : ℝ) ^ 42 := by ring
    have hsqrt_le : 40 * Real.sqrt (z : ℝ) ≤ (z : ℝ) := by
      have : Real.sqrt (z : ℝ) * Real.sqrt (z : ℝ) = (z : ℝ) := Real.mul_self_sqrt hzpos.le
      nlinarith
    have hcoef : 12 * Real.log (20 * (z : ℝ) ^ 40) - (z : ℝ) ^ 43 ≤ -(32 * Real.sqrt z * (z : ℝ) ^ 42) := by
      have hz42 : (0 : ℝ) < (z : ℝ) ^ 42 := by positivity
      have ha : 32 * Real.sqrt z * (z : ℝ) ^ 42 ≤ (4 / 5 : ℝ) * (z : ℝ) ^ 43 := by
        rw [hpow43]
        have : 32 * Real.sqrt (z : ℝ) ≤ (4 / 5 : ℝ) * (z : ℝ) := by linarith
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right this hz42.le
      have hb : (z : ℝ) ^ 42 ≤ (1 / 5 : ℝ) * (z : ℝ) ^ 43 := by
        rw [hpow43]
        have : (1 : ℝ) ≤ (1 / 5 : ℝ) * (z : ℝ) := by linarith
        simpa [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right this hz42.le
      linarith
    have heq : (↑(12 * p.k) : ℝ) * Real.log (20 * (z : ℝ) ^ 40) + -((z : ℝ) ^ 43 * (p.k : ℝ)) =
        (12 * Real.log (20 * (z : ℝ) ^ 40) - (z : ℝ) ^ 43) * (p.k : ℝ) := by push_cast; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hcoef hkpos.le

private lemma ev_outer_le_size (V : ℕ → ℝ) (hv : ∀ z, 1 ≤ V z) :
    ∀ᶠ z : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      0 < Param.outer (z, m) (V z) ∧ Param.outer (z, m) (V z) ≤ Param.size (z, m) := by
  filter_upwards [ev_nat 500] with z hz
  have hz_ge : (500 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hVz : 1 ≤ V z := hv z
  let B0 : ℝ := 10 ^ 6 / (1 - 1 / 2 : ℝ) ^ 7
  have hB0_pos : 0 < B0 := by dsimp [B0]; norm_num
  have hB0_le : B0 ≤ Real.exp 27 := by
    have : B0 = 128 * 10 ^ 6 := by dsimp [B0]; norm_num
    rw [this]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (128 * 10 ^ 6 : ℝ) ≤ (2 : ℝ) ^ 27 := by norm_num
      _ ≤ (Real.exp 1) ^ 27 := pow_le_pow_left₀ (by norm_num) h2e 27
      _ = Real.exp 27 := by rw [← Real.exp_nat_mul]; norm_num
  let C_z : ℝ := B0 ^ (8 * z ^ 53) * (V z) ^ (8 * z ^ 53)
  filter_upwards [ev_const_le_exp_k C_z 1 (by norm_num), ev_nat 1] with m hm hm1
  let p : Param := (z, m)
  have hk_eq : (p.k : ℝ) = (m : ℝ) * (2 : ℝ) ^ m := k_cast z m
  refine ⟨?_, ?_⟩
  · have : 0 < V z := by linarith
    dsimp [p, outer]; positivity
  dsimp only [p, outer, D, total, d, size]
  rw [pow_add]
  have h1 : B0 ^ (12 * p.k) ≤ Real.exp (324 * (p.k : ℝ)) := by
    calc B0 ^ (12 * p.k) ≤ (Real.exp 27) ^ (12 * p.k) := pow_le_pow_left₀ hB0_pos.le hB0_le _
      _ = Real.exp (324 * (p.k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hre : B0 ^ (12 * p.k) * B0 ^ (8 * z ^ 53) * V z ^ (8 * z ^ 53) =
      C_z * B0 ^ (12 * p.k) := by dsimp [C_z]; ring
  rw [hre]
  have hm' : C_z ≤ Real.exp (1 * (p.k : ℝ)) := by rw [hk_eq]; exact hm
  calc C_z * B0 ^ (12 * p.k)
      ≤ Real.exp (1 * (p.k : ℝ)) * Real.exp (324 * (p.k : ℝ)) := by gcongr
    _ = Real.exp (325 * (p.k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((z : ℝ) * (p.k : ℝ)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem counts (da dk : ℕ) (ha : 0 < da) (hk : 0 < dk) (A : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ p : Param in large, p.CountCondition da dk A (Real.exp ((dk + 1 : ℝ) * p.budget)) := by
  apply iterated
  have hV : ∀ z : ℕ, 1 ≤ (8 * (z : ℝ) ^ 53 + 1) := fun z => by
    have : (0 : ℝ) ≤ 8 * (z : ℝ) ^ 53 := by positivity
    linarith
  filter_upwards [ev_outer_le_size (fun z => 8 * (z : ℝ) ^ 53 + 1) hV,
    ev_nat (max 500 (max (401 * da * dk + 1) (16 * (dk + 1))))] with z houter hz
  have hz_ge500 : (500 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hz)
  have hz_ge_da : (401 * (da : ℝ) * (dk : ℝ) + 1 : ℝ) ≤ (z : ℝ) := by
    have h := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz
    have h' : ((401 * da * dk + 1 : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast h
    push_cast at h'; exact h'
  have hz_ge_dk : (16 * ((dk : ℝ) + 1) : ℝ) ≤ (z : ℝ) := by
    have h := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz
    have h' : ((16 * (dk + 1) : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast h
    push_cast at h'; exact h'
  have hzpos : (0 : ℝ) < (z : ℝ) := by positivity
  let B_z : ℝ := 2 * ((z : ℝ) ^ 40 + (z : ℝ) ^ 44 + 1) * (8 * (z : ℝ) ^ 53 + 1) ^ (z ^ 40 + z ^ 44) * A
  have hBz : 0 < B_z := by dsimp [B_z]; positivity
  filter_upwards [houter, ev_pow_L_le_exp_k B_z 1 hBz (by norm_num),
    ev_pow_L_le_exp_k A 1 (by linarith) (by norm_num),
    ev_mul_k_le_exp_k 1 1 (by norm_num),
    ev_mul_k_le_exp_k ((z : ℝ) ^ 106) 1 (by norm_num),
    ev_nat 2] with m hm_out hBz_m hA_m hk_m hnv_m hm2
  let p : Param := (z, m)
  let K := Real.exp ((dk + 1 : ℝ) * p.budget)
  have hk_eq : (p.k : ℝ) = (m : ℝ) * (2 : ℝ) ^ m := k_cast z m
  have hL_eq : (p.L : ℝ) = (2 : ℝ) ^ m := L_cast z m
  have hkpos : (0 : ℝ) < (p.k : ℝ) := by rw [hk_eq]; positivity
  have hk1 : (1 : ℝ) ≤ (p.k : ℝ) := by
    dsimp [p, k, L]; exact_mod_cast Nat.mul_pos (by omega) (Nat.two_pow_pos m)
  have hL_le_k : (p.L : ℝ) ≤ (p.k : ℝ) := by
    rw [hL_eq, hk_eq]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (by omega : 1 ≤ m))
  have hk_m' : (p.k : ℝ) ≤ Real.exp (1 * (p.k : ℝ)) := by rw [hk_eq]; simpa [one_mul] using hk_m
  -- 1. hjet
  have hjet_pos : 0 < p.jetBound A := by
    have : 0 < A := by linarith
    dsimp [p, jetBound, L]; positivity
  have hjet_le : p.jetBound A ≤ p.size := by
    dsimp only [p, jetBound, src, H, tests, D, total, d, depth, size]
    have h2m1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hsrc_le : (((z ^ 40 * Param.L (z, m) + z ^ 44 * Param.L (z, m) : ℕ) : ℝ) + 1) ≤
        ((z : ℝ) ^ 40 + (z : ℝ) ^ 44 + 1) * (2 : ℝ) ^ m := by
      push_cast; rw [hL_eq]; linarith
    have hpow_src : (((z ^ 40 * Param.L (z, m) + z ^ 44 * Param.L (z, m) : ℕ) : ℝ) + 1) ^ (2 ^ m) ≤
        ((z : ℝ) ^ 40 + (z : ℝ) ^ 44 + 1) ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ (2 ^ m) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hsrc_le _
    have hD_pow : (((8 * z ^ 53 : ℕ) : ℝ) + 1) ^ (z ^ 40 * 2 ^ m + z ^ 44 * 2 ^ m) =
        (((8 * (z : ℝ) ^ 53 + 1) ^ (z ^ 40 + z ^ 44)) ^ (2 ^ m)) := by
      rw [← pow_mul, ← add_mul]; push_cast; rfl
    have hBz_pow : B_z ^ (2 ^ m) = 2 ^ (2 ^ m) * ((z : ℝ) ^ 40 + (z : ℝ) ^ 44 + 1) ^ (2 ^ m) *
        ((8 * (z : ℝ) ^ 53 + 1) ^ (z ^ 40 + z ^ 44)) ^ (2 ^ m) * A ^ (2 ^ m) := by
      dsimp [B_z]; simp only [mul_pow]
    have hcomb :
        (Param.L (z, m) : ℝ) * (2 ^ Param.L (z, m) * ((((z ^ 40 * Param.L (z, m) + z ^ 44 * Param.L (z, m) : ℕ) : ℝ) + 1) ^ Param.L (z, m) *
          (((8 * z ^ 53 : ℕ) : ℝ) + 1) ^ (z ^ 40 * Param.L (z, m) + z ^ 44 * Param.L (z, m))) * A ^ Param.L (z, m)) ≤
        (p.k : ℝ) * (B_z ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ (2 ^ m)) := by
      change (p.L : ℝ) * (2 ^ (2 ^ m) * ((((z ^ 40 * Param.L (z, m) + z ^ 44 * Param.L (z, m) : ℕ) : ℝ) + 1) ^ (2 ^ m) *
        (((8 * z ^ 53 : ℕ) : ℝ) + 1) ^ (z ^ 40 * 2 ^ m + z ^ 44 * 2 ^ m)) * A ^ (2 ^ m)) ≤ _
      rw [hD_pow, hBz_pow]
      have hmid :
          2 ^ (2 ^ m) * ((((z ^ 40 * Param.L (z, m) + z ^ 44 * Param.L (z, m) : ℕ) : ℝ) + 1) ^ (2 ^ m) *
            ((8 * (z : ℝ) ^ 53 + 1) ^ (z ^ 40 + z ^ 44)) ^ (2 ^ m)) * A ^ (2 ^ m) ≤
          2 ^ (2 ^ m) * (((z : ℝ) ^ 40 + (z : ℝ) ^ 44 + 1) ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ (2 ^ m) *
            ((8 * (z : ℝ) ^ 53 + 1) ^ (z ^ 40 + z ^ 44)) ^ (2 ^ m)) * A ^ (2 ^ m) := by gcongr
      calc (p.L : ℝ) * (2 ^ (2 ^ m) * ((((z ^ 40 * Param.L (z, m) + z ^ 44 * Param.L (z, m) : ℕ) : ℝ) + 1) ^ (2 ^ m) *
              ((8 * (z : ℝ) ^ 53 + 1) ^ (z ^ 40 + z ^ 44)) ^ (2 ^ m)) * A ^ (2 ^ m))
          ≤ (p.k : ℝ) * (2 ^ (2 ^ m) * (((z : ℝ) ^ 40 + (z : ℝ) ^ 44 + 1) ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ (2 ^ m) *
              ((8 * (z : ℝ) ^ 53 + 1) ^ (z ^ 40 + z ^ 44)) ^ (2 ^ m)) * A ^ (2 ^ m)) := by
            exact mul_le_mul hL_le_k hmid (by positivity) hkpos.le
        _ = _ := by ring
    refine hcomb.trans ?_
    rw [L_pow_L_eq m, ← hk_eq]
    have hBz' : B_z ^ (2 ^ m) ≤ Real.exp (1 * (p.k : ℝ)) := by rw [hk_eq]; exact hBz_m
    calc (p.k : ℝ) * (B_z ^ (2 ^ m) * Real.exp (Real.log 2 * (p.k : ℝ)))
        ≤ Real.exp (1 * (p.k : ℝ)) * (Real.exp (1 * (p.k : ℝ)) * Real.exp (Real.log 2 * (p.k : ℝ))) := by gcongr
      _ = Real.exp ((2 + Real.log 2) * (p.k : ℝ)) := by simp only [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((z : ℝ) * (p.k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_right (by linarith [log_two_le_one]) hkpos.le
  -- 2. he
  have he_pos : 0 < p.entryBound A K := by dsimp [p, entryBound, K, outer]; positivity
  have he_le : p.entryBound A K ≤ Real.exp ((z : ℝ) ^ 5 * p.k) := by
    have hKD : K ^ p.D ≤ Real.exp (1 * (p.k : ℝ)) := by
      dsimp only [K, p, budget, D, total, d]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have h1 : ((8 * z ^ 53 : ℕ) : ℝ) * ((dk + 1 : ℝ) * ((p.k : ℝ) / (z : ℝ) ^ 54)) =
          (8 * ((dk : ℝ) + 1) / (z : ℝ)) * (p.k : ℝ) := by push_cast; field_simp
      change ((8 * z ^ 53 : ℕ) : ℝ) * ((dk + 1 : ℝ) * ((p.k : ℝ) / (z : ℝ) ^ 54)) ≤ _
      rw [h1]
      have hcoef : 8 * ((dk : ℝ) + 1) / (z : ℝ) ≤ 1 := by rw [div_le_one hzpos]; linarith
      exact mul_le_mul_of_nonneg_right hcoef hkpos.le
    have h2M : (2 : ℝ) ^ p.M ≤ Real.exp ((z : ℝ) ^ 4 * (p.k : ℝ)) := by
      dsimp only [p, M]
      conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      have h1 : (z : ℝ) ^ 4 * ((m : ℝ) * (2 : ℝ) ^ m) * Real.log 2 ≤
          (z : ℝ) ^ 4 * ((m : ℝ) * (2 : ℝ) ^ m) * 1 :=
        mul_le_mul_of_nonneg_left log_two_le_one (by positivity)
      rw [hk_eq]; linarith
    have hout_le : p.outer (p.D + 1) ≤ Real.exp ((z : ℝ) * (p.k : ℝ)) := by
      have : (p.D : ℝ) + 1 = 8 * (z : ℝ) ^ 53 + 1 := by dsimp [p, D, total, d]; push_cast; rfl
      rw [this]; exact hm_out.2
    have hout_nn : 0 ≤ p.outer (p.D + 1) := by dsimp [p, outer]; positivity
    have hA_le : A ^ p.L ≤ Real.exp (1 * (p.k : ℝ)) := by dsimp [p, L]; rw [hk_eq]; exact hA_m
    dsimp only [entryBound]
    have h1 : K ^ p.D * A ^ p.L ≤ Real.exp (1 * (p.k : ℝ)) * Real.exp (1 * (p.k : ℝ)) := by gcongr
    have h2 : p.outer (p.D + 1) * 2 ^ p.M ≤
        Real.exp ((z : ℝ) * (p.k : ℝ)) * Real.exp ((z : ℝ) ^ 4 * (p.k : ℝ)) := by gcongr
    have h3 : K ^ p.D * p.jetBound A ≤
        Real.exp (1 * (p.k : ℝ)) * Real.exp ((z : ℝ) * (p.k : ℝ)) := by
      exact mul_le_mul hKD hjet_le hjet_pos.le (Real.exp_nonneg _)
    have h4 : K ^ p.D * p.jetBound A * (p.outer (p.D + 1) * 2 ^ p.M) ≤
        (Real.exp (1 * (p.k : ℝ)) * Real.exp ((z : ℝ) * (p.k : ℝ))) *
          (Real.exp ((z : ℝ) * (p.k : ℝ)) * Real.exp ((z : ℝ) ^ 4 * (p.k : ℝ))) :=
      mul_le_mul h3 h2 (by positivity) (by positivity)
    calc (K ^ p.D * A ^ p.L) * (K ^ p.D * p.jetBound A * (p.outer (p.D + 1) * 2 ^ p.M))
        ≤ (Real.exp (1 * (p.k : ℝ)) * Real.exp (1 * (p.k : ℝ))) *
            ((Real.exp (1 * (p.k : ℝ)) * Real.exp ((z : ℝ) * (p.k : ℝ))) *
              (Real.exp ((z : ℝ) * (p.k : ℝ)) * Real.exp ((z : ℝ) ^ 4 * (p.k : ℝ)))) :=
          mul_le_mul h1 h4 (by positivity) (by positivity)
      _ = Real.exp ((3 + 2 * (z : ℝ) + (z : ℝ) ^ 4) * (p.k : ℝ)) := by
          simp only [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((z : ℝ) ^ 5 * (p.k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hz4 : (z : ℝ) ≤ (z : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by omega)
          have hpow5 : (z : ℝ) ^ 5 = (z : ℝ) * (z : ℝ) ^ 4 := by ring
          have hcoef : 3 + 2 * (z : ℝ) + (z : ℝ) ^ 4 ≤ (z : ℝ) ^ 5 := by
            rw [hpow5]
            have : 4 * (z : ℝ) ^ 4 ≤ (z : ℝ) * (z : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            linarith
          exact mul_le_mul_of_nonneg_right hcoef hkpos.le
  -- 3. nv
  have nv_pos : 0 < p.nvar := by
    have : 0 < z := by omega
    have : 0 < m := by omega
    dsimp [p, nvar, ncol, d, k, L]; positivity
  have nv_le : (p.nvar : ℝ) ≤ p.size := by
    dsimp only [p, nvar, ncol, d, size]
    have hre : ((z ^ 53 * (z ^ 53 * p.k) * p.L : ℕ) : ℝ) =
        ((z : ℝ) ^ 106 * (p.k : ℝ)) * (p.L : ℝ) := by push_cast; ring
    change ((z ^ 53 * (z ^ 53 * p.k) * p.L : ℕ) : ℝ) ≤ Real.exp ((z : ℝ) * (p.k : ℝ))
    rw [hre]
    have hnv' : (z : ℝ) ^ 106 * (p.k : ℝ) ≤ Real.exp (1 * (p.k : ℝ)) := by rw [hk_eq]; exact hnv_m
    calc ((z : ℝ) ^ 106 * (p.k : ℝ)) * (p.L : ℝ)
        ≤ Real.exp (1 * (p.k : ℝ)) * Real.exp (1 * (p.k : ℝ)) :=
          mul_le_mul hnv' (hL_le_k.trans hk_m') (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (2 * (p.k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((z : ℝ) * (p.k : ℝ)) := by
          apply Real.exp_le_exp.mpr; exact mul_le_mul_of_nonneg_right (by linarith) hkpos.le
  -- 4. ratio
  have ratio_le : (p.nrow : ℝ) * (z : ℝ) ^ 5 ≤ 100 * p.nvar := by
    dsimp only [p, nrow, src, H, tests, depth, M, D, total, nvar, ncol, d]
    push_cast
    have h1 : (z : ℝ) ^ 40 + (z : ℝ) ^ 44 ≤ 2 * (z : ℝ) ^ 44 := by
      have : (z : ℝ) ^ 40 ≤ (z : ℝ) ^ 44 := pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    have h2 : 8 * (z : ℝ) ^ 53 + 1 ≤ 9 * (z : ℝ) ^ 53 := by
      have : (1 : ℝ) ≤ (z : ℝ) ^ 53 := one_le_pow₀ (by linarith)
      linarith
    have hprod : ((z : ℝ) ^ 40 + (z : ℝ) ^ 44) * (8 * (z : ℝ) ^ 53 + 1) ≤ 18 * (z : ℝ) ^ 97 := by
      calc ((z : ℝ) ^ 40 + (z : ℝ) ^ 44) * (8 * (z : ℝ) ^ 53 + 1)
          ≤ (2 * (z : ℝ) ^ 44) * (9 * (z : ℝ) ^ 53) := by gcongr
        _ = 18 * (z : ℝ) ^ 97 := by ring
    calc (((z : ℝ) ^ 40 * (p.L : ℝ) + (z : ℝ) ^ 44 * (p.L : ℝ)) *
            ((z : ℝ) ^ 4 * (p.k : ℝ) * (8 * (z : ℝ) ^ 53 + 1))) * (z : ℝ) ^ 5
        = (((z : ℝ) ^ 40 + (z : ℝ) ^ 44) * (8 * (z : ℝ) ^ 53 + 1)) *
            ((z : ℝ) ^ 9 * (p.k : ℝ) * (p.L : ℝ)) := by ring
      _ ≤ (18 * (z : ℝ) ^ 97) * ((z : ℝ) ^ 9 * (p.k : ℝ) * (p.L : ℝ)) := by gcongr
      _ = 18 * ((z : ℝ) ^ 53 * ((z : ℝ) ^ 53 * (p.k : ℝ)) * (p.L : ℝ)) := by ring
      _ ≤ 100 * ((z : ℝ) ^ 53 * ((z : ℝ) ^ 53 * (p.k : ℝ)) * (p.L : ℝ)) := by gcongr; norm_num
  -- 5. base
  have base_nn : 0 ≤ 4 * ((p.nvar : ℝ) * (p.entryBound A K * p.size)) + 1 := by
    have : 0 ≤ p.size := (size_pos' p).le
    have : 0 ≤ p.entryBound A K := he_pos.le
    positivity
  have base_le : 4 * ((p.nvar : ℝ) * (p.entryBound A K * p.size)) + 1 ≤
      Real.exp (2 * (z : ℝ) ^ 5 * p.k) := by
    have hprod : (p.nvar : ℝ) * (p.entryBound A K * p.size) ≤
        Real.exp (((z : ℝ) ^ 5 + 2 * (z : ℝ)) * (p.k : ℝ)) := by
      have h1 : p.entryBound A K * p.size ≤
          Real.exp ((z : ℝ) ^ 5 * (p.k : ℝ)) * Real.exp ((z : ℝ) * (p.k : ℝ)) :=
        mul_le_mul_of_nonneg_right he_le (size_pos' p).le
      calc (p.nvar : ℝ) * (p.entryBound A K * p.size)
          ≤ Real.exp ((z : ℝ) * (p.k : ℝ)) *
              (Real.exp ((z : ℝ) ^ 5 * (p.k : ℝ)) * Real.exp ((z : ℝ) * (p.k : ℝ))) :=
            mul_le_mul nv_le h1 (mul_nonneg he_pos.le (size_pos' p).le) (Real.exp_nonneg _)
        _ = Real.exp (((z : ℝ) ^ 5 + 2 * (z : ℝ)) * (p.k : ℝ)) := by
            simp only [← Real.exp_add]; congr 1; ring
    have h5 : (5 : ℝ) ≤ Real.exp (2 * (p.k : ℝ)) := by
      calc (5 : ℝ) ≤ (27 / 10 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (2 * (p.k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have hge1 : (1 : ℝ) ≤ Real.exp (((z : ℝ) ^ 5 + 2 * (z : ℝ)) * (p.k : ℝ)) :=
      Real.one_le_exp (by positivity)
    calc 4 * ((p.nvar : ℝ) * (p.entryBound A K * p.size)) + 1
        ≤ 5 * Real.exp (((z : ℝ) ^ 5 + 2 * (z : ℝ)) * (p.k : ℝ)) := by linarith
      _ ≤ Real.exp (2 * (p.k : ℝ)) * Real.exp (((z : ℝ) ^ 5 + 2 * (z : ℝ)) * (p.k : ℝ)) := by gcongr
      _ = Real.exp ((2 + (z : ℝ) ^ 5 + 2 * (z : ℝ)) * (p.k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (2 * (z : ℝ) ^ 5 * (p.k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hz5 : (z : ℝ) ^ 5 ≥ (z : ℝ) := le_self_pow₀ (by linarith) (by omega)
          have hcoef : 2 + (z : ℝ) ^ 5 + 2 * (z : ℝ) ≤ 2 * (z : ℝ) ^ 5 := by
            have : (z : ℝ) ^ 2 ≤ (z : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by omega)
            have : 2 + 2 * (z : ℝ) ≤ (z : ℝ) ^ 2 := by nlinarith
            linarith
          exact mul_le_mul_of_nonneg_right hcoef hkpos.le
  -- 6. final CountCondition
  unfold CountCondition
  refine lt_of_le_of_lt (pow_le_pow_left₀ base_nn base_le _) ?_
  dsimp only [size]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_lt_exp]
  push_cast
  have hnv_pos : (0 : ℝ) < (p.nvar : ℝ) := by exact_mod_cast nv_pos
  have h1 : 2 * ((p.nrow : ℝ) * ((da : ℝ) * (dk : ℝ))) * (2 * (z : ℝ) ^ 5 * (p.k : ℝ)) =
      (4 * (da : ℝ) * (dk : ℝ) * ((p.nrow : ℝ) * (z : ℝ) ^ 5)) * (p.k : ℝ) := by ring
  have h2 : (p.nvar : ℝ) * ((z : ℝ) * (p.k : ℝ)) = ((p.nvar : ℝ) * (z : ℝ)) * (p.k : ℝ) := by ring
  rw [h1, h2]
  apply mul_lt_mul_of_pos_right _ hkpos
  have h3 : 4 * (da : ℝ) * (dk : ℝ) * ((p.nrow : ℝ) * (z : ℝ) ^ 5) ≤
      (400 * (da : ℝ) * (dk : ℝ)) * (p.nvar : ℝ) := by
    have := mul_le_mul_of_nonneg_left ratio_le (show (0 : ℝ) ≤ 4 * (da : ℝ) * (dk : ℝ) by positivity)
    linarith
  have h4 : (400 * (da : ℝ) * (dk : ℝ)) * (p.nvar : ℝ) < (z : ℝ) * (p.nvar : ℝ) :=
    mul_lt_mul_of_pos_right (by linarith) hnv_pos
  linarith

private theorem jet_est (a0 : ℝ) (ha : 1 ≤ a0) :
    ∀ᶠ p : Param in large,
      let E := jetErr (a0 * (p.D + 1 : ℝ)) p.precision p.H p.D p.tests p.L
      0 < E ∧ E ≤ p.goal ^ 2 := by
  apply iterated
  filter_upwards [ev_nat 20] with z hz
  have hz_ge : (20 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  let A : ℝ := a0 * ((8 * z ^ 53 : ℕ) + 1 : ℝ)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let C1 : ℝ := Real.exp A * 2
  let B1 : ℝ := (A * Real.exp 1) ^ (z ^ 44)
  have hB1_pos : 0 < B1 := by dsimp [B1]; positivity
  let C2 : ℝ := 2 ^ (8 * z ^ 53 + 1)
  let B2 : ℝ := 2 * (((8 * z ^ 53 : ℕ) + 1 : ℝ) ^ (z ^ 40))
  have hB2_pos : 0 < B2 := by dsimp [B2]; positivity
  filter_upwards [ev_const_le_exp_k C1 1 (by norm_num),
    ev_pow_L_le_exp_k B1 1 hB1_pos (by norm_num),
    ev_const_le_exp_k C2 1 (by norm_num),
    ev_pow_L_le_exp_k B2 1 hB2_pos (by norm_num),
    ev_nat 1] with m hC1 hB1 hC2 hB2 hm1
  let p : Param := (z, m)
  have hk_eq : (p.k : ℝ) = (m : ℝ) * (2 : ℝ) ^ m := k_cast z m
  have hL_eq : (p.L : ℝ) = (2 : ℝ) ^ m := L_cast z m
  have hkpos : (0 : ℝ) < (p.k : ℝ) := by rw [hk_eq]; positivity
  -- 1. err ≤ goal^4
  let err := Real.exp A * (A ^ p.H * (Real.exp p.H / (p.H : ℝ) ^ p.H) * 2)
  have herr_pos : 0 < err := by dsimp [err, p, H, L]; positivity
  have herr_le : err ≤ p.goal ^ 4 := by
    have hHH : Real.exp ((1 / 2 : ℝ) * (z : ℝ) ^ 44 * (p.k : ℝ)) ≤ (p.H : ℝ) ^ p.H := by
      dsimp only [p, H, L]
      have hz44_ge1 : (1 : ℝ) ≤ (z : ℝ) ^ 44 := one_le_pow₀ (by linarith)
      have hgeL : (2 : ℝ) ^ m ≤ ((z ^ 44 * 2 ^ m : ℕ) : ℝ) := by
        push_cast; exact le_mul_of_one_le_left (by positivity) hz44_ge1
      calc Real.exp ((1 / 2 : ℝ) * (z : ℝ) ^ 44 * (p.k : ℝ))
          ≤ Real.exp (Real.log 2 * (p.k : ℝ) * (z : ℝ) ^ 44) := by
            apply Real.exp_le_exp.mpr
            have := mul_le_mul_of_nonneg_right half_le_log_two (show (0 : ℝ) ≤ (z : ℝ) ^ 44 * (p.k : ℝ) by positivity)
            linarith
        _ = (Real.exp (Real.log 2 * (p.k : ℝ))) ^ (z ^ 44) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ = (((2 : ℝ) ^ m) ^ (2 ^ m)) ^ (z ^ 44) := by rw [hk_eq, ← L_pow_L_eq m]
        _ = ((2 : ℝ) ^ m) ^ (z ^ 44 * 2 ^ m) := by rw [← pow_mul, mul_comm (2 ^ m)]
        _ ≤ (((z ^ 44 * 2 ^ m : ℕ) : ℝ)) ^ (z ^ 44 * 2 ^ m) := by gcongr
    have hnum : Real.exp A * (A ^ p.H * Real.exp p.H * 2) ≤ Real.exp (2 * (p.k : ℝ)) := by
      have hpow : A ^ p.H * Real.exp p.H = B1 ^ (2 ^ m) := by
        dsimp only [p, H, L, B1]
        conv_rhs => rw [← pow_mul, mul_pow, ← Real.exp_nat_mul, mul_one]
      have hre : Real.exp A * (A ^ p.H * Real.exp p.H * 2) = C1 * B1 ^ (2 ^ m) := by
        dsimp [C1]; rw [← hpow]; ring
      rw [hre]
      have hC1' : C1 ≤ Real.exp (1 * (p.k : ℝ)) := by rw [hk_eq]; exact hC1
      have hB1' : B1 ^ (2 ^ m) ≤ Real.exp (1 * (p.k : ℝ)) := by rw [hk_eq]; exact hB1
      calc C1 * B1 ^ (2 ^ m)
          ≤ Real.exp (1 * (p.k : ℝ)) * Real.exp (1 * (p.k : ℝ)) := by gcongr
        _ = Real.exp (2 * (p.k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have herr_eq : err = (Real.exp A * (A ^ p.H * Real.exp p.H * 2)) / (p.H : ℝ) ^ p.H := by
      dsimp [err]; ring
    rw [herr_eq]
    have hdiv_le : (Real.exp A * (A ^ p.H * Real.exp p.H * 2)) / (p.H : ℝ) ^ p.H ≤
        Real.exp (2 * (p.k : ℝ)) / Real.exp ((1 / 2 : ℝ) * (z : ℝ) ^ 44 * (p.k : ℝ)) := by gcongr
    refine hdiv_le.trans ?_
    rw [← Real.exp_sub]
    dsimp only [p, goal]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hz43 : (z : ℝ) ^ 44 = (z : ℝ) * (z : ℝ) ^ 43 := by ring
    have hz43_ge : (1 : ℝ) ≤ (z : ℝ) ^ 43 := one_le_pow₀ (by linarith)
    have hcoef : 2 - (1 / 2 : ℝ) * (z : ℝ) ^ 44 ≤ -(4 * (z : ℝ) ^ 43) := by
      rw [hz43]
      have : 10 * (z : ℝ) ^ 43 ≤ (1 / 2 : ℝ) * (z : ℝ) * (z : ℝ) ^ 43 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hkpos.le
    push_cast; linarith
  -- 2. core ≤ goal^3
  let core := 2 ^ p.D * (p.precision + err)
  have hcore_pos : 0 < core := by
    have := precision_pos' p; dsimp [core]; positivity
  have hcore_le : core ≤ p.goal ^ 3 := by
    have hprec_le : p.precision ≤ p.goal ^ 4 := by
      dsimp only [p, precision, goal]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hz43 : (z : ℝ) ^ 44 = (z : ℝ) * (z : ℝ) ^ 43 := by ring
      have hcoef : -((z : ℝ) ^ 44) ≤ -(4 * (z : ℝ) ^ 43) := by
        rw [hz43]
        have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ (z : ℝ) by linarith)
          (show (0 : ℝ) ≤ (z : ℝ) ^ 43 by positivity)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef hkpos.le
      push_cast; linarith
    have hsum : core ≤ C2 * p.goal ^ 4 := by
      dsimp only [core, C2, p, D, total, d]
      rw [show (2 : ℝ) ^ (8 * z ^ 53 + 1) = 2 ^ (8 * z ^ 53) * 2 from pow_succ 2 _]
      have hpe : p.precision + err ≤ 2 * p.goal ^ 4 := by linarith
      have := mul_le_mul_of_nonneg_left hpe (show (0 : ℝ) ≤ (2 : ℝ) ^ (8 * z ^ 53) by positivity)
      linarith
    have hC2' : C2 ≤ Real.exp (1 * (p.k : ℝ)) := by rw [hk_eq]; exact hC2
    have hg4_nn : 0 ≤ p.goal ^ 4 := pow_nonneg (goal_pos' p).le 4
    refine hsum.trans ?_
    calc C2 * p.goal ^ 4
        ≤ Real.exp (1 * (p.k : ℝ)) * p.goal ^ 4 := mul_le_mul_of_nonneg_right hC2' hg4_nn
      _ = Real.exp ((1 - 4 * (z : ℝ) ^ 43) * (p.k : ℝ)) := by
          dsimp only [p, goal]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ p.goal ^ 3 := by
          dsimp only [p, goal]; rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          have hz43_ge : (1 : ℝ) ≤ (z : ℝ) ^ 43 := one_le_pow₀ (by linarith)
          have hmul := mul_le_mul_of_nonneg_right (show 1 - 4 * (z : ℝ) ^ 43 ≤ -(3 * (z : ℝ) ^ 43) by linarith) hkpos.le
          push_cast; linarith
  -- 3. E ≤ goal^2
  change 0 < (p.L + 1 : ℝ) ^ p.L * ((p.D + 1 : ℝ) ^ p.tests * core) ∧
    (p.L + 1 : ℝ) ^ p.L * ((p.D + 1 : ℝ) ^ p.tests * core) ≤ p.goal ^ 2
  refine ⟨by positivity, ?_⟩
  have hL1 : (p.L + 1 : ℝ) ^ p.L ≤ 2 ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ (2 ^ m) := by
    dsimp only [p, L]
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith
  have hD_tests : (p.D + 1 : ℝ) ^ p.tests = (((8 * z ^ 53 : ℕ) + 1 : ℝ) ^ (z ^ 40)) ^ (2 ^ m) := by
    dsimp only [p, D, total, d, tests, depth, L]; rw [← pow_mul]
  have hcomb : (p.L + 1 : ℝ) ^ p.L * (p.D + 1 : ℝ) ^ p.tests ≤
      B2 ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ (2 ^ m) := by
    rw [hD_tests]
    have hB2_pow : B2 ^ (2 ^ m) = 2 ^ (2 ^ m) * (((8 * z ^ 53 : ℕ) + 1 : ℝ) ^ (z ^ 40)) ^ (2 ^ m) := by
      dsimp [B2]; ring
    rw [hB2_pow]
    calc (p.L + 1 : ℝ) ^ p.L * (((8 * z ^ 53 : ℕ) + 1 : ℝ) ^ (z ^ 40)) ^ (2 ^ m)
        ≤ (2 ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ (2 ^ m)) * (((8 * z ^ 53 : ℕ) + 1 : ℝ) ^ (z ^ 40)) ^ (2 ^ m) := by gcongr
      _ = _ := by ring
  have hB2' : B2 ^ (2 ^ m) ≤ Real.exp (1 * (p.k : ℝ)) := by rw [hk_eq]; exact hB2
  have hg3_nn : 0 ≤ p.goal ^ 3 := pow_nonneg (goal_pos' p).le 3
  calc (p.L + 1 : ℝ) ^ p.L * ((p.D + 1 : ℝ) ^ p.tests * core)
      = ((p.L + 1 : ℝ) ^ p.L * (p.D + 1 : ℝ) ^ p.tests) * core := by ring
    _ ≤ (B2 ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ (2 ^ m)) * p.goal ^ 3 :=
        mul_le_mul hcomb hcore_le hcore_pos.le (by positivity)
    _ = (B2 ^ (2 ^ m) * Real.exp (Real.log 2 * (p.k : ℝ))) * p.goal ^ 3 := by
        rw [L_pow_L_eq m, ← hk_eq]
    _ ≤ (Real.exp (1 * (p.k : ℝ)) * Real.exp (Real.log 2 * (p.k : ℝ))) * p.goal ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB2' (Real.exp_nonneg _)) hg3_nn
    _ = Real.exp ((1 + Real.log 2 - 3 * (z : ℝ) ^ 43) * (p.k : ℝ)) := by
        dsimp only [p, goal]; rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    _ ≤ p.goal ^ 2 := by
        dsimp only [p, goal]; rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hz43 : (20 : ℝ) ≤ (z : ℝ) ^ 43 := le_trans hz_ge (le_self_pow₀ (by linarith) (by omega))
        have hmul := mul_le_mul_of_nonneg_right
          (show 1 + Real.log 2 - 3 * (z : ℝ) ^ 43 ≤ -(2 * (z : ℝ) ^ 43) by linarith [log_two_le_one]) hkpos.le
        push_cast; linarith

theorem AuxEstimates.assemblyStep : AuxEstimates where
  count := counts
  transfer c hc V hv a := by
    obtain ⟨a0, ha, h0⟩ : ∃ a0 : ℝ, 1 ≤ a0 ∧ ‖a‖ ≤ a0 := ⟨_, le_max_left .., le_max_right ..⟩
    refine (jet_est a0 ha).mp (iterated ?_)
    have hz_c : ∀ᶠ z : ℕ in atTop, 4 / c + 2 ≤ (z : ℝ) := ev_real_ge (4 / c + 2)
    filter_upwards [ev_outer_le_size V hv, hz_c, ev_nat 500] with z houter hzc hz
    have hz_ge : (500 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hcz : 4 ≤ c * (z : ℝ) := by
      have : 4 / c ≤ (z : ℝ) := by linarith
      have h1 := (div_le_iff₀ hc).mp this
      linarith
    let A : ℝ := a0 * ((8 * z ^ 53 : ℕ) + 1 : ℝ)
    let B3 : ℝ := 2 * ((z : ℝ) ^ 40 + 1) * (((8 * z ^ 53 : ℕ) + 1 : ℝ) ^ (z ^ 40))
    have hB3_pos : 0 < B3 := by dsimp [B3]; positivity
    filter_upwards [houter, ev_pow_L_le_exp_k B3 1 hB3_pos (by norm_num),
      ev_mul_k_le_exp_k 1 1 (by norm_num),
      ev_mul_k_le_exp_k ((z : ℝ) ^ 106) 1 (by norm_num),
      ev_real_ge (2 * A),
      ev_nat 2] with m hm_out hB3 hk_m hncol_m hmA hm2
    let p : Param := (z, m)
    intro he
    have hk_eq : (p.k : ℝ) = (m : ℝ) * (2 : ℝ) ^ m := k_cast z m
    have hL_eq : (p.L : ℝ) = (2 : ℝ) ^ m := L_cast z m
    have hkpos : (0 : ℝ) < (p.k : ℝ) := by rw [hk_eq]; positivity
    have hk1 : (1 : ℝ) ≤ (p.k : ℝ) := by
      dsimp [p, k, L]; exact_mod_cast Nat.mul_pos (by omega) (Nat.two_pow_pos m)
    have hL_le_k : (p.L : ℝ) ≤ (p.k : ℝ) := by
      rw [hL_eq, hk_eq]
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (by omega : 1 ≤ m))
    have hk_m' : (p.k : ℝ) ≤ Real.exp (1 * (p.k : ℝ)) := by rw [hk_eq]; simpa [one_mul] using hk_m
    have hB3' : B3 ^ (2 ^ m) ≤ Real.exp (1 * (p.k : ℝ)) := by rw [hk_eq]; exact hB3
    have hncol_m' : (z : ℝ) ^ 106 * (p.k : ℝ) ≤ Real.exp (1 * (p.k : ℝ)) := by rw [hk_eq]; exact hncol_m
    have hs_nn : 0 ≤ p.size := (size_pos' p).le
    have hts_nn : 0 ≤ p.testSize := (testSize_pos' p).le
    have hout_nn : 0 ≤ p.outer (V z) := hm_out.1.le
    refine ⟨a0 * (p.D + 1 : ℝ), mul_le_mul_of_nonneg_right h0 (by positivity), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- coeff
      have ht1 : (p.tests + 1 : ℝ) ≤ ((z : ℝ) ^ 40 + 1) * (2 : ℝ) ^ m := by
        dsimp [p, tests, depth, L]; push_cast
        have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        linarith
      have hpow_t : (p.tests + 1 : ℝ) ^ p.L ≤ ((z : ℝ) ^ 40 + 1) ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ (2 ^ m) := by
        dsimp only [p, L]; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) ht1 _
      have hD_t : (p.D + 1 : ℝ) ^ p.tests = (((8 * z ^ 53 : ℕ) + 1 : ℝ) ^ (z ^ 40)) ^ (2 ^ m) := by
        dsimp [p, D, total, d, tests, depth, L]; rw [← pow_mul]
      have hB3_le : ((z : ℝ) ^ 40 + 1) ^ (2 ^ m) * (((8 * z ^ 53 : ℕ) + 1 : ℝ) ^ (z ^ 40)) ^ (2 ^ m) ≤ B3 ^ (2 ^ m) := by
        dsimp [B3]; rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        have : (0 : ℝ) ≤ ((z : ℝ) ^ 40 + 1) * ((8 * z ^ 53 : ℕ) + 1 : ℝ) ^ (z ^ 40) := by positivity
        linarith
      have hinner : (p.tests + 1 : ℝ) ^ p.L * (p.D + 1 : ℝ) ^ p.tests ≤
          Real.exp (1 * (p.k : ℝ)) * Real.exp (Real.log 2 * (p.k : ℝ)) := by
        rw [hD_t]
        calc (p.tests + 1 : ℝ) ^ p.L * (((8 * z ^ 53 : ℕ) + 1 : ℝ) ^ (z ^ 40)) ^ (2 ^ m)
            ≤ (((z : ℝ) ^ 40 + 1) ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ (2 ^ m)) *
                (((8 * z ^ 53 : ℕ) + 1 : ℝ) ^ (z ^ 40)) ^ (2 ^ m) := by gcongr
          _ = (((z : ℝ) ^ 40 + 1) ^ (2 ^ m) * (((8 * z ^ 53 : ℕ) + 1 : ℝ) ^ (z ^ 40)) ^ (2 ^ m)) *
                Real.exp (Real.log 2 * (p.k : ℝ)) := by rw [L_pow_L_eq m, ← hk_eq]; ring
          _ ≤ Real.exp (1 * (p.k : ℝ)) * Real.exp (Real.log 2 * (p.k : ℝ)) :=
              mul_le_mul_of_nonneg_right (hB3_le.trans hB3') (Real.exp_nonneg _)
      calc (p.L : ℝ) * (p.size * ((p.tests + 1 : ℝ) ^ p.L * (p.D + 1 : ℝ) ^ p.tests))
          ≤ Real.exp (1 * (p.k : ℝ)) * (p.size * (Real.exp (1 * (p.k : ℝ)) * Real.exp (Real.log 2 * (p.k : ℝ)))) :=
            mul_le_mul (hL_le_k.trans hk_m') (mul_le_mul_of_nonneg_left hinner hs_nn) (by positivity) (Real.exp_nonneg _)
        _ = Real.exp ((2 + (z : ℝ) + Real.log 2) * (p.k : ℝ)) := by
            dsimp [p, size]; simp only [← Real.exp_add]; congr 1; ring
        _ ≤ p.testSize := by
            dsimp [p, testSize]; apply Real.exp_le_exp.mpr
            have hcoef : 2 + (z : ℝ) + Real.log 2 ≤ (z : ℝ) ^ 2 := by nlinarith [log_two_le_one]
            exact mul_le_mul_of_nonneg_right hcoef hkpos.le
    · dsimp [p, H, L]; positivity
    · -- 2 * A ≤ p.H
      dsimp only [p, H, D, total, d, L]
      have h1 : 2 * A ≤ (m : ℝ) := hmA
      have h2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
      have h3 : (1 : ℝ) ≤ (z : ℝ) ^ 44 := one_le_pow₀ (by linarith)
      have h4 : (2 : ℝ) ^ m ≤ (z : ℝ) ^ 44 * (2 : ℝ) ^ m := le_mul_of_one_le_left (by positivity) h3
      have hA_eq : 2 * (a0 * ((8 * z ^ 53 : ℕ) + 1 : ℝ)) = 2 * A := rfl
      rw [hA_eq]; push_cast; linarith
    · -- error
      have hncol_le : ((p.ncol * p.L : ℕ) : ℝ) ≤ Real.exp (2 * (p.k : ℝ)) := by
        dsimp only [p, ncol, d]
        have hre : ((z ^ 53 * (z ^ 53 * p.k) * p.L : ℕ) : ℝ) =
            ((z : ℝ) ^ 106 * (p.k : ℝ)) * (p.L : ℝ) := by push_cast; ring
        change ((z ^ 53 * (z ^ 53 * p.k) * p.L : ℕ) : ℝ) ≤ _
        rw [hre]
        calc ((z : ℝ) ^ 106 * (p.k : ℝ)) * (p.L : ℝ)
            ≤ Real.exp (1 * (p.k : ℝ)) * Real.exp (1 * (p.k : ℝ)) :=
              mul_le_mul hncol_m' (hL_le_k.trans hk_m') (by positivity) (Real.exp_nonneg _)
          _ = Real.exp (2 * (p.k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      have h2le : (2 : ℝ) ≤ Real.exp (1 * (p.k : ℝ)) := by
        calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          _ ≤ Real.exp (1 * (p.k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      have hmid : p.size * jetErr (a0 * (p.D + 1 : ℝ)) p.precision p.H p.D p.tests p.L * p.outer (V z) ≤
          p.size * p.goal ^ 2 * p.size := by
        have h1 : p.size * jetErr (a0 * (p.D + 1 : ℝ)) p.precision p.H p.D p.tests p.L ≤ p.size * p.goal ^ 2 :=
          mul_le_mul_of_nonneg_left he.2 hs_nn
        exact mul_le_mul h1 hm_out.2 hout_nn (mul_nonneg hs_nn (pow_nonneg (goal_pos' p).le 2))
      calc ((p.ncol * p.L : ℕ) : ℝ) *
            (p.size * jetErr (a0 * (p.D + 1 : ℝ)) p.precision p.H p.D p.tests p.L * p.outer (V z))
          ≤ Real.exp (2 * (p.k : ℝ)) * (p.size * p.goal ^ 2 * p.size) :=
            mul_le_mul hncol_le hmid (mul_nonneg (mul_nonneg hs_nn he.1.le) hout_nn) (Real.exp_nonneg _)
        _ = Real.exp ((2 + 2 * (z : ℝ) - 2 * (z : ℝ) ^ 43) * (p.k : ℝ)) := by
            dsimp [p, size, goal]; rw [← Real.exp_nat_mul]; simp only [← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ Real.exp (-((z : ℝ) ^ 43 * (p.k : ℝ))) / Real.exp (1 * (p.k : ℝ)) := by
            rw [← Real.exp_sub]; apply Real.exp_le_exp.mpr
            have hz2 : (z : ℝ) ^ 2 ≤ (z : ℝ) ^ 43 := pow_le_pow_right₀ (by linarith) (by omega)
            have hcoef : 2 + 2 * (z : ℝ) - 2 * (z : ℝ) ^ 43 ≤ -(z : ℝ) ^ 43 - 1 := by
              have : 3 + 2 * (z : ℝ) ≤ (z : ℝ) ^ 2 := by nlinarith
              linarith
            have hmul := mul_le_mul_of_nonneg_right hcoef hkpos.le
            linarith
        _ ≤ p.goal / 2 := by
            dsimp [p, goal]
            exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) h2le
    · -- depth
      dsimp only [p, depth]
      have h1 : (2 : ℝ) ≤ Real.exp (c * ((z ^ 40 : ℕ) : ℝ)) := by
        have hcz40 : (1 : ℝ) ≤ c * ((z ^ 40 : ℕ) : ℝ) := by
          push_cast
          have : (z : ℝ) ≤ (z : ℝ) ^ 40 := le_self_pow₀ (by linarith) (by omega)
          have := mul_le_mul_of_nonneg_left this hc.le
          linarith
        calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          _ ≤ Real.exp (c * ((z ^ 40 : ℕ) : ℝ)) := Real.exp_le_exp.mpr hcz40
      rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      simpa using h1
    · -- save
      have hncol_le : (p.ncol : ℝ) ≤ Real.exp (1 * (p.k : ℝ)) := by
        dsimp only [p, ncol, d]
        have : ((z ^ 53 * (z ^ 53 * p.k) : ℕ) : ℝ) = (z : ℝ) ^ 106 * (p.k : ℝ) := by push_cast; ring
        change ((z ^ 53 * (z ^ 53 * p.k) : ℕ) : ℝ) ≤ _
        rw [this]; exact hncol_m'
      have h2le : (2 : ℝ) ≤ Real.exp (1 * (p.k : ℝ)) := by
        calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          _ ≤ Real.exp (1 * (p.k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      have hfac1 : (p.ncol : ℝ) * (p.testSize * p.outer (V z)) + 1 ≤
          Real.exp ((2 + (z : ℝ) ^ 2 + (z : ℝ)) * (p.k : ℝ)) := by
        have hprod : (p.ncol : ℝ) * (p.testSize * p.outer (V z)) ≤
            Real.exp ((1 + (z : ℝ) ^ 2 + (z : ℝ)) * (p.k : ℝ)) := by
          calc (p.ncol : ℝ) * (p.testSize * p.outer (V z))
              ≤ Real.exp (1 * (p.k : ℝ)) * (p.testSize * p.size) :=
                mul_le_mul hncol_le (mul_le_mul_of_nonneg_left hm_out.2 hts_nn)
                  (mul_nonneg hts_nn hout_nn) (Real.exp_nonneg _)
            _ = Real.exp ((1 + (z : ℝ) ^ 2 + (z : ℝ)) * (p.k : ℝ)) := by
                dsimp [p, testSize, size]; simp only [← Real.exp_add]; congr 1; ring
        have hge1 : (1 : ℝ) ≤ Real.exp ((1 + (z : ℝ) ^ 2 + (z : ℝ)) * (p.k : ℝ)) :=
          Real.one_le_exp (by positivity)
        calc (p.ncol : ℝ) * (p.testSize * p.outer (V z)) + 1
            ≤ 2 * Real.exp ((1 + (z : ℝ) ^ 2 + (z : ℝ)) * (p.k : ℝ)) := by linarith
          _ ≤ Real.exp (1 * (p.k : ℝ)) * Real.exp ((1 + (z : ℝ) ^ 2 + (z : ℝ)) * (p.k : ℝ)) := by gcongr
          _ = Real.exp ((2 + (z : ℝ) ^ 2 + (z : ℝ)) * (p.k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      have hfac2 : (Real.exp (-c * p.depth) / (1 / 2 : ℝ)) ^ p.M ≤
          Real.exp (-(3 * (z : ℝ) ^ 43 * (p.k : ℝ))) := by
        have hbase : Real.exp (-c * p.depth) / (1 / 2 : ℝ) = Real.exp (Real.log 2 - c * p.depth) := by
          rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), neg_mul, Real.exp_neg]
          field_simp
        rw [hbase, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        dsimp only [p, M, depth]
        push_cast
        have h1 : (z : ℝ) ^ 4 * (p.k : ℝ) * (Real.log 2 - c * (z : ℝ) ^ 40) =
            (Real.log 2 * (z : ℝ) ^ 4 - c * (z : ℝ) * (z : ℝ) ^ 43) * (p.k : ℝ) := by ring
        change (z : ℝ) ^ 4 * (p.k : ℝ) * (Real.log 2 - c * (z : ℝ) ^ 40) ≤ _
        rw [h1]
        have hz4 : (z : ℝ) ^ 4 ≤ (z : ℝ) ^ 43 := pow_le_pow_right₀ (by linarith) (by omega)
        have hcoef : Real.log 2 * (z : ℝ) ^ 4 - c * (z : ℝ) * (z : ℝ) ^ 43 ≤ -(3 * (z : ℝ) ^ 43) := by
          have ha : Real.log 2 * (z : ℝ) ^ 4 ≤ (z : ℝ) ^ 43 :=
            (mul_le_mul_of_nonneg_right log_two_le_one (by positivity)).trans (by linarith)
          have hb : 4 * (z : ℝ) ^ 43 ≤ c * (z : ℝ) * (z : ℝ) ^ 43 :=
            mul_le_mul_of_nonneg_right hcz (by positivity)
          linarith
        have hmul := mul_le_mul_of_nonneg_right hcoef hkpos.le
        linarith
      calc (p.ncol * (p.testSize * p.outer (V z)) + 1) * (Real.exp (-c * p.depth) / (1 / 2 : ℝ)) ^ p.M
          ≤ Real.exp ((2 + (z : ℝ) ^ 2 + (z : ℝ)) * (p.k : ℝ)) *
              Real.exp (-(3 * (z : ℝ) ^ 43 * (p.k : ℝ))) :=
            mul_le_mul hfac1 hfac2 (by positivity) (Real.exp_nonneg _)
        _ = Real.exp ((2 + (z : ℝ) ^ 2 + (z : ℝ) - 3 * (z : ℝ) ^ 43) * (p.k : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-((z : ℝ) ^ 43 * (p.k : ℝ))) / Real.exp (1 * (p.k : ℝ)) := by
            rw [← Real.exp_sub]; apply Real.exp_le_exp.mpr
            have hz2 : (z : ℝ) ^ 2 ≤ (z : ℝ) ^ 43 := pow_le_pow_right₀ (by linarith) (by omega)
            have hcoef : 2 + (z : ℝ) ^ 2 + (z : ℝ) - 3 * (z : ℝ) ^ 43 ≤ -(z : ℝ) ^ 43 - 1 := by
              have : 3 + (z : ℝ) ≤ (z : ℝ) ^ 2 := by nlinarith
              linarith
            have hmul := mul_le_mul_of_nonneg_right hcoef hkpos.le
            linarith
        _ ≤ p.goal / 2 := by
            dsimp [p, goal]
            exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) h2le

private theorem lw_small (j D : ℕ) (hj : 0 < j) (hd : 0 < D) (R : ℝ) (hr : 1 ≤ R) :
    ∀ᶠ p : Param in large, ∀ T tiny : ℝ, 1 ≤ T → T ≤ Real.exp ((p.k : ℝ) / p.1) →
      0 < tiny → tiny ≤ p.goal →
      LW.Small j D p.L R T tiny := by
  apply iterated
  filter_upwards [ev_nat (max 20 (4 * j + 10))] with z hz
  have hz_ge20 : (20 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hz)
  have hz_gej : (4 * (j : ℝ) + 10 : ℝ) ≤ (z : ℝ) := by
    have h := le_trans (le_max_right _ _) hz
    have h' : ((4 * j + 10 : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast h
    push_cast at h'; exact h'
  let DR : ℝ := (D : ℝ) * (2 * R)
  have hDR_ge2 : (2 : ℝ) ≤ DR := by
    have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hd
    dsimp [DR]; nlinarith
  let C_m : ℝ := 2 * (j : ℝ) * (Real.exp R * R * Real.exp R) * DR ^ (j + 1)
  let B_H : ℝ := DR ^ (j + 1)
  let B_M : ℝ := (2 * ((j : ℝ) + 1)) ^ (j + 1)
  let C_M : ℝ := 2 * ((j : ℝ) + 1) * (2 * ((j : ℝ) + 1)) ^ (j + 1) * DR ^ (j + 1)
  have hBH_pos : 0 < B_H := by dsimp [B_H]; positivity
  have hBM_pos : 0 < B_M := by dsimp [B_M]; positivity
  filter_upwards [ev_pow_L_le_exp_k B_H (1 / 16 : ℝ) hBH_pos (by norm_num),
    ev_const_le_exp_k C_m (1 / 16 : ℝ) (by norm_num),
    ev_pow_L_le_exp_k B_M 1 hBM_pos (by norm_num),
    ev_mul_k_le_exp_k C_M 1 (by norm_num),
    ev_nat 5] with m hBH hCm hBM hCM hm5
  let p : Param := (z, m)
  have hk_eq : (p.k : ℝ) = (m : ℝ) * (2 : ℝ) ^ m := k_cast z m
  have hL_eq : (p.L : ℝ) = (2 : ℝ) ^ m := L_cast z m
  have hkpos : (0 : ℝ) < (p.k : ℝ) := by rw [hk_eq]; positivity
  have hf : Real.exp ((p.k : ℝ) / 4) ≤ (p.L.factorial : ℝ) := by
    have he := Real.pow_div_factorial_le_exp (p.L : ℝ) (by positivity) p.L
    have hp : (0 : ℝ) < (p.L.factorial : ℝ) := by exact_mod_cast p.L.factorial_pos
    have h1 : (p.L : ℝ) ^ p.L / Real.exp (p.L : ℝ) ≤ (p.L.factorial : ℝ) := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      have h2 := (div_le_iff₀ hp).mp he
      linarith
    refine le_trans ?_ h1
    rw [hL_eq, show p.L = 2 ^ m from rfl, L_pow_L_eq m, ← Real.exp_sub, hk_eq]
    apply Real.exp_le_exp.mpr
    have hm_ge : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
    have hL0 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hlogm : (1 / 2 : ℝ) * (m : ℝ) ≤ Real.log 2 * (m : ℝ) :=
      mul_le_mul_of_nonneg_right half_le_log_two (by positivity)
    have hcoef : (m : ℝ) / 4 ≤ Real.log 2 * (m : ℝ) - 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hL0.le
    linarith
  intro T tiny hT hT' ht ht'
  dsimp only [LW.Small, LW.cost]
  apply lt_of_lt_of_le _ hf
  rw [← add_halves (Real.exp ((p.k : ℝ) / 4))]
  let M : ℕ := (j + 1) * (p.L + 1)
  have hM_eq : M = (j + 1) * 2 ^ m + (j + 1) := by dsimp [M, p, L]; ring
  have hM_le : (M : ℝ) ≤ 2 * ((j : ℝ) + 1) * (p.L : ℝ) := by
    dsimp [M]; push_cast; rw [hL_eq]
    have h2m1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have : ((j : ℝ) + 1) * ((2 : ℝ) ^ m + 1) ≤ ((j : ℝ) + 1) * (2 * (2 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hM_pow : (M : ℝ) ^ M ≤
      ((2 * ((j : ℝ) + 1)) ^ (j + 1)) * B_M ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ ((j + 1) * 2 ^ m + (j + 1)) := by
    have h1 : (M : ℝ) ^ M ≤ (2 * ((j : ℝ) + 1) * (2 : ℝ) ^ m) ^ ((j + 1) * 2 ^ m + (j + 1)) := by
      rw [hM_eq]; exact pow_le_pow_left₀ (by positivity) (by rw [← hL_eq]; exact hM_le) _
    refine h1.trans ?_
    rw [mul_pow, pow_add, pow_mul]
    dsimp [B_M]; ring_nf; exact le_rfl
  have hH_le : DR ^ M ≤ DR ^ (j + 1) * B_H ^ (2 ^ m) := by
    rw [hM_eq, pow_add, pow_mul]; dsimp [B_H]; ring_nf; exact le_rfl
  have hL_pow_j : ((2 : ℝ) ^ m) ^ ((j + 1) * 2 ^ m + (j + 1)) ≤
      Real.exp (((j : ℝ) + 1 + ((j : ℝ) + 1)) * (p.k : ℝ)) := by
    rw [pow_add, mul_comm (j + 1) (2 ^ m), pow_mul, L_pow_L_eq m, ← hk_eq, ← Real.exp_nat_mul]
    have hL2 : ((2 : ℝ) ^ m) ^ (j + 1) ≤ Real.exp (((j : ℝ) + 1) * (p.k : ℝ)) := by
      have h1 : (2 : ℝ) ^ m ≤ Real.exp (p.k : ℝ) := by
        rw [hk_eq]
        have h1' : (2 : ℝ) ^ m ≤ (m : ℝ) * (2 : ℝ) ^ m :=
          le_mul_of_one_le_left (by positivity) (by exact_mod_cast (by omega : 1 ≤ m))
        linarith [Real.add_one_le_exp ((m : ℝ) * (2 : ℝ) ^ m)]
      calc ((2 : ℝ) ^ m) ^ (j + 1) ≤ (Real.exp (p.k : ℝ)) ^ (j + 1) := pow_le_pow_left₀ (by positivity) h1 _
        _ = Real.exp (((j : ℝ) + 1) * (p.k : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; ring
    have hL1 : Real.exp ((j + 1 : ℕ) * (Real.log 2 * (p.k : ℝ))) ≤ Real.exp (((j : ℝ) + 1) * (p.k : ℝ)) := by
      apply Real.exp_le_exp.mpr; push_cast
      have := mul_le_mul_of_nonneg_left log_two_le_one (show (0 : ℝ) ≤ ((j : ℝ) + 1) * (p.k : ℝ) by positivity)
      linarith
    calc Real.exp ((j + 1 : ℕ) * (Real.log 2 * (p.k : ℝ))) * ((2 : ℝ) ^ m) ^ (j + 1)
        ≤ Real.exp (((j : ℝ) + 1) * (p.k : ℝ)) * Real.exp (((j : ℝ) + 1) * (p.k : ℝ)) :=
          mul_le_mul hL1 hL2 (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (((j : ℝ) + 1 + ((j : ℝ) + 1)) * (p.k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have hBH' : B_H ^ (2 ^ m) ≤ Real.exp ((1 / 16 : ℝ) * (p.k : ℝ)) := by rw [hk_eq]; exact hBH
  have hCm' : C_m ≤ Real.exp ((1 / 16 : ℝ) * (p.k : ℝ)) := by rw [hk_eq]; exact hCm
  have hBM' : B_M ^ (2 ^ m) ≤ Real.exp (1 * (p.k : ℝ)) := by rw [hk_eq]; exact hBM
  have hCM' : C_M * (p.k : ℝ) ≤ Real.exp (1 * (p.k : ℝ)) := by rw [hk_eq]; exact hCM
  apply add_lt_add
  · -- Term 1
    have hL_le_k : (p.L : ℝ) ≤ (p.k : ℝ) := by
      rw [hL_eq, hk_eq]
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (by omega : 1 ≤ m))
    have hM_le_k : (M : ℝ) ≤ 2 * ((j : ℝ) + 1) * (p.k : ℝ) :=
      hM_le.trans (mul_le_mul_of_nonneg_left hL_le_k (by positivity))
    have h2le16 : (2 : ℝ) ≤ Real.exp ((1 / 16 : ℝ) * (p.k : ℝ)) := by
      calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        _ ≤ Real.exp ((1 / 16 : ℝ) * (p.k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have h160 : 160 ≤ m * 2 ^ m :=
            calc 160 = 5 * 2 ^ 5 := by norm_num
              _ ≤ m * 2 ^ m := Nat.mul_le_mul hm5 (Nat.pow_le_pow_right (by norm_num) hm5)
          have h160r : (160 : ℝ) ≤ (p.k : ℝ) := by dsimp [p, k, L]; exact_mod_cast h160
          linarith
    have hbig : (M : ℝ) * ((M : ℝ) ^ M * DR ^ M) ≤
        (C_M * (p.k : ℝ)) * (B_M ^ (2 ^ m) * B_H ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ ((j + 1) * 2 ^ m + (j + 1))) := by
      have hstep1 : (M : ℝ) * ((M : ℝ) ^ M * DR ^ M) ≤
          (2 * ((j : ℝ) + 1) * (p.k : ℝ)) *
            (((2 * ((j : ℝ) + 1)) ^ (j + 1) * B_M ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ ((j + 1) * 2 ^ m + (j + 1))) *
              (DR ^ (j + 1) * B_H ^ (2 ^ m))) := by gcongr
      exact hstep1.trans_eq (by dsimp [C_M]; ring)
    have hgoal_nn' : 0 ≤ p.goal := (goal_pos' p).le
    have hterm1 : 2 * (tiny * ((M : ℝ) * ((M : ℝ) ^ M * DR ^ M))) ≤
        Real.exp ((-(z : ℝ) ^ 43 + 3 + 2 * ((j : ℝ) + 1)) * (p.k : ℝ)) := by
      calc 2 * (tiny * ((M : ℝ) * ((M : ℝ) ^ M * DR ^ M)))
          ≤ 2 * (p.goal * ((C_M * (p.k : ℝ)) *
              (B_M ^ (2 ^ m) * B_H ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ ((j + 1) * 2 ^ m + (j + 1))))) := by gcongr
        _ ≤ Real.exp ((1 / 16 : ℝ) * (p.k : ℝ)) * (p.goal * (Real.exp (1 * (p.k : ℝ)) *
              (Real.exp (1 * (p.k : ℝ)) * Real.exp ((1 / 16 : ℝ) * (p.k : ℝ)) *
                Real.exp (((j : ℝ) + 1 + ((j : ℝ) + 1)) * (p.k : ℝ))))) := by
            have hgoal_nn : 0 ≤ p.goal := (goal_pos' p).le
            have hA1 : B_M ^ (2 ^ m) * B_H ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ ((j + 1) * 2 ^ m + (j + 1)) ≤
                Real.exp (1 * (p.k : ℝ)) * Real.exp ((1 / 16 : ℝ) * (p.k : ℝ)) *
                  Real.exp (((j : ℝ) + 1 + ((j : ℝ) + 1)) * (p.k : ℝ)) := by gcongr
            have hA2 : (C_M * (p.k : ℝ)) * (B_M ^ (2 ^ m) * B_H ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ ((j + 1) * 2 ^ m + (j + 1))) ≤
                Real.exp (1 * (p.k : ℝ)) * (Real.exp (1 * (p.k : ℝ)) * Real.exp ((1 / 16 : ℝ) * (p.k : ℝ)) *
                  Real.exp (((j : ℝ) + 1 + ((j : ℝ) + 1)) * (p.k : ℝ))) :=
              mul_le_mul hCM' hA1 (by positivity) (Real.exp_nonneg _)
            exact mul_le_mul h2le16 (mul_le_mul_of_nonneg_left hA2 hgoal_nn) (by positivity) (Real.exp_nonneg _)
        _ = Real.exp ((-(z : ℝ) ^ 43 + (1 / 16 + 1 + 1 + 1 / 16) + 2 * ((j : ℝ) + 1)) * (p.k : ℝ)) := by
            dsimp [p, goal]; simp only [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((-(z : ℝ) ^ 43 + 3 + 2 * ((j : ℝ) + 1)) * (p.k : ℝ)) := by
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_right (by linarith) hkpos.le
    have hlt : Real.exp ((-(z : ℝ) ^ 43 + 3 + 2 * ((j : ℝ) + 1)) * (p.k : ℝ)) < Real.exp ((p.k : ℝ) / 4) := by
      apply Real.exp_lt_exp.mpr
      have hz43 : (z : ℝ) ≤ (z : ℝ) ^ 43 := le_self_pow₀ (by linarith) (by omega)
      have hcoef : -(z : ℝ) ^ 43 + 3 + 2 * ((j : ℝ) + 1) < 1 / 4 := by linarith
      have := mul_lt_mul_of_pos_right hcoef hkpos
      linarith
    linarith
  · -- Term 2
    have hterm2 : 2 * ((j : ℝ) * (T * (Real.exp R * R * (Real.exp R * DR ^ M)))) ≤
        Real.exp (((1 : ℝ) / (z : ℝ) + 1 / 8) * (p.k : ℝ)) := by
      have hre : 2 * ((j : ℝ) * (T * (Real.exp R * R * (Real.exp R * DR ^ M)))) ≤
          C_m * (T * B_H ^ (2 ^ m)) := by
        calc 2 * ((j : ℝ) * (T * (Real.exp R * R * (Real.exp R * DR ^ M))))
            ≤ 2 * ((j : ℝ) * (T * (Real.exp R * R * (Real.exp R * (DR ^ (j + 1) * B_H ^ (2 ^ m)))))) := by gcongr
          _ = C_m * (T * B_H ^ (2 ^ m)) := by dsimp [C_m]; ring
      refine hre.trans ?_
      calc C_m * (T * B_H ^ (2 ^ m))
          ≤ Real.exp ((1 / 16 : ℝ) * (p.k : ℝ)) *
              (Real.exp ((p.k : ℝ) / (z : ℝ)) * Real.exp ((1 / 16 : ℝ) * (p.k : ℝ))) := by gcongr
        _ = Real.exp (((1 : ℝ) / (z : ℝ) + 1 / 8) * (p.k : ℝ)) := by
            simp only [← Real.exp_add]; congr 1; ring
    have hlt : Real.exp (((1 : ℝ) / (z : ℝ) + 1 / 8) * (p.k : ℝ)) < Real.exp ((p.k : ℝ) / 4) := by
      apply Real.exp_lt_exp.mpr
      have : (1 : ℝ) / (z : ℝ) ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hz_ge20
      have := mul_lt_mul_of_pos_right (show (1 : ℝ) / (z : ℝ) + 1 / 8 < 1 / 4 by linarith) hkpos
      linarith
    linarith

theorem LWEstimates.assemblyStep : LWEstimates := by
  intro i K D d hi hk hD hd B hb
  have hr : 1 ≤ 1 + (K : ℝ) * B := le_add_of_nonneg_right (by positivity)
  refine (lw_small (i ^ K) D (by positivity) hD _ hr).mp (iterated ?_)
  filter_upwards [ev_nat (max 20 ((i + 1) * K * (d + 1) + (i + K * (i + 1)) * (d + 1) + 2))] with z hz
  have hz_ge20 : (20 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hz)
  have hz_big : (((i : ℝ) + 1) * (K : ℝ) * ((d : ℝ) + 1) + ((i : ℝ) + (K : ℝ) * ((i : ℝ) + 1)) * ((d : ℝ) + 1) + 2 : ℝ) ≤ (z : ℝ) := by
    have h := le_trans (le_max_right _ _) hz
    have h' : (((i + 1) * K * (d + 1) + (i + K * (i + 1)) * (d + 1) + 2 : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast h
    push_cast at h'; exact h'
  have hzpos : (0 : ℝ) < (z : ℝ) := by positivity
  let C_crude : ℝ := (1 + (i : ℝ) * Real.exp B) ^ K
  filter_upwards [ev_const_le_exp_k C_crude 1 (by norm_num), ev_nat 1] with m hCcrude hm1
  let p : Param := (z, m)
  intro h
  have hk_eq : (p.k : ℝ) = (m : ℝ) * (2 : ℝ) ^ m := k_cast z m
  have hkpos : (0 : ℝ) < (p.k : ℝ) := by rw [hk_eq]; positivity
  unfold LW.Inequality
  let A := Real.exp ((d + 1 : ℝ) * p.budget)
  have hA_ge1 : 1 ≤ A := Real.one_le_exp (by dsimp [p, budget, k, L]; positivity)
  have hAA : A ^ i * A = Real.exp (((i + 1 : ℝ) * (d + 1 : ℝ) / (z : ℝ) ^ 54) * (p.k : ℝ)) := by
    dsimp [A, p, budget]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hT_eq : (A ^ i * A) ^ K = Real.exp (((K : ℝ) * (i + 1 : ℝ) * (d + 1 : ℝ) / (z : ℝ) ^ 54) * (p.k : ℝ)) := by
    rw [hAA, ← Real.exp_nat_mul]; congr 1; ring
  have hCcrude' : C_crude ≤ Real.exp (1 * (p.k : ℝ)) := by rw [hk_eq]; exact hCcrude
  apply h
  · rw [hT_eq]; exact Real.one_le_exp (by positivity)
  · rw [hT_eq]
    apply Real.exp_le_exp.mpr
    have hz54 : (z : ℝ) ^ 54 = (z : ℝ) * (z : ℝ) ^ 53 := by ring
    have hle : (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) ≤ (z : ℝ) ^ 53 := by
      have h1 : (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) ≤ (z : ℝ) := by
        have : 0 ≤ ((i : ℝ) + (K : ℝ) * ((i : ℝ) + 1)) * ((d : ℝ) + 1) := by positivity
        linarith
      exact h1.trans (le_self_pow₀ (by linarith) (by omega))
    have hdiv : (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) / (z : ℝ) ^ 54 ≤ 1 / (z : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hzpos, one_mul, hz54, mul_comm (z : ℝ)]
      exact mul_le_mul_of_nonneg_right hle hzpos.le
    have : (p.k : ℝ) / (z : ℝ) = (1 / (z : ℝ)) * (p.k : ℝ) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hdiv hkpos.le
  · unfold precision LW.crude; positivity
  · have hcr : LW.crude i B (A ^ i * A) ≤ (1 + (i : ℝ) * Real.exp B) * (A ^ i * A) := by
      unfold LW.crude
      have hge1 : 1 ≤ A ^ i * A := by
        have := one_le_pow₀ hA_ge1 (n := i); nlinarith
      linarith
    have hcrK : (LW.crude i B (A ^ i * A)) ^ K ≤ C_crude * (A ^ i * A) ^ K := by
      calc (LW.crude i B (A ^ i * A)) ^ K
          ≤ ((1 + (i : ℝ) * Real.exp B) * (A ^ i * A)) ^ K := pow_le_pow_left₀ (by unfold LW.crude; positivity) hcr K
        _ = C_crude * (A ^ i * A) ^ K := by dsimp [C_crude]; rw [mul_pow]
    have hAp_nn : 0 ≤ A ^ i * p.precision := mul_nonneg (pow_nonneg (by linarith) i) (precision_pos' p).le
    calc A ^ i * p.precision * (LW.crude i B (A ^ i * A)) ^ K
        ≤ A ^ i * p.precision * (C_crude * (A ^ i * A) ^ K) := mul_le_mul_of_nonneg_left hcrK hAp_nn
      _ ≤ A ^ i * p.precision * (Real.exp (1 * (p.k : ℝ)) * (A ^ i * A) ^ K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCcrude' (by rw [hT_eq]; exact Real.exp_nonneg _)) hAp_nn
      _ = Real.exp (((i : ℝ) * (d + 1 : ℝ) / (z : ℝ) ^ 54 - (z : ℝ) ^ 44 + 1 +
            (K : ℝ) * (i + 1 : ℝ) * (d + 1 : ℝ) / (z : ℝ) ^ 54) * (p.k : ℝ)) := by
          rw [hT_eq]; dsimp [A, p, budget, precision]
          rw [← Real.exp_nat_mul]; simp only [← Real.exp_add]; congr 1; ring
      _ ≤ p.goal := by
          dsimp [p, goal]; apply Real.exp_le_exp.mpr
          have hfrac : ((i : ℝ) * ((d : ℝ) + 1) + (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1)) / (z : ℝ) ^ 54 ≤ 1 := by
            rw [div_le_one (by positivity)]
            have h1 : (i : ℝ) * ((d : ℝ) + 1) + (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) ≤ (z : ℝ) := by
              have : 0 ≤ ((i : ℝ) + 1) * (K : ℝ) * ((d : ℝ) + 1) := by positivity
              linarith
            exact h1.trans (le_self_pow₀ (by linarith) (by omega))
          have hz44 : (z : ℝ) ^ 44 = (z : ℝ) * (z : ℝ) ^ 43 := by ring
          have hz43 : (20 : ℝ) ≤ (z : ℝ) ^ 43 := le_trans hz_ge20 (le_self_pow₀ (by linarith) (by omega))
          have hcoef : (i : ℝ) * ((d : ℝ) + 1) / (z : ℝ) ^ 54 - (z : ℝ) ^ 44 + 1 +
              (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) / (z : ℝ) ^ 54 ≤ -((z : ℝ) ^ 43) := by
            have hsum : (i : ℝ) * ((d : ℝ) + 1) / (z : ℝ) ^ 54 +
                (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) / (z : ℝ) ^ 54 ≤ 1 := by
              rw [← add_div]; exact hfrac
            rw [hz44]
            have : 2 * (z : ℝ) ^ 43 ≤ (z : ℝ) * (z : ℝ) ^ 43 :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            linarith
          have hmul := mul_le_mul_of_nonneg_right hcoef hkpos.le
          linarith

end OAI.NumberTheory.Transcendence.Exponential.ME
end



end

theorem OMA.solution : OMA.R_oeis_a342011_R1.H2 :=
  OAI.NumberTheory.Transcendence.Exponential.BasicExclusion.assemblyStep
    (OAI.NumberTheory.Transcendence.Exponential.ME.TateSeparation.assemblyStep
      OAI.NumberTheory.Transcendence.Exponential.ME.Rank.assemblyStep
      OAI.NumberTheory.Transcendence.Exponential.ME.ArcEstimates.assemblyStep
      (OAI.NumberTheory.Transcendence.Exponential.ME.Auxiliary.assemblyStep
        OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assemblyStep
        OAI.NumberTheory.Transcendence.Exponential.ME.AuxEstimates.assemblyStep))
    (OAI.NumberTheory.Transcendence.Exponential.ME.ExpSeparation.assemblyStep
      OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assemblyStep
      (OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation.assemblyStep
        OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assemblyStep
        OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates.assemblyStep))
