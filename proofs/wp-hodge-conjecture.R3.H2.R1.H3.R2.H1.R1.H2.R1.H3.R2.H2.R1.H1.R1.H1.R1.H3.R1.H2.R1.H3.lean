import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @Zihanbubu
/-!
# Iterated support for pulled-back zero cochains

Uses the ordered cap and localization through the prescribed-section
lemma of @Zihanbubu in #420022, including support ingredients there
from @vavo and #408788. The iterated argument is in LastCap below.

Pass to the sum of the supported span and the boundary subspace.
One cap by a closed two-cochain lowers this filtration. A zero-cochain
killing boundaries preserves it. Coassociativity on the nose, with the
shared vertices kept, identifies the iterated operation with the one
in the problem. No regularity of the support is needed.
-/

/- Localization ingredients adapted from our #408788. -/
namespace Lift
-- Step wp-hodge-conjecture.R3.H2.R2.H2.R2.H1.R1.H3.R1.H2: hypothesis H2 of reduction wp-hodge-conjecture.R3.H2.R2.H2.R2.H1.R1.H3.R1
-- Credit: @Zihanbubu
-- H2 := ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →   let E := HSpace n   let Z := fun α : Chain 2 E →ₗ[ℚ] ℚ =>     ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b → α (boundary 2 b) = 0   let cap := fun (j : ℕ) (β : Chain 2 E →ₗ[ℚ] ℚ) =>     Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>       let f : C(BarySimplex 2, BarySimplex (2*j+2)) :=         ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*j+3))),           _root_.stdSimplex.continuous_map _⟩       let g : C(BarySimplex (2*j), BarySimplex (2*j+2)) :=         ⟨_root_.stdSimplex.map (fun i : Fin (2*j+1) => (⟨2+i.val, by omega⟩ : Fin (2*j+3))),           _root_.stdSimplex.continuous_map _⟩       β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))   let A := fun (T : Set E) (j : ℕ) =>     Submodule.span ℚ {c : Chain (2*j) E |       (∃ b, ChainIn T b ∧ boundary (2*j) b = c) ∨       ∃ Y, Y ⊆ T ∧ SmallSupport n j Y ∧ ChainIn Y c ∧ IsCycle c}   ∀ j α, Z α → ∀ v ∈ A X (j+1), cap j α v ∈ A X j


/-!
Full proof of H2 of #405120. Cut by one hyperplane, explicitly
contract the affine complement, and correct the cocycle by a
coboundary. Prove the ordered cap differential formula and localize
the corrected cap by small chains. Prove small chains by induction
using a prism with short time intervals. A neighborhood of the
section can be moved onto it using two ambient retractions.

For the retractions I use the polynomial descent proof of @drdedge
in #402693 as reproduced in #406444. The DivisorProjective facts
come from @matthewalbert-tech and the homogeneous evaluation lemma
from #110080 and the support dimension development.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8b7ad01cd916f45c92b82c5b85df8c84def7fb6d/proofs/wp-hodge-conjecture.R1.H1.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
For projective coordinate conventions see #399891, #327251.
For background see Hatcher, Algebraic Topology, Sections 2.1 and 3.3.
The prism and small chains constructions are shared with my proofs
on other branches of this question. Original statement #36594.
-/
namespace DivisorProjective
open OMA.S_wp_hodge_conjecture
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) = (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [projPt]
  ring

/-- A linear equation vanishing at one lift vanishes at every lift of the same point. -/
theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero' hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

end DivisorProjective

namespace SupportDimension.Facts
open OMA.S_wp_hodge_conjecture
theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

end SupportDimension.Facts
-- PolynomialGrowth
section
noncomputable section
namespace SmallJet
open MvPolynomial
variable {I : Type} [Fintype I]

def value (p : MvPolynomial I ℝ) (x : I → ℝ) : ℝ := aeval x p
def grad (p : MvPolynomial I ℝ) (x : I → ℝ) : I → ℝ :=
  fun i => value (pderiv i p) x

omit [Fintype I] in
lemma value_continuous (p : MvPolynomial I ℝ) : Continuous (value p) := by
  change Continuous (fun x : I → ℝ => aeval x p)
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (continuous_apply i)

omit [Fintype I] in
lemma grad_continuous (p : MvPolynomial I ℝ) : Continuous (grad p) :=
  continuous_pi fun i => value_continuous (pderiv i p)

omit [Fintype I] in
lemma growth (q : MvPolynomial I ℝ) :
    ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ n ≠ 0 ∧ ∀ a : ℝ, 1 ≤ a →
    ∀ y : I → ℝ, (∀ i, |y i| ≤ a) → |aeval y q| ≤ C * a^n := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨max |c| 1, 1, le_max_right _ _, one_ne_zero, ?_⟩
    intro a ha y hy
    rw [aeval_C, pow_one]
    change |c| ≤ max |c| 1 * a
    exact (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) ha)
  | add p q hp hq =>
    obtain ⟨C,m,hC,hm,hp⟩ := hp
    obtain ⟨D,n,hD,hn,hq⟩ := hq
    refine ⟨C+D,m+n,by linarith, by omega, ?_⟩
    intro a ha y hy
    rw [map_add, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ((hp _ ha y hy).trans ?_)
      ((hq _ ha y hy).trans ?_))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (Nat.le_add_right _ _)) (by linarith)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (Nat.le_add_left _ _)) (by linarith)
  | mul_X p i hp =>
    obtain ⟨C,m,hC,hm,hp⟩ := hp
    refine ⟨C,m+1,hC,Nat.succ_ne_zero _,?_⟩
    intro a ha y hy
    rw [map_mul, aeval_X, abs_mul, pow_succ, ← mul_assoc]
    have ha' : 0 ≤ a := by linarith
    have hc' : 0 ≤ C := by linarith
    exact mul_le_mul (hp _ ha y hy) (hy i) (abs_nonneg _) (by positivity)

end SmallJet
end
end

-- RealEncoding
section
noncomputable section
namespace SmallJet
open Set MvPolynomial
variable {I J : Type} [Fintype I]

/-- The vanishing ideal is finitely generated. A sum of squares of
generators gives a single nonnegative defining polynomial. -/
lemma real_equations {Z : Set (I → ℝ)}
    (test : ∀ x, (∀ p : MvPolynomial I ℝ, (∀ z ∈ Z, aeval z p = 0) → aeval x p = 0) →
      x ∈ Z) :
    ∃ p : MvPolynomial I ℝ, (∀ x, 0 ≤ value p x) ∧ ∀ x, x ∈ Z ↔ value p x = 0 := by
  classical
  let A : Ideal (MvPolynomial I ℝ) := ⨅ z : Z, RingHom.ker (aeval (R := ℝ) z.val)
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian A
  refine ⟨∑ p ∈ s, p^2,?_,?_⟩
  · intro x
    simp only [value,map_sum,map_pow]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  intro x
  simp only [value,map_sum,map_pow,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),sq_eq_zero_iff]
  constructor
  · intro hx p hp
    have mem : p ∈ A := by
      rw [← hs]
      exact Submodule.subset_span (show p ∈ (↑s : Set (MvPolynomial I ℝ)) from hp)
    exact RingHom.mem_ker.mp (Ideal.mem_iInf.mp mem ⟨x,hx⟩)
  · intro vanish
    have le : A ≤ RingHom.ker (aeval (R := ℝ) x) := by
      rw [← hs]
      exact Submodule.span_le.mpr (fun p hp => RingHom.mem_ker.mpr (vanish p hp))
    apply test
    intro p hp
    exact RingHom.mem_ker.mp (le (Ideal.mem_iInf.mpr fun z => RingHom.mem_ker.mpr (hp _ z.property)))

def flat (z : J → ℂ) : J × Bool → ℝ :=
  fun i => if i.2 then (z i.1).re else (z i.1).im

def unflat (x : J × Bool → ℝ) : J → ℂ :=
  fun i => ⟨x (i,true), x (i,false)⟩

lemma flat_continuous : Continuous (flat (J := J)) := by
  apply continuous_pi
  rintro ⟨i,b⟩
  cases b
  · exact Complex.continuous_im.comp (continuous_apply i)
  · exact Complex.continuous_re.comp (continuous_apply i)

lemma unflat_continuous : Continuous (unflat (J := J)) := by
  apply continuous_pi
  intro i
  have e : (fun x : J × Bool → ℝ => unflat x i) =
      (fun x => (x (i,true) : ℂ) + (x (i,false) : ℂ) * Complex.I) :=
    funext fun x => (Complex.re_add_im (unflat x i)).symm
  rw [e]
  exact (Complex.continuous_ofReal.comp (continuous_apply (i,true))).add
    ((Complex.continuous_ofReal.comp (continuous_apply (i,false))).mul continuous_const)

@[simp] lemma flat_unflat (x : J × Bool → ℝ) : flat (unflat x) = x := by
  funext i
  rcases i with ⟨i,b⟩
  cases b <;> rfl

@[simp] lemma unflat_flat (z : J → ℂ) : unflat (flat z) = z := by
  funext i
  rfl

/-- A complex-valued polynomial function in real coordinates. -/
def Poly (f : (J → ℂ) → ℂ) : Prop :=
  ∃ a b : MvPolynomial (J × Bool) ℝ,
    (∀ z, aeval (flat z) a = (f z).re) ∧ (∀ z, aeval (flat z) b = (f z).im)

variable {f g : (J → ℂ) → ℂ}

lemma Poly.const (c : ℂ) : Poly (fun _ : J → ℂ => c) :=
  ⟨C c.re, C c.im, fun _ => by rw [aeval_C]; rfl, fun _ => by rw [aeval_C]; rfl⟩

lemma Poly.coord (i : J) : Poly (fun z => z i) :=
  ⟨X (i,true), X (i,false), fun _ => aeval_X _ _, fun _ => aeval_X _ _⟩

lemma Poly.add (hf : Poly f) (hg : Poly g) : Poly fun z => f z + g z := by
  obtain ⟨a,b,ar,bi⟩ := hf
  obtain ⟨c,d,cr,di⟩ := hg
  exact ⟨a+c,b+d,fun z => by rw [map_add, ar, cr, Complex.add_re],
    fun z => by rw [map_add, bi, di, Complex.add_im]⟩

lemma Poly.sub (hf : Poly f) (hg : Poly g) : Poly fun z => f z - g z := by
  obtain ⟨a,b,ar,bi⟩ := hf
  obtain ⟨c,d,cr,di⟩ := hg
  exact ⟨a-c,b-d,fun z => by rw [map_sub, ar, cr, Complex.sub_re],
    fun z => by rw [map_sub, bi, di, Complex.sub_im]⟩

lemma Poly.mul (hf : Poly f) (hg : Poly g) : Poly fun z => f z * g z := by
  obtain ⟨a,b,ar,bi⟩ := hf
  obtain ⟨c,d,cr,di⟩ := hg
  refine ⟨a*c-b*d,a*d+b*c,?_,?_⟩
  · intro z
    simp only [map_sub, map_mul, ar, cr, bi, di, Complex.mul_re]
  · intro z
    simp only [map_add, map_mul, ar, cr, bi, di, Complex.mul_im]

lemma Poly.conj (hf : Poly f) : Poly fun z => star (f z) := by
  obtain ⟨a,b,ar,bi⟩ := hf
  exact ⟨a,-b,fun z => by rw [ar]; rfl,
    fun z => by rw [map_neg,bi]; rfl⟩

lemma Poly.sum (u : I → (J → ℂ) → ℂ) (h : ∀ i, Poly (u i)) :
    Poly fun z => ∑ i, u i z := by
  classical
  suffices ∀ s : Finset I, Poly (fun z => ∑ i ∈ s, u i z) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Poly.const (J := J) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

omit [Fintype I] in
lemma Poly.eval (u : (J → ℂ) → I → ℂ) (hu : ∀ i, Poly (fun z => u z i))
    (p : MvPolynomial I ℂ) : Poly (fun z => MvPolynomial.eval (u z) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact Poly.const c
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp => simp only [map_mul, eval_X]; exact hp.mul (hu j)

end SmallJet
end
end

-- LogGraph
section
/-!
A global polynomial certificate for the gradient inequality.
The algebra of functions on the logarithmic gradient graph is finite type.
Every point has an invertible function value in the full function ring,
so this value acts regularly on its subalgebra. The unit hypothesis then
proves invertibility in the finite type algebra itself.
-/

noncomputable section
namespace SmallJet
open MvPolynomial
open scoped nonZeroDivisors

variable {k I : Type} [Field k] [Fintype I]

def logGraph (p : MvPolynomial I k) (x : I → k) : I ⊕ I → k :=
  Sum.elim x fun i => aeval x (pderiv i p) / aeval x p

theorem log_certificate_of_units (p : MvPolynomial I k)
    (units : ∀ {R : Type} [CommRing R] [Algebra k R] [Algebra.FiniteType k R] (x : I → R),
      (∀ i, aeval x p ∣ aeval x (pderiv i p)) → aeval x p ∈ R⁰ → IsUnit (aeval x p)) :
    ∃ q : MvPolynomial (I ⊕ I) k, ∀ x : I → k, aeval x p ≠ 0 →
      aeval x p * aeval (logGraph p x) q = 1 := by
  let D := {x : I → k // aeval x p ≠ 0}
  let v : (I ⊕ I) → D → k := fun i x => logGraph p x.val i
  let f : MvPolynomial (I ⊕ I) k →ₐ[k] (D → k) := aeval v
  let R := f.range
  have : Algebra.FiniteType k R :=
    Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  let z (i : I ⊕ I) : R := f.rangeRestrict (X i)
  let φ (a : D) : R →ₐ[k] k := (Pi.evalAlgHom k (fun _ : D => k) a).comp f.range.val
  have ev (a : D) (q : MvPolynomial (I ⊕ I) k) :
      φ a (f.rangeRestrict q) = aeval (logGraph p a.val) q := by
    change Pi.evalAlgHom k (fun _ : D => k) a (aeval v q) = _
    rw [comp_aeval_apply]
    rfl
  have ex (a : D) (q : MvPolynomial I k) : φ a (aeval (z ∘ Sum.inl) q) = aeval a.val q := by
    rw [comp_aeval_apply]
    have h (i : I) : φ a (z (.inl i)) = a.val i := by rw [ev, aeval_X]; rfl
    rw [show (fun i => φ a ((z ∘ Sum.inl) i)) = a.val from funext h]
  have grad (i) : aeval (z ∘ Sum.inl) p ∣ aeval (z ∘ Sum.inl) (pderiv i p) := by
    refine ⟨z (.inr i), Subtype.ext ?_⟩
    funext a
    change φ a _ = φ a (aeval (z ∘ Sum.inl) p * z (.inr i))
    rw [map_mul, ex, ex]
    have ey : φ a (z (.inr i)) = aeval a.val (pderiv i p) / aeval a.val p := by
      rw [ev, aeval_X]; rfl
    rw [ey, mul_div_cancel₀ _ a.property]
  have reg : aeval (z ∘ Sum.inl) p ∈ (↥R)⁰ := by
    rw [mem_nonZeroDivisors_iff_right]
    intro b hb
    apply Subtype.ext
    funext a
    have h := congrArg (φ a) hb
    rw [map_mul, ex, map_zero] at h
    exact (mul_eq_zero.mp h).resolve_right a.property
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp (units _ grad reg)
  obtain ⟨q, hq⟩ := f.rangeRestrict_surjective b
  rw [← hq] at hb
  refine ⟨q, ?_⟩
  intro x hx
  have h := congrArg (φ ⟨x,hx⟩) hb
  rw [map_mul, ex, ev, map_one] at h
  exact h

end SmallJet
end
end

-- PowerGradient
section
noncomputable section
namespace SmallJet
open MvPolynomial
variable {I : Type} [Fintype I]

def LogCertificate (p : MvPolynomial I ℝ) : Prop :=
  ∃ q : MvPolynomial (I ⊕ I) ℝ, ∀ x : I → ℝ, aeval x p ≠ 0 →
    aeval x p * aeval (logGraph p x) q = 1

/-- Quantitative polynomial gradient inequality on a bounded box.
No smoothness of the zero locus is required. -/
theorem gradient_power (p : MvPolynomial I ℝ) (cert : LogCertificate p) (M : ℝ) (hM : 1 ≤ M) :
    ∃ (C δ : ℝ) (n : ℕ), 1 ≤ C ∧ 0 < δ ∧ n ≠ 0 ∧
      ∀ x : I → ℝ, ‖x‖ ≤ M → 0 < value p x → value p x < δ →
        value p x ≤ C * (value p x) ^ (n⁻¹ : ℝ) * ‖grad p x‖ := by
  obtain ⟨q, hq⟩ := cert
  obtain ⟨C, n, hC, hn, hg⟩ := growth q
  have hM' : 0 < M := by linarith
  have hC' : 0 < C := by linarith
  refine ⟨C, (C * M^n)⁻¹, n, hC, by positivity, hn, ?_⟩
  intro x hx hf hδ
  let a := ‖grad p x‖ / value p x
  have ha : 0 ≤ a := div_nonneg (norm_nonneg _) hf.le
  have lower : 1 ≤ value p x * (C * (max M a)^n) := by
    have h := hq x hf.ne'
    change value p x * _ = 1 at h
    have ub : |aeval (logGraph p x) q| ≤ C * (max M a)^n := by
      apply hg _ (hM.trans (le_max_left _ _)) _
      intro i
      cases i with
      | inl i =>
        change |x i| ≤ _
        rw [← Real.norm_eq_abs]
        exact ((norm_le_pi_norm x i).trans hx).trans (le_max_left _ _)
      | inr i =>
        change |grad p x i / value p x| ≤ _
        rw [abs_div, abs_of_pos hf, ← Real.norm_eq_abs]
        exact (div_le_div_of_nonneg_right (norm_le_pi_norm _ i) hf.le).trans (le_max_right _ _)
    exact h.ge.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ub) hf.le)
  have hMa : M ≤ a := by
    by_contra! lt
    rw [max_eq_left lt.le] at lower
    rw [← one_div, lt_div_iff₀ (by positivity)] at hδ
    exact lower.not_gt hδ
  rw [max_eq_right hMa] at lower
  let u := value p x ^ (n⁻¹ : ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg hf.le _
  have eu : u^n = value p x := Real.rpow_inv_natCast_pow hf.le hn
  have bound : 1 ≤ (C * u * a)^n := by
    rw [mul_pow, mul_pow, eu]
    calc
      _ ≤ value p x * (C * a^n) := lower
      _ = C * value p x * a^n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_self_pow₀ hC hn) hf.le) (pow_nonneg ha _)
  have b : 1 ≤ C * u * a := by
    by_contra! lt
    exact bound.not_gt (pow_lt_one₀ (by positivity) lt hn)
  change 1 ≤ C * u * (‖grad p x‖ / value p x) at b
  rw [← mul_div_assoc, le_div_iff₀ hf, one_mul] at b
  exact b

lemma root_slope (n : ℕ) {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) :
    u * (u^n - v^n) ≤ n * u^n * (u-v) := by
  have hu := hv.trans hvu
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih hu
    have h₂ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hvu n) (sub_nonneg.mpr hvu)) hu
    rw [Nat.cast_succ, pow_succ, pow_succ]
    linarith only [h₁,h₂]

lemma potential_decrease {x y g C η : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hg : 0 ≤ g) (hC : 0 ≤ C) (hη : 0 < η)
    (descent : y + η/2 * g^2 ≤ x)
    (grad : 0 < x → x ≤ C * x^(n⁻¹ : ℝ) * g) :
    η * g ≤ 2 * n * C * x^(n⁻¹ : ℝ) - 2 * n * C * y^(n⁻¹ : ℝ) := by
  have yx : y ≤ x := le_trans (le_add_of_nonneg_right (by positivity)) descent
  let u := x^(n⁻¹ : ℝ)
  let v := y^(n⁻¹ : ℝ)
  have hv : 0 ≤ v := Real.rpow_nonneg hy _
  have hvu : v ≤ u := Real.rpow_le_rpow hy yx (by positivity)
  by_cases nz : g = 0
  · rw [nz, mul_zero, sub_nonneg]
    exact mul_le_mul_of_nonneg_left hvu (by positivity)
  have gp : 0 < g := lt_of_le_of_ne hg (Ne.symm nz)
  have xp : 0 < x := lt_of_lt_of_le (by positivity) descent
  have up : 0 < u := Real.rpow_pos_of_pos xp _
  have slope : u * (x-y) ≤ n * x * (u-v) := by
    have h := root_slope n hv hvu
    rw [show u^n = x from Real.rpow_inv_natCast_pow hx hn,
        show v^n = y from Real.rpow_inv_natCast_pow hy hn] at h
    exact h
  have h₁ := mul_le_mul_of_nonneg_left (show η/2 * g^2 ≤ x-y from by linarith) up.le
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (grad xp) (Nat.cast_nonneg n)) (sub_nonneg.mpr hvu)
  apply le_of_mul_le_mul_left _ (show 0 < u * g by positivity)
  change u * g * (η * g) ≤ u * g * (2 * n * C * u - 2 * n * C * v)
  change (n:ℝ) * x * (u-v) ≤ n * (C * u * g) * (u-v) at h₂
  linarith only [h₁, slope, h₂]

end SmallJet
end
end

-- PolynomialStep
section
/-! Elementary Taylor control and a fixed gradient descent step in the
sup norm. Only polynomial arithmetic and compactness are used here. -/

noncomputable section
namespace SmallJet
open MvPolynomial Metric
variable {I : Type} [Fintype I]

def first (p : MvPolynomial I ℝ) (x h : I → ℝ) : ℝ :=
  ∑ i, h i * grad p x i

lemma first_mul (p : MvPolynomial I ℝ) (j : I) (x h : I → ℝ) :
    first (p * X j) x h = first p x h * x j + h j * value p x := by
  classical
  simp only [first, grad, value, pderiv_mul, map_add, map_mul, aeval_X, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · rw [Finset.sum_eq_single j]
    · rw [pderiv_X_self, map_one, mul_one]
    · intro i _ h
      rw [pderiv_X_of_ne (Ne.symm h), map_zero, mul_zero, mul_zero]
    · simp

lemma taylor (p : MvPolynomial I ℝ) (M : ℝ) (hM : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x h : I → ℝ, ‖x‖ ≤ M → ‖h‖ ≤ 1 →
    |value p (x+h) - value p x| ≤ C * ‖h‖ ∧
    |value p (x+h) - value p x - first p x h| ≤ C * ‖h‖^2 := by
  have hM' : 0 ≤ M := by linarith
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨1, le_rfl, ?_⟩
    intro x h hx hh
    simp [value, first, grad]
  | add p q hp hq =>
    obtain ⟨C, hC, cp⟩ := hp
    obtain ⟨D, hD, dq⟩ := hq
    refine ⟨C+D, by linarith, ?_⟩
    intro x h hx hh
    obtain ⟨p₁,p₂⟩ := cp x h hx hh
    obtain ⟨q₁,q₂⟩ := dq x h hx hh
    have v (y) : value (p+q) y = value p y + value q y := map_add _ _ _
    have e : first (p+q) x h = first p x h + first q x h := by
      simp only [first, grad, value, map_add, mul_add, Finset.sum_add_distrib]
    rw [v, v, e, add_sub_add_comm, add_sub_add_comm, add_mul, add_mul]
    exact ⟨(abs_add_le _ _).trans (add_le_add p₁ q₁),
      (abs_add_le _ _).trans (add_le_add p₂ q₂)⟩
  | mul_X p j ih =>
    obtain ⟨C, hC, cp⟩ := ih
    have hc : 0 ≤ C := by linarith
    obtain ⟨D, ub⟩ := (isCompact_closedBall (0 : I → ℝ) (M+1)).exists_bound_of_continuousOn
      (value_continuous p).continuousOn
    let B := max D C
    have hb : C ≤ B := le_max_right _ _
    refine ⟨C*M+B, by linarith [mul_nonneg hc hM'], ?_⟩
    intro x h hx hh
    have hxi : |x j| ≤ M := by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ j).trans hx
    have hhi : |h j| ≤ ‖h‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ j
    have ub' : |value p (x+h)| ≤ B := by
      rw [← Real.norm_eq_abs]
      exact (ub _ (by rw [mem_closedBall, dist_zero_right]
                      exact (norm_add_le _ _).trans (add_le_add hx hh))).trans (le_max_left _ _)
    obtain ⟨p₁,p₂⟩ := cp x h hx hh
    have v (y) : value (p * X j) y = value p y * y j := by simp [value]
    rw [v, v, Pi.add_apply, first_mul]
    constructor
    · rw [show value p (x+h)*(x j+h j)-value p x*x j =
          (value p (x+h)-value p x)*x j + value p (x+h)*h j by ring,
        add_mul (C*M) B]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, mul_right_comm C M]
      exact add_le_add (mul_le_mul p₁ hxi (abs_nonneg _) (by positivity))
        (mul_le_mul ub' hhi (abs_nonneg _) (hc.trans hb))
    · rw [show value p (x+h)*(x j+h j)-value p x*x j -
          (first p x h*x j + h j*value p x) =
          (value p (x+h)-value p x-first p x h)*x j +
            (value p (x+h)-value p x)*h j by ring,
        add_mul (C*M) B]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, mul_right_comm C M]
      refine add_le_add (mul_le_mul p₂ hxi (abs_nonneg _) (by positivity)) ?_
      calc
        _ ≤ B * ‖h‖ * ‖h‖ := mul_le_mul
          (p₁.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
          hhi (abs_nonneg _) (mul_nonneg (hc.trans hb) (norm_nonneg _))
        _ = _ := by ring

lemma norm_sq_le_sum (g : I → ℝ) : ‖g‖^2 ≤ ∑ i, g i ^ 2 := by
  classical
  have nonneg : 0 ≤ ∑ i, g i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h : ‖g‖ ≤ Real.sqrt (∑ i, g i ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ => sq_nonneg (g i))
      (Finset.mem_univ i))
  simpa only [Real.sq_sqrt nonneg] using pow_le_pow_left₀ (norm_nonneg _) h 2

def step (p : MvPolynomial I ℝ) (η : ℝ) (x : I → ℝ) :=
  x + (-η) • grad p x

omit [Fintype I] in
lemma step_continuous (p : MvPolynomial I ℝ) (η : ℝ) : Continuous (step p η) :=
  continuous_id.add ((continuous_const (y := -η)).smul (grad_continuous p))

lemma step_dist (p : MvPolynomial I ℝ) (x : I → ℝ) {η : ℝ} (hη : 0 < η) :
    dist x (step p η x) = η * ‖grad p x‖ := by
  rw [step, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
    norm_neg, Real.norm_eq_abs, abs_of_pos hη]

theorem descent (p : MvPolynomial I ℝ) (M : ℝ) (hM : 1 ≤ M) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : I → ℝ, ‖x‖ ≤ M →
      value p (step p η x) + η / 2 * ‖grad p x‖^2 ≤ value p x := by
  obtain ⟨C,hC,ht⟩ := taylor p M hM
  obtain ⟨D,bound⟩ := (isCompact_closedBall (0 : I → ℝ) M).exists_bound_of_continuousOn
    (grad_continuous p).continuousOn
  let B := max (2*C) D
  have b : 2*C ≤ B := le_max_left _ _
  have pos : 0 < B := by linarith
  let η := B⁻¹
  have hη : 0 < η := inv_pos.mpr pos
  refine ⟨η,hη,?_⟩
  intro x hx
  let g := grad p x
  have gn : ‖g‖ ≤ B :=
    (bound _ (by rw [mem_closedBall, dist_zero_right]; exact hx)).trans (le_max_right _ _)
  have norm : ‖(-η) • g‖ = η * ‖g‖ := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos hη]
  have small : ‖(-η) • g‖ ≤ 1 := by
    rw [norm]
    exact (mul_le_mul_of_nonneg_left gn hη.le).trans_eq (inv_mul_cancel₀ pos.ne')
  have lin : first p x ((-η) • g) ≤ -(η * ‖g‖^2) := by
    have eq : first p x ((-η) • g) = -η * ∑ i, g i ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change ((-η)*g i)*g i = -η * (g i)^2
      ring
    rw [eq, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (norm_sq_le_sum _) hη.le)
  have er := (le_abs_self _).trans (ht x ((-η) • g) hx small).2
  rw [norm] at er
  have bound' : C * η ≤ 1/2 := by
    change C * B⁻¹ ≤ _
    rw [← div_eq_mul_inv, div_le_iff₀ pos]
    linarith
  have aux := mul_le_mul_of_nonneg_right bound' (show 0 ≤ η * ‖g‖^2 by positivity)
  change value p (x + (-η) • g) + η / 2 * ‖g‖^2 ≤ value p x
  linarith only [er, lin, aux]

end SmallJet
end
end

-- DescentLimit
section
/-!
A fixed-step iteration gives a continuous retraction provided the length
is paid for by a decreasing potential. There is no appeal to a flow
on the singular zero locus.
-/

noncomputable section
namespace SmallJet
open Set Filter Metric
open scoped Topology

variable {E : Type} [MetricSpace E] [CompleteSpace E] [Nonempty E]

theorem descent_limit (T : E → E) (P B : E → ℝ) (ct : Continuous T)
    (cp : Continuous P) (cb : Continuous B) (nn : ∀ x, 0 ≤ P x)
    (hb : ∀ x, B x < 0 → B (T x) ≤ B x)
    (dec : ∀ x, B x < 0 → dist x (T x) ≤ P x - P (T x))
    (stationary : ∀ x, B x < 0 → T x = x → P x = 0) :
    ∃ r : E → E, ContinuousOn r {x | B x < 0} ∧
      (∀ x, B x < 0 → P (r x) = 0) ∧
      ∀ x, B x < 0 → P x = 0 → r x = x := by
  let s (x : E) (n : ℕ) := T^[n] x
  have step (x n) : s x (n+1) = T (s x n) := Function.iterate_succ_apply' _ _ _
  have inv (x) (hx : B x < 0) (n : ℕ) : B (s x n) ≤ B x := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [step]
      exact (hb _ (ih.trans_lt hx)).trans ih
  have bound (x) (hx : B x < 0) (m n : ℕ) (mn : m ≤ n) :
      dist (s x m) (s x n) ≤ P (s x m) - P (s x n) := by
    induction n, mn using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      rw [step]
      refine (dist_triangle _ (s x n) _).trans ?_
      linarith only [ih, dec _ ((inv x hx n).trans_lt hx)]
  have cauchy (x) (hx : B x < 0) : CauchySeq (s x) := by
    let p := fun n => P (s x n)
    have lower : BddBelow (range p) := ⟨0, by rintro _ ⟨n,rfl⟩; exact nn _⟩
    refine Metric.cauchySeq_iff'.mpr ?_
    intro ε hε
    obtain ⟨m, hm⟩ := exists_lt_of_ciInf_lt (show iInf p < iInf p + ε by linarith)
    refine ⟨m, ?_⟩
    intro n hn
    rw [dist_comm]
    refine (bound x hx m n hn).trans_lt ?_
    change p m - p n < ε
    linarith only [hm, ciInf_le lower n]
  let r (x) := limUnder atTop (s x)
  have conv (x) (hx : B x < 0) : Tendsto (s x) atTop (𝓝 (r x)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchy x hx))
  have zero (x) (hx : B x < 0) : P (r x) = 0 := by
    have h := conv x hx
    apply stationary
    · exact lt_of_le_of_lt (le_of_tendsto (cb.continuousAt.tendsto.comp h)
        (Eventually.of_forall (inv x hx))) hx
    · apply tendsto_nhds_unique (ct.continuousAt.tendsto.comp h)
      simpa only [Function.comp_def, step] using h.comp (tendsto_add_atTop_nat 1)
  have tail (x) (hx : B x < 0) (n : ℕ) : dist (s x n) (r x) ≤ P (s x n) := by
    refine le_of_tendsto (tendsto_const_nhds.dist (conv x hx)) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (bound _ hx n m hm).trans (sub_le_self _ (nn _))
  refine ⟨r, ?_, zero, ?_⟩
  · rw [Metric.continuousOn_iff']
    intro x hx ε hε
    have h := conv x hx
    have tend : Tendsto (fun n => P (s x n) + dist (s x n) (r x)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero x hx, dist_self, add_zero]
        using (cp.continuousAt.tendsto.comp h).add
          (h.dist (tendsto_const_nhds (x := r x)))
    obtain ⟨n, hn⟩ := (tend.eventually (gt_mem_nhds hε)).exists
    have cont : Continuous (fun y => P (s y n) + dist (s y n) (r x)) :=
      (cp.comp (ct.iterate n)).add ((ct.iterate n).dist continuous_const)
    have nb : ∀ᶠ y in 𝓝 x, P (s y n) + dist (s y n) (r x) < ε :=
      cont.continuousAt.eventually (gt_mem_nhds hn)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds nb] with y hy he
    exact (dist_triangle (r y) (s y n) (r x)).trans_lt (lt_of_le_of_lt
      (add_le_add_left (by rw [dist_comm]; exact tail _ hy n) _) he)
  · intro x hx hp
    have e : dist x (r x) ≤ 0 := (tail _ hx 0).trans_eq hp
    exact (dist_le_zero.mp e).symm

end SmallJet
end
end

-- RealRetract
section
noncomputable section
namespace SmallJet
open Set Metric MvPolynomial
variable {I : Type} [Fintype I]

/-- A compact real polynomial zero set is an ambient neighborhood retract.
The input may be reducible or singular, and p may vanish to high order. -/
theorem real_retract (p : MvPolynomial I ℝ) (cert : LogCertificate p) (nn : ∀ x, 0 ≤ value p x)
    {Z : Set (I → ℝ)} (hz : ∀ x, x ∈ Z ↔ value p x = 0) (hc : IsCompact Z) :
    ∃ (V : Set (I → ℝ)) (r : (I → ℝ) → I → ℝ), IsOpen V ∧ Z ⊆ V ∧
      ContinuousOn r V ∧ MapsTo r V Z ∧ ∀ x ∈ Z, r x = x := by
  obtain ⟨M₀, ub⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  let M := max M₀ 1 + 1
  have hM : 1 ≤ M := by unfold M; linarith [le_max_right M₀ 1]
  obtain ⟨C, δ, n, hC, hδ, hn, grad_est⟩ := gradient_power p cert M hM
  obtain ⟨η,hη,hd⟩ := descent p M hM
  have hC' : 0 < C := by linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let T := step p η
  let P := fun x => 2 * n * C * (value p x)^(n⁻¹ : ℝ)
  let B := fun x => max (‖x‖ + P x - M) (value p x - δ)
  have cp : Continuous P :=
    continuous_const.mul ((value_continuous p).rpow_const fun x => .inr (by positivity))
  have cb : Continuous B := ((continuous_id.norm.add cp).sub continuous_const).max
    ((value_continuous p).sub continuous_const)
  have pn (x) : 0 ≤ P x := mul_nonneg (by positivity) (Real.rpow_nonneg (nn x) _)
  have pz (x) : P x = 0 ↔ x ∈ Z := by
    rw [hz x]
    constructor
    · intro h
      by_contra nz
      exact (show 0 < P x from mul_pos (by positivity)
        (Real.rpow_pos_of_pos (lt_of_le_of_ne (nn x) (Ne.symm nz)) _)).ne' h
    · intro h
      unfold P
      rw [h, Real.zero_rpow (by positivity : (n⁻¹ : ℝ) ≠ 0), mul_zero]
  have inside (x) (hx : B x < 0) : ‖x‖ ≤ M ∧ value p x < δ := by
    obtain ⟨l,r⟩ := max_lt_iff.mp hx
    exact ⟨by linarith [pn x], by linarith⟩
  have dec (x) (hx : B x < 0) : dist x (T x) ≤ P x - P (T x) := by
    obtain ⟨a,b⟩ := inside x hx
    rw [show dist x (T x) = _ from step_dist p x hη]
    exact potential_decrease hn (nn x) (nn (T x)) (norm_nonneg _) hC'.le hη (hd x a)
      (fun pos => grad_est x a pos b)
  have drop (x) (hx : B x < 0) : B (T x) ≤ B x := by
    have hnorm : ‖T x‖ - ‖x‖ ≤ dist x (T x) := by
      rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le _ _
    apply max_le
    · apply le_trans _ (le_max_left _ _)
      linarith only [hnorm, dec x hx]
    · apply le_trans _ (le_max_right _ _)
      have h := hd x (inside x hx).1
      change value p (T x) + _ ≤ value p x at h
      have nn' : 0 ≤ η / 2 * ‖grad p x‖^2 := by positivity
      linarith only [h,nn']
  have fix (x) (hx : B x < 0) (e : T x = x) : P x = 0 := by
    rw [pz x, hz x]
    by_contra ne
    have pos := lt_of_le_of_ne (nn x) (Ne.symm ne)
    obtain ⟨a,b⟩ := inside x hx
    have gs := grad_est x a pos b
    have z : dist x (T x) = η * ‖grad p x‖ := step_dist p x hη
    rw [e, dist_self] at z
    have gz := (mul_eq_zero.mp z.symm).resolve_left hη.ne'
    rw [gz, mul_zero] at gs
    exact pos.not_ge gs
  obtain ⟨r, cr, rz, rf⟩ := descent_limit T P B (step_continuous _ _) cp cb pn drop dec fix
  have sub : Z ⊆ {x | B x < 0} := by
    intro x hx
    change B x < 0
    have h : ‖x‖ ≤ M₀ := ub x hx
    unfold B
    rw [(pz x).mpr hx, (hz x).mp hx]
    unfold M
    exact max_lt (by linarith [le_max_left M₀ 1]) (by linarith)
  exact ⟨_,r,isOpen_lt cb continuous_const,sub,cr,fun x hx => (pz _).mp (rz x hx),
    fun x hx => rf x (sub hx) ((pz x).mpr hx)⟩

end SmallJet
end
end

-- RealLocus
section
noncomputable section
namespace SmallJet
open Set MvPolynomial
variable {J : Type} [Fintype J]

lemma complex_retract (cert : ∀ p : MvPolynomial (J × Bool) ℝ, LogCertificate p)
    {Y : Set (J → ℂ)} (hc : IsCompact Y)
    (test : ∀ z, (∀ f, Poly f → (∀ y ∈ Y, f y = 0) → f z = 0) → z ∈ Y) :
    ∃ (V : Set (J → ℂ)) (r : (J → ℂ) → J → ℂ), IsOpen V ∧ Y ⊆ V ∧
      ContinuousOn r V ∧ MapsTo r V Y ∧ ∀ z ∈ Y, r z = z := by
  let Z := flat '' Y
  have real_test (x) (hx : ∀ p : MvPolynomial (J × Bool) ℝ,
      (∀ y ∈ Z, aeval y p = 0) → aeval x p = 0) : x ∈ Z := by
    refine ⟨unflat x, test _ ?_, flat_unflat _⟩
    rintro f ⟨a,b,ar,bi⟩ zero
    have ha := hx a (by rintro _ ⟨z,hz,rfl⟩; rw [ar, zero z hz, Complex.zero_re])
    have hb := hx b (by rintro _ ⟨z,hz,rfl⟩; rw [bi, zero z hz, Complex.zero_im])
    apply Complex.ext
    · rw [← ar, flat_unflat, ha, Complex.zero_re]
    · rw [← bi, flat_unflat, hb, Complex.zero_im]
  obtain ⟨p,nn,hp⟩ := real_equations real_test
  obtain ⟨V,r,op,sub,cr,rm,rf⟩ := real_retract p (cert p) nn hp (hc.image flat_continuous)
  refine ⟨flat ⁻¹' V, unflat ∘ r ∘ flat, op.preimage flat_continuous,
    fun y hy => sub (mem_image_of_mem _ hy), ?_, ?_, ?_⟩
  · exact unflat_continuous.comp_continuousOn
      (cr.comp flat_continuous.continuousOn (fun _ h => h))
  · intro y hy
    obtain ⟨z, hz, he⟩ := rm (show flat y ∈ V from hy)
    change unflat (r (flat y)) ∈ Y
    rwa [← he, unflat_flat]
  · intro y hy
    simp only [Function.comp_apply, rf _ (mem_image_of_mem _ hy), unflat_flat]

end SmallJet
end
end

-- MatrixEquations
section
/-!
Real polynomial equations for arbitrary projective supports in the
matrix model used by the statement. The diagonal multiplier in the
last equation also handles nonzero constant equations and empty loci.
-/

noncomputable section
namespace SmallJet
open Set MvPolynomial OMA.S_wp_hodge_conjecture DivisorProjective
variable {n : ℕ}

def col (j : Fin (n+1)) (x : HSpace n) : Fin (n+1) → ℂ :=
  fun i => x (i,j)

def rankEq (j : Fin (n+1)) (ab : Fin (n+1) × Fin (n+1)) (x : HSpace n) : ℂ :=
  x ab * (∑ i, col j x i * star (col j x i)) - col j x ab.1 * star (col j x ab.2)

lemma col_proj (j : Fin (n+1)) (v : Fin (n+1) → ℂ) :
    ∃ a : ℂ, col j (projPt v) = a • v := by
  refine ⟨star (v j) / (∑ i, v i * star (v i)), ?_⟩
  funext i
  simp only [col, projPt, Pi.smul_apply, smul_eq_mul]
  ring

lemma is_rank (j : Fin (n+1)) (ab : Fin (n+1) × Fin (n+1)) (v : Fin (n+1) → ℂ) :
    rankEq j ab (projPt v) = 0 := by
  obtain ⟨a, e⟩ := col_proj j v
  by_cases h : col j (projPt v) = 0
  · simp [rankEq, h]
  have ha : a ≠ 0 := fun z => h (e.trans (by rw [z,zero_smul]))
  have he : projPt (col j (projPt v)) = projPt v := by rw [e, projPt_smul _ ha]
  exact sub_eq_zero.mpr ((eq_div_iff (normSum_ne_zero' h)).mp (congrFun he.symm ab))

/-- Every projective common zero set is cut out in its matrix realization
by polynomial equations in the real and imaginary coordinates. -/
lemma projective_test {Y : Set (HSpace n)} (hY : ProjAlg n Y) (x : HSpace n)
    (test : ∀ f, Poly f → (∀ y ∈ Y, f y = 0) → f x = 0) : x ∈ Y := by
  obtain ⟨S,hom,desc⟩ := hY
  have trace : ∑ j, x (j,j) = 1 := by
    apply sub_eq_zero.mp
    apply test (fun y => (∑ j, y (j,j)) - 1)
      ((Poly.sum (fun j y => y (j,j)) (fun j => Poly.coord _)).sub (Poly.const 1))
    intro y hy
    obtain ⟨v,hv,rfl,_⟩ := (desc y).mp hy
    simp only [projPt, ← Finset.sum_div, div_self (normSum_ne_zero' hv), sub_self]
  obtain ⟨j,hj⟩ : ∃ j, x (j,j) ≠ 0 := by
    by_contra! hzero
    exact zero_ne_one ((Finset.sum_eq_zero fun i _ => hzero i).symm.trans trace)
  have nz : col j x ≠ 0 := fun e => hj (congrFun e j)
  refine (desc x).mpr ⟨col j x, nz, ?_, ?_⟩
  · funext ab
    apply Eq.symm
    apply (eq_div_iff (normSum_ne_zero' nz)).mpr
    apply sub_eq_zero.mp
    apply test (rankEq j ab)
    · exact ((Poly.coord ab).mul
        (Poly.sum (fun i y => col j y i * star (col j y i)) (fun i =>
          (Poly.coord (i,j)).mul (Poly.coord (i,j)).conj))).sub
          ((Poly.coord (ab.1,j)).mul (Poly.coord (ab.2,j)).conj)
    · intro y hy
      obtain ⟨v,_,rfl,_⟩ := (desc y).mp hy
      exact is_rank j ab v
  · intro p hp
    obtain ⟨d,hd⟩ := hom p hp
    apply (mul_eq_zero.mp (test (fun y => y (j,j) * eval (col j y) p)
      ((Poly.coord _).mul (Poly.eval (col j) (fun i => Poly.coord (i,j)) p)) ?_)).resolve_left hj
    intro y hy
    obtain ⟨v,_,rfl,hv⟩ := (desc y).mp hy
    obtain ⟨a,e⟩ := col_proj j v
    rw [e, SupportDimension.Facts.eval_smul hd, hv p hp,
      mul_zero, mul_zero]

/-- Compactness of the matrix model follows by using the sup-norm
unit sphere of homogeneous representatives. -/
theorem projective_compact {Y : Set (HSpace n)} (hY : ProjAlg n Y) : IsCompact Y := by
  obtain ⟨S,hom,desc⟩ := hY
  let Z := ⋂ p ∈ S, {z : Fin (n+1) → ℂ | eval z p = 0}
  have cl : IsClosed Z :=
    isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  let A := Metric.sphere (0 : Fin (n+1) → ℂ) 1 ∩ Z
  have comp : IsCompact A := (isCompact_sphere _ _).inter_right cl
  have nz : ∀ z ∈ A, z ≠ 0 := by
    intro z h e
    have hd := Metric.mem_sphere.mp h.1
    simp [e] at hd
  have cont : ContinuousOn (projPt (n := n)) A := by
    refine continuousOn_pi.mpr fun ij => ?_
    exact ContinuousOn.div
      (((continuous_apply ij.1).continuousOn).mul
        (continuous_star.comp (continuous_apply ij.2)).continuousOn)
      (continuousOn_finsetSum Finset.univ fun j _ =>
        ((continuous_apply j).continuousOn).mul (continuous_star.comp (continuous_apply j)).continuousOn)
      (fun z hz => normSum_ne_zero' (nz z hz))
  have e : projPt '' A = Y := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (desc _).mpr ⟨z,nz z hz,rfl,fun p hp => mem_iInter.mp (mem_iInter.mp hz.2 p) hp⟩
    · intro hx
      obtain ⟨z,hz,rfl,van⟩ := (desc x).mp hx
      let c : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ)
      have hp := norm_pos_iff.mpr hz
      have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hp.ne')
      refine ⟨c • z, ⟨?_,?_⟩, projPt_smul z hc⟩
      · rw [Metric.mem_sphere,dist_zero_right,norm_smul]
        unfold c
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
      · refine mem_iInter.mpr fun p => mem_iInter.mpr fun h => ?_
        obtain ⟨d,hd⟩ := hom p h
        change eval (c • z) p = 0
        rw [SupportDimension.Facts.eval_smul hd,van p h,mul_zero]
  rw [← e]
  exact comp.image_of_continuousOn cont

theorem projective_retract_of_cert
    (cert : ∀ (I : Type) [Fintype I] (p : MvPolynomial I ℝ), LogCertificate p)
    {Y : Set (HSpace n)} (hY : ProjAlg n Y) :
    ∃ (V : Set (HSpace n)) (r : HSpace n → HSpace n), IsOpen V ∧ Y ⊆ V ∧
      ContinuousOn r V ∧ MapsTo r V Y ∧ ∀ z ∈ Y, r z = z :=
  complex_retract (cert _) (projective_compact hY) (projective_test hY)

end SmallJet
end
end

-- JetObstruction
section
/-!
A finite jet obstruction to logarithmic partial derivatives being regular.
Use the Euler operator T * d/dT. There is no division by the uniformizer
in the truncated algebra and no assumption that it is reduced.
-/

noncomputable section
namespace SmallJet
open Polynomial

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

lemma unit_plus_nil {u t : A} (hu : IsUnit u) (ht : IsNilpotent t) (z : A) :
    IsUnit (u + t * z) := by
  have h : IsNilpotent (t * z) := by
    obtain ⟨n, hn⟩ := ht
    exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩
  exact h.isUnit_add_left_of_commute hu (Commute.all _ _)

lemma unit_eval_nil {t : A} (ht : IsNilpotent t) {q : K[X]} (h : ¬ X ∣ q) :
    IsUnit (aeval t q) := by
  have hn : q.coeff 0 ≠ 0 := mt X_dvd_iff.mpr h
  obtain ⟨r, hr⟩ := (X_dvd_iff (f := q - C (q.coeff 0))).mpr (by simp)
  have e : q = C (q.coeff 0) + X * r := by
    rw [← hr]
    ring
  rw [e, map_add, map_mul, aeval_X, aeval_C]
  exact unit_plus_nil ((isUnit_iff_ne_zero.mpr hn).map (algebraMap K A)) ht _

/-- A nonzero nilpotent value of a polynomial has nonzero logarithmic
derivative numerator at the same jet. No division by that value is taken. -/
lemma euler_nonzero [CharZero K] {t : A} (ht : IsNilpotent t) (p : K[X])
    (hp : aeval t p ≠ 0) (hn : ¬ IsUnit (aeval t p)) :
    t * aeval t (derivative p) ≠ 0 := by
  have hne : p ≠ 0 := fun e => hp (by rw [e, map_zero])
  obtain ⟨q, he, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hne 0
  simp only [map_zero, sub_zero] at he hq
  have hu := unit_eval_nil ht hq
  generalize p.rootMultiplicity 0 = m at he
  cases m with
  | zero =>
    rw [he, pow_zero, one_mul] at hn
    exact (hn hu).elim
  | succ n =>
    rw [he, map_mul, map_pow, aeval_X] at hp
    have hpow : t ^ (n+1) ≠ 0 := fun h => hp (by rw [h, zero_mul])
    have hnz : (n : K) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have ha := (isUnit_iff_ne_zero.mpr hnz).map (algebraMap K A)
    have hub := unit_plus_nil (ha.mul hu) ht (aeval t (derivative q))
    rw [he, derivative_mul, derivative_X_pow_succ]
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
    intro h
    apply hpow
    apply hub.mul_left_eq_zero.mp
    convert h using 1
    rw [map_add]
    ring

lemma jet_surjective {t : A} (ht : IsNilpotent t)
    (coeff : ∀ a : A, ∃ c : K, ∃ b : A, a = algebraMap K A c + t * b) :
    Function.Surjective (aeval t : K[X] →ₐ[K] A) := by
  have approx (n : ℕ) (a : A) : ∃ p : K[X], ∃ b : A, a = aeval t p + t^n * b := by
    induction n generalizing a with
    | zero => exact ⟨0,a,by simp⟩
    | succ n ih =>
      obtain ⟨c,b,e⟩ := coeff a
      obtain ⟨p,z,ez⟩ := ih b
      refine ⟨C c + X * p, z, ?_⟩
      rw [e, ez, map_add, map_mul, aeval_C, aeval_X]
      ring
  obtain ⟨n, hn⟩ := ht
  intro a
  obtain ⟨p,b,e⟩ := approx n a
  exact ⟨p, by simpa only [hn, zero_mul, add_zero] using e.symm⟩

variable {I : Type} [Fintype I]

lemma derivative_substitute (v : I → K[X]) (p : MvPolynomial I K) :
    derivative (MvPolynomial.aeval v p) =
      ∑ i, MvPolynomial.aeval v (MvPolynomial.pderiv i p) * derivative (v i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    rw [map_add, derivative_add, hp, hq]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.aeval_X, derivative_mul, hp, Finset.sum_mul]
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.aeval_X,
      add_mul, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl
      intro i _
      exact mul_right_comm _ _ _
    · rw [Finset.sum_eq_single j]
      · rw [MvPolynomial.pderiv_X_self, map_one, mul_one]
      · intro i _ h
        rw [MvPolynomial.pderiv_X_of_ne (Ne.symm h), map_zero, mul_zero, zero_mul]
      · simp

/-- No nonzero critical value can live in the socle of a
characteristic-zero one-generator infinitesimal neighborhood. -/
lemma no_critical_jet [CharZero K] {t : A} (ht : IsNilpotent t)
    (coeff : ∀ a : A, ∃ c : K, ∃ b : A, a = algebraMap K A c + t * b)
    (x : I → A) (p : MvPolynomial I K)
    (hp : MvPolynomial.aeval x p ≠ 0) (hn : ¬ IsUnit (MvPolynomial.aeval x p))
    (hgrad : ∀ i, t * MvPolynomial.aeval x (MvPolynomial.pderiv i p) = 0) :
    False := by
  choose v hv using fun i => jet_surjective ht coeff (x i)
  have e (q : MvPolynomial I K) :
      aeval t (MvPolynomial.aeval v q) = MvPolynomial.aeval x q := by
    rw [MvPolynomial.comp_aeval_apply, show (fun i => aeval t (v i)) = x from funext hv]
  refine euler_nonzero ht (MvPolynomial.aeval v p) (by rwa [e]) (by rwa [e]) ?_
  rw [derivative_substitute, map_sum, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_mul, e, ← mul_assoc, hgrad i, zero_mul]

end SmallJet
end
end

-- PrincipalJet
section
/-!
Reduction from a logarithmic gradient in a local principal domain to
the nilpotent obstruction. The coefficient field is obtained only
modulo (f * t), by formal smoothness of a characteristic-zero field.
-/

noncomputable section
namespace SmallJet
open MvPolynomial IsLocalRing
variable {k I A R : Type} [Field k] [CharZero k] [Fintype I]
    [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]

lemma smooth_field (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] :
    Algebra.FormallySmooth k K := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  have : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (Subtype.val : s → K))) K :=
    hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

/-- A curvilinear Artin quotient with residue field of characteristic zero. -/
lemma no_residue_jet {K : Type} [Field K] [Algebra k K] (res : A →ₐ[k] K)
    (sur : Function.Surjective res) {t : A} (ht : IsNilpotent t)
    (ker : RingHom.ker res = Ideal.span {t})
    (x : I → A) (p : MvPolynomial I k)
    (hp : aeval x p ≠ 0) (hn : ¬ IsUnit (aeval x p))
    (hgrad : ∀ i, t * aeval x (pderiv i p) = 0) : False := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.FormallySmooth k K := smooth_field k K
  have nil : IsNilpotent (RingHom.ker res) := by
    obtain ⟨n, hn⟩ := ht
    refine ⟨n, ?_⟩
    rw [ker, Ideal.span_singleton_pow, hn, Ideal.span_singleton_eq_bot.mpr rfl]
    rfl
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k K) res sur nil
  let : Algebra K A := s.toRingHom.toAlgebra
  let : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' s.comp_algebraMap.symm
  have coeff (a : A) : ∃ c : K, ∃ b : A, a = algebraMap K A c + t * b := by
    have ha : a - s (res a) ∈ RingHom.ker res := by
      rw [RingHom.mem_ker, map_sub]
      exact sub_eq_zero.mpr
        (Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k K) res sur nil (res a)).symm
    rw [ker, Ideal.mem_span_singleton] at ha
    obtain ⟨b, hb⟩ := ha
    exact ⟨res a,b,by change a = s (res a) + t * b; rw [← hb]; ring⟩
  refine no_critical_jet ht coeff x (MvPolynomial.map (algebraMap k K) p)
    (by rwa [aeval_map_algebraMap]) (by rwa [aeval_map_algebraMap]) ?_
  intro i
  rw [pderiv_map, aeval_map_algebraMap, hgrad]

omit [CharZero k] [Fintype I] in
lemma gradient_transport (g : R →ₐ[k] A) (x : I → R) (p : MvPolynomial I k)
    (grad : ∀ i, aeval x p ∣ aeval x (pderiv i p)) :
    ∀ i, aeval (g ∘ x) p ∣ aeval (g ∘ x) (pderiv i p) := by
  intro i
  simpa only [MvPolynomial.comp_aeval_apply, Function.comp_def] using map_dvd g (grad i)

lemma local_obstruction [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    (principal : (maximalIdeal R).IsPrincipal)
    (x : I → R) (p : MvPolynomial I k)
    (grad : ∀ i, aeval x p ∣ aeval x (pderiv i p))
    (hp : aeval x p ≠ 0) (hn : ¬ IsUnit (aeval x p)) : False := by
  let f := aeval x p
  have orig := principal
  obtain ⟨t, ht : maximalIdeal R = Ideal.span {t}⟩ := principal
  have tm : t ∈ maximalIdeal R := ht.symm ▸ Ideal.mem_span_singleton_self t
  have fm : f ∈ maximalIdeal R := hn
  let J : Ideal R := Ideal.span {f * t}
  have le : J ≤ maximalIdeal R :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mul_mem_left _ _ tm)
  let g := Ideal.Quotient.mkₐ k J
  let r : (R ⧸ J) →ₐ[k] ResidueField R := Ideal.Quotient.factorₐ k le
  have r_g (a : R) : r (g a) = residue R a := rfl
  have ker : RingHom.ker r = Ideal.span {g t} := by
    ext b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k J b
    change r (g a) = 0 ↔ g a ∈ Ideal.span {g t}
    constructor
    · rw [r_g, residue_eq_zero_iff, ht, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      exact map_dvd g
    · rw [Ideal.mem_span_singleton]
      rintro ⟨u, hu⟩
      rw [hu, map_mul, r_g, (residue_eq_zero_iff _).mpr tm, zero_mul]
  have gf : g f ≠ 0 := by
    intro z
    have h : f ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp z
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h
    have e : f * 1 = f * (t * u) := by rw [mul_one, ← mul_assoc]; exact hu
    have tu : t * u = 1 := (mul_left_cancel₀ hp e).symm
    exact (show ¬ IsUnit t from tm) (IsUnit.of_mul_eq_one u tu)
  have ft : g f * g t = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have nt : IsNilpotent (g t) := by
    obtain ⟨n, he⟩ := exists_maximalIdeal_pow_eq_of_principal R orig (Ideal.span {f})
      (mt Ideal.span_singleton_eq_bot.mp hp)
    have h : t^n ∈ (Ideal.span {f} : Ideal R) := by
      rw [he, ht, Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h
    refine ⟨n+1, ?_⟩
    rw [pow_succ, ← map_pow, hu, map_mul, mul_right_comm, ft, zero_mul]
  have gn : ¬ IsUnit (g f) := by
    intro h
    have hz : r (g f) = 0 := (residue_eq_zero_iff _).mpr fm
    exact (h.map r).ne_zero hz
  have ep : aeval (g ∘ x) p = g f := (MvPolynomial.comp_aeval_apply x g p).symm
  refine no_residue_jet r (Ideal.Quotient.factor_surjective le) nt ker (g ∘ x) p
    (by rwa [ep]) (by rwa [ep]) ?_
  intro i
  obtain ⟨u, hu⟩ := gradient_transport g x p grad i
  rw [hu, ep, ← mul_assoc, mul_comm (g t), ft, zero_mul]

end SmallJet
end
end

-- LogGradient
section
/-!
On an affine variety in characteristic zero a regular function cannot have
a zero on an irreducible component where its logarithmic differential is
regular, unless it vanishes identically there. We only need the case in
which the logarithmic partial derivatives lift to regular functions.
-/

noncomputable section
namespace SmallJet
open MvPolynomial IsLocalRing
open scoped nonZeroDivisors
variable {k R : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]

lemma principal_of_height [IsLocalRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] (h : (maximalIdeal R).height ≤ 1) :
    (maximalIdeal R).IsPrincipal := by
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 3 4).mp
  refine ⟨inferInstance, ?_⟩
  intro P hp hprime
  have := hprime
  by_contra ne
  have hlt := lt_of_le_of_ne (le_maximalIdeal_of_isPrime P) ne
  have l : 1 ≤ P.height :=
    Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp hp)
  have bad : (1 : ℕ∞) + 1 ≤ 1 :=
    (add_le_add_left l 1).trans ((Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans h)
  norm_num at bad

variable {I : Type} [Fintype I]

lemma log_grad_unit_normal [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (x : I → R) (p : MvPolynomial I k)
    (grad : ∀ i, aeval x p ∣ aeval x (pderiv i p))
    (hp : aeval x p ≠ 0) : IsUnit (aeval x p) := by
  by_contra hn
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes
    (mt (Ideal.span_singleton_eq_top (x := aeval x p)).mp hn)
  have := hP.isPrime
  let B := Localization.AtPrime P
  let g := IsScalarTower.toAlgHom k R B
  have : IsIntegrallyClosed B := isIntegrallyClosed_of_isLocalization B P.primeCompl
    P.primeCompl_le_nonZeroDivisors
  have h : (maximalIdeal B).height ≤ 1 := by
    rw [← IsLocalization.height_under P.primeCompl,
      IsLocalization.AtPrime.under_maximalIdeal B P]
    exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hP
  have gi : Function.Injective g :=
    IsLocalization.injective B P.primeCompl_le_nonZeroDivisors
  have e : aeval (g ∘ x) p = g (aeval x p) := (comp_aeval_apply x g p).symm
  refine local_obstruction (principal_of_height h) (g ∘ x) p
    (gradient_transport g x p grad) ?_ ?_
  · rw [e]
    exact (map_ne_zero_iff g gi).mpr hp
  · rw [e]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff B P _).mpr
      (hP.1.2 (Ideal.mem_span_singleton_self _))

/-- Noether normalization is used only to know that the normalization of
an affine characteristic-zero domain in its own fraction field is Noetherian. -/
lemma finite_normalization_aux (A R : Type) [CommRing A] [CommRing R] [IsDomain A]
    [IsDomain R] [IsNoetherianRing A] [IsIntegrallyClosed A] [CharZero A]
    [Algebra A R] [Module.Finite A R] [Module.IsTorsionFree A R] :
    IsNoetherianRing (integralClosure R (FractionRing R)) := by
  let K := FractionRing A
  let L := FractionRing R
  let C := integralClosure R L
  let : Algebra K L := FractionRing.liftAlgebra A L
  have : FiniteDimensional K L := .of_isLocalization A R A⁰
  have : IsIntegralClosure C A L := by
    refine ⟨IsIntegralClosure.algebraMap_injective C R L, ?_⟩
    intro z
    rw [← IsIntegralClosure.isIntegral_iff (R := R) (A := C)]
    exact ⟨fun hi => hi.tower_top, fun hi => isIntegral_trans (R := A) z hi⟩
  exact IsIntegralClosure.isNoetherianRing A K L C

lemma finite_normalization (k R : Type) [Field k] [CharZero k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] :
    IsNoetherianRing (integralClosure R (FractionRing R)) := by
  obtain ⟨n, g, inj, fin⟩ := exists_finite_inj_algHom_of_fg k R
  let A := MvPolynomial (Fin n) k
  let : Algebra A R := g.toRingHom.toAlgebra
  have : Module.Finite A R := fin
  have : Module.IsTorsionFree A R := Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  have : IsIntegrallyClosed A := UniqueFactorizationMonoid.instIsIntegrallyClosed
  exact finite_normalization_aux A R

lemma log_grad_unit_domain [IsDomain R] [Algebra.FiniteType k R]
    (x : I → R) (p : MvPolynomial I k)
    (grad : ∀ i, aeval x p ∣ aeval x (pderiv i p))
    (hp : aeval x p ≠ 0) : IsUnit (aeval x p) := by
  let C := integralClosure R (FractionRing R)
  have : IsNoetherianRing C := finite_normalization k R
  have : IsIntegrallyClosed C :=
    integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing R)
  let : Algebra k C := ((algebraMap R C).comp (algebraMap k R)).toAlgebra
  let : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq' rfl
  let g := IsScalarTower.toAlgHom k R C
  have inj : Function.Injective (algebraMap R C) := by
    intro x y e
    apply IsFractionRing.injective R (FractionRing R)
    rw [IsScalarTower.algebraMap_eq R C (FractionRing R)]
    exact congrArg (algebraMap C (FractionRing R)) e
  have : FaithfulSMul R C := (faithfulSMul_iff_algebraMap_injective R C).mpr inj
  apply isUnit_of_map_unit (algebraMap R C)
  change IsUnit (g (aeval x p))
  rw [comp_aeval_apply]
  refine log_grad_unit_normal _ _ (gradient_transport g x p grad) ?_
  rw [← comp_aeval_apply]
  exact (map_ne_zero_iff g inj).mpr hp

/-- For an arbitrary finite type ring it is enough for f to be regular. -/
lemma log_grad_unit [Algebra.FiniteType k R] (x : I → R) (p : MvPolynomial I k)
    (grad : ∀ i, aeval x p ∣ aeval x (pderiv i p))
    (hp : aeval x p ∈ R⁰) : IsUnit (aeval x p) := by
  by_contra hn
  obtain ⟨M, hM, inc⟩ := Ideal.exists_le_maximal _
    (mt (Ideal.span_singleton_eq_top (x := aeval x p)).mp hn)
  have := hM
  obtain ⟨P, hP, pm⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ M)
  have := hP.isPrime
  let g := Ideal.Quotient.mkₐ k P
  have ep : aeval (g ∘ x) p = g (aeval x p) := (comp_aeval_apply x g p).symm
  have ne : aeval (g ∘ x) p ≠ 0 := by
    rw [ep]
    intro e
    exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes
      (Ideal.Quotient.eq_zero_iff_mem.mp e) hP hp
  have u := log_grad_unit_domain _ p (gradient_transport g x p grad) ne
  rw [ep] at u
  have um := u.map (Ideal.Quotient.factor pm)
  have zero : Ideal.Quotient.factor pm (g (aeval x p)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (inc (Ideal.mem_span_singleton_self _))
  exact um.ne_zero zero

end SmallJet
end
end

-- GraphIdentity
section
noncomputable section
namespace SmallJet
open MvPolynomial
variable {k I : Type} [Field k] [CharZero k] [Fintype I]

theorem log_certificate (p : MvPolynomial I k) :
    ∃ q : MvPolynomial (I ⊕ I) k, ∀ x : I → k, aeval x p ≠ 0 →
      aeval x p * aeval (logGraph p x) q = 1 := by
  apply log_certificate_of_units
  intro R _ _ _ x
  exact log_grad_unit x p

end SmallJet
end
end

-- ProjectiveRetract
section
noncomputable section
namespace SmallJet
open Set OMA.S_wp_hodge_conjecture
variable {n : ℕ}

theorem projective_retract {Y : Set (HSpace n)} (hY : ProjAlg n Y) :
    ∃ (V : Set (HSpace n)) (r : HSpace n → HSpace n), IsOpen V ∧ Y ⊆ V ∧
      ContinuousOn r V ∧ MapsTo r V Y ∧ ∀ z ∈ Y, r z = z :=
  projective_retract_of_cert (fun _ _ p => log_certificate p) hY

end SmallJet
end
end


namespace CapSection
open OMA.S_wp_hodge_conjecture
open Set Filter Topology Metric
noncomputable section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {k : ℕ}
def idx (i : Fin (k+1)) (j : Fin (k+2)) : Fin (k+1) :=
  ⟨if j.val ≤ i.val then j.val else j.val-1,by split <;> omega⟩
def ht (i : Fin (k+1)) (j : Fin (k+2)) : Fin 2 :=
  ⟨if j.val ≤ i.val then 1 else 0,by split <;> omega⟩

def stepP (H : C(ℝ × E,F)) (s : Simplex k E) (i : Fin (k+1)) :
    Simplex (k+1) F := ⟨fun x => H ((stdSimplex.map (ht i) x).val 1,
      s (stdSimplex.map (idx i) x)), by
    have e := stdSimplex.continuous_map (S:=ℝ) (idx i)
    have h := stdSimplex.continuous_map (S:=ℝ) (ht i)
    exact H.continuous.comp (((continuous_apply 1).comp (continuous_subtype_val.comp h)).prodMk (s.continuous.comp e))⟩

lemma upval (i : Fin (k+1)) (j : Fin k) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val+1 := by
  split
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def,Fin.val_castSucc]; omega)]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.le_def,Fin.val_castSucc]; omega)]; rfl

lemma middleP (H : C(ℝ × E,F)) (s : Simplex k E) (i : Fin k) :
    simplexFace (stepP H s i.castSucc) i.castSucc.succ =
      simplexFace (stepP H s i.succ) i.succ.castSucc := by
  have a : (ht i.castSucc).comp i.castSucc.succ.succAbove =
      (ht i.succ).comp i.succ.castSucc.succAbove := by
    funext j
    apply Fin.ext
    simp only [Function.comp_apply,ht,upval,Fin.val_succ,Fin.val_castSucc]
    split_ifs <;> omega
  have b : (idx i.castSucc).comp i.castSucc.succ.succAbove =
      (idx i.succ).comp i.succ.castSucc.succAbove := by
    funext j
    apply Fin.ext
    simp only [Function.comp_apply,idx,upval,Fin.val_succ,Fin.val_castSucc]
    split_ifs <;> omega
  apply ContinuousMap.ext
  intro x
  simp only [simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,stepP,
    stdSimplex.map_comp_apply,a,b]

def swapP (x : Fin (k+2) × Fin (k+1)) : Fin (k+2) × Fin (k+1) :=
  (x.1.succAbove x.2,⟨if x.2.val < x.1.val then x.1.val-1 else x.1.val,by split <;> omega⟩)
lemma swapTwice : Function.Involutive (swapP (k:=k)) := by
  rintro ⟨i,j⟩
  apply Prod.ext <;> apply Fin.ext <;> simp only [swapP,upval] <;> split_ifs <;> omega

set_option maxHeartbeats 750000 in
lemma skipP (H : C(ℝ × E,F)) (s : Simplex (k+1) E)
    (i : Fin (k+2)) (j : Fin (k+1)) :
    simplexFace (stepP H s i) (i.succ.succAbove (i.succAbove j)) =
      stepP H (simplexFace s (swapP (i,j)).1) (swapP (i,j)).2 := by
  have a : (ht i).comp (i.succ.succAbove (i.succAbove j)).succAbove =
      ht (swapP (i,j)).2 := by
    funext v
    apply Fin.ext
    simp only [Function.comp_apply,ht,swapP,upval,Fin.val_succ]
    split_ifs <;> omega
  have b : (idx i).comp (i.succ.succAbove (i.succAbove j)).succAbove =
      (swapP (i,j)).1.succAbove.comp (idx (swapP (i,j)).2) := by
    funext v
    apply Fin.ext
    simp only [Function.comp_apply,idx,swapP,upval,Fin.val_succ]
    split_ifs <;> omega
  apply ContinuousMap.ext
  intro x
  simp only [simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,stepP,
    stdSimplex.map_comp_apply,a,b]


lemma endsP (H : C(ℝ × E,F)) (s : Simplex k E) (f g : C(E,F))
    (ha : ∀ x, H (0,s x) = f (s x)) (hb : ∀ x, H (1,s x) = g (s x)) :
    simplexFace (stepP H s 0) 0 = f.comp s ∧
    simplexFace (stepP H s (Fin.last k)) (Fin.last (k+1)) = g.comp s := by
  have a : (ht (0:Fin (k+1))).comp (0:Fin (k+2)).succAbove = fun _ => 0 := by
    funext j
    apply Fin.ext
    simp [ht]
  have b : (idx (0:Fin (k+1))).comp (0:Fin (k+2)).succAbove = id := by
    funext j
    apply Fin.ext
    simp [idx]
  have c : (ht (Fin.last k)).comp (Fin.last (k+1)).succAbove = fun _ => 1 := by
    funext j
    apply Fin.ext
    simp only [Function.comp_apply,ht,upval,Fin.val_last,Fin.val_one]
    split_ifs <;> omega
  have d : (idx (Fin.last k)).comp (Fin.last (k+1)).succAbove = id := by
    funext j
    apply Fin.ext
    simp only [Function.comp_apply,idx,upval,Fin.val_last,id_eq]
    split_ifs <;> omega
  constructor
  · ext1 x
    simp only [simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,stepP,
      stdSimplex.map_comp_apply,a,b,stdSimplex.map_id_apply]
    have e : (stdSimplex.map (fun _ : Fin (k+1) => (0:Fin 2)) x).val 1 = 0 := by
      change FunOnFinite.linearMap ℝ ℝ _ x.val (1:Fin 2) = 0
      simp [FunOnFinite.linearMap_apply_apply]
    rw [e]
    exact ha _
  · ext1 x
    simp only [simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,stepP,
      stdSimplex.map_comp_apply,c,d,stdSimplex.map_id_apply]
    have e : (stdSimplex.map (fun _ : Fin (k+1) => (1:Fin 2)) x).val 1 = 1 := by
      change FunOnFinite.linearMap ℝ ℝ _ x.val (1:Fin 2) = 1
      simp [FunOnFinite.linearMap_apply_apply,x.property.2]
    rw [e]
    exact hb _

abbrev oneP {D : Type} [TopologicalSpace D] {j : ℕ} (s : Simplex j D) :=
  Finsupp.single s (1:ℚ)

def prism (H : C(ℝ × E,F)) (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) F :=
  Finsupp.linearCombination ℚ (fun s =>
    ∑ i, (-1:ℚ)^i.val • oneP (stepP H s i))

lemma prism_gen (H : C(ℝ × E,F)) (s : Simplex k E) :
    prism H k (oneP s) = ∑ i, (-1:ℚ)^i.val • oneP (stepP H s i) := by
  simp [prism,oneP,Finsupp.linearCombination_single]

lemma bd_gen {D : Type} [TopologicalSpace D] (s : Simplex (k+1) D) :
    boundary k (oneP s) = ∑ i, (-1:ℚ)^i.val • oneP (simplexFace s i) := by
  simp [boundary,oneP,Finsupp.linearCombination_single,Finsupp.smul_single]

lemma prism_mem (H : C(ℝ × E,F)) (s : Simplex k E)
    (T : Set F) (h : ∀ x, ∀ t ∈ Icc (0:ℝ) 1, H (t,s x) ∈ T) :
    ChainIn T (prism H k (oneP s)) := by
  intro r hr y
  by_contra hy
  apply hr
  rw [prism_gen,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have e : r ≠ stepP H s i := by
    rintro rfl
    apply hy
    apply h
    let t := stdSimplex.map (ht i) y
    refine ⟨t.property.1 _,?_⟩
    have z := t.property.2
    rw [Fin.sum_univ_two] at z
    exact (le_add_of_nonneg_left (t.property.1 0)).trans z.le
  simp [oneP,Finsupp.single_eq_of_ne e]

lemma weightedFace (H : C(ℝ × E,F)) (s : Simplex k E)
    (i : Fin (k+1)) :
    (-1:ℚ)^i.val • boundary k (oneP (stepP H s i)) =
    oneP (simplexFace (stepP H s i) i.castSucc) -
    oneP (simplexFace (stepP H s i) i.succ) +
    ∑ j : Fin k, (-1:ℚ)^(i.val+(i.succ.succAbove (i.succAbove j)).val) •
      oneP (simplexFace (stepP H s i) (i.succ.succAbove (i.succAbove j))) := by
  have e : (-1:ℚ)^i.val * (-1:ℚ)^i.val = 1 := by rw [← mul_pow]; norm_num
  have ei : i.succ.succAbove i = i.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ]; omega)
  rw [bd_gen,Fin.sum_univ_succAbove _ i.succ,Fin.sum_univ_succAbove _ i,ei]
  simp only [smul_add,Fin.val_succ,Fin.val_castSucc,Finset.smul_sum,smul_smul,
    pow_succ,← mul_assoc,e,one_smul,one_mul,neg_one_smul,pow_add]
  abel

lemma outerP (H : C(ℝ × E,F)) (s : Simplex k E) (f g : C(E,F))
    (ha : ∀ x, H (0,s x) = f (s x)) (hb : ∀ x, H (1,s x) = g (s x)) :
    (∑ i : Fin (k+1), (oneP (simplexFace (stepP H s i) i.castSucc) -
         oneP (simplexFace (stepP H s i) i.succ))) = oneP (f.comp s) - oneP (g.comp s) := by
  obtain ⟨h0,h1⟩ := endsP H s f g ha hb
  rw [Finset.sum_sub_distrib,Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => oneP (simplexFace (stepP H s i) i.succ))]
  have hc : (∑ i : Fin k, oneP (simplexFace (stepP H s i.castSucc) i.castSucc.succ)) =
      ∑ i : Fin k, oneP (simplexFace (stepP H s i.succ) i.succ.castSucc) :=
    Finset.sum_congr rfl (fun i _ => congrArg _ (middleP H s i))
  rw [hc, show (0:Fin (k+1)).castSucc = 0 from rfl,
    show (Fin.last k).succ = Fin.last (k+1) from rfl,h0,h1]
  abel

lemma signP (i : Fin (k+2)) (j : Fin (k+1)) :
    (-1:ℚ)^(i.val+(i.succ.succAbove (i.succAbove j)).val) =
    -((-1:ℚ)^(swapP (i,j)).1.val * (-1:ℚ)^(swapP (i,j)).2.val) := by
  rw [← pow_add]
  rw [show i.val+(i.succ.succAbove (i.succAbove j)).val =
        (swapP (i,j)).1.val+(swapP (i,j)).2.val+1 by
          simp only [swapP,upval,Fin.val_succ];split_ifs <;> omega,pow_succ]
  ring

lemma prism_eq (H : C(ℝ × E,F)) (s : Simplex (k+1) E) (f g : C(E,F))
    (ha : ∀ x, H (0,s x) = f (s x)) (hb : ∀ x, H (1,s x) = g (s x)) :
    boundary (k+1) (prism H (k+1) (oneP s)) =
      oneP (f.comp s) - oneP (g.comp s) - prism H k (boundary k (oneP s)) := by
  let e : Equiv.Perm (Fin (k+2) × Fin (k+1)) := ⟨swapP,swapP,swapTwice,swapTwice⟩
  let v := fun x : Fin (k+2) × Fin (k+1) => ((-1:ℚ)^x.1.val * (-1:ℚ)^x.2.val) •
    oneP (stepP H (simplexFace s x.1) x.2)
  have aux : (∑ i, ∑ j, v (swapP (i,j))) = ∑ i, ∑ j, v (i,j) := by
    have e' := Equiv.sum_comp e v
    simp only [Fintype.sum_prod_type] at e'
    exact e'
  rw [prism_gen,map_sum]
  simp only [map_smul,weightedFace,Finset.sum_add_distrib,outerP H s f g ha hb,
    skipP,signP,neg_smul,Finset.sum_neg_distrib]
  rw [bd_gen,map_sum]
  simp only [map_smul,prism_gen,Finset.smul_sum,smul_smul]
  rw [aux,sub_eq_add_neg (oneP (f.comp s) - oneP (g.comp s))]


def imageP (f : C(E,F)) (k : ℕ) : Chain k E →ₗ[ℚ] Chain k F :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E => oneP (f.comp s))

lemma imageP_gen (f : C(E,F)) (s : Simplex k E) :
    imageP f k (oneP s) = oneP (f.comp s) := by
  simp [imageP,oneP,Finsupp.linearCombination_single]

lemma apply_supported {S : Set E} {G : Type} [AddCommGroup G] [Module ℚ G]
    (c : Chain k E) (hc : ChainIn S c) (f g : Chain k E →ₗ[ℚ] G)
    (h : ∀ s : Simplex k E, (∀ x, s x ∈ S) → f (oneP s)=g (oneP s)) :
    f c = g c := by
  have e : c = ∑ s ∈ c.support, c s • oneP s := by
    classical
    ext x
    simp [oneP,Finsupp.smul_single,Finsupp.finsetSum_apply,Finsupp.single_apply,
      Finsupp.mem_support_iff]
  rw [e,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_smul,map_smul,h _ (hc s (Finsupp.mem_support_iff.mp hs))]



def cut {a b : ℕ} (f : Fin (a+1) → Fin (b+1)) :
    C(BarySimplex a,BarySimplex b) :=
  ⟨stdSimplex.map f, stdSimplex.continuous_map _⟩

lemma cutCut {a b c d : ℕ} {E : Type} [TopologicalSpace E]
    (s : Simplex c E) (f : Fin (b+1) → Fin (c+1)) (g : Fin (a+1) → Fin (b+1))
    (h : Fin (d+1) → Fin (c+1)) (k : Fin (a+1) → Fin (d+1))
    (p : ∀ i, f (g i) = h (k i)) :
    (s.comp (cut f)).comp (cut g) = (s.comp (cut h)).comp (cut k) := by
  apply ContinuousMap.ext
  intro x
  change s (stdSimplex.map f (stdSimplex.map g x)) =
    s (stdSimplex.map h (stdSimplex.map k x))
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply,
    show f.comp g = h.comp k from funext p]




lemma bd_sq_gen (s : Simplex (k+2) E) :
    boundary k (boundary (k+1) (oneP s)) = 0 := by
  let e : Equiv.Perm (Fin (k+3) × Fin (k+2)) := ⟨swapP,swapP,swapTwice,swapTwice⟩
  let v := fun x : Fin (k+3) × Fin (k+2) => ((-1:ℚ)^x.1.val * (-1:ℚ)^x.2.val) •
    oneP (simplexFace (simplexFace s x.1) x.2)
  have aux (x : Fin (k+3) × Fin (k+2)) : v (e x) = -v x := by
    obtain ⟨i,j⟩ := x
    have a : simplexFace (simplexFace s (swapP (i,j)).1) (swapP (i,j)).2 =
        simplexFace (simplexFace s i) j := by
      apply cutCut
      intro l
      apply Fin.ext
      simp only [swapP,upval]
      split_ifs <;> omega
    have b : (-1:ℚ)^(swapP (i,j)).1.val * (-1:ℚ)^(swapP (i,j)).2.val =
        -((-1:ℚ)^i.val * (-1:ℚ)^j.val) := by
      rw [← pow_add,← pow_add]
      by_cases u : j.val < i.val
      · rw [show i.val+j.val = (swapP (i,j)).1.val+(swapP (i,j)).2.val+1 by
          simp only [swapP,upval];split_ifs <;> omega,pow_succ]
        ring
      · rw [show (swapP (i,j)).1.val+(swapP (i,j)).2.val = i.val+j.val+1 by
          simp only [swapP,upval];split_ifs <;> omega,pow_succ]
        ring
    change v (swapP (i,j)) = _
    simp only [v,a,b,neg_smul]
  have q := Equiv.sum_comp e v
  simp only [aux,Finset.sum_neg_distrib] at q
  have u : (2:ℚ) • (∑ i, v i) = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp q
  have w := (smul_eq_zero.mp u).resolve_left (by norm_num)
  simp only [bd_gen,map_sum,map_smul,Finset.smul_sum,smul_smul]
  rw [Fintype.sum_prod_type] at w
  exact w

lemma bd_sq (c : Chain (k+2) E) :
    boundary k (boundary (k+1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,add_zero]
  | single s a =>
    rw [show Finsupp.single s a = a • oneP s by simp [oneP,Finsupp.smul_single],
      map_smul,map_smul,bd_sq_gen,smul_zero]

def allOn {K : Type} (p : K → Prop) (c : K →₀ ℚ) := ∀ s, c s ≠ 0 → p s
section Closure
variable {K D : Type} {p : K → Prop} {a b : K →₀ ℚ}
lemma onAdd (x : allOn p a) (y : allOn p b) : allOn p (a+b) := by
  intro s h
  by_cases u : a s = 0
  · exact y s (by simpa [u] using h)
  exact x s u
lemma onSub (x : allOn p a) (y : allOn p b) : allOn p (a-b) := by
  intro s h
  by_cases u : a s = 0
  · exact y s (by simpa [u] using h)
  exact x s u
lemma onSum (t : Finset D) (f : D → K →₀ ℚ)
    (h : ∀ i ∈ t, allOn p (f i)) : allOn p (∑ i ∈ t, f i) := by
  intro s hs
  by_contra hn
  apply hs
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero (fun i hi => Classical.byContradiction fun ne => hn (h i hi s ne))
lemma onSmul (r : ℚ) (h : allOn p a) : allOn p (r • a) := by
  intro s hs
  exact h s (fun z => hs (by simp [z]))
lemma onApply {c : D →₀ ℚ} (f : (D →₀ ℚ) →ₗ[ℚ] K →₀ ℚ)
    (h : ∀ s, c s ≠ 0 → allOn p (f (Finsupp.single s 1))) : allOn p (f c) := by
  have z : c = ∑ s ∈ c.support, c s • Finsupp.single s (1:ℚ) := by
    classical
    ext x
    simp [Finsupp.smul_single,Finsupp.finsetSum_apply,Finsupp.single_apply,Finsupp.mem_support_iff]
  rw [z,map_sum]
  apply onSum
  intro i hi
  rw [map_smul]
  exact onSmul _ (h i (Finsupp.mem_support_iff.mp hi))
end Closure

lemma onOne {p : Simplex k E → Prop} {s : Simplex k E} (h : p s) :
    allOn p (oneP s) := by
  intro t ht
  by_cases e : t = s
  · exact e.symm ▸ h
  · exact (ht (Finsupp.single_eq_of_ne e)).elim

lemma push_bd (f : C(E,F)) (c : Chain (k+1) E) :
    boundary k (imageP f _ c) = imageP f _ (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s a =>
    rw [show Finsupp.single s a = a • oneP s by simp [oneP,Finsupp.smul_single]]
    simp only [map_smul,imageP_gen,bd_gen,map_sum]
    rfl

lemma push_comp {D : Type} [TopologicalSpace D] (f : C(E,F)) (g : C(D,E))
    (c : Chain k D) : imageP f _ (imageP g _ c) = imageP (f.comp g) _ c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s a =>
    rw [show Finsupp.single s a = a • oneP s by simp [oneP,Finsupp.smul_single]]
    simp only [map_smul,imageP_gen]
    rfl

lemma fullPrism (c : Chain (k+1) E) (H : C(ℝ × E,F)) (f g : C(E,F))
    (a : ∀ x, H (0,x)=f x) (b : ∀ x, H (1,x)=g x) :
    boundary (k+1) (prism H _ c) =
      imageP f _ c - imageP g _ c - prism H _ (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy];abel
  | single s u =>
    rw [show Finsupp.single s u = u • oneP s by simp [oneP,Finsupp.smul_single]]
    simp only [map_smul,imageP_gen,prism_eq H s f g (fun x => a _) (fun x => b _),smul_sub]

lemma pushIdentity (c : Chain k E) : imageP (ContinuousMap.id E) k c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single s u =>
    rw [show Finsupp.single s u = u • oneP s by simp [oneP,Finsupp.smul_single],
      map_smul,imageP_gen]
    rfl

def tiny {D : Type} [MetricSpace D] (ε : ℝ) (s : Simplex k D) :=
  ∀ x y, dist (s x) (s y) < ε

lemma thin_step {D : Type} [MetricSpace D] (ε δ : ℝ) (H : C(ℝ × D,D))
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, ∀ x y, dist x y < δ →
          dist (H (t,x)) (H (u,y)) < ε)
    {c : Chain k D} (hc : allOn (tiny δ) c) :
    allOn (tiny ε) (prism H k c) := by
  apply onApply
  intro s hs
  rw [prism_gen]
  apply onSum
  intro i _
  apply onSmul
  apply onOne
  intro x y
  have unit (v : BarySimplex 1) : v.val 1 ∈ Icc (0:ℝ) 1 := by
    have z := v.property.2
    rw [Fin.sum_univ_two] at z
    exact ⟨v.property.1 _,(le_add_of_nonneg_left (v.property.1 0)).trans z.le⟩
  exact h _ (unit (stdSimplex.map (ht i) x)) _ (unit (stdSimplex.map (ht i) y))
    _ _ (hc s hs (stdSimplex.map (idx i) x) (stdSimplex.map (idx i) y))

lemma contractGrid (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let D := BarySimplex j
    ∃ (δ : ℝ) (N : ℕ) (a : D) (f : ℕ → C(D,D)) (H : ℕ → C(ℝ × D,D)),
      0 < δ ∧ f 0 = ContinuousMap.id D ∧ f N = ContinuousMap.const D a ∧
      ∀ i ∈ Finset.range N, (∀ x, H i (0,x)=f i x) ∧ (∀ x, H i (1,x)=f (i+1) x) ∧
        ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, ∀ x y, dist x y < δ →
          dist (H i (t,x)) (H i (u,y)) < ε := by
  intro D
  have : ContractibleSpace D :=
    (convex_stdSimplex ℝ (Fin (j+1))).contractibleSpace (Set.nonempty_coe_sort.mp inferInstance)
  obtain ⟨a,⟨H⟩⟩ := id_nullhomotopic D
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous H.continuous) ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  let z : ℝ → unitInterval := Set.projIcc _ _ zero_le_one
  have cz : Continuous z := continuous_projIcc
  let f (i : ℕ) : C(D,D) := ⟨fun x => H (z (i/(n+1:ℝ)),x),by fun_prop⟩
  let G (i : ℕ) : C(ℝ × D,D) := ⟨fun p => H (z ((i+p.1)/(n+1:ℝ)),p.2),by fun_prop⟩
  have nd : 0 < (n:ℝ)+1 := by positivity
  have a0 : z 0=0 := by ext;exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one))
  have a1 : z 1=1 := by ext;exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one))
  refine ⟨δ,n+1,a,f,G,hδ,?_,?_,?_⟩
  · ext1 x
    simp [f,a0]
  · ext1 x
    simp [f,div_self nd.ne',a1]
  intro i hi
  refine ⟨fun x => by simp [G,f],fun x => by simp [G,f],?_⟩
  intro t ht u hu x y hxy
  apply h
  rw [Prod.dist_eq,max_lt_iff]
  refine ⟨?_,hxy⟩
  have aux (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      (z ((i+v)/(n+1:ℝ))).val = (i+v)/(n+1:ℝ) := by
    have ii : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hm : (i+v)/(n+1:ℝ) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hv.1) nd.le,
        (div_le_one nd).mpr (add_le_add ii hv.2)⟩
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hm)
  rw [Subtype.dist_eq,aux t ht,aux u hu,Real.dist_eq,← sub_div,abs_div,abs_of_pos nd]
  apply lt_of_le_of_lt _ hn
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [ht.1,hu.2],by linarith [ht.2,hu.1]⟩) nd.le

lemma thin_fill (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : Chain (k+1) (BarySimplex j),
      allOn (tiny δ) (boundary k c) →
      ∃ p, allOn (tiny ε) (c - boundary (k+1) p) := by
  obtain ⟨δ,N,a,f,H,hδ,h0,hN,h⟩ := contractGrid j ε hε
  refine ⟨δ,hδ,fun c hc => ⟨∑ i ∈ Finset.range N, prism (H i) _ c,?_⟩⟩
  have u : boundary (k+1) (∑ i ∈ Finset.range N, prism (H i) _ c) =
      c - imageP (ContinuousMap.const _ a) _ c -
      ∑ i ∈ Finset.range N, prism (H i) k (boundary k c) := by
    rw [map_sum]
    have aux : ∀ i ∈ Finset.range N,
        boundary (k+1) (prism (H i) _ c) =
          imageP (f i) _ c - imageP (f (i+1)) _ c - prism (H i) _ (boundary k c) :=
      fun i hi => fullPrism c _ _ _ (h i hi).1 (h i hi).2.1
    rw [Finset.sum_congr rfl aux,Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun i => imageP (f i) _ c),h0,hN,pushIdentity]
  rw [u]
  have z : allOn (tiny ε) (imageP (ContinuousMap.const (BarySimplex j) a) _ c) := by
    apply onApply
    intro s _
    rw [imageP_gen]
    exact onOne (fun x y => by simpa using hε)
  convert onAdd z (onSum (Finset.range N) (fun i => prism (H i) k (boundary k c))
    (fun i hi => thin_step ε δ (H i) (h i hi).2.2 hc)) using 1
  abel

def adapt (p : Chain (k+1) (BarySimplex k)) (D : Type) [TopologicalSpace D] :
    Chain k D →ₗ[ℚ] Chain (k+1) D :=
  Finsupp.linearCombination ℚ (fun s => imageP s (k+1) p)
lemma adapt_gen (p : Chain (k+1) (BarySimplex k)) (s : Simplex k E) :
    adapt p E (oneP s) = imageP s _ p := by
  simp [adapt,oneP,Finsupp.linearCombination_single]
lemma adapt_push (p : Chain (k+1) (BarySimplex k)) (f : C(E,F)) (c : Chain k E) :
    adapt p F (imageP f _ c) = imageP f _ (adapt p E c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single s u =>
    rw [show Finsupp.single s u = u • oneP s by simp [oneP,Finsupp.smul_single]]
    simp only [map_smul,imageP_gen,adapt_gen,push_comp]

def modeled (c : Chain k E) (ε : ℝ) (x : Simplex k E) : Prop :=
  ∃ s, c s ≠ 0 ∧ ∃ v : Simplex k (BarySimplex k), tiny ε v ∧ s.comp v = x
lemma transfer (ε : ℝ) {a : Chain k (BarySimplex k)} (ha : allOn (tiny ε) a)
    (c : Chain k E) :
    allOn (modeled c ε) (Finsupp.linearCombination ℚ
      (fun s : Simplex k E => imageP s _ a) c) := by
  apply onApply
  intro s hs
  rw [Finsupp.linearCombination_single,one_smul]
  apply onApply
  intro v hv
  rw [imageP_gen]
  exact onOne ⟨s,hs,v,ha v hv,rfl⟩

lemma finite_bound {ι : Type} (t : Finset ι) (P : ι → ℝ → Prop)
    (mono : ∀ i, ∀ a b : ℝ, a ≤ b → P i b → P i a)
    (h : ∀ i ∈ t, ∃ a, 0 < a ∧ P i a) :
    ∃ a, 0 < a ∧ ∀ i ∈ t, P i a := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert j t _ ih =>
    obtain ⟨x,hx,px⟩ := h j (Finset.mem_insert_self _ _)
    obtain ⟨y,hy,py⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨min x y,lt_min hx hy,fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|q
    · exact mono _ _ _ (min_le_left _ _) px
    · exact mono _ _ _ (min_le_right _ _) (py _ q)

lemma shrink_model (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Chain (k+1) (BarySimplex k), ∀ (D : Type) [TopologicalSpace D] (c : Chain k D),
      IsCycle c → allOn (modeled c ε) (c - boundary k (adapt p D c)) := by
  induction k generalizing ε with
  | zero =>
    refine ⟨0,fun D _ c _ => ?_⟩
    have u : adapt (k:=0) 0 D c = 0 := by
      simp [adapt,Finsupp.linearCombination_apply]
    rw [u,map_zero,sub_zero]
    intro s hs
    refine ⟨s,hs,ContinuousMap.id _,fun a b => ?_,rfl⟩
    have e : a=b := by
      ext i
      have f := a.property.2
      have g := b.property.2
      rw [Fin.sum_univ_one] at f g
      fin_cases i
      exact f.trans g.symm
    simpa only [e,dist_self] using hε
  | succ k ih =>
    let B := BarySimplex (k+1)
    let s := ContinuousMap.id B
    let u : Chain (k+1) B := oneP s
    obtain ⟨δ,hδ,fill⟩ := thin_fill (k:=k) (k+1) ε hε
    obtain ⟨η,hη,face⟩ := finite_bound (boundary k u).support
      (fun v r => ∀ x y, dist x y < r → dist (v x) (v y) < δ)
      (fun _ _ _ h h' x y e => h' x y (e.trans_le h))
      (fun v _ => Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous v.continuous) δ hδ)
    obtain ⟨a,ha⟩ := ih η hη
    have cy : IsCycle (boundary k u) := by
      cases k with
      | zero => trivial
      | succ j => exact bd_sq u
    let y := u - adapt a B (boundary k u)
    have hy : allOn (tiny δ) (boundary k y) := by
      unfold y
      rw [map_sub]
      intro v hv
      obtain ⟨t,ht,r,hr,rfl⟩ := ha B _ cy v hv
      exact fun x z => face _ (Finsupp.mem_support_iff.mpr ht) _ _ (hr x z)
    obtain ⟨p,hp⟩ := fill y hy
    refine ⟨p,fun D _ c hc => ?_⟩
    let Z := Finsupp.linearCombination ℚ
      (fun v : Simplex (k+1) D => imageP v _ (y - boundary (k+1) p))
    have e : Z c = c - adapt a D (boundary k c) - boundary (k+1) (adapt p D c) := by
      clear hc
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add x z hx hz => simp only [map_add,hx,hz];abel
      | single t r =>
        rw [show Finsupp.single t r = r • oneP t by simp [oneP,Finsupp.smul_single]]
        have et : imageP t _ u = oneP t := imageP_gen t s
        have ez : Z (oneP t) = imageP t _ (y - boundary (k+1) p) := by
          unfold Z;rw [Finsupp.linearCombination_single,one_smul]
        have ea : imageP t _ (adapt a B (boundary k u)) = adapt a D (boundary k (oneP t)) := by
          rw [← adapt_push,← push_bd,et]
        simp only [map_smul,ez,y,map_sub,ea,← push_bd,et,adapt_gen,smul_sub]
    change boundary k c = 0 at hc
    rw [hc,map_zero,sub_zero] at e
    rw [← e]
    exact transfer ε hp c

lemma localize {X U V : Set E} (ou : IsOpen U) (ov : IsOpen V)
    {c : Chain k E} (hc : ChainIn X c) (cov : X ⊆ U ∪ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : Simplex k E, modeled c ε v →
      (∀ x, v x ∈ X ∩ U) ∨ (∀ x, v x ∈ X ∩ V) := by
  let P := fun (s : Simplex k E) (δ : ℝ) => ∀ x, (∀ y ∈ ball x δ, s y ∈ U) ∨
    (∀ y ∈ ball x δ, s y ∈ V)
  have h (s : Simplex k E) (hs : s ∈ c.support) : ∃ a, 0 < a ∧ P s a := by
    let f (i : Bool) := if i then s ⁻¹' U else s ⁻¹' V
    have op : ∀ i, IsOpen (f i) := by
      intro i
      cases i
      · exact ov.preimage s.continuous
      · exact ou.preimage s.continuous
    have cv : (univ : Set (BarySimplex k)) ⊆ ⋃ i, f i := by
      intro x _
      rcases cov (hc s (Finsupp.mem_support_iff.mp hs) x) with hu|hv
      · exact mem_iUnion.mpr ⟨true,hu⟩
      exact mem_iUnion.mpr ⟨false,hv⟩
    obtain ⟨a,ha,z⟩ := lebesgue_number_lemma_of_metric isCompact_univ op cv
    refine ⟨a,ha,fun x => ?_⟩
    obtain ⟨i,hi⟩ := z x (mem_univ _)
    cases i
    · exact Or.inr fun y hy => hi hy
    · exact Or.inl fun y hy => hi hy
  have mono (s : Simplex k E) (a b : ℝ) (le : a ≤ b) (q : P s b) : P s a := by
    intro x
    exact (q x).imp (fun r y hy => r y (ball_subset_ball le hy))
      (fun r y hy => r y (ball_subset_ball le hy))
  obtain ⟨ε,hε,hh⟩ := finite_bound _ P mono h
  refine ⟨ε,hε,?_⟩
  rintro _ ⟨s,hs,v,hv,rfl⟩
  let x := Classical.arbitrary (BarySimplex k)
  exact (hh _ (Finsupp.mem_support_iff.mpr hs) (v x)).imp
    (fun r y => ⟨hc _ hs _,r _ (hv y x)⟩) (fun r y => ⟨hc _ hs _,r _ (hv y x)⟩)

lemma small_split {X U V : Set E} (ou : IsOpen U) (ov : IsOpen V) (cov : X ⊆ U ∪ V)
    (c : Chain k E) (hc : ChainIn X c) (cy : IsCycle c) :
    ∃ a b e, ChainIn (X ∩ U) a ∧ ChainIn (X ∩ V) b ∧ ChainIn X e ∧
      IsCycle (a+b) ∧ c = a+b+boundary k e := by
  classical
  obtain ⟨ε,he,hs⟩ := localize ou ov hc cov
  obtain ⟨p,h⟩ := shrink_model k ε he
  let e := adapt p E c
  let d := c - boundary k e
  let good := fun s : Simplex k E => ∀ x, s x ∈ X ∩ U
  let a := d.filter good
  have he' : ChainIn X e := by
    change allOn (fun s => ∀ y, s y ∈ X) (adapt p E c)
    apply onApply
    intro s h'
    rw [adapt_gen]
    apply onApply
    intro v _
    rw [imageP_gen]
    exact onOne (fun _ => hc s h' _)
  have hc' : IsCycle d := by
    cases k with
    | zero => trivial
    | succ i =>
      change boundary i c=0 at cy
      change boundary i (c - boundary (i+1) e) = 0
      rw [map_sub,cy,bd_sq,sub_zero]
  have da : a+(d-a)=d := by abel
  refine ⟨a,d-a,e,?_,?_,he',by rwa [da],?_⟩
  · intro s ha
    by_contra hn
    exact ha (by simp [a,show ¬good s from hn])
  · intro s h'
    have q : ¬good s := by
      intro hg
      exact h' (by simp [a,hg])
    have hd : d s ≠ 0 := by simpa [a,q] using h'
    exact (hs s (h E c cy s hd)).resolve_left q
  · rw [da]
    exact (sub_add_cancel _ _).symm

lemma push_support {X : Set E} {Y : Set F} (f : C(E,F)) (h : MapsTo f X Y)
    {c : Chain k E} (hc : ChainIn X c) : ChainIn Y (imageP f _ c) := by
  change allOn (fun s : Simplex k F => ∀ y, s y ∈ Y) (imageP f k c)
  apply onApply
  intro s hs
  rw [imageP_gen]
  exact onOne (fun x => h (hc _ hs x))

lemma push_fix {X : Set E} (f : C(E,E)) (h : ∀ x ∈ X, f x=x)
    {c : Chain k E} (hc : ChainIn X c) : imageP f _ c = c := by
  apply apply_supported c hc (imageP f _) LinearMap.id
  intro s hs
  rw [imageP_gen]
  have e : f.comp s = s := ContinuousMap.ext (fun x => h _ (hs x))
  rw [e];rfl


-- The singular prism lemma. No algebraicity, finiteness of a cover,
-- differential forms, or constraints on diameters are involved.
def GeneralPrism : Prop :=
  ∀ (E F : Type) [TopologicalSpace E] [TopologicalSpace F]
    (S : Set E) (T : Set F) (k : ℕ) (c : Chain k E),
    ChainIn S c → IsCycle c →
    ∀ (f g : C(E,F)) (H : C(ℝ × E,F)),
    (∀ z ∈ S, H (0,z) = f z ∧ H (1,z) = g z ∧ ∀ t ∈ Icc (0:ℝ) 1, H (t,z) ∈ T) →
    ∃ b : Chain (k+1) F, ChainIn T b ∧ boundary k b =
      (Finsupp.linearCombination ℚ (fun s : Simplex k E => Finsupp.single (f.comp s) (1:ℚ))) c -
      (Finsupp.linearCombination ℚ (fun s : Simplex k E => Finsupp.single (g.comp s) (1:ℚ))) c

theorem singularPrism : GeneralPrism := by
  intro E F te tf S T k c hc cy f g H h
  refine ⟨prism H k c,?_,?_⟩
  · intro r hr y
    by_contra hy
    apply hr
    rw [prism,Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro s hs
    have z := prism_mem H s T (fun x => (h _ (hc _ (Finsupp.mem_support_iff.mp hs) x)).2.2)
    have v : prism H k (oneP s) r = 0 := by
      by_contra hn
      exact hy (z r hn y)
    rw [prism_gen] at v
    rw [Finsupp.smul_apply,v,smul_zero]
  change boundary k (prism H k c) = imageP f k c - imageP g k c
  cases k with
  | zero =>
    apply apply_supported c hc ((boundary 0).comp (prism H 0)) (imageP f 0 - imageP g 0)
    intro s hs
    rw [LinearMap.comp_apply,LinearMap.sub_apply,imageP_gen,imageP_gen,prism_gen,map_sum]
    simp only [map_smul,weightedFace,Fin.sum_univ_zero,add_zero]
    exact outerP H s f g (fun x => (h _ (hs x)).1) (fun x => (h _ (hs x)).2.1)
  | succ k =>
    have z := apply_supported c hc ((boundary (k+1)).comp (prism H (k+1)))
      (imageP f (k+1) - imageP g (k+1) - (prism H k).comp (boundary k)) (by
        intro s hs
        rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,imageP_gen,imageP_gen,
          LinearMap.comp_apply]
        exact prism_eq H s f g (fun x => (h _ (hs x)).1) (fun x => (h _ (hs x)).2.1))
    change boundary k c=0 at cy
    simpa only [LinearMap.comp_apply,LinearMap.sub_apply,cy,map_zero,sub_zero] using z

end

-- Neighborhood retract property, with an ambient continuous extension.
def ProjectiveRetract : Prop :=
  ∀ n Z, ProjAlg n Z → ∃ p : C(HSpace n,HSpace n),
    ∀ z ∈ Z, p z = z ∧ ∀ᶠ y in 𝓝 z, p y ∈ Z

-- Relative regular neighborhoods, needed only on rational cycles.
def H1 : Prop :=
  ∀ (n : ℕ) (Y D : Set (HSpace n)), ProjAlg n Y → ProjAlg n D → D ⊆ Y →
  ∃ U : Set (HSpace n), IsOpen U ∧ D ⊆ U ∧
    ∀ (k : ℕ) (c : Chain k (HSpace n)), ChainIn (Y ∩ U) c → IsCycle c →
      ∃ z b, ChainIn D z ∧ IsCycle z ∧ ChainIn Y b ∧ c = z + boundary k b

-- Small-chain subdivision for a two-set open cover.
def H2 : Prop :=
  ∀ (n : ℕ) (Y U V : Set (HSpace n)), IsOpen U → IsOpen V → Y ⊆ U ∪ V →
    ∀ (k : ℕ) (c : Chain k (HSpace n)), ChainIn Y c → IsCycle c →
    ∃ a b e, ChainIn (Y ∩ U) a ∧ ChainIn (Y ∩ V) b ∧ ChainIn Y e ∧
      IsCycle (a+b) ∧ c = a+b+boundary k e


noncomputable section
variable {n r : ℕ}
variable {m p : ℕ}

def headF (p r : ℕ) (h : m = p+r) (i : Fin (p+1)) :
    Fin (m+1) := ⟨i.val,by omega⟩
def tailF (p r : ℕ) (h : m = p+r) (i : Fin (r+1)) :
    Fin (m+1) := ⟨p + i.val,by omega⟩

abbrev Cq (n k : ℕ) := Chain k (HSpace n) →ₗ[ℚ] ℚ
abbrev Gen {k : ℕ} (s : Simplex k (HSpace n)) := Finsupp.single s (1:ℚ)
def aw (r : ℕ) (α : Cq n p) (h : m = p+r) :
    Chain m (HSpace n) →ₗ[ℚ] Chain r (HSpace n) :=
  Finsupp.linearCombination ℚ (fun s =>
    α (Gen (s.comp (cut (headF p r h)))) • Gen (s.comp (cut (tailF p r h))))

lemma aw_gen (α : Cq n p) (h : m = p+r) (s : Simplex m (HSpace n)) :
    aw r α h (Gen s) =
      α (Gen (s.comp (cut (headF p r h)))) • Gen (s.comp (cut (tailF p r h))) := by
  simp [aw,Gen,Finsupp.linearCombination_single]

lemma bound_gen (s : Simplex (m+1) (HSpace n)) :
    boundary m (Gen s) = ∑ i, (-1:ℚ)^i.val • Gen (simplexFace s i) := by
  simp [boundary,Gen,Finsupp.linearCombination_single,Finsupp.smul_single]

def early (r : ℕ) (h : m = p+r) (i : Fin (p+1)) : Fin (m+2) :=
  ⟨i.val,by omega⟩
def late (p : ℕ) (h : m = p+r) (i : Fin (r+1)) : Fin (m+2) :=
  ⟨p+1+i.val,by omega⟩

lemma splitSum {G : Type} [AddCommMonoid G]
    (h : m = p+r) (f : Fin (m+2) → G) :
    ∑ i, f i = (∑ i, f (early r h i)) + ∑ i, f (late p h i) := by
  let e := finSumFinEquiv.trans (finCongr (show p+1+(r+1) = m+2 by omega))
  rw [← Equiv.sum_comp e f,Fintype.sum_sum_type]
  rfl

set_option maxHeartbeats 650000 in
lemma earlyF (s : Simplex (m+1) (HSpace n)) (h : m = p+r) (i : Fin (p+1)) :
    (simplexFace s (early r h i)).comp (cut (headF p r h)) =
      simplexFace (s.comp (cut (headF (p+1) r (m:=m+1) (by omega)))) i.castSucc ∧
    (simplexFace s (early r h i)).comp (cut (tailF p r h)) =
      s.comp (cut (tailF (p+1) r (m:=m+1) (by omega))) := by
  constructor
  · apply cutCut
    intro j
    by_cases e : j < i
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by exact e),
        Fin.succAbove_of_castSucc_lt _ _ (by exact e)]
      rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (by exact le_of_not_gt e),
        Fin.succAbove_of_le_castSucc _ _ (by exact le_of_not_gt e)]
      rfl
  · apply ContinuousMap.ext
    intro x
    change s (stdSimplex.map (early r h i).succAbove (stdSimplex.map (tailF p r h) x)) = _
    rw [stdSimplex.map_comp_apply]
    change s (stdSimplex.map _ x) = s (stdSimplex.map (tailF (p+1) r (m:=m+1) _) x)
    congr 2
    funext j
    simp only [Function.comp_apply]
    rw [Fin.succAbove_of_le_castSucc _ _ (by change i.val ≤ p+j.val; omega)]
    apply Fin.ext
    change p+j.val+1 = p+1+j.val
    omega

lemma lateF (s : Simplex (m+1) (HSpace n)) (h : m = p+r) (i : Fin (r+1)) :
    (simplexFace s (late p h i)).comp (cut (headF p r h)) =
      s.comp (cut (headF p (r+1) (m:=m+1) (by omega))) ∧
    (simplexFace s (late p h i)).comp (cut (tailF p r h)) =
      simplexFace (s.comp (cut (tailF p (r+1) (m:=m+1) (by omega)))) i.succ := by
  constructor
  · apply ContinuousMap.ext
    intro x
    change s (stdSimplex.map (late p h i).succAbove (stdSimplex.map (headF p r h) x)) = _
    rw [stdSimplex.map_comp_apply]
    change s (stdSimplex.map _ x) = s (stdSimplex.map (headF p (r+1) (m:=m+1) _) x)
    congr 2
    funext j
    simp only [Function.comp_apply]
    rw [Fin.succAbove_of_castSucc_lt _ _ (by change j.val < p+1+i.val;omega)]
    rfl
  · apply cutCut
    intro j
    by_cases e : j.val < i.val+1
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by change p+j.val < p+1+i.val;omega),
        Fin.succAbove_of_castSucc_lt _ _ e]
      rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (by change p+1+i.val ≤ p+j.val; omega),
        Fin.succAbove_of_le_castSucc _ _ (by exact le_of_not_gt e)]
      apply Fin.ext
      change p+j.val+1=p+(j.val+1)
      omega


lemma headEnd (s : Simplex (m+1) (HSpace n)) (h : m = p+r) :
    simplexFace (s.comp (cut (headF (p+1) r (m:=m+1) (by omega)))) (Fin.last (p+1)) =
      s.comp (cut (headF p (r+1) (m:=m+1) (by omega))) := by
  apply ContinuousMap.ext
  intro x
  change s (stdSimplex.map _ (stdSimplex.map (Fin.last (p+1)).succAbove x)) = _
  rw [stdSimplex.map_comp_apply]
  change s (stdSimplex.map _ x) = s (stdSimplex.map (headF p (r+1) (m:=m+1) _) x)
  congr 2
  funext j
  simp only [Function.comp_apply,Fin.succAbove_last]
  rfl

lemma tailStart (s : Simplex (m+1) (HSpace n)) (h : m = p+r) :
    simplexFace (s.comp (cut (tailF p (r+1) (m:=m+1) (by omega)))) 0 =
      s.comp (cut (tailF (p+1) r (m:=m+1) (by omega))) := by
  apply ContinuousMap.ext
  intro x
  change s (stdSimplex.map _ (stdSimplex.map (0 : Fin (r+2)).succAbove x)) = _
  rw [stdSimplex.map_comp_apply]
  change s (stdSimplex.map _ x) = s (stdSimplex.map (tailF (p+1) r (m:=m+1) _) x)
  congr 2
  funext j
  simp only [Function.comp_apply,Fin.succAbove_zero]
  apply Fin.ext
  change p+(j.val+1)=p+1+j.val
  omega

set_option maxHeartbeats 1200000 in
lemma cap_gen (α : Cq n p) (h : m = p+r) (s : Simplex (m+1) (HSpace n)) :
    aw r α h (boundary m (Gen s)) =
      aw r (α.comp (boundary p)) (by omega) (Gen s) +
      (-1:ℚ)^p • boundary r (aw (r+1) α (by omega) (Gen s)) := by
  rw [bound_gen,map_sum,splitSum h]
  simp only [map_smul,aw_gen,LinearMap.comp_apply,bound_gen]
  rw [Fin.sum_univ_castSucc (n := p+1), Fin.sum_univ_succ (n := r+1)]
  simp only [map_add,map_sum,map_smul,add_smul,Finset.sum_smul,
    Finset.smul_sum,smul_add,Fin.val_castSucc,Fin.val_last,Fin.val_succ,
    Fin.val_zero,pow_zero,one_smul,headEnd s h,tailStart s h,
    (earlyF s h _).1,(earlyF s h _).2,(lateF s h _).1,(lateF s h _).2]
  have er (i : Fin (p+1)) : (early r h i).val = i.val := rfl
  have lt (i : Fin (r+1)) : (late p h i).val = p+(i.val+1) := by
    change p+1+i.val = _
    omega
  simp only [er,lt,pow_add,smul_smul,smul_eq_mul,mul_comm,mul_assoc]
  try module


lemma cap_eq (α : Cq n p) (h : m = p+r) (c : Chain (m+1) (HSpace n)) :
    aw r α h (boundary m c) = aw r (α.comp (boundary p)) (by omega) c +
      (-1:ℚ)^p • boundary r (aw (r+1) α (by omega) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add,hc,hd,smul_add]; abel
  | single s a =>
    rw [show Finsupp.single s a = a • Gen s by simp [Gen,Finsupp.smul_single]]
    simp only [map_smul,cap_gen α h s,smul_add]
    rw [smul_comm a ((-1:ℚ)^p)]

open Set
lemma aw_mem {X : Set (HSpace n)} (α : Cq n p) (h : m = p+r)
    {c : Chain m (HSpace n)} (hc : ChainIn X c) : ChainIn X (aw r α h c) := by
  intro t ht x
  by_contra hx
  apply ht
  rw [aw,Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  have ne : t ≠ s.comp (cut (tailF p r h)) := by
    rintro rfl
    exact hx (hc _ (Finsupp.mem_support_iff.mp hs) _)
  simp [Gen,Finsupp.single_eq_of_ne ne]

lemma aw_zero {X : Set (HSpace n)} (α : Cq n p) (h : m = p+r)
    {c : Chain m (HSpace n)} (hc : ChainIn X c)
    (hz : ∀ s : Simplex p (HSpace n), (∀ u, s u ∈ X) → α (Gen s) = 0) : aw r α h c = 0 := by
  rw [aw,Finsupp.linearCombination_apply,Finsupp.sum]
  apply Finset.sum_eq_zero
  intro s hs
  have hx : ∀ u, (s.comp (cut (headF p r h))) u ∈ X :=
    fun _ => hc _ (Finsupp.mem_support_iff.mp hs) _
  rw [hz _ hx,zero_smul,smul_zero]

lemma in_one {m : ℕ} {Y : Set (HSpace n)} {s : Simplex m (HSpace n)}
    (h : ∀ u, s u ∈ Y) : ChainIn Y (Gen s) := by
  intro t ht
  by_cases e : t = s
  · exact e.symm ▸ h
  · exact (ht (Finsupp.single_eq_of_ne e)).elim

def Proj (n : ℕ) : Set (HSpace n) := {x | ∃ z, z ≠ 0 ∧ projPt z = x}

lemma proj_subset {X : Set (HSpace n)} (hx : ProjAlg n X) : X ⊆ Proj n := by
  obtain ⟨_,_,eq⟩ := hx
  intro x h
  obtain ⟨z,hz,e,_⟩ := (eq _).mp h
  exact ⟨z,hz,e⟩

def ClosedTwo (α : Cq n 2) : Prop :=
  ∀ s : Simplex 3 (HSpace n), (∀ u, s u ∈ Proj n) → α (boundary 2 (Gen s)) = 0

lemma aw_bd {α : Cq n 2} (z : ClosedTwo α) (h : m = 2+r)
    {c : Chain (m+1) (HSpace n)} (hc : ChainIn (Proj n) c) :
    aw r α h (boundary m c) = boundary r (aw (r+1) α (by omega) c) := by
  rw [cap_eq α h,aw_zero (r:=r) (α.comp (boundary 2)) (by omega) hc (fun s h => z s h)]
  norm_num

lemma aw_cyc {α : Cq n 2} (z : ClosedTwo α) (h : m = 2+r)
    {c : Chain m (HSpace n)} (hc : ChainIn (Proj n) c) (cy : IsCycle c) :
    IsCycle (aw r α h c) := by
  cases r with
  | zero => trivial
  | succ r =>
    cases m with
    | zero => omega
    | succ m =>
      change boundary m c = 0 at cy
      change boundary r _ = 0
      rw [← aw_bd z (show m=2+r by omega) hc,cy,map_zero]

lemma aw_sub (α β : Cq n p) (h : m = p+r) (c : Chain m (HSpace n)) :
    aw r (α - β) h c = aw r α h c - aw r β h c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add,hc,hd]; abel
  | single s a =>
    rw [show Finsupp.single s a = a • Gen s by simp [Gen,Finsupp.smul_single]]
    simp only [map_smul,aw_gen,LinearMap.sub_apply,sub_smul,smul_sub]

lemma doubleBoundary (s : Simplex 3 (HSpace n)) :
    boundary 1 (boundary 2 (Gen s)) = 0 := by
  have e (i : Fin 3) (j : Fin 3) (h : i ≤ j) :
      simplexFace (simplexFace s j.succ) i = simplexFace (simplexFace s i.castSucc) j := by
    apply cutCut
    intro k
    revert h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  simp only [bound_gen,Fin.sum_univ_succ,Fin.sum_univ_zero,map_add,map_smul]
  have e00 := e 0 0 le_rfl
  have e01 := e 0 1 (by decide)
  have e02 := e 0 2 (by decide)
  have e11 := e 1 1 le_rfl
  have e12 := e 1 2 (by decide)
  have e22 := e 2 2 le_rfl
  norm_num at *
  simp only [e00,e01,e02,e11,e12,e22]
  abel_nf
  simp

lemma avoid_cap {X : Set (HSpace n)}
    (α : Cq n 2)
    (B : Cq n 1) (h : m = 2+r)
    {c : Chain m (HSpace n)} (hc : ChainIn X c) (cy : IsCycle c) :
    ∃ b, ChainIn X b ∧
      aw r α h c = aw r (α - B.comp (boundary 1)) h c + boundary r b := by
  cases m with
  | zero => omega
  | succ m =>
    have e := cap_eq B (show m = 1+r by omega) c
    change boundary m c = 0 at cy
    rw [cy,map_zero,pow_one,neg_one_smul,← sub_eq_add_neg] at e
    refine ⟨_,aw_mem B (show m+1 = 1+(r+1) by omega) hc,?_⟩
    rw [aw_sub,sub_eq_zero.mp e.symm,sub_add_cancel]

lemma closed_change {α : Cq n 2} (z : ClosedTwo α) (B : Cq n 1) :
    ClosedTwo (α - B.comp (boundary 1)) := by
  intro s hs
  rw [LinearMap.sub_apply,LinearMap.comp_apply,z s hs,doubleBoundary,map_zero,sub_zero]


lemma normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

lemma eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

lemma cont_proj {n : ℕ} {z : Fin (n+1) → ℂ} (nz : z ≠ 0) : ContinuousAt projPt z := by
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

lemma same_line {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
  projPt z = projPt w → ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  intro h
  have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hw (funext h0)
  obtain ⟨j₀, hwj⟩ := hex
  have hNz : (∑ j, z j * star (z j)) ≠ 0 := normSum_ne_zero' hz
  have hNw : (∑ j, w j * star (w j)) ≠ 0 := normSum_ne_zero' hw
  have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
      w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
  have hzj : z j₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_div] at hdiag
    exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
  have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
  have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
  refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
    div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
  have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
      w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
  field_simp [hNz, hNw, hsz] at hij ⊢
  linear_combination hij

lemma projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']


lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  exact (cont_proj nz).continuousWithinAt


abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
def lin (L : Vec n) : Vec n →ₗ[ℂ] ℂ :=
  ∑ i, L i • LinearMap.proj i

lemma lin_apply (L z : Vec n) : lin L z = ∑ i, L i * z i := by
  simp [lin,LinearMap.sum_apply]

def cell (L : Vec n) : Set (HSpace n) :=
  {x | ∃ z : Vec n, z ≠ 0 ∧ projPt z = x ∧ lin L z ≠ 0}

open MvPolynomial in
lemma sliceDown {Y : Set (HSpace n)} {j : ℕ} (hy : SmallSupport n (j+1) Y) :
    ∃ D ⊆ Y, SmallSupport n j D ∧ ∃ L, Y \ D ⊆ cell L := by
  classical
  obtain ⟨⟨S,hs,es⟩,F,hF⟩ := hy
  let L := F 0
  let q : MvPolynomial (Fin (n+1)) ℂ := ∑ i, C (L i) * X i
  have hq : q.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ =>
    (isHomogeneous_C _ (L i)).mul (isHomogeneous_X ℂ i)
  have eq (z : Vec n) : eval z q = lin L z := by simp [q,lin_apply]
  let D := {x | ∃ z : Vec n, z ≠ 0 ∧ projPt z = x ∧ ∀ p ∈ insert q S, eval z p = 0}
  have sub : D ⊆ Y := by
    rintro _ ⟨z,hz,rfl,h⟩
    exact (es _).mpr ⟨z,hz,rfl,fun p hp => h p (Or.inr hp)⟩
  refine ⟨D,sub,⟨⟨insert q S,?_,fun _ => Iff.rfl⟩,fun i => F i.succ,?_⟩,L,?_⟩
  · rintro p (rfl|hp)
    · exact ⟨1,hq⟩
    · exact hs p hp
  · intro z hz hd
    have yz := sub hd
    obtain ⟨v,hv,e,ev⟩ := hd
    have lz : lin L z = 0 := by
      obtain ⟨c,_,hc⟩ := same_line hz hv e.symm
      rw [show z = c • v from funext hc,map_smul,← eq,ev _ (Or.inl rfl),smul_zero]
    obtain ⟨i,hi⟩ := hF z hz yz
    cases i using Fin.cases with
    | zero => exact (hi ((lin_apply L z).symm.trans lz)).elim
    | succ i => exact ⟨i,hi⟩
  · rintro x ⟨hx,hd⟩
    obtain ⟨z,hz,rfl,ev⟩ := (es _).mp hx
    refine ⟨z,hz,rfl,fun he => hd ⟨z,hz,rfl,?_⟩⟩
    rintro p (rfl|hp)
    · exact (eq z).trans he
    · exact ev p hp

-- Multiplication of a rank-one projector by the conjugate coefficients
-- produces a nonzero vector on the line whenever the form does not vanish.
def col (L : Vec n) (x : HSpace n) : Vec n := fun i => ∑ j, x (i,j) * star (L j)

lemma col_eq (L z : Vec n) :
    col L (projPt z) =
      (star (lin L z) / ∑ j, z j * star (z j)) • z := by
  funext i
  simp only [col,projPt,lin_apply,star_sum,star_mul,Finset.sum_div,
    Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

def normalized (L : Vec n) (x : HSpace n) : Vec n :=
  (lin L (col L x))⁻¹ • col L x

lemma col_data {L : Vec n} {x : HSpace n} (hx : x ∈ cell L) :
    lin L (col L x) ≠ 0 ∧ lin L (normalized L x) = 1 ∧ projPt (normalized L x) = x := by
  obtain ⟨z,hz,rfl,h⟩ := hx
  let c := star (lin L z) / ∑ j, z j * star (z j)
  have cn : c ≠ 0 := div_ne_zero (star_ne_zero.mpr h) (normSum_ne_zero' hz)
  have nz : lin L (col L (projPt z)) ≠ 0 := by
    rw [col_eq,map_smul,smul_eq_mul]
    exact mul_ne_zero cn h
  refine ⟨nz,?_,?_⟩
  · rw [normalized,map_smul,smul_eq_mul,inv_mul_cancel₀ nz]
  · rw [normalized,projPt_smul _ (inv_ne_zero nz),col_eq,projPt_smul _ cn]

lemma cellContract (L : Vec n) (a : HSpace n) (ha : a ∈ cell L) :
    ∃ (p : HSpace n) (f : ℝ × HSpace n → HSpace n),
      ContinuousOn f (Icc 0 1 ×ˢ cell L) ∧ ∀ x ∈ cell L, f (0,x) = x ∧ f (1,x) = p ∧
        ∀ t ∈ Icc (0:ℝ) 1, f (t,x) ∈ cell L := by
  let g := fun z : ℝ × HSpace n =>
    (1 - (z.1:ℂ)) • normalized L z.2 + (z.1:ℂ) • normalized L a
  have cg : ContinuousOn g (Icc 0 1 ×ˢ cell L) := by
    have c : Continuous (col L) := by unfold col; fun_prop
    have cn : ContinuousOn (normalized L) (cell L) :=
      (((lin L).continuous_of_finiteDimensional.comp c).continuousOn.inv₀
        (fun _ h => (col_data h).1)).smul c.continuousOn
    exact ((continuous_const.sub (Complex.continuous_ofReal.comp continuous_fst)).continuousOn.smul
      (cn.comp continuous_snd.continuousOn (fun _ h => h.2))).add
        ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.smul continuousOn_const)
  have eg (z : ℝ × HSpace n) (hx : z.2 ∈ cell L) : lin L (g z) = 1 := by
    simp [g,map_smul,(col_data hx).2.1,(col_data ha).2.1]
  have nz (z : ℝ × HSpace n) (hx : z.2 ∈ cell L) : g z ≠ 0 := by
    intro e
    simpa [e] using eg z hx
  refine ⟨a,projPt ∘ g,fun z hz => (cont_proj (nz z hz.2)).comp_continuousWithinAt (cg z hz),?_⟩
  intro x hx
  exact ⟨by simp [g,(col_data hx).2.2],by simp [g,(col_data ha).2.2],
    fun t _ => ⟨g (t,x),nz _ hx,rfl,by rw [eg _ hx];exact one_ne_zero⟩⟩


variable {k : ℕ}
lemma simplexDecomp (k : ℕ) :
    ∃ q : Icc (0:ℝ) 1 × BarySimplex k → BarySimplex (k+1),
    Continuous q ∧ Function.Surjective q ∧
    ∀ t x, (q (t,x)).val 0 = t.val ∧
      ∀ i : Fin (k+1), (q (t,x)).val i.succ = (1-t.val) * x.val i := by
  let q : Icc (0:ℝ) 1 × BarySimplex k → BarySimplex (k+1) := fun a =>
    ⟨Fin.cons a.1.val (fun i => (1-a.1.val)*a.2.val i),by
      constructor
      · intro i
        cases i using Fin.cases with
        | zero => exact a.1.property.1
        | succ i => exact mul_nonneg (sub_nonneg.mpr a.1.property.2) (a.2.property.1 i)
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ, ← Finset.mul_sum, a.2.property.2]
        ring⟩
  refine ⟨q,?_,?_,fun t x => ⟨rfl, fun _ => rfl⟩⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_subtype_val.comp continuous_fst
    | succ i =>
      simp only [Fin.cons_succ]
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
  · intro z
    have h := z.property.2
    rw [Fin.sum_univ_succ] at h
    have hz : z.val 0 ≤ 1 := by
      have : 0 ≤ ∑ i : Fin (k+1), z.val i.succ :=
        Finset.sum_nonneg fun i _ => z.property.1 _
      linarith
    let t : Icc (0:ℝ) 1 := ⟨z.val 0, z.property.1 _,hz⟩
    by_cases he : z.val 0 = 1
    · let x : BarySimplex k := ⟨_,single_mem_stdSimplex ℝ 0⟩
      refine ⟨(t,x),Subtype.ext ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        change (1-z.val 0)*x.val i = _
        have hh : z.val i.succ ≤ ∑ j : Fin (k+1), z.val j.succ :=
          Finset.single_le_sum (f := fun j : Fin (k+1) => z.val j.succ)
            (fun j _ => z.property.1 _) (Finset.mem_univ i)
        rw [he,sub_self,zero_mul]
        linarith [z.property.1 i.succ]
    · have hp := sub_pos.mpr (lt_of_le_of_ne hz he)
      let x : BarySimplex k := ⟨fun i => z.val i.succ / (1-z.val 0),by
        exact ⟨fun i => div_nonneg (z.property.1 _) hp.le,by
          rw [← Finset.sum_div,div_eq_iff hp.ne']; linarith⟩⟩
      refine ⟨(t,x),Subtype.ext ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact mul_div_cancel₀ _ hp.ne'

lemma coneExists {Y : Set (HSpace n)} {p : HSpace n}
    {f : ℝ × HSpace n → HSpace n}
    (hf : ContinuousOn f (Icc 0 1 ×ˢ Y))
    (h : ∀ x ∈ Y, f (0,x) = x ∧ f (1,x) = p ∧ ∀ t ∈ Icc (0:ℝ) 1, f (t,x) ∈ Y)
    (s : Simplex k (HSpace n)) (hs : ∀ x, s x ∈ Y) :
    ∃ v : Simplex (k+1) (HSpace n), (∀ z, v z ∈ Y) ∧
      ∀ (z : BarySimplex (k+1)) (x : BarySimplex k),
        (∀ i, z.val (Fin.succ i) = (1-z.val 0)*x.val i) → v z = f (z.val 0, s x) := by
  classical
  obtain ⟨q,cq,sq,coords⟩ := simplexDecomp k
  let a : BarySimplex (k+1) → Icc (0:ℝ) 1 × BarySimplex k := fun z => (sq z).choose
  let v := fun z => f ((a z).1.val, s (a z).2)
  have eq (z : BarySimplex (k+1)) (x : BarySimplex k)
      (ex : ∀ i, z.val (Fin.succ i) = (1-z.val 0)*x.val i) :
      v z = f (z.val 0,s x) := by
    have ec := coords (a z).1 (a z).2
    rw [show q ((a z).1,(a z).2) = z from (sq z).choose_spec] at ec
    unfold v
    rw [← ec.1]
    by_cases h1 : z.val 0 = 1
    · rw [h1,(h _ (hs _)).2.1,(h _ (hs _)).2.1]
    congr 2
    apply congrArg s
    apply Subtype.ext
    funext i
    exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm h1))
      (by rw [← ex,ec.1]; exact (ec.2 _).symm)
  have cv : Continuous v := by
    let : CompactSpace (BarySimplex k) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ..)
    rw [(Topology.IsQuotientMap.of_surjective_continuous sq cq).continuous_iff]
    have hh : v ∘ q = fun a => f (a.1.val, s a.2) := by
      funext ⟨t,x⟩
      exact (eq _ x (by rw [(coords t x).1]; exact (coords t x).2)).trans
        (by rw [(coords t x).1])
    rw [hh]
    exact hf.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (s.continuous.comp continuous_snd)) (fun a => ⟨a.1.property,hs _⟩)
  exact ⟨⟨v,cv⟩,fun z => (h _ (hs _)).2.2 _ (a z).1.property,eq⟩

lemma faceMiss (i : Fin (k+2)) (x : BarySimplex k) :
    (stdSimplex.map i.succAbove x).val i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove x.val i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero
  intro j hj
  exact (Fin.succAbove_ne _ _ (Finset.mem_filter.mp hj).2).elim

lemma faceKeep (i : Fin (k+2)) (x : BarySimplex k) (j : Fin (k+1)) :
    (stdSimplex.map i.succAbove x).val (i.succAbove j) = x.val j := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove x.val (i.succAbove j) = _
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Finset.sum_filter]

lemma coneFaces {Y : Set (HSpace n)} {p : HSpace n}
    {f : ℝ × HSpace n → HSpace n}
    (hf : ContinuousOn f (Icc 0 1 ×ˢ Y))
    (h : ∀ x ∈ Y, f (0,x) = x ∧ f (1,x) = p ∧ ∀ t ∈ Icc (0:ℝ) 1, f (t,x) ∈ Y) :
    ∃ Cn : ∀ j, Simplex j (HSpace n) → Simplex (j+1) (HSpace n),
      (∀ j s, (∀ x, s x ∈ Y) → ∀ z, Cn j s z ∈ Y) ∧
      (∀ j s, (∀ x, s x ∈ Y) → simplexFace (Cn j s) 0 = s) ∧
      (∀ s, (∀ x, s x ∈ Y) → simplexFace (Cn 0 s) 1 = ContinuousMap.const _ p) ∧
      (∀ j s, (∀ x, s x ∈ Y) → ∀ i, simplexFace (Cn (j+1) s) i.succ =
        Cn j (simplexFace s i)) := by
  classical
  choose! v hv eq using (fun j (s : Simplex j (HSpace n)) => coneExists hf h s)
  refine ⟨v,hv,?_,?_,?_⟩
  · intro j s hs
    ext1 x
    change v j s (stdSimplex.map (0:Fin (j+2)).succAbove x) = _
    rw [eq _ s hs _ x,faceMiss,(h _ (hs x)).1]
    intro i
    rw [faceMiss,sub_zero,one_mul]
    exact faceKeep 0 x i
  · intro s hs
    ext1 x
    let z := stdSimplex.map (1:Fin 2).succAbove x
    have e : z.val 0 = 1 := by
      have h0 := z.property.2
      rw [Fin.sum_univ_two,show z.val 1 = 0 from faceMiss 1 x,add_zero] at h0
      exact h0
    change v 0 s z = p
    rw [eq _ s hs _ x,e,(h _ (hs x)).2.1]
    intro i
    rw [e,sub_self,zero_mul]
    fin_cases i
    exact faceMiss 1 x
  · intro j s hs i
    ext1 x
    obtain ⟨q,_,sur,coords⟩ := simplexDecomp j
    obtain ⟨⟨t,y⟩,rfl⟩ := sur x
    let z := stdSimplex.map i.succ.succAbove (q (t,y))
    let y' := stdSimplex.map i.succAbove y
    have ze : z.val 0 = t.val := by
      have a := faceKeep i.succ (q (t,y)) 0
      rw [Fin.succ_succAbove_zero] at a
      exact a.trans (coords t y).1
    have h' : ∀ a, simplexFace s i a ∈ Y := fun a => hs _
    change v (j+1) s z = v j (simplexFace s i) (q (t,y))
    rw [eq _ s hs z y',eq _ _ h' _ y,ze,(coords t y).1]
    · rfl
    · intro l
      rw [(coords t y).1]
      exact (coords t y).2 l
    intro l
    rw [ze]
    refine Fin.succAboveCases i ?_ (fun a => ?_) l
    · change z.val i.succ = (1-t.val)*y'.val i
      rw [show y'.val i = 0 from faceMiss i y, mul_zero]
      exact faceMiss _ _
    · change z.val (i.succAbove a).succ = (1-t.val)*y'.val (i.succAbove a)
      rw [← Fin.succ_succAbove_succ,show y'.val (i.succAbove a) = y.val a from faceKeep i y a]
      exact (faceKeep _ _ a.succ).trans ((coords t y).2 a)

lemma chAdd {Y : Set (HSpace n)} {a b : Chain k (HSpace n)}
    (ha : ChainIn Y a) (hb : ChainIn Y b) : ChainIn Y (a+b) := by
  intro s hs
  by_cases h : a s = 0
  · exact hb s (by simpa [h] using hs)
  · exact ha s h

lemma chSub {Y : Set (HSpace n)} {a b : Chain k (HSpace n)}
    (ha : ChainIn Y a) (hb : ChainIn Y b) : ChainIn Y (a-b) := by
  intro s hs
  by_cases h : a s = 0
  · exact hb s (by simpa [h] using hs)
  · exact ha s h

lemma chIncl {Y Z : Set (HSpace n)} {a : Chain k (HSpace n)}
    (h : Y ⊆ Z) (ha : ChainIn Y a) : ChainIn Z a :=
  fun s hs t => h (ha s hs t)



lemma cell_primitive (L : Vec n) {α : Cq n 2} (z : ClosedTwo α) :
    ∃ B : Cq n 1, ∀ s : Simplex 2 (HSpace n), (∀ u, s u ∈ cell L) →
      (α - B.comp (boundary 1)) (Gen s) = 0 := by
  by_cases e : (cell L).Nonempty
  · obtain ⟨a,ha⟩ := e
    obtain ⟨p,f,hf,h⟩ := cellContract L a ha
    obtain ⟨C,hC,h0,_,hd⟩ := coneFaces hf h
    let B : Cq n 1 := Finsupp.linearCombination ℚ (fun u => α (Gen (C 1 u)))
    refine ⟨B,?_⟩
    intro s hs
    have hcs : ∀ t, C 2 s t ∈ Proj n := by
      intro t
      obtain ⟨v,hv,he,_⟩ := hC 2 s hs t
      exact ⟨v,hv,he⟩
    have ec := z (C 2 s) hcs
    have be (u : Simplex 1 (HSpace n)) : B (Gen u) = α (Gen (C 1 u)) := by
      simp [B,Gen,Finsupp.linearCombination_single]
    rw [bound_gen,map_sum,Fin.sum_univ_succ] at ec
    simp only [Fin.val_zero,pow_zero,one_smul,map_smul,map_neg,Fin.val_succ,pow_succ,
      mul_neg_one,neg_smul,Finset.sum_neg_distrib,h0 _ _ hs,hd _ _ hs] at ec
    rw [LinearMap.sub_apply,LinearMap.comp_apply,bound_gen,map_sum]
    simp only [map_smul,be]
    rw [sub_eq_add_neg]
    exact ec
  · refine ⟨0,?_⟩
    intro s hs
    exact (e ⟨_,hs (stdSimplex.vertex (0 : Fin 3))⟩).elim

def supported (X : Set (HSpace n)) (j : ℕ) :=
  Submodule.span ℚ {c : Chain (2*j) (HSpace n) |
    (∃ b, ChainIn X b ∧ boundary (2*j) b = c) ∨
    ∃ Y, Y ⊆ X ∧ SmallSupport n j Y ∧ ChainIn Y c ∧ IsCycle c}

lemma supported_boundary {j : ℕ} {X : Set (HSpace n)}
    {b : Chain (2*j+1) (HSpace n)} (hb : ChainIn X b) :
    boundary (2*j) b ∈ supported X j :=
  Submodule.subset_span (Or.inl ⟨b,hb,rfl⟩)


end
theorem relative_from_neighborhood (h : ProjectiveRetract) : H1 := by
  intro n Y D ay ad sub
  obtain ⟨p,hp⟩ := h n Y ay
  obtain ⟨q,hq⟩ := h n D ad
  let S := {x | q x ∈ D ∧ ∀ t ∈ Icc (0:ℝ) 1, p ((1-t) • x+t • q x) ∈ Y}
  have ss : D ⊆ interior S := by
    intro x hx
    obtain ⟨ex,nx⟩ := hq x hx
    obtain ⟨r,hr,br⟩ := Metric.eventually_nhds_iff.mp (hp x (sub hx)).2
    rw [mem_interior_iff_mem_nhds]
    have bx : ball x r ∈ 𝓝 x := ball_mem_nhds _ hr
    have bq : ∀ᶠ y in 𝓝 x, q y ∈ ball x r :=
      q.continuous.continuousAt.eventually (show ball x r ∈ 𝓝 (q x) by rwa [ex])
    filter_upwards [bx,nx,bq] with y hy hy' uq
    refine ⟨hy',fun t ht => ?_⟩
    exact br (mem_ball.mp ((convex_ball x r) hy uq (sub_nonneg.mpr ht.2) ht.1 (by ring)))
  refine ⟨interior S,isOpen_interior,ss,?_⟩
  intro k c hc cy
  let H : C(ℝ × HSpace n,HSpace n) :=
    ⟨fun z => p ((1-z.1) • z.2 + z.1 • q z.2),by fun_prop⟩
  have g : MapsTo q (Y ∩ interior S) D := fun x hx => (interior_subset hx.2).1
  obtain ⟨b,hb,eb⟩ := singularPrism _ _ _ Y k c hc cy (ContinuousMap.id _) q H (by
    intro x hx
    exact ⟨by simpa [H,zero_smul] using (hp x hx.1).1,
      by simpa [H,zero_smul] using (hp (q x) (sub (g hx))).1,(interior_subset hx.2).2⟩)
  change boundary k b = imageP (ContinuousMap.id _) k c - imageP q k c at eb
  rw [pushIdentity] at eb
  refine ⟨imageP q k c,b,push_support q g hc,?_,hb,by rw [eb];abel⟩
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j c=0 at cy
    change boundary j (imageP q _ c) = 0
    rw [push_bd,cy,map_zero]

theorem small_open : H2 := by
  intro n X U V ou ov cov j c hc cy
  exact small_split ou ov cov c hc cy


theorem ambientRetract : ProjectiveRetract := by
  intro n Z alg
  obtain ⟨V,r,op,sub,cont,mem,fix⟩ := SmallJet.projective_retract alg
  obtain ⟨W,ow,sw,cv⟩ := (SmallJet.projective_compact alg).exists_isOpen_closure_subset
    (op.mem_nhdsSet.mpr sub)
  obtain ⟨p,hp⟩ := ContinuousMap.exists_restrict_eq isClosed_closure
    (⟨(closure W).domRestrict r,continuousOn_iff_continuous_domRestrict.mp
      (cont.mono cv)⟩ : C(closure W,HSpace n))
  have he (x) (h : x ∈ W) : p x = r x :=
    DFunLike.congr_fun hp ⟨x,subset_closure h⟩
  refine ⟨p,fun x hx => ⟨(he _ (sw hx)).trans (fix _ hx),?_⟩⟩
  filter_upwards [ow.mem_nhds (sw hx)] with y hy
  rw [he _ hy]
  exact mem (cv (subset_closure hy))

end CapSection

end Lift


-- Step wp-hodge-conjecture.R3.H1: hypothesis H1 of reduction wp-hodge-conjecture.R3
-- Credit: @vavo

namespace SupportCertificate
open MvPolynomial
variable {I J : Type} [Fintype I] [Fintype J]
abbrev Pol (I : Type) := MvPolynomial I ℂ
noncomputable def row (L : J × I → ℂ) (j : J) : Pol I :=
  ∑ i, C (L (j,i)) * X i

private lemma full_degree (D : Ideal (Pol I))
    (h : ∀ z ∈ zeroLocus ℂ D, z = 0) :
    ∃ d : ℕ, ∀ p ∈ homogeneousSubmodule I ℂ d, p ∈ D := by
  classical
  let A : Ideal (Pol I) := Ideal.span (Set.range X)
  have ha : A ≤ D.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    simp [h z hz]
  obtain ⟨d,hd⟩ := Ideal.exists_pow_le_of_le_radical_of_fg ha (isNoetherian_def.mp inferInstance A)
  refine ⟨d, fun p hp => hd ?_⟩
  rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X] at hp
  have aux (n : ℕ) : (Submodule.span ℂ (Set.range (X : I → Pol I))) ^ n ≤
      (A ^ n).restrictScalars ℂ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      apply Submodule.mul_le.mpr
      intro a ha b hb
      have inc : Submodule.span ℂ (Set.range (X : I → Pol I)) ≤ A.restrictScalars ℂ :=
        Submodule.span_le.mpr (fun _ hx => Ideal.subset_span hx)
      exact Ideal.mul_mem_mul (ih ha) (inc hb)
  exact aux d hp

private lemma deform (E : Set (Pol I)) (he : ∀ f ∈ E, ∃ e, f.IsHomogeneous e)
    (d : ℕ) (L₀ : J × I → ℂ) (b : homogeneousSubmodule I ℂ d)
    (hb : b.val ∈ Ideal.span E ⊔ Ideal.span (Set.range (row L₀))) :
    ∃ (a : homogeneousSubmodule I ℂ d) (v : J × I → homogeneousSubmodule I ℂ d),
      a + ∑ t, L₀ t • v t = b ∧
      ∀ L : J × I → ℂ, (a + ∑ t, L t • v t).val ∈
        Ideal.span E ⊔ Ideal.span (Set.range (row L)) := by
  classical
  obtain ⟨u,hu,w,hw,eq⟩ := Submodule.mem_sup.mp hb
  obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hw
  let proj : Pol I →ₗ[ℂ] homogeneousSubmodule I ℂ d :=
    (homogeneousComponent d).codRestrict _ (fun p => homogeneousComponent_mem _ _)
  let v := fun t : J × I => proj (c t.1 * X t.2)
  have rep (L : J × I → ℂ) : proj u + ∑ t, L t • v t =
      proj (u + ∑ j, c j * row L j) := by
    rw [map_add, map_sum, Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [row, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change L (j,i) • proj (c j * X i) = _
    rw [← map_smul, smul_eq_C_mul]
    congr 1
    ring
  refine ⟨proj u,v,?_,?_⟩
  · rw [rep,eq]
    exact Subtype.ext (homogeneousComponent_eq_self b.property)
  intro L
  rw [rep]
  let : GradedAlgebra (homogeneousSubmodule I ℂ) := MvPolynomial.gradedAlgebra
  have hi : (Ideal.span E ⊔ Ideal.span (Set.range (row L))).IsHomogeneous
      (homogeneousSubmodule I ℂ) := by
    rw [← Ideal.span_union]
    apply Ideal.homogeneous_span
    rintro f (hf|⟨j,rfl⟩)
    · exact he f hf
    · exact ⟨1, IsHomogeneous.sum _ _ _ (fun i _ =>
        (isHomogeneous_C I (L (j,i))).mul (isHomogeneous_X ℂ i))⟩
  apply homogeneousComponent_mem_of_mem hi
  exact Submodule.mem_sup.mpr ⟨u,hu,_,Ideal.mem_span_range_iff_exists_fun.mpr ⟨c,rfl⟩,rfl⟩

private lemma certificate (E : Set (Pol I)) (he : ∀ f ∈ E, ∃ e, f.IsHomogeneous e)
    (L₀ : J × I → ℂ) (h : ∀ z ∈ zeroLocus ℂ
      (Ideal.span E ⊔ Ideal.span (Set.range (row L₀))), z = 0) :
    ∃ p : Pol (J × I), p ≠ 0 ∧ ∀ L : J × I → ℂ, eval L p ≠ 0 →
      ∀ z ∈ zeroLocus ℂ (Ideal.span E ⊔ Ideal.span (Set.range (row L))), z = 0 := by
  classical
  obtain ⟨d,hd⟩ := full_degree _ h
  let V := homogeneousSubmodule I ℂ d
  let : Module.Finite ℂ V := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let B := Fin (Module.finrank ℂ V)
  let b := Module.finBasis ℂ V
  choose a v hav hm using fun i : B => deform E he d L₀ (b i) (hd _ (b i).property)
  let w := fun (L : J × I → ℂ) (i : B) => a i + ∑ t, L t • v i t
  let M : Matrix B B (Pol (J × I)) := Matrix.of fun i j =>
    C (b.repr (a j) i) + ∑ t, X t * C (b.repr (v j t) i)
  have det (L : J × I → ℂ) : eval L M.det = b.det (w L) := by
    rw [RingHom.map_det, Module.Basis.det_apply]
    congr 1
    ext i j
    simp [Module.Basis.toMatrix_apply, M, w]
  refine ⟨M.det, ?_, ?_⟩
  · have heq : w L₀ = b := funext hav
    intro hh
    have h0 := det L₀
    rw [heq, b.det_self, hh, map_zero] at h0
    exact zero_ne_one h0
  intro L hL z hz
  rw [det] at hL
  have hs := (b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hL)).2
  let ev := (aeval z : Pol I →ₐ[ℂ] ℂ).toLinearMap.comp V.subtype
  have hk : Submodule.span ℂ (Set.range (w L)) ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_zeroLocus_iff.mp hz _ (hm i L)
  rw [hs] at hk
  funext i
  have hi : (X i : Pol I) ^ d ∈ V := by
    rw [show V = homogeneousSubmodule I ℂ d from rfl, mem_homogeneousSubmodule]
    simpa using (isHomogeneous_X ℂ i).pow d
  have hez : aeval z ((X i : Pol I)^d) = 0 :=
    hk (show (⟨_,hi⟩ : V) ∈ (⊤ : Submodule ℂ V) from trivial)
  simp only [map_pow, aeval_X] at hez
  exact eq_zero_of_pow_eq_zero hez

open OMA.S_wp_hodge_conjecture

-- Adapted from sum_mul_star_ne_zero in reductions/wp-hodge-conjecture.R1.lean.
private lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  have hex : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  obtain ⟨i, hi⟩ := hex
  have hre : (∑ j : Fin (n + 1), z j * star (z j)).re = ∑ j : Fin (n + 1), Complex.normSq (z j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hpos : 0 < ∑ j : Fin (n + 1), Complex.normSq (z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  intro h0
  rw [h0, Complex.zero_re] at hre
  linarith

private lemma transfer {n : ℕ} {z w : Fin (n+1) → ℂ} (hw : w ≠ 0)
    (h : projPt w = projPt z) (l : Fin (n+1) → ℂ) (hz : ∑ i, l i * z i = 0) :
    ∑ i, l i * w i = 0 := by
  obtain ⟨r,hr⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw
  have e : (∑ i, l i * w i) * star (w r) / (∑ i, w i * star (w i)) =
      (∑ i, l i * z i) * star (z r) / (∑ i, z i * star (z i)) := by
    simp only [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [projPt, ← mul_div_assoc, ← mul_assoc] using
      congrArg (l i * ·) (congrFun h (i,r))
  rw [hz, zero_mul, zero_div] at e
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right
    (sum_mul_star_ne_zero hw))).resolve_right (star_ne_zero.mpr hr)

end SupportCertificate

open SupportCertificate OMA.S_wp_hodge_conjecture MvPolynomial in
theorem avoidCertificate : OMA.R_wp_hodge_conjecture_R3.H1 := by
  classical
  rintro n k Y ⟨⟨E,he,hY⟩,L₀,h₀⟩
  let L' : Fin (k+1) × Fin (n+1) → ℂ := Function.uncurry L₀
  have hc : ∀ z ∈ zeroLocus ℂ (Ideal.span E ⊔ Ideal.span (Set.range (row L'))), z = 0 := by
    intro z hz
    by_contra hn
    rw [← Ideal.span_union] at hz
    have hz' := mem_zeroLocus_iff.mp hz
    have hy : projPt z ∈ Y := (hY _).mpr ⟨z,hn,rfl,fun f hf => by
      rw [← aeval_eq_eval]
      exact hz' f (Ideal.subset_span (Or.inl hf))⟩
    obtain ⟨j,hj⟩ := h₀ z hn hy
    apply hj
    have hh := hz' (row L' j) (Ideal.subset_span (Or.inr (Set.mem_range_self j)))
    simpa [row,L',Function.uncurry] using hh
  obtain ⟨p,hp,good⟩ := certificate E he L' hc
  refine ⟨p,hp,?_⟩
  intro L hL z _ hy
  obtain ⟨w,hw,hwz,hE⟩ := (hY _).mp hy
  by_contra! hbad
  apply hw
  apply good L hL w
  rw [mem_zeroLocus_iff]
  change Ideal.span E ⊔ Ideal.span (Set.range (row L)) ≤ RingHom.ker (aeval w).toRingHom
  apply sup_le
  · apply Ideal.span_le.mpr
    intro f hf
    change aeval w f = 0
    rw [aeval_eq_eval]
    exact hE f hf
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change aeval w (row L j) = 0
    simpa [row] using transfer hw hwz (fun i => L (j,i)) (hbad j)


/- Generic one-step slicing of an arbitrary, possibly singular support.
The proof above of the polynomial certificate is due to @vavo. -/
namespace Slice
open OMA.S_wp_hodge_conjecture MvPolynomial Set Topology Filter
noncomputable section

def hyper {n : ℕ} (l : Fin (n+1) → ℂ) :=
  {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x ∧ ∑ i, l i * z i = 0}

theorem algebraic {n : ℕ} {Y : Set (HSpace n)} (hy : ProjAlg n Y) (l : Fin (n+1) → ℂ) :
    ProjAlg n (Y ∩ hyper l) := by
  obtain ⟨E,hE,he⟩ := hy
  let f : MvPolynomial (Fin (n+1)) ℂ := ∑ i, C (l i) * X i
  have ef (z : Fin (n+1) → ℂ) : eval z f = ∑ i, l i * z i := by simp [f]
  refine ⟨insert f E,?_,?_⟩
  · rintro g (rfl|hg)
    · refine ⟨1,?_⟩
      apply IsHomogeneous.sum
      intro i _
      exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
    · exact hE g hg
  · intro x
    constructor
    · rintro ⟨hx,z,hz,pz,eq⟩
      obtain ⟨w,hw,pw,ew⟩ := (he x).mp hx
      refine ⟨w,hw,pw,?_⟩
      intro g hg
      rcases hg with rfl|hg
      · rw [ef]
        exact SupportCertificate.transfer hw (pw.trans pz.symm) l eq
      exact ew g hg
    · rintro ⟨z,hz,pz,ez⟩
      exact ⟨(he x).mpr ⟨z,hz,pz,fun g hg => ez g (Set.mem_insert_of_mem _ hg)⟩,
        z,hz,pz,(ef z).symm.trans (ez f (Set.mem_insert _ _))⟩

/-- Even the remaining p+1 linear forms can be chosen independently of the cut. -/
theorem slice {n p : ℕ} {Y : Set (HSpace n)} (s : SmallSupport n (p+1) Y) :
    ∃ U : Set (Fin (n+1) → ℂ), IsOpen U ∧ Dense U ∧
      ∀ l ∈ U, SmallSupport n p (Y ∩ hyper l) := by
  obtain ⟨P,hP,good⟩ := avoidCertificate n (p+1) Y s
  obtain ⟨v,hv⟩ : ∃ v, eval v P ≠ 0 := by
    by_contra! e
    apply hP
    exact MvPolynomial.funext fun y => (e y).trans (map_zero _).symm
  let pack (l : Fin (n+1) → ℂ) (ij : Fin (p+1+1) × Fin (n+1)) :=
    if ij.1 = 0 then l ij.2 else v ij
  let F (l : Fin (n+1) → ℂ) := eval (pack l) P
  have ana : AnalyticOnNhd ℂ F univ := by
    unfold F
    clear good hP hv
    induction P using MvPolynomial.induction_on with
    | C a => simp only [eval_C]; exact analyticOnNhd_const
    | add a b ha hb => simp only [map_add]; exact ha.add hb
    | mul_X a j ha =>
      simp only [map_mul, eval_X]
      apply ha.mul
      by_cases hj : j.1 = 0
      · let f : (Fin (n+1) → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j.2
        simp only [pack,hj,if_true]
        exact f.analyticOnNhd univ
      · simp only [pack,hj,if_false]
        exact analyticOnNhd_const
  have eq : pack (fun i => v (0,i)) = v := by
    funext j
    rcases j with ⟨a,b⟩
    by_cases h : a = 0 <;> simp [pack,h]
  refine ⟨{l | F l ≠ 0}, isOpen_ne_fun (continuousOn_univ.mp ana.continuousOn) continuous_const,
    ?_, ?_⟩
  · rw [dense_iff_inter_open]
    intro W wo hw
    by_contra no
    obtain ⟨w,hw⟩ := hw
    have ez : F =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [wo.mem_nhds hw] with l hl
      exact by_contra fun ne => no ⟨l,hl,ne⟩
    have h := ana.eq_of_eventuallyEq analyticOnNhd_const ez
    apply hv
    have h0 := congrFun h (fun i => v (0,i))
    simpa only [F,eq] using h0
  · intro l hl
    refine ⟨algebraic s.1 l, fun j i => v (j.succ,i), ?_⟩
    rintro z hz ⟨hy,w,hw,pw,ew⟩
    obtain ⟨j,hj⟩ := good (pack l) hl z hz hy
    cases j using Fin.cases with
    | zero =>
      have o := SupportCertificate.transfer hz pw.symm l ew
      exact False.elim (hj (by simpa [pack] using o))
    | succ j => exact ⟨j,by simpa [pack] using hj⟩
end
end Slice



/- Adapt the small-chain and relative retract argument of #408788 (Zihanbubu).
Instead of choosing our own hyperplane we localize along a prescribed section. -/
open OMA.S_wp_hodge_conjecture Set Submodule
noncomputable section
namespace Lift.CapSection

variable {n p : ℕ}
def bounds (T : Set (HSpace n)) (j : ℕ) :=
  span ℚ {c : Chain (2*j) (HSpace n) | ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
def sections (T : Set (HSpace n)) (j : ℕ) (l : Vec n) :=
  span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ Z ⊆ T ∩ Slice.hyper l, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
lemma isBound {j : ℕ} {X : Set (HSpace n)}
    {b : Chain (2*j+1) (HSpace n)} (hb : ChainIn X b) :
    boundary (2*j) b ∈ bounds X j :=
  subset_span ⟨b,hb,rfl⟩

set_option maxHeartbeats 1100000 in
lemma prescribed {X Y : Set (HSpace n)} (sub : Y ⊆ X)
    {j : ℕ} (hy : SmallSupport n (j+1) Y) {α : Cq n 2} (z : ClosedTwo α)
    {c : Chain (2*j+2) (HSpace n)} (hc : ChainIn Y c) (cy : IsCycle c)
    (L : Vec n) (hd : SmallSupport n j (Y ∩ Slice.hyper L)) :
    ∃ b ∈ sections X j L, aw (2*j) α (by omega) c - b ∈ bounds X j := by
  let D := Y ∩ Slice.hyper L
  have dy : D ⊆ Y := inter_subset_left
  have aff : Y \ D ⊆ cell L := by
    rintro x ⟨y,nd⟩
    obtain ⟨w,hw,e⟩ := proj_subset hy.1 y
    refine ⟨w,hw,e,?_⟩
    rw [lin_apply]
    exact fun h => nd ⟨y,w,hw,e,h⟩
  have hyP := proj_subset hy.1
  have ret := relative_from_neighborhood ambientRetract
  have small := small_open
  obtain ⟨U,ou,du,hu⟩ := ret n Y D hy.1 hd.1 dy
  have cv : Y ⊆ U ∪ Dᶜ := fun x _ => or_iff_not_imp_left.mpr fun h e => h (du e)
  obtain ⟨a,b,e,ha,hb,he,cy',eq⟩ := small n Y U Dᶜ ou
    (projective_compact hd.1).isClosed.isOpen_compl cv _ c hc cy
  obtain ⟨B,hB⟩ := cell_primitive L z
  have h : 2*j+2 = 2+2*j := by omega
  have hab : ChainIn Y (a+b) := chAdd (chIncl inter_subset_left ha) (chIncl inter_subset_left hb)
  have cβ := aw_cyc (closed_change z B) h (chIncl hyP hab) cy'
  obtain ⟨b',hb',eq'⟩ := avoid_cap α B h hab cy'
  have zero := aw_zero (r:=2*j) _ h (chIncl aff hb) hB
  rw [map_add,zero,add_zero] at cβ
  conv_rhs at eq' => lhs;rw [map_add,zero,add_zero]
  obtain ⟨w,t,hw,cw,ht,et⟩ := hu _ _ (aw_mem (α - B.comp (boundary 1)) h ha) cβ
  have ee := aw_bd z (r:=2*j) (by omega) (chIncl hyP he)

  refine ⟨w,subset_span ⟨D,fun x h => ⟨sub h.1,h.2⟩,hd,hw,cw⟩,?_⟩
  rw [eq,map_add,ee,eq',et]
  rw [show ∀ a b c d : Chain (2*j) (HSpace n), a+b+c+d-a = b+c+d by intros; abel]
  exact (bounds X j).add_mem ((bounds X j).add_mem
    (isBound (chIncl sub ht)) (isBound (chIncl sub hb'))) (isBound (aw_mem α _ (chIncl sub he)))


end Lift.CapSection
end

noncomputable section
namespace LastCap
open OMA.S_wp_hodge_conjecture Lift.CapSection Set Module Submodule
open scoped Classical
variable {n k l m : ℕ} {T : Set (HSpace n)}

def alg (T : Set (HSpace n)) (j : ℕ) :=
  span ℚ {v : Chain (2*j) (HSpace n) |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z v ∧ IsCycle v}

abbrev good (T : Set (HSpace n)) (j : ℕ) := alg T j ⊔ bounds T j

lemma reduce2 {α : Cq n 2} (z : ClosedTwo α) (sub : T ⊆ Proj n) (j : ℕ)
    {v : Chain (2*(j+1)) (HSpace n)} (hv : v ∈ good T (j+1)) :
    aw (2*j) α (by omega) v ∈ good T j := by
  apply (show good T (j+1) ≤ (good T j).comap (aw (2*j) α (by omega)) from ?_) hv
  apply sup_le
  · apply span_le.mpr
    rintro c ⟨Y,i,hy,hc,cy⟩
    obtain ⟨U,_,dense,all⟩ := Slice.slice hy
    obtain ⟨f,hf⟩ := dense.nonempty
    obtain ⟨b,hb,e⟩ := prescribed i hy z hc cy f (all f hf)
    have hs : sections T j f ≤ alg T j := by
      apply span_le.mpr
      rintro a ⟨Z,hZ,r,s,t⟩
      exact subset_span ⟨Z,fun p hp => (hZ hp).1,r,s,t⟩
    exact (mem_sup.mpr ⟨b,hs hb,_,e,add_sub_cancel _ _⟩ :
        aw (2*j) α (by omega) c ∈ good T j)
  · apply span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    change aw (2*j) α _ _ ∈ good T j
    rw [aw_bd z _ (chIncl sub hb)]
    exact (show bounds T j ≤ good T j from le_sup_right)
      (subset_span ⟨_,aw_mem α _ hb,rfl⟩)

lemma zero_bd {g : Cq n 0} (z : ∀ b, ChainIn T b → g (boundary 0 b) = 0)
    {c : Chain (m+1) (HSpace n)} (hc : ChainIn T c) :
    aw m g (by omega) (boundary m c) = boundary m (aw (m+1) g (by omega) c) := by
  rw [cap_eq g (by omega),aw_zero (r:=m) (g.comp (boundary 0)) (by omega) hc
    (fun _ h => z _ (in_one h))]
  simp

lemma zero_cyc {g : Cq n 0} (z : ∀ b, ChainIn T b → g (boundary 0 b) = 0)
    {c : Chain m (HSpace n)} (hc : ChainIn T c) (cy : IsCycle c) :
    IsCycle (aw m g (by omega) c) := by
  cases m with
  | zero => trivial
  | succ r =>
    change boundary r _ = 0
    change boundary r c = 0 at cy
    rw [← zero_bd z hc,cy,map_zero]

lemma reduce0 {g : Cq n 0} (z : ∀ b, ChainIn T b → g (boundary 0 b) = 0)
    (j : ℕ) {v : Chain (2*j) (HSpace n)} (hv : v ∈ good T j) :
    aw (2*j) g (by omega) v ∈ good T j := by
  apply (show good T j ≤ (good T j).comap (aw (2*j) g (by omega)) from ?_) hv
  apply sup_le
  · apply span_le.mpr
    rintro c ⟨Y,i,hy,hc,cy⟩
    exact (show alg T j ≤ good T j from le_sup_left)
      (subset_span ⟨Y,i,hy,aw_mem g _ hc,zero_cyc z (chIncl i hc) cy⟩)
  · apply span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    change aw (2*j) g _ _ ∈ good T j
    rw [zero_bd z hb]
    exact (show bounds T j ≤ good T j from le_sup_right)
      (subset_span ⟨_,aw_mem g _ hb,rfl⟩)

lemma compFace {a b c : ℕ} (s : Simplex c (HSpace n))
    (f : Fin (b+1) → Fin (c+1)) (g : Fin (a+1) → Fin (b+1))
    (h : Fin (a+1) → Fin (c+1)) (e : ∀ i, f (g i) = h i) :
    (s.comp (cut f)).comp (cut g) = s.comp (cut h) := by
  apply ContinuousMap.ext
  intro x
  change s (stdSimplex.map f (stdSimplex.map g x)) = s (stdSimplex.map h x)
  rw [stdSimplex.map_comp_apply,show f ∘ g = h from funext e]

set_option maxHeartbeats 650000 in
lemma iter (α : Cq n 2) (f : Cq n k) (hm : m = (k+2)+l)
    (w : Chain m (HSpace n)) :
    aw l (f.comp (aw k α (m:=k+2) (by omega))) hm w =
      aw l f (m:=k+l) rfl (aw (k+l) α (by omega) w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | single s q =>
    rw [show Finsupp.single s q = q • Gen s by simp [Gen],map_smul,map_smul,map_smul]
    simp only [aw_gen,LinearMap.comp_apply,map_smul,smul_smul]
    have front := compFace s (headF (k+2) l hm)
      (headF 2 k (m:=k+2) (by omega)) (headF 2 (k+l) (by omega)) (fun _ => rfl)
    have mid := cutCut s (headF (k+2) l hm) (tailF 2 k (m:=k+2) (by omega))
      (tailF 2 (k+l) (by omega)) (headF k l rfl) (fun _ => rfl)
    have back := compFace s (tailF 2 (k+l) (by omega))
      (tailF k l rfl) (tailF (k+2) l hm) (fun i => by
        apply Fin.ext; simp only [tailF]; omega)
    rw [front,mid,back,smul_eq_mul]

end LastCap
end

noncomputable section
namespace LastCap
open OMA.S_wp_hodge_conjecture Lift.CapSection Set Module Submodule
open scoped Classical
variable {n m l k : ℕ} {T : Set (HSpace n)}

def power (α : Cq n 2) (g : Cq n 0) : ∀ i : ℕ, Cq n (2*i)
  | 0 => g
  | i+1 => (power α g i).comp (aw (2*i) α (by omega))

lemma compress {α : Cq n 2} (z : ClosedTwo α) (sub : T ⊆ Proj n)
    {g : Cq n 0} (zg : ∀ b, ChainIn T b → g (boundary 0 b) = 0)
    (l k : ℕ) {w : Chain (2*(l+k)) (HSpace n)} (hw : w ∈ good T (l+k)) :
    aw (2*l) (power α g k) (by omega) w ∈ good T l := by
  induction k with
  | zero => exact reduce0 zg l hw
  | succ i ih =>
    rw [power]
    have e := iter (k:=2*i) (l:=2*l) α (power α g i) (by omega : 2*(l+(i+1))=(2*i+2)+2*l) w
    have aux (r : ℕ) (eq : r = 2*(l+i)) :
        aw (2*l) (power α g i) (m:=r) (by omega) (aw r α (by omega) w) ∈ good T l := by
      subst r
      exact ih (reduce2 z sub _ hw)
    rw [e]
    exact aux _ (by omega)

lemma finish {α : Cq n 2} (z : ClosedTwo α) (l k : ℕ)
    (hy : SmallSupport n (l+k) T)
    {g : Cq n 0} (zg : ∀ b, ChainIn T b → g (boundary 0 b) = 0)
    (h : m = 2*k + 2*l) {w : Chain m (HSpace n)} (hw : ChainIn T w) (cy : IsCycle w) :
    aw (2*l) (power α g k) h w ∈ good T l := by
  have e : m = 2*(l+k) := by omega
  revert h w
  rw [e]
  intro h w hw cy
  apply compress z (proj_subset hy.1) zg l k
  apply (show alg T (l+k) ≤ good T (l+k) from le_sup_left)
  exact subset_span ⟨T,Set.Subset.rfl,hy,hw,cy⟩

end LastCap
end

noncomputable section
namespace LastCap
open OMA.S_wp_hodge_conjecture Lift.CapSection Set Module Submodule
open Finsupp (single)
open scoped Classical
set_option maxHeartbeats 1500000 in
theorem finalCut :
  ∀ n p T, SmallSupport n (2*p+1) T →
  let E := HSpace n
  let B := fun j => span ℚ {c : Chain (2*j) E |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let A := fun j => span ℚ {c : Chain (2*j) E |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let V := fun j => (A j).map (B j).mkQ
  let Q := fun j => Chain (2*j) E ⧸ B j
  let face := fun {a b : ℕ} (u : Fin (a+1) → Fin (b+1)) =>
    (⟨_root_.stdSimplex.map u, _root_.stdSimplex.continuous_map _⟩ :
      C(BarySimplex a, BarySimplex b))
  let hit := fun (k l : ℕ) (w : Chain (2*l+2*k) E) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*l+2*k) E =>
      let f := face (fun i : Fin (2*k+1) => (⟨i.val,by omega⟩ : Fin (2*l+2*k+1)))
      let g := face (fun i : Fin (2*l+1) => (⟨2*k+i.val,by omega⟩ : Fin (2*l+2*k+1)))
      (Dual.eval ℚ (Q k) ((B k).mkQ (single (s.comp f) 1))).smulRight
        ((B l).mkQ (single (s.comp g) 1))) w
  let P := {x : E | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x}
  let cap := fun (j : ℕ) => fun β : Chain 2 E →ₗ[ℚ] ℚ =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*j), BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*j+1) => (⟨2+i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  let cuts := fun (L : ∀ j, Q (j+1) →ₗ[ℚ] Q j) (U : ∀ j, Q p →ₗ[ℚ] Q j) =>
    (∃ α : Dual ℚ (Chain 2 E),
      (∀ b, ChainIn P b → α (boundary 2 b) = 0) ∧
      (∃ c, ChainIn P c ∧ IsCycle c ∧ α c ≠ 0) ∧
      (∀ j ≤ p, ∀ c : Chain (2*(j+1)) E,
        L j ((B (j+1)).mkQ c) = (B j).mkQ (cap j α c))) ∧
    U p = LinearMap.id ∧ (∀ j < p, U j = (L j).comp (U (j+1)))
  ∀ L U, cuts L U →
  ∀ w : Chain (2*(p+1)+2*p) E, ChainIn T w → IsCycle w →
    ∀ g : Dual ℚ (Q 0), hit p (p+1) w (g.comp (U 0)) ∈ V (p+1) := by
  intro n p T hy E B A V Q face hit P cap cuts L U hc w hw cw g
  obtain ⟨⟨α,coc,_,real⟩,idU,step⟩ := hc
  let f : Cq n 0 := g.comp (B 0).mkQ
  have z : ClosedTwo α := fun s hs => coc _ (in_one hs)
  have zg : ∀ b, ChainIn T b → f (boundary 0 b) = 0 := by
    intro b hb
    have e : (B 0).mkQ (boundary 0 b) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (subset_span ⟨b,hb,rfl⟩)
    simp only [f,LinearMap.comp_apply,e,map_zero]
  have peel (i : ℕ) (hi : i ≤ p) (x : Q p) (v : Chain (2*i) E)
      (hv : U i x = (B i).mkQ v) :
      g (U 0 x) = power α f i v := by
    induction i with
    | zero =>
      rw [hv]
      rfl
    | succ i ih =>
      have e : U i x = (B i).mkQ (cap i α v) := by
        rw [step i hi,LinearMap.comp_apply,hv,real i (by omega)]
      exact ih (by omega) (cap i α v) e
  have input : (g.comp (U 0)).comp (B p).mkQ = power α f p := by
    apply LinearMap.ext
    intro v
    exact peel p le_rfl _ v (by rw [idU,LinearMap.id_apply])
  have compare (v : Chain (2*(p+1)+2*p) E) :
      hit p (p+1) v (g.comp (U 0)) =
      (B (p+1)).mkQ (aw (2*(p+1)) (power α f p) (by omega) v) := by
    rw [← input]
    induction v using Finsupp.induction_linear with
    | zero => simp [hit]
    | add a b ha hb =>
      rw [map_add,map_add,← ha,← hb]
      simp [hit]
    | single s q =>
      simp only [hit,aw,Gen,Finsupp.linearCombination_single,LinearMap.comp_apply,
        LinearMap.smul_apply,LinearMap.smulRight_apply,map_smul]
      rfl
  have hs : SmallSupport n (p+1+p) T := by rwa [show p+1+p = 2*p+1 by omega]
  obtain ⟨a,ha,b,hb,e⟩ := mem_sup.mp (finish z (p+1) p hs zg (by omega) hw cw)
  refine ⟨a,ha,?_⟩
  have eb : (B (p+1)).mkQ b = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hb
  rw [compare,← e,map_add,eb,add_zero]

end LastCap
end

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  exact LastCap.finalCut
