import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2
import Mathlib

-- Step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2.H3: hypothesis H3 of reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2
-- Credit: @Zihanbubu
/-!
An explicit proof of H3 of #407860.

For a fixed finite list of degrees, take the joint parameter space of
linear forms and polynomial coefficients. Fibers are the zero sets cut
out on T by the linear form and each system. They vary upper
semicontinuously by compactness of the unit sphere. In particular:

* The condition of avoiding a complementary linear space is open.
* Carrying a fixed class in the sum of the images on homology is closed.
  Indeed all nearby fibers are inside tubes about the central ones.
  Retract each tube onto its central fiber. To see that this preserves
  classes in T, run a straight segment and project it back into T.
  The supported prism identity only needs endpoint control there.

Thus the admissible parameters form a locally closed set and have
sigma compact image. Noetherianity and finite spans show that countably
many such spaces suffice. We work with arbitrary chains in the last
argument, with no regularity or cycle requirement on the given chain.
The homogeneous-coordinate comparison is adapted from #110080.

The prism argument uses the orientation of my #408290, see Hatcher,
Algebraic Topology, section 2.1. Reuses the compact presentation and
polynomial descent calculations as adapted for the neighborhood
retraction property there.
For the retraction of Z, use polynomial descent by @drdedge (#402693)
as reproduced in #406444. DivisorProjective uses @matthewalbert-tech's
projective computations. See also #327251 for the coordinate model.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8b7ad01cd916f45c92b82c5b85df8c84def7fb6d/proofs/wp-hodge-conjecture.R1.H1.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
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




open OMA.S_wp_hodge_conjecture Set Filter Topology Metric


namespace CarrierLocus
lemma ambient :
  ∀ n Z, ProjAlg n Z → ∃ p : C(HSpace n,HSpace n),
    ∀ z ∈ Z, p z = z ∧ ∀ᶠ y in 𝓝 z, p y ∈ Z := by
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
open OMA.S_wp_hodge_conjecture
open Set Filter Topology Metric
noncomputable section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {k : ℕ}
-- Duplicate vertex i of a prism. Time is 1 up to i and 0 afterwards.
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
lemma pushIdentity (c : Chain k E) : imageP (ContinuousMap.id E) k c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single s u =>
    rw [show Finsupp.single s u = u • oneP s by simp [oneP,Finsupp.smul_single],
      map_smul,imageP_gen]
    rfl

theorem singularPrism :
  ∀ (E F : Type) [TopologicalSpace E] [TopologicalSpace F]
    (S : Set E) (T : Set F) (k : ℕ) (c : Chain k E),
    ChainIn S c → IsCycle c →
    ∀ (f g : C(E,F)) (H : C(ℝ × E,F)),
    (∀ z ∈ S, H (0,z) = f z ∧ H (1,z) = g z ∧ ∀ t ∈ Icc (0:ℝ) 1, H (t,z) ∈ T) →
    ∃ b : Chain (k+1) F, ChainIn T b ∧ boundary k b =
      (Finsupp.linearCombination ℚ (fun s : Simplex k E => Finsupp.single (f.comp s) (1:ℚ))) c -
      (Finsupp.linearCombination ℚ (fun s : Simplex k E => Finsupp.single (g.comp s) (1:ℚ))) c := by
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

end CarrierLocus

open OMA.S_wp_hodge_conjecture Set Filter Topology Metric Submodule
namespace CarrierLocus
noncomputable section
variable {n p : ℕ}

private def bdSpace (T : Set (HSpace n)) (p : ℕ) :=
  span ℚ {c : Chain (2*p) (HSpace n) | ∃ b, ChainIn T b ∧ boundary (2*p) b = c}

private def carried {I : Type} (Z : I → Set (HSpace n)) (p : ℕ) :=
  span ℚ {c : Chain (2*p) (HSpace n) | ∃ i, ChainIn (Z i) c ∧ IsCycle c}

private lemma pushIn {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {S : Set A} {T : Set B} {f : C(A,B)} {k : ℕ} {c : Chain k A}
    (h : MapsTo f S T) (hc : ChainIn S c) : ChainIn T (imageP f k c) := by
  apply onApply (p := fun s : Simplex k B => ∀ t, s t ∈ T)
  intro s hs
  change allOn _ (imageP f k (oneP s))
  rw [imageP_gen]
  exact onOne (fun t => h (hc s hs t))

private lemma pushCycle {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) {k : ℕ} {c : Chain k A}
    (h : IsCycle c) : IsCycle (imageP f k c) := by
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at h
    change boundary j (imageP f _ c) = 0
    rw [push_bd,h,map_zero]

/-- Every cycle in a sufficiently small relative neighborhood of an algebraic
set can be moved into that set without changing its class in T. -/
private theorem tubeMove {T Z : Set (HSpace n)} (hT : ProjAlg n T)
    (hZ : ProjAlg n Z) (sub : Z ⊆ T) (p : ℕ) :
    ∃ W : Set (HSpace n), IsOpen W ∧ Z ⊆ W ∧
      ∀ c : Chain (2*p) (HSpace n), ChainIn (T ∩ W) c → IsCycle c →
        ∃ a, ChainIn Z a ∧ IsCycle a ∧ c-a ∈ bdSpace T p := by
  obtain ⟨r,hr⟩ := ambient _ _ hZ
  obtain ⟨q,hq⟩ := ambient _ _ hT
  let line : ℝ × HSpace n → HSpace n := fun w =>
    (1-w.1) • w.2 + w.1 • r w.2
  have cont : Continuous line := by unfold line; fun_prop
  have hsub : Icc (0:ℝ) 1 ×ˢ Z ⊆ line ⁻¹' interior (q ⁻¹' T) := by
    rintro ⟨t,z⟩ ⟨_,hz⟩
    have e : line (t,z) = z := by
      dsimp [line]
      rw [(hr _ hz).1,← add_smul,sub_add_cancel,one_smul]
    exact mem_preimage.mpr (e.symm ▸ mem_interior_iff_mem_nhds.mpr (hq _ (sub hz)).2)
  obtain ⟨A,B,_,ob,ta,zb,hb⟩ := generalized_tube_lemma isCompact_Icc
    (SmallJet.projective_compact hZ) (isOpen_interior.preimage cont) hsub
  let W := B ∩ interior (r ⁻¹' Z)
  have sw : Z ⊆ W := fun z hz => ⟨zb hz,mem_interior_iff_mem_nhds.mpr (hr _ hz).2⟩
  refine ⟨W,ob.inter isOpen_interior,sw,?_⟩
  intro c hc cy
  have rm : MapsTo r (T ∩ W) Z := fun y h => (show y ∈ r ⁻¹' Z from interior_subset h.2.2)
  let H : C(ℝ × HSpace n,HSpace n) := ⟨q ∘ line,q.continuous.comp cont⟩
  obtain ⟨b,mem,eq⟩ := singularPrism _ _ (T ∩ W) T _ c hc cy (ContinuousMap.id _) r H (by
    intro z hz
    refine ⟨?_,?_,?_⟩
    · simpa [H,line] using (hq z hz.1).1
    · simpa [H,line] using (hq _ (sub (rm hz))).1
    · intro t ht
      change line (t,z) ∈ q ⁻¹' T
      exact interior_subset (show line (t,z) ∈ interior (q ⁻¹' T) from hb ⟨ta ht,hz.2.1⟩))
  change boundary (2*p) b = imageP (ContinuousMap.id _) _ c - imageP r _ c at eq
  rw [pushIdentity] at eq
  exact ⟨_,pushIn rm hc,pushCycle r cy,Submodule.subset_span ⟨b,mem,eq⟩⟩

/-- Upper semicontinuity suffices: the approximating sets only need to
be inside a tube about the limiting carrier. -/
private theorem closedCarrier {I P : Type} [Finite I] [TopologicalSpace P]
    {T : Set (HSpace n)} (hT : ProjAlg n T) (Z : P → I → Set (HSpace n))
    (alg : ∀ x i, ProjAlg n (Z x i)) (sub : ∀ x i, Z x i ⊆ T)
    (usc : ∀ x i W, IsOpen W → Z x i ⊆ W → ∀ᶠ y in 𝓝 x, Z y i ⊆ W)
    (c : Chain (2*p) (HSpace n)) :
    IsClosed {x | c ∈ carried (Z x) p ⊔ bdSpace T p} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  change c ∉ carried (Z x) p ⊔ bdSpace T p at hx
  have localize (i : I) : ∀ᶠ y in 𝓝 x, ∀ a : Chain (2*p) (HSpace n),
      ChainIn (Z y i) a → IsCycle a → a ∈ carried (Z x) p ⊔ bdSpace T p := by
    obtain ⟨W,op,sw,h⟩ := tubeMove hT (alg x i) (sub x i) p
    filter_upwards [usc x i W op sw] with y hy
    intro a ha za
    obtain ⟨b,hb,zb,eq⟩ := h a (fun s hs t => ⟨sub y i (ha s hs t),hy (ha s hs t)⟩) za
    exact Submodule.mem_sup.mpr ⟨b,Submodule.subset_span ⟨i,hb,zb⟩,_,eq,by abel⟩
  filter_upwards [eventually_all.mpr localize] with y hy
  have hle : carried (Z y) p ≤ carried (Z x) p ⊔ bdSpace T p := by
    apply Submodule.span_le.mpr
    rintro a ⟨i,h,z⟩
    exact hy i a h z
  exact fun h => hx (sup_le hle le_sup_right h)



variable {n : ℕ}
open MvPolynomial
private abbrev Poly (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ
private abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
private abbrev Hom (n d : ℕ) := ↥(homogeneousSubmodule (Fin (n+1)) ℂ d)
private abbrev Coefs (n d : ℕ) := Fin (Module.finrank ℂ (Hom n d)) → ℂ

private def basis (n d : ℕ) :
    Module.Basis (Fin (Module.finrank ℂ (Hom n d))) ℂ (Hom n d) := by
  letI : Module.Finite ℂ (Hom n d) := Module.Finite.of_fg (homogeneousSubmodule_fg _ _ d)
  exact Module.finBasis _ _

private def polynomial (d : ℕ) (w : Coefs n d) : Poly n :=
  ((basis n d).equivFun.symm w).val

private lemma polyHom {d : ℕ} (w : Coefs n d) : (polynomial d w).IsHomogeneous d :=
  ((basis n d).equivFun.symm w).property

private lemma polyEval (d : ℕ) :
    Continuous (fun x : Coefs n d × Vec n => eval x.2 (polynomial d x.1)) := by
  have e (x : Coefs n d × Vec n) :
      eval x.2 (polynomial d x.1) =
        ∑ i, x.1 i * eval x.2 ((basis n d i).val) := by
    simp only [polynomial,Module.Basis.equivFun_symm_apply,Submodule.coe_sum,
      Submodule.coe_smul,Algebra.smul_def,algebraMap_eq,map_sum,map_mul,eval_C]
  simp_rw [e]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul
      ((continuous_eval (basis n d i).val).comp continuous_snd)

private def lin (l : Vec n) : Poly n := ∑ i, C (l i) * X i

private lemma linHom (l : Vec n) : (lin l).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)

private lemma linEval (l z : Vec n) : eval z (lin l) = ∑ i, l i*z i := by
  simp [lin]

private def locus (S : Set (Poly n)) : Set (HSpace n) :=
  {x | ∃ z : Vec n, z ≠ 0 ∧ projPt z = x ∧ ∀ f ∈ S, eval z f = 0}

private def homogeneous (S : Set (Poly n)) : Prop :=
  ∀ f ∈ S, ∃ e, f.IsHomogeneous e

private lemma present {Z : Set (HSpace n)} (h : ProjAlg n Z) :
    ∃ S : Set (Poly n), homogeneous S ∧ locus S = Z := by
  obtain ⟨S,hom,h⟩ := h
  exact ⟨S,hom,Set.ext fun x => (h x).symm⟩

private lemma finiteSystem {Z : Set (HSpace n)} (h : ProjAlg n Z) :
    ∃ (r : ℕ) (e : Fin r → ℕ) (w : ∀ i, Coefs n (e i)),
      locus (Set.range fun i => polynomial (e i) (w i)) = Z := by
  classical
  obtain ⟨S,hom,rfl⟩ := present h
  obtain ⟨t,sub,eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := Poly n) S).mp
    (IsNoetherian.noetherian _)
  let v := t.equivFin.symm
  choose e he using fun i => hom (v i) (sub (v i).property)
  let q : ∀ i, Hom n (e i) := fun i => ⟨(v i).val,he i⟩
  let w := fun i => (basis n (e i)).equivFun (q i)
  refine ⟨t.card,e,w,?_⟩
  have e' (i) : polynomial (e i) (w i) = (v i).val := by simp [polynomial,w,q]
  have rng : Set.range (fun i => polynomial (e i) (w i)) = (t : Set (Poly n)) := by
    simp_rw [e']
    ext f
    constructor
    · rintro ⟨i,rfl⟩
      exact (v i).property
    · intro h
      obtain ⟨i,hi⟩ := v.surjective ⟨f,h⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  rw [rng]
  ext x
  constructor
  · rintro ⟨z,hz,rfl,zero⟩
    have le : Ideal.span S ≤ RingHom.ker (eval z) := by
      change Submodule.span (Poly n) S ≤ _
      rw [eq]
      exact Ideal.span_le.mpr (fun f hf => zero f hf)
    exact ⟨z,hz,rfl,fun f hf => le (Ideal.subset_span hf)⟩
  · rintro ⟨z,hz,rfl,zero⟩
    exact ⟨z,hz,rfl,fun f hf => zero f (sub hf)⟩



private lemma normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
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

private lemma cont_proj {n : ℕ} {z : Fin (n+1) → ℂ} (nz : z ≠ 0) : ContinuousAt projPt z := by
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

private lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w → ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  intro h
  · have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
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


private lemma vanish {S : Set (Poly n)} (hS : homogeneous S) {z : Vec n} (hz : z ≠ 0)
    (m : projPt z ∈ locus S) : ∀ f ∈ S, eval z f = 0 := by
  obtain ⟨w,hw,h,zero⟩ := m
  obtain ⟨c,_,e⟩ := projPt_eq_iff hz hw h.symm
  have eq : z = c • w := funext e
  intro f hf
  obtain ⟨d,hd⟩ := hS f hf
  rw [eq,SupportDimension.Facts.eval_smul hd,zero f hf,mul_zero]

private lemma algebraic {S : Set (Poly n)} (hs : homogeneous S) :
    ProjAlg n (locus S) := ⟨S,hs,fun _ => Iff.rfl⟩

private theorem upper {P : Type} [TopologicalSpace P] (S : P → Set (Poly n))
    (hs : ∀ x, homogeneous (S x))
    (hc : IsClosed {v : P × Vec n | ∀ f ∈ S v.1, eval v.2 f = 0})
    (x : P) (W : Set (HSpace n)) (op : IsOpen W) (sub : locus (S x) ⊆ W) :
    ∀ᶠ y in 𝓝 x, locus (S y) ⊆ W := by
  let A : Set (Vec n) := {z | z ≠ 0 ∧ projPt z ∈ W}
  have oa : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact inter_mem (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hz.1)
      ((cont_proj hz.1) (op.mem_nhds hz.2))
  let K := sphere (0 : Vec n) 1 ∩ Aᶜ
  have ck : IsCompact K := (isCompact_sphere _ _).inter_right oa.isClosed_compl
  have incl : ({x} : Set P) ×ˢ K ⊆ {v : P × Vec n | ∀ f ∈ S v.1, eval v.2 f = 0}ᶜ := by
    rintro ⟨y,z⟩ ⟨hy,hz,ha⟩ zero
    have h : y = x := hy
    subst y
    have nz : z ≠ 0 := by intro h; simp [h] at hz
    exact ha ⟨nz,sub ⟨z,nz,rfl,zero⟩⟩
  obtain ⟨U,V,ou,_,xu,kv,tube⟩ := generalized_tube_lemma isCompact_singleton
    ck hc.isOpen_compl incl
  filter_upwards [ou.mem_nhds (xu (mem_singleton x))] with y hy
  rintro _ ⟨z,nz,rfl,eq⟩
  let a : ℂ := (‖z‖ : ℂ)⁻¹
  have norm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr nz
  have an : a ≠ 0 := inv_ne_zero (by exact_mod_cast norm)
  have hsp : a • z ∈ sphere 0 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul]
    simp [a,inv_mul_cancel₀ norm]
  have hz : a • z ∈ A := by
    by_contra h
    apply tube (show (y,a • z) ∈ U ×ˢ V from ⟨hy,kv ⟨hsp,h⟩⟩)
    intro f hf
    obtain ⟨d,hd⟩ := hs y f hf
    exact (SupportDimension.Facts.eval_smul hd a z).trans (by rw [eq _ hf,mul_zero])
  rw [← DivisorProjective.projPt_smul z an]; exact hz.2

private lemma smallOpen {P : Type} [TopologicalSpace P]
    (Z : P → Set (HSpace n)) (alg : ∀ x, ProjAlg n (Z x))
    (usc : ∀ x W, IsOpen W → Z x ⊆ W → ∀ᶠ y in 𝓝 x, Z y ⊆ W) (p : ℕ) :
    IsOpen {x | SmallSupport n p (Z x)} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨_,L,h⟩
  let bad := locus (Set.range fun j => lin (L j))
  have hb : ProjAlg n bad := by
    apply algebraic
    rintro _ ⟨j,rfl⟩
    exact ⟨1,linHom _⟩
  have incl : Z x ⊆ badᶜ := by
    rintro _ hz ⟨z,nz,rfl,he⟩
    obtain ⟨j,hj⟩ := h z nz hz
    exact hj ((linEval _ _).symm.trans (he _ (mem_range_self j)))
  filter_upwards [usc x _ (SmallJet.projective_compact hb).isClosed.isOpen_compl incl] with y hy
  refine ⟨alg y,L,?_⟩
  intro z nz hz
  by_contra! hn
  apply hy hz
  refine ⟨z,nz,rfl,?_⟩
  rintro _ ⟨j,rfl⟩
  exact (linEval _ _).trans (hn j)



private abbrev Shape := Σ m : ℕ, Fin m → Σ r : ℕ, Fin r → ℕ
private abbrev Coeff (n : ℕ) (e : Σ r : ℕ, Fin r → ℕ) :=
  (j : Fin e.1) → Coefs n (e.2 j)
private abbrev Param (n : ℕ) (s : Shape) := Vec n × ((i : Fin s.1) → Coeff n (s.2 i))

private def hyper (l : Vec n) : Set (HSpace n) :=
  {x | ∃ z : Vec n, z ≠ 0 ∧ projPt z = x ∧ ∑ i, l i * z i = 0}

private def eqns (A : Set (Poly n)) (s : Shape) (x : Param n s) (i : Fin s.1) :=
  insert (lin x.1) (A ∪ Set.range fun j => polynomial ((s.2 i).2 j) (x.2 i j))

private def fiber (A : Set (Poly n)) (s : Shape) (x : Param n s) (i : Fin s.1) :=
  locus (eqns A s x i)

private lemma systemHom {A : Set (Poly n)} (hA : homogeneous A) (s : Shape)
    (x : Param n s) (i : Fin s.1) : homogeneous (eqns A s x i) := by
  rintro f (rfl|ha|⟨j,rfl⟩)
  · exact ⟨1,linHom _⟩
  · exact hA _ ha
  · exact ⟨_,polyHom _⟩

private theorem fiberSub (A : Set (Poly n)) (s : Shape) (x : Param n s) (i : Fin s.1) :
    fiber A s x i ⊆ locus A ∩ hyper x.1 := by
  rintro _ ⟨z,hz,rfl,h⟩
  exact ⟨⟨z,hz,rfl,fun g hg => h g (Or.inr (Or.inl hg))⟩,
    ⟨z,hz,rfl,(linEval _ _).symm.trans (h _ (Or.inl rfl))⟩⟩

private lemma closedEval {X : Type} [TopologicalSpace X] (d : ℕ)
    (f : X → Coefs n d × Vec n) (h : Continuous f) :
    IsClosed {x | eval (f x).2 (polynomial d (f x).1) = 0} := by
  have h' : IsClosed {v : Coefs n d × Vec n | eval v.2 (polynomial d v.1) = 0} :=
    isClosed_eq (polyEval d) continuous_const
  exact h'.preimage h


set_option maxHeartbeats 1200000 in
private lemma fiberUpper {A : Set (Poly n)} (ha : homogeneous A) (s : Shape)
    (x : Param n s) (i : Fin s.1) (W : Set (HSpace n))
    (op : IsOpen W) (sub : fiber A s x i ⊆ W) :
    ∀ᶠ y in 𝓝 x, fiber A s y i ⊆ W := by
  refine upper (fun y => eqns A s y i) (fun y => systemHom ha s y i) ?_ x W op sub
  have eq : {v : Param n s × Vec n | ∀ f ∈ eqns A s v.1 i, eval v.2 f = 0} =
      {v | (∑ j, v.1.1 j * v.2 j) = 0} ∩
      {v | ∀ f ∈ A, eval v.2 f = 0} ∩
      {v | ∀ j, eval v.2 (polynomial ((s.2 i).2 j) (v.1.2 i j)) = 0} := by
    ext v
    simp [eqns,linEval,and_assoc,or_imp,forall_and]
  rw [eq]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_eq (continuous_finsetSum _ fun j _ =>
      (((continuous_apply j).comp continuous_fst).comp continuous_fst).mul
        ((continuous_apply j).comp continuous_snd)) continuous_const
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_eval f).comp continuous_snd) continuous_const
  · rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro j
    have h : Continuous (fun v : Param n s × Vec n => (v.1.2 i j,v.2)) := by
      apply Continuous.prodMk _ continuous_snd
      exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
    exact closedEval (n := n) ((s.2 i).2 j) (fun v : Param n s × Vec n => (v.1.2 i j,v.2)) h

private def permits (A : Set (Poly n)) (s : Shape) (c : Chain (2*p) (HSpace n)) :
    Set (Param n s) :=
  {x | c ∈ carried (fiber A s x) p ⊔ bdSpace (locus A) p} ∩
    {x | ∀ i, SmallSupport n p (fiber A s x i)}

private theorem sigmaParams {A : Set (Poly n)} (ha : homogeneous A) (s : Shape)
    (c : Chain (2*p) (HSpace n)) : IsSigmaCompact (permits A s c) := by
  have a := closedCarrier (algebraic ha) (fiber A s)
    (fun x i => algebraic (systemHom ha s x i))
    (fun x i => (fiberSub A s x i).trans inter_subset_left) (fiberUpper ha s) c
  have v : IsOpen {x | ∀ i, SmallSupport n p (fiber A s x i)} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => smallOpen (fun x => fiber A s x i)
      (fun x => algebraic (systemHom ha s x i)) (fun x => fiberUpper ha s x i) p)
  have h : IsLocallyClosed (permits A s c) := a.isLocallyClosed.inter v.isLocallyClosed
  letI := h.locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance



private def inSection (T : Set (HSpace n)) (p : ℕ) (l : Vec n) :=
  span ℚ {b : Chain (2*p) (HSpace n) |
    ∃ Z ⊆ T ∩ hyper l, SmallSupport n p Z ∧ ChainIn Z b ∧ IsCycle b}

/-- Recut with the equations of T and the chosen hyperplane. They
already contain Z. Hence no smoothness of the hyperplane is needed. -/
private theorem recut {A : Set (Poly n)} (ha : homogeneous A) {l : Vec n}
    {Z : Set (HSpace n)} (h : Z ⊆ locus A ∩ hyper l) (alg : ProjAlg n Z) :
    ∃ (e : Σ r : ℕ, Fin r → ℕ) (w : Coeff n e),
      locus (insert (lin l) (A ∪ Set.range (fun j => polynomial (e.2 j) (w j)))) = Z := by
  obtain ⟨r,e,w,he⟩ := finiteSystem alg
  refine ⟨⟨r,e⟩,w,?_⟩
  have heq : locus (Set.range fun j => polynomial (e j) (w j)) = Z := he
  apply Set.Subset.antisymm
  · rintro _ ⟨z,hz,rfl,zero⟩
    rw [← heq]
    exact ⟨z,hz,rfl,fun f hf => zero f (Or.inr (Or.inr hf))⟩
  · intro y hy
    have hz := h hy
    rw [← heq] at hy
    obtain ⟨z,nz,rfl,zero⟩ := hy
    obtain ⟨v,nv,ev,dot⟩ := hz.2
    refine ⟨z,nz,rfl,?_⟩
    rintro f (rfl|ha'|hg)
    · rw [linEval]
      exact DivisorProjective.dot_eq_zero_of_projPt_eq nz ev l dot
    · exact vanish ha nz hz.1 f ha'
    · exact zero f hg

private theorem characterize {A : Set (Poly n)} (ha : homogeneous A)
    (c : Chain (2*p) (HSpace n)) :
    {l | ∃ b ∈ inSection (locus A) p l, c-b ∈ bdSpace (locus A) p} =
      ⋃ s : Shape, Prod.fst '' permits A s c := by
  classical
  ext l
  constructor
  · rintro ⟨b,hb,diff⟩
    unfold inSection at hb
    obtain ⟨t,sub,mem⟩ := Submodule.mem_span_finite_of_mem_span hb
    let e := t.equivFin.symm
    choose Z hz sm ch cy using fun i => sub (e i).property
    choose deg w hw using fun i => recut ha (hz i) (sm i).1
    let s : Shape := ⟨t.card,deg⟩
    let x : Param n s := ⟨l,w⟩
    have eq (i : Fin s.1) : fiber A s x i = Z i := hw i
    have incl : (t : Set (Chain (2*p) (HSpace n))) ⊆
        {a | ∃ i : Fin s.1, ChainIn (fiber A s x i) a ∧ IsCycle a} := by
      intro a h
      obtain ⟨i,hi⟩ := e.surjective ⟨a,h⟩
      have ee : a = (e i).val := congrArg Subtype.val hi.symm
      rw [ee]
      exact ⟨i,by rw [eq]; exact ch i,cy i⟩
    have bc : b ∈ carried (fiber A s x) p := Submodule.span_mono incl mem
    refine mem_iUnion.mpr ⟨s,x,⟨?_,?_⟩,rfl⟩
    · exact Submodule.mem_sup.mpr ⟨b,bc,_,diff,by abel⟩
    · intro i
      rw [eq]
      exact sm i
  · intro hl
    obtain ⟨s,x,⟨m,hsmall⟩,rfl⟩ := mem_iUnion.mp hl
    obtain ⟨b,hb,w,hw,add⟩ := Submodule.mem_sup.mp m
    have sub : carried (fiber A s x) p ≤ inSection (locus A) p x.1 := by
      apply Submodule.span_le.mpr
      rintro a ⟨i,chi,ci⟩
      exact Submodule.subset_span ⟨_,fiberSub A s x i,hsmall i,chi,ci⟩
    exact ⟨b,sub hb,by rw [← add,add_sub_cancel_left]; exact hw⟩

theorem carryLocus {T : Set (HSpace n)} (hT : ProjAlg n T)
    (c : Chain (2*p) (HSpace n)) :
    ∃ F : ℕ → Set (Vec n), (∀ j, IsClosed (F j)) ∧
      ∀ l, (∃ b ∈ inSection T p l, c-b ∈ bdSpace T p) ↔ ∃ j, l ∈ F j := by
  obtain ⟨A,hA,rfl⟩ := present hT
  have hσ : IsSigmaCompact {l | ∃ b ∈ inSection (locus A) p l, c-b ∈ bdSpace (locus A) p} := by
    rw [characterize hA c]
    exact isSigmaCompact_iUnion _ fun s => (sigmaParams hA s c).image continuous_fst
  obtain ⟨F,k,hF⟩ := hσ
  refine ⟨F,fun j => (k j).isClosed,?_⟩
  intro l
  exact (Set.ext_iff.mp hF.symm l).trans mem_iUnion



end
end CarrierLocus

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2.H3 := by
  intro n p T hT Z _ _ c _ _
  exact CarrierLocus.carryLocus hT.1 c
