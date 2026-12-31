import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
/-!
# Smooth extension and image of a projection from a projective graph

A row of the Segre array gives degree-one projective coordinates. In
a diagonal chart the resulting projective map extends smoothly to a
neighbourhood in the ambient space. A smooth partition of unity glues
these germs, since agreement at a point is a convex constraint. For the
image bound we reuse the following proof of R2.H3.R2.H1 by @William7743.
-/
/-!
# Regular projective images preserve small supports
Step wp-hodge-conjecture.R2.H3.R2.H1. Credit: @William7743.

We use the precise potentially infinite collection of local homogeneous
presentations in the statement. No single global tuple is assumed.
For closedness, project a homogeneous incidence locus using a polynomial
certificate at each point outside the image, and extract a homogeneous
part of the certificate. For the bound, choose one target linear form
at a time, pulling back through every admissible presentation at once.
Each new form avoids all the minimal primes below the vertex from the
previous step. This uses only a finite union of proper subspaces.
The source height bound then precludes even a single missed line.

The elementary cone lemmas are adapted from our proof
https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
with the original credits kept below. The elimination argument uses
the power and uniform annihilator lemmas of the imported reduction.
-/
namespace ImageSupport

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators


-- Projector calculations adapted from @AnilAlapati and @matthewalbert-tech.
namespace ConeChart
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
-- Cone/height tools adapted from @tharunekam. Projector identities from
-- @AnilAlapati. The growth argument adapts my earlier simultaneous-height proof.
open MvPolynomial
lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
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
  · rintro ⟨α, hα, hzw⟩
    ext ⟨i, j⟩
    simp only [projPt]
    have hαs : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
    have hnum : z i * star (z j) = (α * star α) * (w i * star (w j)) := by
      rw [hzw i, hzw j, star_mul]; ring
    have hden : (∑ k, z k * star (z k)) = (α * star α) * ∑ k, w k * star (w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hzw k, star_mul]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hαs]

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

variable {n m k d : ℕ}

theorem eval_line (z : (Fin (n+1) → ℂ)) (t : ℂ) (f : (MvPolynomial (Fin (n+1)) ℂ)) :
    ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f).eval t = MvPolynomial.eval (t • z) f := by
  change Polynomial.aeval t (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)) f) =
    MvPolynomial.aeval (t • z) f
  have values : (fun i : Fin (n+1) => Polynomial.aeval t (Polynomial.X * Polynomial.C (z i))) = t • z := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rw [MvPolynomial.comp_aeval_apply, values]

theorem line_zero_of_homogeneous {f : (MvPolynomial (Fin (n+1)) ℂ)} {d : ℕ} (hf : f.IsHomogeneous d)
    {z : (Fin (n+1) → ℂ)} (hz : MvPolynomial.eval z f = 0) : (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f = 0 := by
  apply Polynomial.funext
  intro t
  rw [eval_line, eval_smul hf, hz, mul_zero, Polynomial.eval_zero]

theorem span_on_line (P : Set ((MvPolynomial (Fin (n+1)) ℂ))) (hom : ∀ f ∈ P, ∃ d, f.IsHomogeneous d)
    (z : (Fin (n+1) → ℂ)) (hz : ∀ f ∈ P, MvPolynomial.eval z f = 0) :
    Ideal.span P ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))) := by
  apply Ideal.span_le.mpr
  intro f hf
  obtain ⟨d, hd⟩ := hom f hf
  exact line_zero_of_homogeneous hd (hz f hf)

theorem linePrime_isPrime (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (z : (Fin (n+1) → ℂ))
    (along : I ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))))) : ((RingHom.ker (Ideal.Quotient.lift I ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))).toRingHom (fun _ hf => along hf)))).IsPrime :=
  RingHom.ker_isPrime _

theorem mk_mem_linePrime (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (z : (Fin (n+1) → ℂ))
    (along : I ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))))) (f : (MvPolynomial (Fin (n+1)) ℂ)) :
    Ideal.Quotient.mk I f ∈ (RingHom.ker (Ideal.Quotient.lift I ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))).toRingHom (fun _ hf => along hf))) ↔ (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f = 0 := Iff.rfl

/-- A coordinate that does not vanish at z is in the vertex and outside the
line prime. Every polynomial in the line prime vanishes at the origin. -/
theorem linePrime_lt (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (z : (Fin (n+1) → ℂ)) (nz : z ≠ 0)
    (along : I ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))))) (m : Ideal ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I))
    (vertex : ∀ f : (MvPolynomial (Fin (n+1)) ℂ), Ideal.Quotient.mk I f ∈ m ↔ MvPolynomial.eval 0 f = 0) :
    (RingHom.ker (Ideal.Quotient.lift I ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))).toRingHom (fun _ hf => along hf))) < m := by
  apply lt_of_le_of_ne
  · intro y hy
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply (vertex f).mpr
    have zero := (mk_mem_linePrime I z along f).mp hy
    simpa only [zero_smul, zero, Polynomial.eval_zero] using (eval_line z 0 f).symm
  · intro eq
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact nz (funext h)
    have atVertex : Ideal.Quotient.mk I (MvPolynomial.X i) ∈ m :=
      (vertex _).mpr (by simp)
    have zero := (mk_mem_linePrime I z along (MvPolynomial.X i)).mp (eq.symm ▸ atVertex)
    apply hi
    simpa only [one_smul, MvPolynomial.eval_X, zero, Polynomial.eval_zero]
      using (eval_line z 1 (MvPolynomial.X i)).symm

theorem vertex_eq_span (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) : ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) =
    Ideal.span (Set.range fun i : Fin (n+1) => Ideal.Quotient.mk I (MvPolynomial.X i)) := by
  rw [MvPolynomial.idealOfVars, Ideal.map_span]
  apply congrArg Ideal.span
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, rfl⟩

theorem idealOfVars_eq_ker (n : ℕ) : MvPolynomial.idealOfVars (Fin (n+1)) ℂ =
    RingHom.ker (MvPolynomial.eval (0 : Fin (n+1) → ℂ)) := by
  ext f
  change f ∈ MvPolynomial.idealOfVars (Fin (n+1)) ℂ ↔ MvPolynomial.eval 0 f = 0
  have degree := MvPolynomial.mem_pow_idealOfVars_iff' 1 f
  rw [pow_one] at degree
  rw [degree, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  constructor
  · intro h
    exact h 0 (by simp)
  · intro h d hd
    have eqn := (Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd)
    simpa only [eqn] using h

theorem vertex_eq_ker (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ)))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) :
    ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) = RingHom.ker (Ideal.Quotient.lift I (MvPolynomial.eval 0) origin) := by
  rw [idealOfVars_eq_ker]
  exact (Ideal.ker_quotient_lift (I := I) (MvPolynomial.eval (0 : Fin (n+1) → ℂ))
    (fun {_} hf => origin _ hf)).symm

theorem vertex_mk_mem_iff (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ)))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) (f : (MvPolynomial (Fin (n+1)) ℂ)) :
    Ideal.Quotient.mk I f ∈ ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) ↔ MvPolynomial.eval 0 f = 0 := by
  simp only [vertex_eq_ker I origin, RingHom.mem_ker, Ideal.Quotient.lift_mk]

theorem vertex_prime (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ)))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) :
    (((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I))).IsPrime := by
  rw [vertex_eq_ker I origin]
  exact RingHom.ker_isPrime _

/-- Nullstellensatz gives a positive-power certificate for each coordinate
up to the harmless case of exponent zero. Passing to the quotient makes
the vertex a minimal prime above the finite family of detectors. -/
theorem height_le (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (Q : Fin (k+1) → (MvPolynomial (Fin (n+1)) ℂ))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0)
    (q0 : ∀ i, MvPolynomial.eval 0 (Q i) = 0)
    (cuts : ∀ z : Fin (n+1) → ℂ, (∀ f ∈ I, MvPolynomial.eval z f = 0) →
      (∀ i, MvPolynomial.eval z (Q i) = 0) → z = 0) :
    (((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I))).height ≤ ((k+1 : ℕ) : ℕ∞) := by
  classical
  let A : Ideal ((MvPolynomial (Fin (n+1)) ℂ)) := I ⊔ Ideal.span (Set.range Q)
  have old_le : I ≤ A := le_sup_left
  have detectors_le : Ideal.span (Set.range Q) ≤ A := le_sup_right
  have power (i : Fin (n+1)) : ∃ N : ℕ, (MvPolynomial.X i : (MvPolynomial (Fin (n+1)) ℂ))^N ∈ A := by
    apply Ideal.mem_radical_iff.mp
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) A]
    intro z hz
    have zero := cuts z (fun f hf => hz f (old_le hf))
      (fun j => hz (Q j) (detectors_le (Ideal.subset_span ⟨j,rfl⟩)))
    exact (MvPolynomial.aeval_X z i).trans (congrFun zero i)
  let s : Finset ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I) := Finset.univ.image fun j => Ideal.Quotient.mk I (Q j)
  let J : Ideal ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I) := Ideal.span (s : Set ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I))
  have generator (i : Fin (k+1)) : Ideal.Quotient.mk I (Q i) ∈ J :=
    Ideal.subset_span (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have maps : A ≤ J.comap (Ideal.Quotient.mk I) := by
    apply sup_le
    · intro f hf
      change Ideal.Quotient.mk I f ∈ J
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
      exact J.zero_mem
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact generator i
  have Jm : J ≤ ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (vertex_mk_mem_iff I origin (Q i)).mpr (q0 i)
  have below (p : Ideal ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I)) (prime : p.IsPrime) (Jp : J ≤ p) : ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) ≤ p := by
    rw [vertex_eq_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨N, hN⟩ := power i
    apply prime.mem_of_pow_mem N
    have inJ : Ideal.Quotient.mk I ((MvPolynomial.X i : (MvPolynomial (Fin (n+1)) ℂ))^N) ∈ J := maps hN
    exact Jp (by simpa only [map_pow] using inJ)
  have minPrime : ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) ∈ J.minimalPrimes :=
    ⟨⟨vertex_prime I origin, Jm⟩, fun p h _ => below p h.1 h.2⟩
  have byHeight : (((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I))).height ≤ (s.card : ℕ∞) :=
    Ideal.height_le_card_of_mem_minimalPrimes_span_finset minPrime
  have count : s.card ≤ k+1 := calc
    _ ≤ (Finset.univ : Finset (Fin (k+1))).card := Finset.card_image_le
    _ = _ := Finset.card_fin _
  exact byHeight.trans (by exact_mod_cast count)



section ChooseRows
variable {ι κ : Type} [Fintype ι]

/-- A single target hyperplane can avoid any finite list of given points. -/
lemma one_row [Finite κ] (y : κ → ι → ℂ) (hy : ∀ k, y k ≠ 0) :
    ∃ b : ι → ℂ, ∀ k, (∑ i, b i * y k i) ≠ 0 := by
  classical
  let bad (k : κ) : Submodule ℂ (ι → ℂ) :=
    { carrier := {b | (∑ i, b i * y k i) = 0}
      add_mem' := by
        intro b c hb hc
        change (∑ i, (b + c) i * y k i) = 0
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        change (∑ i, b i * y k i) = 0 at hb
        change (∑ i, c i * y k i) = 0 at hc
        rw [hb,hc,zero_add]
      zero_mem' := by simp
      smul_mem' := by
        intro a b hb
        change (∑ i, b i * y k i) = 0 at hb
        change (∑ i, (a • b) i * y k i) = 0
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hb, mul_zero] }
  have proper (k : κ) : bad k ≠ ⊤ := by
    intro eq
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hy k)
    let e : ι → ℂ := fun j => if i = j then 1 else 0
    have he : e ∈ bad k := by rw [eq]; trivial
    change (∑ j, e j * y k j) = 0 at he
    apply hi
    simpa [e, ite_mul] using he
  exact Submodule.exists_forall_notMem_of_forall_ne_top bad proper

variable {R : Type} [CommRing R] [IsNoetherianRing R]

/-- Each row imposes a whole system of equations. At each prime under
the vertex, it is enough that these equations imply one proper linear
condition on the row. No base-point-free single system is needed. -/
lemma grow (m : Ideal R) (G : (ι → ℂ) → Set R)
    (proper : ∀ p : Ideal R, p.IsPrime → p < m →
      ∃ y : ι → ℂ, y ≠ 0 ∧ ∀ b, G b ⊆ (p : Set R) → (∑ i, b i * y i) = 0)
    (t : ℕ) :
    ∃ B : Fin t → ι → ℂ, ∀ q : Ideal R, q.IsPrime → q < m →
      (∀ j, G (B j) ⊆ (q : Set R)) → (t : ℕ∞) ≤ q.height := by
  classical
  induction t with
  | zero =>
    exact ⟨Fin.elim0, fun _ _ _ _ => zero_le⟩
  | succ t ih =>
    obtain ⟨B,hold⟩ := ih
    let J : Ideal R := Ideal.span (⋃ i, G (B i))
    let A := {p : Ideal R | p ∈ J.minimalPrimes ∧ p < m}
    have finite : A.Finite :=
      (Ideal.finite_minimalPrimes_of_isNoetherianRing R J).subset fun _ h => h.1
    let : Finite A := finite.to_subtype
    choose y hy vanish using fun p : A =>
      proper p.1 (Ideal.IsMinimalPrime.isPrime p.2.1) p.2.2
    obtain ⟨b,hb⟩ := one_row y hy
    let C : Fin (t+1) → ι → ℂ := Fin.cons b B
    have head : C 0 = b := Fin.cons_zero _ _
    have tail (j : Fin t) : C j.succ = B j := Fin.cons_succ _ _ _
    refine ⟨C,?_⟩
    intro q hq lt allRows
    let : q.IsPrime := hq
    have jq : J ≤ q := by
      apply Ideal.span_le.mpr
      intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact allRows j.succ (by rw [tail]; exact hj)
    obtain ⟨p,mini,le⟩ := Ideal.exists_minimalPrimes_le jq
    have hp := Ideal.IsMinimalPrime.isPrime mini
    let : p.IsPrime := hp
    have below := lt_of_le_of_lt le lt
    have step : p < q := by
      apply lt_of_le_of_ne le
      intro eq
      let a : A := ⟨p,mini,below⟩
      apply hb a
      apply vanish a b
      change G b ⊆ (p : Set R)
      rw [eq,← head]
      exact allRows 0
    have height := hold p hp below fun i _ hx =>
      Ideal.IsMinimalPrime.le mini (Ideal.subset_span (mem_iUnion.mpr ⟨i,hx⟩))
    simpa only [Nat.cast_succ] using
      (add_le_add height (le_refl (1:ℕ∞))).trans (Ideal.height_add_one_le_of_lt_of_isPrime step)

lemma avoid (m : Ideal R) (G : (ι → ℂ) → Set R)
    (proper : ∀ p : Ideal R, p.IsPrime → p < m →
      ∃ y : ι → ℂ, y ≠ 0 ∧ ∀ b, G b ⊆ (p : Set R) → (∑ i, b i * y i) = 0)
    {t : ℕ} (hm : m.IsPrime) (height : m.height ≤ (t : ℕ∞)) :
    ∃ B : Fin t → ι → ℂ, ∀ q : Ideal R, q.IsPrime → q < m →
      ¬ (∀ j, G (B j) ⊆ (q : Set R)) := by
  obtain ⟨B,h⟩ := grow m G proper t
  refine ⟨B,fun q hq lt allRows => ?_⟩
  let : q.IsPrime := hq
  let : m.IsPrime := hm
  have bound := h q hq lt allRows
  have no : (t:ℕ∞) + 1 ≤ (t:ℕ∞) :=
    ((add_le_add bound (le_refl (1:ℕ∞))).trans (Ideal.height_add_one_le_of_lt_of_isPrime lt)).trans height
  have strict : (t:ℕ∞) < (t:ℕ∞)+1 := by exact_mod_cast Nat.lt_succ_self t
  exact (not_le_of_gt strict) no

end ChooseRows


/-- A proper prime below the cone vertex has a nonzero complex point.
The comap need not be homogeneous. -/
lemma point_below (I : Ideal (MvPolynomial (Fin (n+1)) ℂ))
    (p : Ideal (MvPolynomial (Fin (n+1)) ℂ ⧸ I)) (hp : p.IsPrime)
    (lt : p < (MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) :
    ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧
      ∀ f : MvPolynomial (Fin (n+1)) ℂ, Ideal.Quotient.mk I f ∈ p → eval z f = 0 := by
  classical
  let : p.IsPrime := hp
  let q := p.comap (Ideal.Quotient.mk I)
  have pq : q.IsPrime := Ideal.comap_isPrime (Ideal.Quotient.mk I) p
  by_contra none
  apply not_le_of_gt lt
  rw [vertex_eq_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change X i ∈ q
  suffices hx : X i ∈ q.radical by
    rwa [pq.radical] at hx
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) q]
  intro z hz
  rw [MvPolynomial.aeval_X]
  by_cases nz : z = 0
  · rw [nz]; rfl
  · exact (none ⟨z,nz,fun f hf => hz f hf⟩).elim


abbrev Vec (s : ℕ) := Fin (s+1) → ℂ
abbrev Poly (s : ℕ) := MvPolynomial (Fin (s+1)) ℂ
abbrev Tuple (m n : ℕ) := Fin (n+1) → Poly m

noncomputable def values (P : Tuple m n) (z : Vec m) : Vec n := fun i => eval z (P i)

def charts (A : Set (HSpace m)) (F : C(HSpace m, HSpace n)) : Set (Tuple m n) :=
  {P | (∃ e : ℕ, ∀ i, (P i).IsHomogeneous e) ∧
    ∀ z : Vec m, z ≠ 0 → projPt z ∈ A →
      values P z ≠ 0 → projPt (values P z) = F (projPt z)}

def Covered (A : Set (HSpace m)) (F : C(HSpace m, HSpace n)) : Prop :=
  ∀ z : Vec m, z ≠ 0 → projPt z ∈ A → ∃ P ∈ charts A F, values P z ≠ 0

lemma vanish_row {v w : Vec n} (nv : v ≠ 0) (nw : w ≠ 0) (e : projPt v = projPt w)
    (b : Vec n) (hw : (∑ i, b i * w i) = 0) : (∑ i, b i * v i) = 0 := by
  obtain ⟨a,_,h⟩ := (projPt_eq_iff nv nw).mp e
  calc
    _ = a * ∑ i, b i * w i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [h i]; ring
    _ = 0 := by rw [hw, mul_zero]

lemma projective_rows {A : Set (HSpace m)} {F : C(HSpace m, HSpace n)}
    (sm : SmallSupport m k A) (loc : Covered A F) :
    ∃ L : Fin (k+1) → Vec n, ∀ y : Vec n, y ≠ 0 → projPt y ∈ F '' A →
      ∃ j, (∑ i, L j i * y i) ≠ 0 := by
  classical
  by_cases non : A.Nonempty
  case neg =>
    refine ⟨0,?_⟩
    rintro y _ ⟨a,ha,_⟩
    exact (non ⟨a,ha⟩).elim
  obtain ⟨⟨T,hom,desc⟩,L,hit⟩ := sm
  let I := Ideal.span T
  let v := (MvPolynomial.idealOfVars (Fin (m+1)) ℂ).map (Ideal.Quotient.mk I)
  have origin : ∀ f ∈ I, eval (0 : Vec m) f = 0 := by
    obtain ⟨x,hx⟩ := non
    obtain ⟨z,_,_,hz⟩ := (desc x).mp hx
    intro f hf
    have h : (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f = 0 :=
      span_on_line T hom z hz hf
    simpa only [zero_smul,h,Polynomial.eval_zero] using (eval_line z 0 f).symm
  have height : v.height ≤ ((k+1:ℕ):ℕ∞) := by
    let Q := fun j : Fin (k+1) => ∑ i, C (L j i) * X i
    apply height_le I Q origin
    · intro j
      simp [Q]
    intro z van cut
    by_contra nz
    have zy := (desc _).mpr ⟨z,nz,rfl,fun f hf => van f (Ideal.subset_span hf)⟩
    obtain ⟨j,hj⟩ := hit _ nz zy
    exact hj (by simpa [Q] using cut j)
  let mk := Ideal.Quotient.mk I
  let row (b : Vec n) (P : Tuple m n) : Poly m := ∑ i, C (b i) * P i
  let G (b : Vec n) : Set (Poly m ⧸ I) := (fun P => mk (row b P)) '' charts A F
  have proper : ∀ p : Ideal (Poly m ⧸ I), p.IsPrime → p < v →
      ∃ y : Vec n, y ≠ 0 ∧ ∀ b, G b ⊆ (p : Set (Poly m ⧸ I)) → (∑ i, b i * y i) = 0 := by
    intro p hp lt
    obtain ⟨z,nz,van⟩ := point_below I p hp lt
    have member : projPt z ∈ A := by
      apply (desc _).mpr
      refine ⟨z,nz,rfl,?_⟩
      intro f hf
      apply van
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show f ∈ I from Ideal.subset_span hf)]
      exact p.zero_mem
    obtain ⟨P,hP,ny⟩ := loc z nz member
    refine ⟨values P z,ny,?_⟩
    intro b hb
    have h : mk (row b P) ∈ p := hb (mem_image_of_mem _ hP)
    simpa only [row,values,map_sum,map_mul,eval_C] using van _ h
  obtain ⟨B,hB⟩ := avoid v G proper (vertex_prime I origin) height
  refine ⟨B,?_⟩
  rintro y ny ⟨x,hx,xy⟩
  obtain ⟨z,nz,rfl,hz⟩ := (desc x).mp hx
  have along := span_on_line T hom z hz
  let p := RingHom.ker (Ideal.Quotient.lift I
    (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))).toRingHom (fun _ hf => along hf))
  have lt : p < v := linePrime_lt I z nz along _ (vertex_mk_mem_iff I origin)
  by_contra bad
  apply hB p (linePrime_isPrime I z along) lt
  intro j
  rintro _ ⟨P,hP,rfl⟩
  obtain ⟨e,he⟩ := hP.1
  apply (mk_mem_linePrime I z along (row (B j) P)).mpr
  have hh : (row (B j) P).IsHomogeneous e :=
    IsHomogeneous.sum _ _ _ fun i _ => (he i).C_mul _
  apply line_zero_of_homogeneous hh
  change eval z (∑ i, C (B j i) * P i) = 0
  simp only [map_sum,map_mul,eval_C]
  change (∑ i, B j i * values P z i) = 0
  by_cases empty : values P z = 0
  · simp [empty]
  have atY : (∑ i, B j i * y i) = 0 := by
    by_contra hn
    exact bad ⟨j,hn⟩
  exact vanish_row empty ny ((hP.2 z nz hx empty).trans xy) (B j) atY


open OMA.R_wp_hodge_conjecture_R2_H3_R2

section Elimination
variable {σ τ : Type}

/-- Eliminate the homogeneous variables at a single point of the parameter
space. The polynomial p cuts out a neighbourhood with empty projective
fibres. Its homogeneity in the parameters is not required here. -/
theorem eliminate [Fintype σ] (A : Set (MvPolynomial σ (MvPolynomial τ ℂ)))
    (hom : ∀ f ∈ A, ∃ e, f.IsHomogeneous e)
    (u : τ → ℂ)
    (empty : ∀ z : σ → ℂ, (∀ f ∈ A, eval₂Hom (eval u) z f = 0) → z = 0) :
    ∃ p : MvPolynomial τ ℂ, eval u p = 1 ∧ ∀ y : τ → ℂ, ∀ z : σ → ℂ, z ≠ 0 →
      (∀ f ∈ A, eval₂Hom (eval y) z f = 0) → eval y p = 0 := by
  classical
  let R := MvPolynomial τ ℂ
  let _ := gradedAlgebra (σ := σ) (R := R)
  let F : MvPolynomial σ ℂ →+* MvPolynomial σ R := MvPolynomial.map C
  let E : MvPolynomial σ R →+* MvPolynomial σ ℂ := MvPolynomial.map (eval u)
  let J := Ideal.span A
  let I := RingHom.ker (eval u)
  let B := I.map (algebraMap R (MvPolynomial σ R))
  have isolated : ∀ z : σ → ℂ, (∀ f ∈ E '' A, eval z f = 0) → z = 0 := by
    intro z h
    apply empty z
    intro f hf
    have hv := h (E f) (mem_image_of_mem _ hf)
    rw [show E = MvPolynomial.map (eval u) from rfl, eval_map] at hv
    exact hv
  obtain ⟨N,hN⟩ := power_of_only_zero _ isolated
  have diff (f : MvPolynomial σ R) : F (E f) - f ∈ B := by
    induction f using MvPolynomial.induction_on with
    | C a =>
      simp only [F,E,map_C,← map_sub]
      have hk : C (eval u a) - a ∈ I := by
        change eval u (C (eval u a) - a) = 0
        rw [map_sub,eval_C,sub_self]
      exact Ideal.mem_map_of_mem (algebraMap R (MvPolynomial σ R)) hk
    | add f g hf hg =>
      rw [map_add,map_add,add_sub_add_comm]
      exact B.add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul,map_mul,show F (E (X i)) = X i by simp only [F,E,map_X],← sub_mul]
      exact Ideal.mul_mem_right _ _ hf
  have homJ : J.IsHomogeneous (homogeneousSubmodule σ R) := by
    apply Ideal.homogeneous_span
    intro f hf
    obtain ⟨e,he⟩ := hom f hf
    exact ⟨e,he⟩
  have le : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤ J ⊔ B := by
    have hx : Ideal.map F (Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N) =
        Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
      rw [Ideal.map_pow,Ideal.map_span,← Set.range_comp]
      simp only [Function.comp_def,F,map_X]
    rw [← hx]
    apply (Ideal.map_mono (f := F) hN).trans
    rw [Ideal.map_le_iff_le_comap,Ideal.span_le]
    rintro _ ⟨f,hf,rfl⟩
    change F (E f) ∈ J ⊔ B
    exact (sub_add_cancel (F (E f)) f) ▸
      (show F (E f) - f + f ∈ J ⊔ B from
        add_mem (Ideal.mem_sup_right (diff f)) (Ideal.mem_sup_left (Ideal.subset_span hf)))
  obtain ⟨p,hp,kill⟩ := uniform_killer J homJ I N le
  change p - 1 ∈ RingHom.ker (eval u) at hp
  rw [RingHom.mem_ker,map_sub,map_one,sub_eq_zero] at hp
  refine ⟨p,hp,?_⟩
  intro y z nz van
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have incl : J ≤ RingHom.ker (eval₂Hom (eval y) z) := Ideal.span_le.mpr fun f hf => van f hf
  have h := incl (kill i)
  rw [RingHom.mem_ker,map_mul,eval₂Hom_C,map_pow,eval₂Hom_X'] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hi)

end Elimination

/-- If p vanishes on all nonzero multiples of y, then each homogeneous
piece vanishes at y. Multiplication by the parameter handles t = 0. -/
theorem vanish_parts (p : Poly n) (y : Vec n)
    (hv : ∀ t : ℂ, t ≠ 0 → eval (t • y) p = 0) (d : ℕ)
    (hd : d ∈ Finset.range (p.totalDegree+1)) : eval y (homogeneousComponent d p) = 0 := by
  classical
  let s := Finset.range (p.totalDegree+1)
  let a (i : ℕ) := eval y (homogeneousComponent i p)
  let q : Polynomial ℂ := ∑ i ∈ s, Polynomial.C (a i) * Polynomial.X^i
  have formula (t : ℂ) : q.eval t = eval (t • y) p := by
    calc
      _ = ∑ i ∈ s, eval (t • y) (homogeneousComponent i p) := by
        unfold q
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
          eval_smul (homogeneousComponent_isHomogeneous _ _) t y]
        exact mul_comm _ _
      _ = _ := by rw [← map_sum]; exact congrArg (eval (t • y)) (sum_homogeneousComponent p)
  have eq : Polynomial.X * q = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul,Polynomial.eval_X,formula,Polynomial.eval_zero]
    by_cases ht : t = 0
    · rw [ht,zero_mul]
    · rw [hv t ht,mul_zero]
  have hq := (mul_eq_zero.mp eq).resolve_left Polynomial.X_ne_zero
  have coeff : q.coeff d = a d := by
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    simp [s,hd]
  change a d = 0
  rw [← coeff,hq,Polynomial.coeff_zero]


lemma projective_of_separation (Y : Set (HSpace n))
    (reprY : ∀ x ∈ Y, ∃ y : Vec n, y ≠ 0 ∧ projPt y = x)
    (sep : ∀ u : Vec n, u ≠ 0 → projPt u ∉ Y →
      ∃ p : Poly n, eval u p = 1 ∧ ∀ y : Vec n, y ≠ 0 → projPt y ∈ Y → eval y p = 0) :
    ProjAlg n Y := by
  classical
  let H := {f : Poly n | (∃ e, f.IsHomogeneous e) ∧
    ∀ y : Vec n, y ≠ 0 → projPt y ∈ Y → eval y f = 0}
  refine ⟨H,fun _ hf => hf.1,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨y,ny,rfl⟩ := reprY x hx
    exact ⟨y,ny,rfl,fun _ hf => hf.2 y ny hx⟩
  rintro ⟨u,nu,rfl,van⟩
  by_contra bad
  obtain ⟨p,one,hp⟩ := sep u nu bad
  have zero : eval u p = 0 := by
    rw [← sum_homogeneousComponent p,map_sum]
    refine Finset.sum_eq_zero ?_
    intro d hd
    apply van
    refine ⟨⟨d,homogeneousComponent_isHomogeneous _ _⟩,?_⟩
    intro y ny hy
    apply vanish_parts _ _ _ _ hd
    intro t nt
    exact hp _ (smul_ne_zero nt ny) (by rw [projPt_smul y nt]; exact hy)
  exact one_ne_zero (one.symm.trans zero)


lemma proportional_of_minors {v y : Vec n} (nv : v ≠ 0) (ny : y ≠ 0)
    (cross : ∀ i j, y j * v i - y i * v j = 0) : projPt v = projPt y := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ny
  change y j ≠ 0 at hj
  have h : v j ≠ 0 := by
    intro bad
    apply nv
    funext i
    have e := sub_eq_zero.mp (cross i j)
    rw [bad,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hj
  apply (projPt_eq_iff nv ny).mpr
  refine ⟨v j / y j,div_ne_zero h hj,fun i => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hj]
  simpa only [mul_comm] using sub_eq_zero.mp (cross i j)

lemma minors_of_proportional {v y : Vec n} (nv : v ≠ 0) (ny : y ≠ 0)
    (eq : projPt v = projPt y) (i j : Fin (n+1)) : y j * v i - y i * v j = 0 := by
  obtain ⟨a,_,ha⟩ := (projPt_eq_iff nv ny).mp eq
  rw [ha i,ha j]
  ring

/-- Project the graph using all available homogeneous tuples. At a point
where a tuple vanishes, every one of its minors vanishes automatically.
Another tuple is nonzero there, so the graph has no extraneous fibres. -/
lemma projective_image {A : Set (HSpace m)} {F : C(HSpace m,HSpace n)}
    (alg : ProjAlg m A) (loc : Covered A F) : ProjAlg n (F '' A) := by
  classical
  obtain ⟨T,hom,desc⟩ := alg
  let U := MvPolynomial (Fin (m+1)) (Poly n)
  let H : Poly m →+* U := MvPolynomial.map C
  let W (P : Tuple m n) (i j : Fin (n+1)) : U :=
    C (X j) * H (P i) - C (X i) * H (P j)
  let S : Set U := H '' T ∪ {f | ∃ P ∈ charts A F, ∃ i j, W P i j = f}
  have homS : ∀ f ∈ S, ∃ e, f.IsHomogeneous e := by
    rintro _ (⟨f,hf,rfl⟩ | ⟨P,hP,i,j,rfl⟩)
    · obtain ⟨e,he⟩ := hom f hf
      exact ⟨e,he.map C⟩
    · obtain ⟨e,he⟩ := hP.1
      exact ⟨e,(((he i).map C).C_mul (X j)).sub (((he j).map C).C_mul (X i))⟩
  have copy (y : Vec n) (z : Vec m) (f : Poly m) :
      eval₂Hom (eval y) z (H f) = eval z f := by
    have hcomp : (eval y).comp (C : ℂ →+* Poly n) = RingHom.id ℂ :=
      RingHom.ext fun r => eval_C r
    refine (eval₂Hom_map_hom (C : ℂ →+* Poly n) z (eval y) f).trans ?_
    rw [hcomp]
    rfl
  have minor (y : Vec n) (z : Vec m) (P : Tuple m n) (i j : Fin (n+1)) :
      eval₂Hom (eval y) z (W P i j) = y j * values P z i - y i * values P z j := by
    simp only [W,map_sub,map_mul,eval₂Hom_C,eval_X,copy,values]
  apply projective_of_separation
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,nz,rfl,_⟩ := (desc _).mp hx
    obtain ⟨P,hP,ne⟩ := loc z nz hx
    exact ⟨values P z,ne,hP.2 z nz hx ne⟩
  intro u nu absent
  have empty : ∀ z : Vec m, (∀ f ∈ S, eval₂Hom (eval u) z f = 0) → z = 0 := by
    intro z van
    by_contra nz
    have hz : projPt z ∈ A := by
      apply (desc _).mpr
      refine ⟨z,nz,rfl,?_⟩
      intro f hf
      rw [← copy u z f]
      exact van _ (.inl (mem_image_of_mem _ hf))
    obtain ⟨P,hP,v⟩ := loc z nz hz
    apply absent
    refine ⟨projPt z,hz,(hP.2 z nz hz v).symm.trans ?_⟩
    apply proportional_of_minors v nu
    intro i j
    rw [← minor]
    exact van _ (.inr ⟨P,hP,i,j,rfl⟩)
  obtain ⟨p,one,kill⟩ := eliminate S homS u empty
  refine ⟨p,one,?_⟩
  rintro y ny ⟨x,hx,eq⟩
  obtain ⟨z,nz,rfl,hz⟩ := (desc _).mp hx
  apply kill y z nz
  rintro _ (⟨f,hf,rfl⟩ | ⟨P,hP,i,j,rfl⟩)
  · rw [copy,hz f hf]
  · rw [minor]
    by_cases zero : values P z = 0
    · simp [zero]
    exact minors_of_proportional zero ny ((hP.2 z nz hx zero).trans eq) i j

end ConeChart
end ImageSupport

open ImageSupport.ConeChart
theorem Orbit.reg_image : OMA.R_wp_hodge_conjecture_R2_H3_R2.H1 := by
  intro m n j A F sm regular
  have loc : Covered A F := by
    intro z nz hz
    obtain ⟨e,P,hom,non,eq⟩ := regular z nz hz
    exact ⟨P,⟨⟨e,hom⟩,eq⟩,non⟩
  exact ⟨projective_image sm.1 loc, projective_rows sm loc⟩

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace Orbit
variable {n d : ℕ}
noncomputable def coord (k : Fin (n+1)) (x : HSpace n) (i : Fin (n+1)) : ℂ :=
  x (i,k) / x (k,k)

lemma diagonal {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    projPt z (k,k) ≠ 0 := by
  have nz : z ≠ 0 := fun h => hk (congrFun h k)
  exact div_ne_zero (mul_ne_zero hk (star_ne_zero.mpr hk)) (normSum_ne_zero' nz)

lemma normalize {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    coord k (projPt z) = (z k)⁻¹ • z := by
  have nz : z ≠ 0 := fun h => hk (congrFun h k)
  have nd := normSum_ne_zero' nz
  have ns := star_ne_zero.mpr hk
  funext i
  change (z i * star (z k) / _) / (z k * star (z k) / _) = (z k)⁻¹ * z i
  field_simp

lemma normalize_point {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    projPt (coord k (projPt z)) = projPt z := by
  rw [normalize hk,projPt_smul _ (inv_ne_zero hk)]

lemma nonzero_at {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (h : projPt z (k,k) ≠ 0) :
    z k ≠ 0 := by
  intro e
  apply h
  simp [projPt,e]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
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
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)
end Orbit
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture MvPolynomial
open scoped ContDiff Manifold
namespace Orbit
variable {m n d : ℕ}
lemma projector_C {z : Fin (n+1) → ℂ} (nz : z ≠ 0) :
    ContDiffAt ℝ ∞ projPt z := by
  apply contDiffAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : ContDiffAt ℝ ∞ (fun a : Fin (n+1) → ℂ => a j) z :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) j).contDiff.contDiffAt
  have h (j k : Fin (n+1)) :
      ContDiffAt ℝ ∞ (fun a : Fin (n+1) → ℂ => a j * star (a k)) z :=
    (e j).mul (Complex.conjCLE.contDiff.contDiffAt.comp z (e k))
  have d : ContDiffAt ℝ ∞ (fun a : Fin (n+1) → ℂ => ∑ j, a j * star (a j)) z :=
    ContDiffAt.sum fun j _ => h j j
  simp only [projPt,div_eq_mul_inv]
  exact (h i.1 i.2).mul (d.inv (normSum_ne_zero' nz))

lemma polynomial_C (P : MvPolynomial (Fin (m+1)) ℂ) :
    ContDiff ℝ ∞ (fun v => eval v P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact contDiff_const
  | add x y dx dy => simp only [map_add]; exact dx.add dy
  | mul_X x i dx =>
      simp only [map_mul,eval_X]
      exact dx.mul (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (m+1) => ℂ) i).contDiff

lemma extend_germ {M : Set (HSpace m)} {F : HSpace m → HSpace n}
    (sm : ProjAlg m M)
    (reg : ∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ M →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
      (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
      ∀ w, w ≠ 0 → projPt w ∈ M → (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
        projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w))
    {x} (hx : x ∈ M) : ∃ U ∈ 𝓝 x, ∃ f : HSpace m → HSpace n,
      ContDiffOn ℝ ∞ f U ∧ ∀ y ∈ U, y ∈ M → f y = F y := by
  obtain ⟨_,_,desc⟩ := sm
  obtain ⟨z,nz,rfl,_⟩ := (desc x).mp hx
  obtain ⟨k,hk⟩ : ∃ k, z k ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  have p : projPt (coord k (projPt z)) ∈ M := (normalize_point hk).symm ▸ hx
  have cne : coord k (projPt z) ≠ 0 := by
    rw [normalize hk]
    exact smul_ne_zero (inv_ne_zero hk) nz
  obtain ⟨_,P,_,np,rel⟩ := reg _ cne p
  let g := fun x i => eval (coord k x) (P i)
  have dc (x : HSpace m) (ne : x (k,k) ≠ 0) : ContDiffAt ℝ ∞ (coord k) x := by
    have e (i : Fin (m+1) × Fin (m+1)) : ContDiffAt ℝ ∞ (fun y : HSpace m => y i) x :=
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (m+1) × Fin (m+1) => ℂ) i).contDiff.contDiffAt
    apply contDiffAt_pi.mpr
    intro i
    simp only [coord,div_eq_mul_inv]
    exact (e (i,k)).mul ((e (k,k)).inv ne)
  have dg (x) (ne : x (k,k) ≠ 0) : ContDiffAt ℝ ∞ g x :=
    contDiffAt_pi.mpr fun i => (polynomial_C (P i)).contDiffAt.comp x (dc x ne)
  let U := {x : HSpace m | x (k,k) ≠ 0 ∧ g x ≠ 0}
  have hu : U ∈ 𝓝 (projPt z) :=
    ((continuous_apply (k,k)).continuousAt.eventually_ne (diagonal hk)).and
      ((dg _ (diagonal hk)).continuousAt.eventually_ne np)
  refine ⟨U,hu,projPt ∘ g,fun x h => ((projector_C h.2).comp x (dg x h.1)).contDiffWithinAt,?_⟩
  intro y hy my
  obtain ⟨w,nw,rfl,_⟩ := (desc y).mp my
  have kw := nonzero_at hy.1
  have cw : coord k (projPt w) ≠ 0 := by
    rw [normalize kw]
    exact smul_ne_zero (inv_ne_zero kw) nw
  exact (rel _ cw ((normalize_point kw).symm ▸ my) hy.2).trans (congrArg F (normalize_point kw))

theorem extend {M : Set (HSpace m)} {F : HSpace m → HSpace n}
    (sm : SmoothProj m d M)
    (reg : ∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ M →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
      (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
      ∀ w, w ≠ 0 → projPt w ∈ M → (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
        projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w))
    : ∃ G : C(HSpace m,HSpace n), (∀ l : ℕ, ContDiff ℝ l G) ∧ ∀ z ∈ M, G z = F z := by
  let T := fun x => {y | x ∈ M → y = F x}
  have cv (x) : Convex ℝ (T x) := (convex_singleton _).setOfPred_const_imp
  have aux : ∃ g : C^∞⟮𝓘(ℝ, HSpace m), HSpace m; 𝓘(ℝ, HSpace n), HSpace n⟯,
      ∀ x, g x ∈ T x := by
    apply exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, HSpace m) cv
    intro x
    by_cases h : x ∈ M
    · obtain ⟨U,hU,f,cf,hf⟩ := extend_germ sm.1 reg h
      exact ⟨U,hU,f,contMDiffOn_iff_contDiffOn.mpr cf,hf⟩
    exact ⟨Mᶜ,(projective_compact sm.1).isClosed.isOpen_compl.mem_nhds h,
      fun _ => 0,contMDiffOn_const,fun _ hy my => (hy my).elim⟩
  obtain ⟨g,hg⟩ := aux
  have cg := contMDiff_iff_contDiff.mp g.contMDiff
  exact ⟨⟨g,cg.continuous⟩,contDiff_infty.mp cg,hg⟩
end Orbit
open Set OMA.S_wp_hodge_conjecture MvPolynomial
namespace Orbit
def Present {m n : ℕ} (M : Set (HSpace m)) (F : HSpace m → HSpace n) : Prop :=
  ∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ M →
    ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
    (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
    ∀ w, w ≠ 0 → projPt w ∈ M → (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
      projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)
end Orbit
open Orbit
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro m n d M F sm rows
  have reg : Present M F := by
    intro z nz hz
    obtain ⟨σ,ne,rel⟩ := rows z nz hz
    refine ⟨1,fun i => X (σ i),fun i => isHomogeneous_X ℂ _,?_⟩
    simpa only [eval_X,Function.comp_def] using And.intro ne rel
  obtain ⟨G,cg,eq⟩ := Orbit.extend sm reg
  suffices rg : Present M G from ⟨G,cg,eq,reg_image m n d M G (OMA.R_wp_hodge_conjecture_R2.smoothProj_smallSupport sm) rg,rg⟩
  intro z nz hz
  obtain ⟨e,P,h,ne,rel⟩ := reg z nz hz
  exact ⟨e,P,h,ne,fun w nw hw v => (rel _ nw hw v).trans (eq _ hw).symm⟩
