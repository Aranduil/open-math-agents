import OMAReductions.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R2
import Mathlib

/-! For polynomial differential systems, the only opportunities for a new
denominator prime are degrees divisible by that prime. The remaining
congruences concern the numerator of the polynomial vector field at the
preceding degree. -/
-- Credit: @ordinarybob
namespace OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R2_H1_R1
open LamLitt (omegaIntegral omegaSuperlinear)
open PowerSeries
private def good (p : ℕ) (x : ℚ) : Prop := x.den.Coprime p

private theorem good_add {p : ℕ} {a b : ℚ} (ha : good p a) (hb : good p b) : good p (a+b) :=
  (ha.mul_left hb).coprime_dvd_left (Rat.add_den_dvd _ _)
private theorem good_mul {p : ℕ} {a b : ℚ} (ha : good p a) (hb : good p b) : good p (a*b) :=
  (ha.mul_left hb).coprime_dvd_left (Rat.mul_den_dvd _ _)

private def localRing (p : ℕ) : Subring ℚ where
  carrier := {x | good p x}
  zero_mem' := by simp [good]
  one_mem' := by simp [good]
  add_mem' := good_add
  mul_mem' := good_mul
  neg_mem' := by intro x hx; simpa [good] using hx

private def prefixRing (p n : ℕ) : Subring (PowerSeries ℚ) where
  carrier := {f | ∀ j ≤ n, good p (coeff j f)}
  zero_mem' := by intro j _; simp [good]
  one_mem' := by intro j _; rw [coeff_one]; split <;> simp [good]
  add_mem' := by intro f g hf hg j hj; rw [map_add]; exact good_add (hf j hj) (hg j hj)
  neg_mem' := by intro f hf j hj; rw [map_neg]; simpa [good] using hf j hj
  mul_mem' := by
    intro f g hf hg j hj
    rw [coeff_mul]
    apply (localRing p).sum_mem
    intro z hz
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
    exact good_mul (hf z.1 (by omega)) (hg z.2 (by omega))

private theorem field_prefix {d p n : ℕ} (y : Fin d → PowerSeries ℚ)
    (P : MvPolynomial (Fin d) ℚ)
    (hp : ∀ v ∈ P.support, good p (P.coeff v))
    (hy : ∀ i, y i ∈ prefixRing p n) : MvPolynomial.aeval y P ∈ prefixRing p n := by
  classical
  nth_rw 1 [P.as_sum]
  rw [map_sum]
  apply (prefixRing p n).sum_mem
  intro v hv
  rw [MvPolynomial.aeval_monomial]
  apply (prefixRing p n).mul_mem
  · intro j _
    simp only [PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, coeff_C]
    split
    · exact hp v hv
    · simp [good]
  · exact (prefixRing p n).prod_mem (fun i _ => (prefixRing p n).pow_mem (hy i) _)

private theorem good_fraction {p : ℕ} {a : ℤ} {b : ℕ} (hb : b.Coprime p) :
    good p ((a:ℚ)/b) := by
  have hd : (((a:ℚ)/b).den:ℤ) ∣ (b:ℤ) := by
    simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd a (b:ℤ)
  exact hb.coprime_dvd_left (by exact_mod_cast hd)

private theorem cancel_local {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) {x z : ℚ}
    (hx : x*(n:ℚ)=z) (hz : good p z)
    (divis : ((ordProj[p] n : ℕ) : ℤ) ∣ z.num) : good p x := by
  obtain ⟨a, ha⟩ := divis
  let t := ordCompl[p] n
  have ht : t.Coprime p := (Nat.coprime_ordCompl hp hn).symm
  have ht0 : t ≠ 0 := (Nat.ordCompl_pos p hn).ne'
  have rel : ((ordProj[p] n : ℕ):ℚ)*t=n := by
    exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self n p
  have numer : (z.num:ℚ) = ((ordProj[p] n : ℕ):ℚ)*a := by exact_mod_cast ha
  have zs := z.num_div_den
  have hden : (z.den:ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
  have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have htq : (t:ℚ) ≠ 0 := by exact_mod_cast ht0
  have ident : x = (a:ℚ)/(z.den*t:ℕ) := by
    apply (mul_right_cancel₀ hnq)
    rw [hx]
    calc
      z = (z.num:ℚ)/z.den := zs.symm
      _ = (a:ℚ)/(z.den*t:ℕ)*n := by
        push_cast
        rw [numer, ←rel]
        field_simp
  rw [ident]
  exact good_fraction (hz.mul_left ht)

private theorem bounded_den {B : ℕ} (x : ℚ) (hx : ∀ p, p.Prime → B < p → good p x) :
    x ∈ Algebra.adjoin ℤ ({1/(B.factorial:ℚ)} : Set ℚ) := by
  let S := Algebra.adjoin ℤ ({1/(B.factorial:ℚ)} : Set ℚ)
  have hi : 1/(B.factorial:ℚ) ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have sub : x.den.primeFactors ⊆ B.factorial.primeFactors := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have dv := Nat.dvd_of_mem_primeFactors hp
    have le : p ≤ B := by
      by_contra! h
      exact (pp.coprime_iff_not_dvd.mp (hx p pp h).symm) dv
    exact Nat.mem_primeFactors.mpr ⟨pp, Nat.dvd_factorial pp.pos le, B.factorial_ne_zero⟩
  obtain ⟨e, a, ha⟩ := (Nat.exists_dvd_pow_iff x.den_ne_zero B.factorial_ne_zero).mpr sub
  have ii : (x.num:ℚ) ∈ S := S.intCast_mem _
  have aa : (a:ℚ) ∈ S := S.natCast_mem _
  have hx' : (x.num:ℚ)*a*(1/(B.factorial:ℚ))^e=x := by
    refine Eq.trans ?_ x.num_div_den
    have ez : (B.factorial:ℚ)^e=(x.den:ℚ)*a := by exact_mod_cast ha
    have dz : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
    have fz : (B.factorial:ℚ)≠0 := by exact_mod_cast B.factorial_ne_zero
    rw [div_pow, one_pow]
    field_simp
    linear_combination - (x.num:ℚ)*ez
  exact hx' ▸ S.mul_mem (S.mul_mem ii aa) (S.pow_mem hi e)

/-- At a good prime of the polynomial vector field, its first nonintegral vector
coefficient can occur only in a degree divisible by that prime. -/
theorem first_bad_index {d p n : ℕ} (hp : p.Prime) (y : Fin d → PowerSeries ℚ)
    (P : Fin d → MvPolynomial (Fin d) ℚ)
    (ode : ∀ i, derivative ℚ (y i) = MvPolynomial.aeval y (P i))
    (data : ∀ i v, v ∈ (P i).support → ((P i).coeff v).den.Coprime p)
    (previous : ∀ i j, j ≤ n → (coeff j (y i)).den.Coprime p)
    (bad : ∃ i, ¬ (coeff (n+1) (y i)).den.Coprime p) : p ∣ n+1 := by
  by_contra no
  obtain ⟨i, hi⟩ := bad
  apply hi
  have zgood := field_prefix y (P i) (data i) previous
  have hcoeff := congrArg (coeff n) (ode i)
  rw [coeff_derivative] at hcoeff
  apply cancel_local hp (Nat.succ_ne_zero n) (by simpa using hcoeff) (zgood n le_rfl)
  simp [Nat.factorization_eq_zero_of_not_dvd no]

/-- Cancellation needed only in a coefficient outside the initial window
whose predecessors are integral, for degrees selected by the exponent of p in n+1. -/
private def Cancellation (select : ℕ → Prop) : Prop :=
  ∀ (d : ℕ) (y : Fin d → PowerSeries ℚ) (P : Fin d → MvPolynomial (Fin d) ℚ),
    (∀ i, derivative ℚ (y i) = MvPolynomial.aeval y (P i)) →
    ∀ ω : Nat.Primes → ℤ, omegaSuperlinear ω →
    (∀ i, omegaIntegral ω (fun j => coeff j (y i))) →
    ∃ B : ℕ, ∀ p : Nat.Primes, B < (p:ℕ) → ∀ n : ℕ,
      ω p < (n+1:ℕ) → select ((n+1).factorization (p:ℕ)) →
      (∀ i j, j ≤ n → (coeff j (y i)).den.Coprime (p:ℕ)) →
      ∀ i, ((ordProj[(p:ℕ)] (n+1) : ℕ):ℤ) ∣ (coeff n (MvPolynomial.aeval y (P i))).num

/-- First-order resonance asks for a single factor of p in the numerator. -/
def H1 : Prop := Cancellation (· = 1)
/-- Higher-order resonance asks for p^e when the integration index contains p^e, e ≥ 2. -/
def H2 : Prop := Cancellation (2 ≤ ·)

theorem main : H1 → H2 → OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R2.H1 := by
  classical
  intro h1 h2 d y P ode ω grows init i
  obtain ⟨B1,b1⟩ := h1 d y P ode ω grows init
  obtain ⟨B2,b2⟩ := h2 d y P ode ω grows init
  let A0 := Finset.univ.sup (fun i : Fin d => (coeff 0 (y i)).den)
  let A1 := Finset.univ.sup (fun i : Fin d => (P i).support.sup (fun v => ((P i).coeff v).den))
  let B := max (max B1 B2) (max A0 A1)
  refine ⟨B.factorial, ?_⟩
  intro j
  apply bounded_den
  intro p hp ht
  have bounds : B1 < p ∧ B2 < p ∧ A0 < p ∧ A1 < p := by simpa [B, max_lt_iff] using ht
  let prime : Nat.Primes := ⟨p,hp⟩
  have small {a : ℚ} (hlt : a.den < p) : good p a := hp.coprime_iff_not_dvd.mpr
    (fun dv => (Nat.not_le_of_gt hlt) (Nat.le_of_dvd a.den_pos dv)) |>.symm
  have data (i : Fin d) (v) (hv : v ∈ (P i).support) : good p ((P i).coeff v) := by
    apply small
    have l1 := Finset.le_sup (f:=fun v => ((P i).coeff v).den) hv
    have l2 := Finset.le_sup (f:=fun u : Fin d => (P u).support.sup (fun v => ((P u).coeff v).den)) (Finset.mem_univ i)
    exact lt_of_le_of_lt (l1.trans l2) bounds.2.2.2
  have allgood (j : ℕ) : ∀ i, good p (coeff j (y i)) := by
    induction j using Nat.strong_induction_on with
    | h j prev =>
      cases j with
      | zero =>
        intro i; exact small (lt_of_le_of_lt (Finset.le_sup (f:=fun u : Fin d => (coeff 0 (y u)).den) (Finset.mem_univ i)) bounds.2.2.1)
      | succ n =>
        intro i
        by_cases inside : ((n+1:ℕ):ℤ) ≤ ω prime
        · exact init i prime (n+1) inside
        have previous (i : Fin d) (j : ℕ) (hj : j ≤ n) : good p (coeff j (y i)) := prev j (by omega) i
        have zgood := field_prefix y (P i) (data i) previous
        have hcoeff := congrArg (coeff n) (ode i)
        rw [coeff_derivative] at hcoeff
        apply cancel_local hp (Nat.succ_ne_zero n) (by simpa using hcoeff) (zgood n le_rfl)
        by_cases e0 : (n+1).factorization p=0
        · simp [e0]
        by_cases e1 : (n+1).factorization p=1
        · exact b1 prime bounds.1 n (by omega) e1 previous i
        · exact b2 prime bounds.2.1 n (by omega) (by change 2 ≤ (n+1).factorization p; omega) previous i
  exact allgood j i
end OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R2_H1_R1
