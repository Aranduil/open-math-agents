import OMAReductions.R_mo_13681_R1_H2_R1
import Mathlib

-- Credit: @kumagi
/-!
# Katz's question and two simultaneous shears
Source: Andrea Mori, https://mathoverflow.net/questions/13681.
Motivation: OpenAI, Monodromy and algebraic relations among periods
(December 11, 2026), on algebraic relations along period orbits.
We isolate the part needed for the product with the conjugate curve.
Only bilinear relations and the two parameters +1 and -1 are tested.
The two independence criteria below are conditional.
-/
namespace OMA.R_mo_13681_R1_H2_R1_H2_R1
open OMA.S_mo_13681 MvPolynomial
open scoped ComplexConjugate

/-- A nonzero antiholomorphic period line determines the conjugate
motion uniquely if it persists at the two other points. -/
def H1 : Prop :=
  ∀ (K : Subfield ℂ) (L : PeriodPair), HodgeSplittingDefinedOver K L →
    let P : Fin 4 → ℂ := ![L.ω₁,L.ω₂,quasiPeriod L L.ω₁,quasiPeriod L L.ω₂]
    let W : Fin 2 → ℂ := ![conj L.ω₁,conj L.ω₂]
    ∀ r s : ℂ, (
      ∀ A : Fin 4 → Fin 2 → K,
        let F (p : Fin 4 → ℂ) (w : Fin 2 → ℂ) :=
          ∑ i, ∑ j, (A i j : ℂ) * p i * w j
        F P W = 0 → ∀ t ∈ ({1,-1} : Set ℂ),
          F ![P 0 + t*P 1, P 1, P 2 + t*P 3, P 3] ![W 0 + t*r, W 1 + t*s] = 0) → r = W 1 ∧ s = 0

/-- A bilinear period-orbit input. The first four entries are the periods
and quasiperiods. The last pair are the conjugate holomorphic periods.
A single simultaneous shear with different motions suffices. -/
def H2 : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K] (L : PeriodPair),
    L.g₃ ≠ 0 → L.g₂ ≠ 0 → L.g₂ ∈ K → L.g₃ ∈ K → ¬ HasCM L →
    let P : Fin 4 → ℂ := ![L.ω₁,L.ω₂,quasiPeriod L L.ω₁,quasiPeriod L L.ω₂]
    let W : Fin 2 → ℂ := ![conj L.ω₁,conj L.ω₂]
    ∃ r s : ℂ, ¬ (r = W 1 ∧ s = 0) ∧
      ∀ A : Fin 4 → Fin 2 → K,
        let F (p : Fin 4 → ℂ) (w : Fin 2 → ℂ) :=
          ∑ i, ∑ j, (A i j : ℂ) * p i * w j
        F P W = 0 → ∀ t ∈ ({1,-1} : Set ℂ),
          F ![P 0 + t*P 1, P 1, P 2 + t*P 3, P 3] ![W 0 + t*r, W 1 + t*s] = 0

theorem rigid : ∀ x y c r s : ℂ, y ≠ 0 → c ≠ 0 →
    (∀ t ∈ ({1,-1} : Set ℂ),
      (c*x+t*(c*y)) * (y+t*s) - (c*y) * (x+t*r) = 0) →
    r = y ∧ s = 0 := by
  intro x y c r s hy hc h
  have plus := h 1 (by simp)
  have minus := h (-1) (by simp)
  have z : c * y * s = 0 := by linear_combination plus / 2 + minus / 2
  have hs := (mul_eq_zero.mp z).resolve_left (mul_ne_zero hc hy)
  subst s
  have e : c * y * (y - r) = 0 := by linear_combination plus
  exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero hc hy))).symm, rfl⟩

theorem second_ne (L : PeriodPair) : L.ω₂ ≠ 0 :=
  (linearIndependent_fin2.mp L.indep).1

theorem H1_holds : H1 := by
  intro K L split P W r s motion
  obtain ⟨a,b,c,hc,ha,hb⟩ := split
  let A : Fin 4 → Fin 2 → K := ![![0,a],![-a,0],![0,-b],![b,0]]
  unfold deRhamPeriod at ha hb
  have act := motion A
  unfold P W at act
  have init : (a:ℂ)*L.ω₁ * conj L.ω₂ + (-(a:ℂ)*L.ω₂ * conj L.ω₁ +
      (-(b:ℂ)*quasiPeriod L L.ω₁ * conj L.ω₂ + (b:ℂ)*quasiPeriod L L.ω₂ * conj L.ω₁)) = 0 := by
    linear_combination conj L.ω₂ * ha - conj L.ω₁ * hb
  apply rigid (conj L.ω₁) (conj L.ω₂) c r s (by simpa using second_ne L) hc
  intro t ht
  have eq := act (by simp [A, Fin.sum_univ_succ]; linear_combination init) t ht
  simp [A, Fin.sum_univ_succ] at eq
  linear_combination eq - (conj L.ω₂+t*s)*ha + (conj L.ω₁+t*r-t*(conj L.ω₂+t*s))*hb

/-- A rational relation to the conjugate pair cannot give the same
motion in the first coordinate. In the linked case the two
transvections would otherwise commute with conjugation. -/
theorem orientation (L : PeriodPair) (z : ℂ) (m n : ℤ)
    (h : conj L.ω₁ = z * (m * L.ω₁ + n * L.ω₂)) :
    z * ((m : ℂ) * L.ω₂) ≠ conj L.ω₂ := by
  intro e
  have hy := second_ne L
  have hm : (m:ℂ) ≠ 0 := by
    intro hz
    rw [hz, zero_mul, mul_zero] at e
    exact (show conj L.ω₂ ≠ 0 by simpa using hy) e.symm
  have dif : (m:ℂ) * (conj L.ω₁ * L.ω₂ - L.ω₁ * conj L.ω₂) =
      n * (conj L.ω₂ * L.ω₂) := by
    linear_combination (m:ℂ)*L.ω₂*h + ((m:ℂ)*L.ω₁+n*L.ω₂)*e
  have dif' := congrArg (starRingEnd ℂ) dif
  simp only [map_mul, map_sub, map_intCast, starRingEnd_self_apply] at dif'
  have zero : (m:ℂ) * (conj L.ω₁ * L.ω₂ - L.ω₁ * conj L.ω₂) = 0 := by
    linear_combination dif / 2 - dif' / 2
  have line := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left hm)
  have ratio : conj (L.ω₁ / L.ω₂) = L.ω₁ / L.ω₂ := by
    rw [map_div₀]
    exact (div_eq_div_iff (by simpa using hy) hy).mpr line
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp ratio
  apply (linearIndependent_fin2.mp L.indep).2 r
  change r • L.ω₂ = L.ω₁
  rw [Complex.real_smul]
  exact ((div_eq_iff hy).mp hr).symm

/-- With six algebraically independent coordinates even the conjugate
periods may be held fixed. -/
theorem independent_transfer (K : Subfield ℂ) (P : Fin 4 → ℂ) (W : Fin 2 → ℂ)
    (h : AlgebraicIndependent K (Sum.elim P W))
    (A : Fin 4 → Fin 2 → K)
    (hz : ∑ i, ∑ j, (A i j : ℂ) * P i * W j = 0)
    (p : Fin 4 → ℂ) (w : Fin 2 → ℂ) :
    ∑ i, ∑ j, (A i j : ℂ) * p i * w j = 0 := by
  let f : MvPolynomial (Fin 4 ⊕ Fin 2) K :=
    ∑ i, ∑ j, C (A i j) * X (Sum.inl i) * X (Sum.inr j)
  have zero := h.eq_zero_of_aeval_eq_zero f (by
    simpa [f, map_sum] using! hz)
  have e := congrArg (aeval (Sum.elim p w) : MvPolynomial (Fin 4 ⊕ Fin 2) K →ₐ[K] ℂ) zero
  simpa [f, map_sum] using! e

/-- For a linked pair, the multiplier z need not belong to K.
It factors out of each relation by homogeneity. -/
theorem linked_transfer (K : Subfield ℂ) (P : Fin 4 → ℂ)
    (h : AlgebraicIndependent K P) (A : Fin 4 → Fin 2 → K)
    (m n : Fin 2 → ℤ) (z : ℂ) (nz : z ≠ 0)
    (hz : ∑ i, ∑ j, (A i j : ℂ) * P i * (z * (m j * P 0 + n j * P 1)) = 0)
    (p : Fin 4 → ℂ) :
    ∑ i, ∑ j, (A i j : ℂ) * p i * (z * (m j * p 0 + n j * p 1)) = 0 := by
  let f : MvPolynomial (Fin 4) K :=
    ∑ i, ∑ j, C (A i j) * X i * ((m j : MvPolynomial (Fin 4) K) * X 0 + (n j : MvPolynomial (Fin 4) K) * X 1)
  have ev (u : Fin 4 → ℂ) :
      ∑ i, ∑ j, (A i j : ℂ) * u i * (z * (m j * u 0 + n j * u 1)) =
        z * aeval u f := by
    simp only [f, map_sum, map_mul, map_add, map_intCast, aeval_X, aeval_C, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change (A i j : ℂ) * u i * (z * (m j * u 0 + n j * u 1)) =
      z * ((A i j : ℂ) * u i * (m j * u 0 + n j * u 1))
    ring
  rw [ev P] at hz
  have zero := h.eq_zero_of_aeval_eq_zero f ((mul_eq_zero.mp hz).resolve_left nz)
  rw [ev p, zero, map_zero, mul_zero]

/-- A sufficient period-theoretic dichotomy. For curves not isogenous to
their conjugate it suffices to have independence of the six indicated
coordinates. For a link by a rational matrix (denominators cleared),
single-curve independence suffices. -/
theorem motion_of_dichotomy
    (periods : ∀ (K : Subfield ℂ) [NumberField K] (L : PeriodPair),
      L.g₃ ≠ 0 → L.g₂ ≠ 0 → L.g₂ ∈ K → L.g₃ ∈ K → ¬ HasCM L →
      let P : Fin 4 → ℂ := ![L.ω₁,L.ω₂,quasiPeriod L L.ω₁,quasiPeriod L L.ω₂]
      let W : Fin 2 → ℂ := ![conj L.ω₁,conj L.ω₂]
      AlgebraicIndependent K (Sum.elim P W) ∨
        (AlgebraicIndependent K P ∧ ∃ (m n : Fin 2 → ℤ) (z : ℂ), z ≠ 0 ∧
          ∀ j, W j = z * (m j * P 0 + n j * P 1))) : H2 := by
  intro K hk L h3 h2 h2K h3K no P W
  rcases periods K L h3 h2 h2K h3K no with free | ⟨ind,m,n,z,nz,link⟩
  · refine ⟨0,0,?_,?_⟩
    · intro e
      have h : conj L.ω₂ ≠ 0 := by simpa using second_ne L
      exact h e.1.symm
    intro A F hz t _
    exact independent_transfer K P W free A hz _ _
  · change ∀ j, W j = z * (m j * P 0 + n j * P 1) at link
    let R (j : Fin 2) := z * (m j * P 1)
    refine ⟨R 0,R 1,?_,?_⟩
    · exact fun e => orientation L z (m 0) (n 0) (link 0) e.1
    intro A F hz t _
    let p : Fin 4 → ℂ := ![P 0+t*P 1,P 1,P 2+t*P 3,P 3]
    have move : (![W 0+t*R 0,W 1+t*R 1] : Fin 2 → ℂ) =
        fun j => z * (m j * p 0 + n j * p 1) := by
      funext j
      fin_cases j <;> simp [p,R,link] <;> ring
    rw [move]
    apply linked_transfer K P ind A m n z nz _ p
    unfold F at hz
    simp_rw [link] at hz
    exact hz

/-- A lattice homomorphism from the conjugate curve gives the linked branch,
without any field-of-definition requirement on its multiplier. -/
theorem link_of_lattice (L : PeriodPair) (α : ℂ) (ha : α ≠ 0)
    (h : ∀ w ∈ L.lattice, α * conj w ∈ L.lattice) :
    ∃ (m n : Fin 2 → ℤ) (z : ℂ), z ≠ 0 ∧
      ∀ j, (![conj L.ω₁,conj L.ω₂] : Fin 2 → ℂ) j = z * (m j * L.ω₁ + n j * L.ω₂) := by
  obtain ⟨a,b,e⟩ := PeriodPair.mem_lattice.mp (h _ L.ω₁_mem_lattice)
  obtain ⟨c,d,f⟩ := PeriodPair.mem_lattice.mp (h _ L.ω₂_mem_lattice)
  refine ⟨![a,c],![b,d],α⁻¹,inv_ne_zero ha,?_⟩
  intro j
  fin_cases j
  · change conj L.ω₁ = α⁻¹ * ((a:ℂ) * L.ω₁ + b * L.ω₂)
    rw [e, inv_mul_cancel_left₀ ha]
  · change conj L.ω₂ = α⁻¹ * ((c:ℂ) * L.ω₁ + d * L.ω₂)
    rw [f, inv_mul_cancel_left₀ ha]

/-- Two standard period-independence inputs suffice. Only the single
curve is needed when the conjugate lattice maps to the original one. -/
theorem from_independence
    (single : ∀ (K : Subfield ℂ) [NumberField K] (L : PeriodPair),
      L.g₃ ≠ 0 → L.g₂ ≠ 0 → L.g₂ ∈ K → L.g₃ ∈ K → ¬ HasCM L →
      AlgebraicIndependent K
        (![L.ω₁,L.ω₂,quasiPeriod L L.ω₁,quasiPeriod L L.ω₂] : Fin 4 → ℂ))
    (pair : ∀ (K : Subfield ℂ) [NumberField K] (L : PeriodPair),
      L.g₃ ≠ 0 → L.g₂ ≠ 0 → L.g₂ ∈ K → L.g₃ ∈ K → ¬ HasCM L →
      (¬ ∃ α : ℂ, α ≠ 0 ∧ ∀ w ∈ L.lattice, α * conj w ∈ L.lattice) →
      AlgebraicIndependent K (Sum.elim
        (![L.ω₁,L.ω₂,quasiPeriod L L.ω₁,quasiPeriod L L.ω₂] : Fin 4 → ℂ)
        (![conj L.ω₁,conj L.ω₂] : Fin 2 → ℂ))) : H2 := by
  apply motion_of_dichotomy
  intro K hk L h3 h2 hk2 hk3 hnc P W
  by_cases link : ∃ α : ℂ, α ≠ 0 ∧ ∀ w ∈ L.lattice, α * conj w ∈ L.lattice
  · obtain ⟨α,ha,h⟩ := link
    exact Or.inr ⟨single K L h3 h2 hk2 hk3 hnc, link_of_lattice L α ha h⟩
  · exact Or.inl (pair K L h3 h2 hk2 hk3 hnc link)

theorem main : H1 → H2 → OMA.R_mo_13681_R1_H2_R1.H2 := by
  intro h₁ h₂ K hk L h3 h2 h2K h3K split
  by_contra hnc
  obtain ⟨r,s,ne,motion⟩ := h₂ K L h3 h2 h2K h3K hnc
  exact ne (h₁ K L split r s motion)

end OMA.R_mo_13681_R1_H2_R1_H2_R1
