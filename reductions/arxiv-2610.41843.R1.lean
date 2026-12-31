import OMAStatements.S_arxiv_2610_41843
import Mathlib

-- Reduction arxiv-2610.41843.R1 of A conjecture on Galois groups and large fields
-- Credit: @para1lel

namespace OMA.R_arxiv_2610_41843_R1

open AlgebraicGeometry CategoryTheory
open OMA.S_arxiv_2610_41843 (PrimeToAbsoluteGaloisGroup RationalPoints IsLarge)


-- H1 (Classical Algebraic Geometry, Pop 1996, Type 0, no Galois hypothesis):
-- Over any infinite field K : Type, if every plane curve with a smooth K-point has infinitely many
-- K-points, then every m-equation standard-smooth 1D system (m >= 2) with a non-singular K-point
-- has infinitely many K-points.
def H1 : Prop :=
  ∀ (K : Type) [Field K], Infinite K →
    (∀ (F : MvPolynomial (Fin 2) K) (a b : K),
      MvPolynomial.eval ![a, b] F = 0 →
      MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 0 F) ≠ 0 →
      Set.Infinite {q : K × K | MvPolynomial.eval ![q.1, q.2] F = 0}) →
    ∀ (m : ℕ), 2 ≤ m →
      ∀ (g : Fin m → MvPolynomial (Fin (m + 1)) K) (a : Fin (m + 1) → K),
        (∀ j, MvPolynomial.eval a (g j) = 0) →
        (Matrix.of fun i j : Fin m =>
          MvPolynomial.eval a (MvPolynomial.pderiv i.castSucc (g j))).det ≠ 0 →
        Set.Infinite {b : Fin (m + 1) → K | ∀ j, MvPolynomial.eval b (g j) = 0}

-- H2 (Open Conjecture arXiv:2610.41843 in characteristic 0, Type 0, plane curves of degree >= 3):
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ), p.Prime →
    PrimeToAbsoluteGaloisGroup K p →
    ∀ (F : MvPolynomial (Fin 2) K) (a b : K),
      3 ≤ F.totalDegree →
      MvPolynomial.eval ![a, b] F = 0 →
      MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 0 F) ≠ 0 →
      Set.Infinite {q : K × K | MvPolynomial.eval ![q.1, q.2] F = 0}

-- H3 (Open Conjecture arXiv:2610.41843 in positive characteristic, Type 0, plane curves of degree >= 3):
def H3 : Prop :=
  ∀ (K : Type) [Field K] (q : ℕ), q.Prime → CharP K q →
    ∀ (p : ℕ), p.Prime →
    PrimeToAbsoluteGaloisGroup K p →
    ∀ (F : MvPolynomial (Fin 2) K) (a b : K),
      3 ≤ F.totalDegree →
      MvPolynomial.eval ![a, b] F = 0 →
      MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 0 F) ≠ 0 →
      Set.Infinite {r : K × K | MvPolynomial.eval ![r.1, r.2] F = 0}

section Helpers

universe u

/-!  Part 1: Any Field with Prime-to-p Absolute Galois Group is Infinite -/

private lemma infinite_of_primeToAbsoluteGaloisGroup {K : Type u} [Field K] {p : ℕ}
    (hp : p.Prime) (hGal : PrimeToAbsoluteGaloisGroup K p) : Infinite K := by
  by_contra hnot
  have : Finite K := not_infinite_iff_finite.mp hnot
  obtain ⟨q, hchar⟩ := CharP.exists K
  have hq0 : q ≠ 0 := by
    intro h0
    subst h0
    have : CharZero K := CharP.charP_to_charZero K
    exact not_finite K
  have : NeZero q := ⟨hq0⟩
  have hq : q.Prime := (CharP.char_is_prime_of_pos K q).out
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let E := FiniteField.Extension K q p
  let L := ULift.{u} E
  let eAlg : E ≃ₐ[K] L :=
    { toRingEquiv := ULift.ringEquiv.symm
      commutes' := fun _ => rfl }
  have : FiniteDimensional K L := eAlg.toLinearEquiv.finiteDimensional
  have : IsGalois K L := IsGalois.of_algEquiv eAlg
  have hfin : Module.finrank K L = p := by
    rw [← eAlg.toLinearEquiv.finrank_eq, FiniteField.finrank_extension]
  exact hGal L (by rw [hfin])

/-!  Part 2: Complete Unconditional Discharge of Smooth Plane Curves of Degree <= 2 (All Characteristics) -/

private lemma mvPoly_fin2_decomp_deg_le_two {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin 2) K) (hdeg : F.totalDegree ≤ 2) :
    ∃ f00 f10 f01 f20 f11 f02 : K,
      F = MvPolynomial.C f00 +
          MvPolynomial.C f10 * MvPolynomial.X 0 +
          MvPolynomial.C f01 * MvPolynomial.X 1 +
          MvPolynomial.C f20 * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C f11 * MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.C f02 * MvPolynomial.X 1 ^ 2 := by
  let d00 : Fin 2 →₀ ℕ := 0
  let d10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let d01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let d20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let d11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let d02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  refine ⟨F.coeff d00, F.coeff d10, F.coeff d01, F.coeff d20, F.coeff d11, F.coeff d02, ?_⟩
  ext d
  by_cases hle : d 0 + d 1 ≤ 2
  · have hcases : d = d00 ∨ d = d10 ∨ d = d01 ∨ d = d20 ∨ d = d11 ∨ d = d02 := by
      have h0 : d 0 ≤ 2 := by omega
      have h1 : d 1 ≤ 2 := by omega
      interval_cases h0v : d 0 <;> interval_cases h1v : d 1
      · left; ext i; fin_cases i <;> simp [d00, h0v, h1v]
      · right; right; left; ext i; fin_cases i <;> simp [d01, h0v, h1v]
      · right; right; right; right; right; ext i; fin_cases i <;> simp [d02, h0v, h1v]
      · right; left; ext i; fin_cases i <;> simp [d10, h0v, h1v]
      · right; right; right; right; left; ext i; fin_cases i <;> simp [d11, h0v, h1v]
      · omega
      · right; right; right; left; ext i; fin_cases i <;> simp [d20, h0v, h1v]
      · omega
      · omega
    have hX0 : MvPolynomial.X (0 : Fin 2) = MvPolynomial.monomial d10 (1 : K) := by
      simp [MvPolynomial.X, d10]
    have hX1 : MvPolynomial.X (1 : Fin 2) = MvPolynomial.monomial d01 (1 : K) := by
      simp [MvPolynomial.X, d01]
    have hRHS :
        MvPolynomial.C (F.coeff d00) +
        MvPolynomial.C (F.coeff d10) * MvPolynomial.X 0 +
        MvPolynomial.C (F.coeff d01) * MvPolynomial.X 1 +
        MvPolynomial.C (F.coeff d20) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (F.coeff d11) * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C (F.coeff d02) * MvPolynomial.X 1 ^ 2 =
        MvPolynomial.monomial d00 (F.coeff d00) +
        MvPolynomial.monomial d10 (F.coeff d10) +
        MvPolynomial.monomial d01 (F.coeff d01) +
        MvPolynomial.monomial d20 (F.coeff d20) +
        MvPolynomial.monomial d11 (F.coeff d11) +
        MvPolynomial.monomial d02 (F.coeff d02) := by
      simp only [MvPolynomial.C_apply, hX0, hX1, sq, MvPolynomial.monomial_mul,
        mul_one, zero_add]
      have hd00 : (0 : Fin 2 →₀ ℕ) = d00 := rfl
      have hd20 : d10 + d10 = d20 := by ext i; fin_cases i <;> simp [d10, d20]
      have hd02 : d01 + d01 = d02 := by ext i; fin_cases i <;> simp [d01, d02]
      have hd11 : d10 + d01 = d11 := rfl
      rw [hd00, hd20, hd02, hd11]
    rw [hRHS]
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have : d00 ≠ d10 ∧ d00 ≠ d01 ∧ d00 ≠ d20 ∧ d00 ≠ d11 ∧ d00 ≠ d02 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have h0 := DFunLike.congr_fun h 0 <;>
          have h1 := DFunLike.congr_fun h 1 <;> simp [d00, d10, d01, d20, d11, d02] at h0 h1
      simp [this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.1.symm, this.2.2.2.2.symm]
    · have : d10 ≠ d00 ∧ d10 ≠ d01 ∧ d10 ≠ d20 ∧ d10 ≠ d11 ∧ d10 ≠ d02 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have h0 := DFunLike.congr_fun h 0 <;>
          have h1 := DFunLike.congr_fun h 1 <;> simp [d00, d10, d01, d20, d11, d02] at h0 h1
      simp [this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.1.symm, this.2.2.2.2.symm]
    · have : d01 ≠ d00 ∧ d01 ≠ d10 ∧ d01 ≠ d20 ∧ d01 ≠ d11 ∧ d01 ≠ d02 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have h0 := DFunLike.congr_fun h 0 <;>
          have h1 := DFunLike.congr_fun h 1 <;> simp [d00, d10, d01, d20, d11, d02] at h0 h1
      simp [this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.1.symm, this.2.2.2.2.symm]
    · have : d20 ≠ d00 ∧ d20 ≠ d10 ∧ d20 ≠ d01 ∧ d20 ≠ d11 ∧ d20 ≠ d02 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have h0 := DFunLike.congr_fun h 0 <;>
          have h1 := DFunLike.congr_fun h 1 <;> simp [d00, d10, d01, d20, d11, d02] at h0 h1
      simp [this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.1.symm, this.2.2.2.2.symm]
    · have : d11 ≠ d00 ∧ d11 ≠ d10 ∧ d11 ≠ d01 ∧ d11 ≠ d20 ∧ d11 ≠ d02 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have h0 := DFunLike.congr_fun h 0 <;>
          have h1 := DFunLike.congr_fun h 1 <;> simp [d00, d10, d01, d20, d11, d02] at h0 h1
      simp [this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.1.symm, this.2.2.2.2.symm]
    · have : d02 ≠ d00 ∧ d02 ≠ d10 ∧ d02 ≠ d01 ∧ d02 ≠ d20 ∧ d02 ≠ d11 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have h0 := DFunLike.congr_fun h 0 <;>
          have h1 := DFunLike.congr_fun h 1 <;> simp [d00, d10, d01, d20, d11, d02] at h0 h1
      simp [this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.1.symm, this.2.2.2.2.symm]
  · have hF0 : F.coeff d = 0 := by
      by_contra hne
      have hmem : d ∈ F.support := MvPolynomial.mem_support_iff.mpr hne
      have hsum : d.sum (fun _ n => n) ≤ F.totalDegree := MvPolynomial.le_totalDegree hmem
      have hdsum : d.sum (fun _ n => n) = d 0 + d 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    rw [hF0]
    have hX0 : MvPolynomial.X (0 : Fin 2) = MvPolynomial.monomial d10 (1 : K) := by
      simp [MvPolynomial.X, d10]
    have hX1 : MvPolynomial.X (1 : Fin 2) = MvPolynomial.monomial d01 (1 : K) := by
      simp [MvPolynomial.X, d01]
    have hRHS :
        MvPolynomial.C (F.coeff d00) +
        MvPolynomial.C (F.coeff d10) * MvPolynomial.X 0 +
        MvPolynomial.C (F.coeff d01) * MvPolynomial.X 1 +
        MvPolynomial.C (F.coeff d20) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (F.coeff d11) * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C (F.coeff d02) * MvPolynomial.X 1 ^ 2 =
        MvPolynomial.monomial d00 (F.coeff d00) +
        MvPolynomial.monomial d10 (F.coeff d10) +
        MvPolynomial.monomial d01 (F.coeff d01) +
        MvPolynomial.monomial d20 (F.coeff d20) +
        MvPolynomial.monomial d11 (F.coeff d11) +
        MvPolynomial.monomial d02 (F.coeff d02) := by
      simp only [MvPolynomial.C_apply, hX0, hX1, sq, MvPolynomial.monomial_mul,
        mul_one, zero_add]
      have hd00 : (0 : Fin 2 →₀ ℕ) = d00 := rfl
      have hd20 : d10 + d10 = d20 := by ext i; fin_cases i <;> simp [d10, d20]
      have hd02 : d01 + d01 = d02 := by ext i; fin_cases i <;> simp [d01, d02]
      have hd11 : d10 + d01 = d11 := rfl
      rw [hd00, hd20, hd02, hd11]
    rw [hRHS]
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial]
    have hne_all : d00 ≠ d ∧ d10 ≠ d ∧ d01 ≠ d ∧ d20 ≠ d ∧ d11 ≠ d ∧ d02 ≠ d := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;>
        simp [d00, d10, d01, d20, d11, d02] at hle
    simp [hne_all.1, hne_all.2.1, hne_all.2.2.1, hne_all.2.2.2.1, hne_all.2.2.2.2.1,
      hne_all.2.2.2.2.2]

private lemma plane_curve_deg_le_two_infinite {K : Type*} [Field K] [Infinite K]
    (F : MvPolynomial (Fin 2) K) (a b : K) (hdeg : F.totalDegree ≤ 2)
    (h0 : MvPolynomial.eval ![a, b] F = 0)
    (hdx : MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 0 F) ≠ 0) :
    Set.Infinite {q : K × K | MvPolynomial.eval ![q.1, q.2] F = 0} := by
  classical
  obtain ⟨f00, f10, f01, f20, f11, f02, hF⟩ := mvPoly_fin2_decomp_deg_le_two F hdeg
  have heval : ∀ x y : K, MvPolynomial.eval ![x, y] F =
      f00 + f10 * x + f01 * y + f20 * x ^ 2 + f11 * x * y + f02 * y ^ 2 := by
    intro x y
    rw [hF]
    simp [MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hbase : f00 + f10 * a + f01 * b + f20 * a ^ 2 + f11 * a * b + f02 * b ^ 2 = 0 := by
    rwa [heval] at h0
  have hc1_ne : f10 + 2 * f20 * a + f11 * b ≠ 0 := by
    rw [hF] at hdx
    have hpderiv : MvPolynomial.pderiv (0 : Fin 2)
        (MvPolynomial.C f00 + MvPolynomial.C f10 * MvPolynomial.X 0 +
         MvPolynomial.C f01 * MvPolynomial.X 1 + MvPolynomial.C f20 * MvPolynomial.X 0 ^ 2 +
         MvPolynomial.C f11 * MvPolynomial.X 0 * MvPolynomial.X 1 +
         MvPolynomial.C f02 * MvPolynomial.X 1 ^ 2) =
        MvPolynomial.C f10 + MvPolynomial.C (2 * f20) * MvPolynomial.X 0 +
        MvPolynomial.C f11 * MvPolynomial.X 1 := by
      simp only [sq, map_add, MvPolynomial.pderiv_C, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne h01.symm, map_mul, map_ofNat]
      ring
    rw [hpderiv] at hdx
    simpa [MvPolynomial.eval_X, MvPolynomial.eval_C, mul_assoc] using hdx
  set c1 : K := f10 + 2 * f20 * a + f11 * b
  set c2 : K := f01 + f11 * a + 2 * f02 * b
  have hshift : ∀ u v : K, MvPolynomial.eval ![a + u, b + v] F =
      c1 * u + c2 * v + f20 * u ^ 2 + f11 * u * v + f02 * v ^ 2 := by
    intro u v
    rw [heval]
    linear_combination hbase
  by_cases hquad : f20 = 0 ∧ f11 = 0 ∧ f02 = 0
  · rcases hquad with ⟨hf20, hf11, hf02⟩
    let φ : K → K × K := fun v => (a - c2 / c1 * v, b + v)
    have hφ_inj : Function.Injective φ := by
      intro v1 v2 h
      have h2 : b + v1 = b + v2 := congrArg Prod.snd h
      exact add_left_cancel h2
    have hφ_mem : Set.range φ ⊆ {q : K × K | MvPolynomial.eval ![q.1, q.2] F = 0} := by
      rintro _ ⟨v, rfl⟩
      show MvPolynomial.eval ![a - c2 / c1 * v, b + v] F = 0
      rw [show a - c2 / c1 * v = a + (-(c2 / c1 * v)) by ring, hshift, hf20, hf11, hf02]
      field_simp [hc1_ne]
      ring
    exact (Set.infinite_range_of_injective hφ_inj).mono hφ_mem
  · let Q : Polynomial K := Polynomial.C f20 * Polynomial.X ^ 2 +
      Polynomial.C f11 * Polynomial.X + Polynomial.C f02
    let L : Polynomial K := Polynomial.C c1 * Polynomial.X + Polynomial.C c2
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have h0' := congrArg (fun p : Polynomial K => p.coeff 0) hQ0
      have h1' := congrArg (fun p : Polynomial K => p.coeff 1) hQ0
      have h2' := congrArg (fun p : Polynomial K => p.coeff 2) hQ0
      simp [Q, Polynomial.coeff_X, Polynomial.coeff_X_pow] at h0' h1' h2'
      exact hquad ⟨h2', h1', h0'⟩
    have hL_ne : L ≠ 0 := by
      intro hL0
      have h1' := congrArg (fun p : Polynomial K => p.coeff 1) hL0
      simp [L] at h1'
      exact hc1_ne h1'
    let Bad : Set K := (Q.roots.toFinset : Set K) ∪ (L.roots.toFinset : Set K)
    let Good : Set K := Badᶜ
    have hBad_fin : Bad.Finite := (Finset.finite_toSet _).union (Finset.finite_toSet _)
    have hGood_inf : Good.Infinite := hBad_fin.infinite_compl
    let ψ : Good → K × K := fun t =>
      let v := -(L.eval t.1) / (Q.eval t.1)
      (a + t.1 * v, b + v)
    have hψ_inj : Function.Injective ψ := by
      intro t1 t2 h
      have hQ1 : Q.eval t1.1 ≠ 0 := by
        intro h0'; exact t1.2 (Or.inl (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr h0')))
      have hL1 : L.eval t1.1 ≠ 0 := by
        intro h0'; exact t1.2 (Or.inr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hL_ne).mpr h0')))
      have hv1_ne : -(L.eval t1.1) / (Q.eval t1.1) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hL1) hQ1
      have h1 : a + t1.1 * (-(L.eval t1.1) / (Q.eval t1.1)) =
          a + t2.1 * (-(L.eval t2.1) / (Q.eval t2.1)) := congrArg Prod.fst h
      have h2 : b + (-(L.eval t1.1) / (Q.eval t1.1)) =
          b + (-(L.eval t2.1) / (Q.eval t2.1)) := congrArg Prod.snd h
      have hv_eq : -(L.eval t1.1) / (Q.eval t1.1) = -(L.eval t2.1) / (Q.eval t2.1) :=
        add_left_cancel h2
      have hmul : t1.1 * (-(L.eval t1.1) / (Q.eval t1.1)) =
          t2.1 * (-(L.eval t1.1) / (Q.eval t1.1)) := by
        have h3 := add_left_cancel h1
        rwa [← hv_eq] at h3
      exact Subtype.ext (mul_right_cancel₀ hv1_ne hmul)
    have hψ_mem : Set.range ψ ⊆ {q : K × K | MvPolynomial.eval ![q.1, q.2] F = 0} := by
      rintro _ ⟨t, rfl⟩
      have hQ : Q.eval t.1 ≠ 0 := by
        intro h0'; exact t.2 (Or.inl (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr h0')))
      show MvPolynomial.eval ![a + t.1 * (-(L.eval t.1) / Q.eval t.1), b + (-(L.eval t.1) / Q.eval t.1)] F = 0
      rw [hshift]
      have hQval : Q.eval t.1 = f20 * t.1 ^ 2 + f11 * t.1 + f02 := by simp [Q]
      have hLval : L.eval t.1 = c1 * t.1 + c2 := by simp [L]
      rw [hQval] at hQ
      rw [hQval, hLval]
      field_simp [hQ]
      ring
    have : Infinite Good := hGood_inf.to_subtype
    exact (Set.infinite_range_of_injective hψ_inj).mono hψ_mem

/-!  Part 3: Combining H1, H2, H3 for All Type-0 Non-Singular Systems -/

private lemma nonsingular_system_infinite_type0 (h1 : H1) (h2 : H2) (h3 : H3)
    (K : Type) [Field K] (p : ℕ) (hp : p.Prime) (hGal : PrimeToAbsoluteGaloisGroup K p)
    (m : ℕ) (g : Fin m → MvPolynomial (Fin (m + 1)) K) (a : Fin (m + 1) → K)
    (ha : ∀ j, MvPolynomial.eval a (g j) = 0)
    (hjac : (Matrix.of fun i j : Fin m =>
      MvPolynomial.eval a (MvPolynomial.pderiv i.castSucc (g j))).det ≠ 0) :
    Set.Infinite {b : Fin (m + 1) → K | ∀ j, MvPolynomial.eval b (g j) = 0} := by
  have hinf : Infinite K := infinite_of_primeToAbsoluteGaloisGroup hp hGal
  have hplane : ∀ (F : MvPolynomial (Fin 2) K) (x y : K),
      MvPolynomial.eval ![x, y] F = 0 →
      MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 0 F) ≠ 0 →
      Set.Infinite {q : K × K | MvPolynomial.eval ![q.1, q.2] F = 0} := by
    intro F x y hF0 hFdx
    by_cases hdeg : F.totalDegree ≤ 2
    · exact plane_curve_deg_le_two_infinite F x y hdeg hF0 hFdx
    · have hdeg3 : 3 ≤ F.totalDegree := by omega
      obtain ⟨q, hchar⟩ := CharP.exists K
      by_cases hq0 : q = 0
      · subst hq0
        have : CharZero K := CharP.charP_to_charZero K
        exact h2 K p hp hGal F x y hdeg3 hF0 hFdx
      · have : NeZero q := ⟨hq0⟩
        have hq : q.Prime := (CharP.char_is_prime_of_pos K q).out
        exact h3 K q hq hchar p hp hGal F x y hdeg3 hF0 hFdx
  rcases m with _ | m
  · have huniv : {b : Fin 1 → K | ∀ j : Fin 0, MvPolynomial.eval b (g j) = 0} = Set.univ := by
      ext b; simp
    rw [huniv]
    exact Set.infinite_univ
  · rcases m with _ | m
    · have ha_eq : ![a 0, a 1] = a := by ext i; fin_cases i <;> rfl
      have h0 : MvPolynomial.eval ![a 0, a 1] (g 0) = 0 := by rw [ha_eq]; exact ha 0
      have hdx : MvPolynomial.eval ![a 0, a 1] (MvPolynomial.pderiv 0 (g 0)) ≠ 0 := by
        rw [ha_eq]
        simpa [Matrix.det_unique] using hjac
      have hinf2 := hplane (g 0) (a 0) (a 1) h0 hdx
      let φ : K × K → (Fin 2 → K) := fun q => ![q.1, q.2]
      have hφ_inj : Function.Injective φ := by
        intro q1 q2 h
        exact Prod.ext (congrFun h 0) (congrFun h 1)
      have hsub : φ '' {q : K × K | MvPolynomial.eval ![q.1, q.2] (g 0) = 0} ⊆
          {b : Fin 2 → K | ∀ j : Fin 1, MvPolynomial.eval b (g j) = 0} := by
        rintro _ ⟨q, hq, rfl⟩ j
        fin_cases j
        exact hq
      exact (hinf2.image hφ_inj.injOn).mono hsub
    · exact h1 K hinf hplane (m + 2) (by omega) g a ha hjac

/-!  Part 4: Downward Lowenheim-Skolem Descent from `Type u` to `Type 0` -/

private lemma countable_subfield_closure {K : Type u} [Field K] {S : Set K}
    (hS : S.Countable) : Countable (Subfield.closure S) := by
  let step : Set K → Set K := fun A =>
    A ∪ (Set.image2 (· + ·) A A) ∪ (Set.image (fun x => -x) A) ∪
      (Set.image2 (· * ·) A A) ∪ (Set.image (fun x => x⁻¹) A)
  have hstep_cnt : ∀ A : Set K, A.Countable → (step A).Countable := fun A hA =>
    ((((hA.union (hA.image2 hA _)).union (hA.image _)).union (hA.image2 hA _)).union (hA.image _))
  let A : ℕ → Set K := Nat.rec (S ∪ {0, 1}) (fun _ prev => step prev)
  have hA_cnt : ∀ n, (A n).Countable := by
    intro n
    induction n with
    | zero => exact hS.union ((Set.countable_singleton 0).union (Set.countable_singleton 1))
    | succ n ih => exact hstep_cnt (A n) ih
  have hA_mono : ∀ n, A n ⊆ A (n + 1) := fun n x hx => Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have hA_le : ∀ {m n}, m ≤ n → A m ⊆ A n := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hA_mono _)
  let U : Subfield K :=
    { carrier := ⋃ n, A n
      zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inl rfl)⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inr rfl)⟩
      add_mem' := by
        rintro x y ⟨_, ⟨n, rfl⟩, hx⟩ ⟨_, ⟨m, rfl⟩, hy⟩
        refine Set.mem_iUnion.mpr ⟨max n m + 1, ?_⟩
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hA_le (le_max_left n m) hx, y, hA_le (le_max_right n m) hy, rfl⟩)))
      neg_mem' := by
        rintro x ⟨_, ⟨n, rfl⟩, hx⟩
        exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))⟩
      mul_mem' := by
        rintro x y ⟨_, ⟨n, rfl⟩, hx⟩ ⟨_, ⟨m, rfl⟩, hy⟩
        refine Set.mem_iUnion.mpr ⟨max n m + 1, ?_⟩
        exact Or.inl (Or.inr ⟨x, hA_le (le_max_left n m) hx, y, hA_le (le_max_right n m) hy, rfl⟩)
      inv_mem' := by
        rintro x ⟨_, ⟨n, rfl⟩, hx⟩
        exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨x, hx, rfl⟩⟩ }
  have hle : Subfield.closure S ≤ U := by
    rw [Subfield.closure_le]
    intro x hx
    exact Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
  have hU_cnt : (U : Set K).Countable := Set.countable_iUnion hA_cnt
  exact (hU_cnt.mono hle).to_subtype

private noncomputable def relativeAlgClosure {K : Type u} [Field K] (k₀ : Subfield K) :
    Subfield K where
  carrier := {z : K | IsAlgebraic k₀ z}
  zero_mem' := isAlgebraic_zero
  one_mem' := isAlgebraic_one
  add_mem' := fun ha hb => ha.add hb
  neg_mem' := fun ha => ha.neg
  mul_mem' := fun ha hb => ha.mul hb
  inv_mem' := fun {_} ha => ha.inv

private lemma countable_relativeAlgClosure {K : Type u} [Field K] (k₀ : Subfield K)
    [Countable k₀] : Countable (relativeAlgClosure k₀) := by
  classical
  have : Countable (Polynomial k₀) := by
    let emb : Polynomial k₀ → List k₀ := fun p => List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i.1)
    have hemb : Function.Injective emb := by
      intro p q h
      have hlen : p.natDegree + 1 = q.natDegree + 1 := by
        have := congrArg List.length h
        simpa [emb] using this
      ext n
      by_cases hn : n < p.natDegree + 1
      · have hget := congrArg (fun l : List k₀ => l[n]?) h
        simp only [emb, List.getElem?_ofFn] at hget
        rw [dif_pos hn, dif_pos (by omega : n < q.natDegree + 1)] at hget
        exact congrArg Subtype.val (Option.some.inj hget)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Function.Injective.countable hemb
  have hsub : (relativeAlgClosure k₀ : Set K) ⊆
      ⋃ p : {p : Polynomial k₀ // p ≠ 0}, {z : K | Polynomial.aeval z p.1 = 0} := by
    intro z ⟨p, hp0, hpz⟩
    exact Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, hpz⟩
  have hpiece : ∀ p : {p : Polynomial k₀ // p ≠ 0},
      ({z : K | Polynomial.aeval z p.1 = 0}).Countable := by
    intro ⟨p, hp0⟩
    have hmap0 : p.map k₀.subtype ≠ 0 := Polynomial.map_ne_zero hp0
    have hfin : ({z : K | Polynomial.aeval z p = 0}).Finite := by
      refine (p.map k₀.subtype).roots.toFinset.finite_toSet.subset ?_
      intro z hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap0]
      change (p.map k₀.subtype).eval z = 0
      rw [Polynomial.eval_map]
      exact hz
    exact hfin.countable
  exact ((Set.countable_iUnion hpiece).mono hsub).to_subtype

private lemma poly_coeffs_integral_of_prod_roots {R Ω : Type*} [CommRing R] [Field Ω]
    [Algebra R Ω] (s : Multiset Ω) (hs : ∀ r ∈ s, IsIntegral R r) :
    ∀ n : ℕ, IsIntegral R ((s.map (fun r => Polynomial.X - Polynomial.C r)).prod.coeff n) := by
  induction s using Multiset.induction_on with
  | empty =>
    intro n
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  | cons a t ih =>
    intro n
    have ha : IsIntegral R a := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ r ∈ t, IsIntegral R r := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    have iht := ih ht
    rw [Multiset.map_cons, Multiset.prod_cons]
    set P := (t.map (fun r => Polynomial.X - Polynomial.C r)).prod
    have hmul : (Polynomial.X - Polynomial.C a) * P = Polynomial.X * P - Polynomial.C a * P := by
      ring
    rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have h1 : IsIntegral R ((Polynomial.X * P).coeff n) := by
      cases n with
      | zero => simp [isIntegral_zero]
      | succ m => rw [Polynomial.coeff_X_mul]; exact iht m
    exact h1.sub (ha.mul (iht n))

private lemma primeToAbsoluteGaloisGroup_of_relAlgClosed {K : Type u} [Field K]
    (k₀ : Subfield K) {k' : Type} [Field k'] (e : k' ≃+* relativeAlgClosure k₀)
    {p : ℕ} (hGal : PrimeToAbsoluteGaloisGroup K p) :
    PrimeToAbsoluteGaloisGroup k' p := by
  let k := relativeAlgClosure k₀
  let ι : k' →+* K := k.subtype.comp e.toRingHom
  have hι_inj : Function.Injective ι := k.subtype.injective.comp e.injective
  intro L _ _ _ _
  obtain ⟨α, hα_prim⟩ := Field.exists_primitive_element k' L
  have hα_int : IsIntegral k' α := Algebra.IsIntegral.isIntegral α
  let f : Polynomial k' := minpoly k' α
  have hf_mon : f.Monic := minpoly.monic hα_int
  have hf_irr : Irreducible f := minpoly.irreducible hα_int
  have hf_sep : f.Separable := (Algebra.IsSeparable.isSeparable k' α)
  have hf_deg : f.natDegree = Module.finrank k' L := by
    rw [← IntermediateField.adjoin.finrank hα_int, hα_prim, IntermediateField.finrank_top']
  let fK : Polynomial K := f.map ι
  have hfK_mon : fK.Monic := hf_mon.map ι
  have hfK_sep : fK.Separable := hf_sep.map
  have hfK_deg : fK.natDegree = f.natDegree := Polynomial.natDegree_map_eq_of_injective hι_inj f
  -- Show fK is irreducible over K using relative algebraic closure of k in K
  have hfK_irr : Irreducible fK := by
    rw [irreducible_iff]
    refine ⟨?_, ?_⟩
    · intro hunit
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
      rw [hfK_deg, hf_deg] at hdeg0
      have hpos : 0 < Module.finrank k' L := Module.finrank_pos
      omega
    · intro u v huv
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hu_nu, hv_nu⟩
      have hu0 : u ≠ 0 := fun h => by rw [h, zero_mul] at huv; exact hfK_mon.ne_zero huv
      have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at huv; exact hfK_mon.ne_zero huv
      have hu_deg : 1 ≤ u.natDegree := by
        by_contra h0
        have hu_d0 : u.natDegree = 0 := by omega
        have huC : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu_d0
        have hc0 : u.coeff 0 ≠ 0 := by
          intro h; apply hu0; rw [huC, h, map_zero]
        exact hu_nu (by rw [huC]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      have hv_deg : 1 ≤ v.natDegree := by
        by_contra h0
        have hv_d0 : v.natDegree = 0 := by omega
        have hvC : v = Polynomial.C (v.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hv_d0
        have hc0 : v.coeff 0 ≠ 0 := by
          intro h; apply hv0; rw [hvC, h, map_zero]
        exact hv_nu (by rw [hvC]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      let u1 : Polynomial K := Polynomial.C u.leadingCoeff⁻¹ * u
      let v1 : Polynomial K := Polynomial.C v.leadingCoeff⁻¹ * v
      have hu1_mon : u1.Monic := by
        rw [show u1 = u * Polynomial.C u.leadingCoeff⁻¹ by dsimp [u1]; ring]
        exact Polynomial.monic_mul_leadingCoeff_inv hu0
      have hv1_mon : v1.Monic := by
        rw [show v1 = v * Polynomial.C v.leadingCoeff⁻¹ by dsimp [v1]; ring]
        exact Polynomial.monic_mul_leadingCoeff_inv hv0
      have huv_lc : u.leadingCoeff * v.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← huv, hfK_mon.leadingCoeff]
      have hfK_eq : fK = u1 * v1 := by
        have hlc : u.leadingCoeff⁻¹ * v.leadingCoeff⁻¹ = 1 := by
          rw [← mul_inv, huv_lc, inv_one]
        calc fK = u * v := huv
          _ = Polynomial.C (u.leadingCoeff⁻¹ * v.leadingCoeff⁻¹) * (u * v) := by
                rw [hlc, map_one, one_mul]
          _ = (Polynomial.C u.leadingCoeff⁻¹ * u) * (Polynomial.C v.leadingCoeff⁻¹ * v) := by
                rw [map_mul]; ring
      -- Every coefficient of u1 and v1 is algebraic over k₀, hence in k = range ι
      have hfactor_in_range : ∀ w : Polynomial K, w.Monic → w ∣ fK →
          ∃ w0 : Polynomial k', w0.map ι = w := by
        intro w hw_mon hwdvd
        let Ω := AlgebraicClosure K
        let : Algebra k' Ω := RingHom.toAlgebra ((algebraMap K Ω).comp ι)
        have hΩ_splits : (w.map (algebraMap K Ω)).Splits := IsAlgClosed.splits _
        have hprod := hΩ_splits.eq_prod_roots_of_monic (hw_mon.map (algebraMap K Ω))
        have hroots_int : ∀ r ∈ (w.map (algebraMap K Ω)).roots, IsIntegral k' r := by
          intro r hr
          have hr_w : (w.map (algebraMap K Ω)).eval r = 0 :=
            (Polynomial.mem_roots (hw_mon.map (algebraMap K Ω)).ne_zero).mp hr
          obtain ⟨q, hq⟩ := hwdvd
          have hr_fK : (fK.map (algebraMap K Ω)).eval r = 0 := by
            rw [hq, Polynomial.map_mul, Polynomial.eval_mul, hr_w, zero_mul]
          refine ⟨f, hf_mon, ?_⟩
          rw [← Polynomial.eval_map]
          change (f.map ((algebraMap K Ω).comp ι)).eval r = 0
          rw [← Polynomial.map_map]
          exact hr_fK
        have hcoeff_mem : ∀ n : ℕ, w.coeff n ∈ k := by
          intro n
          have hintΩ : IsIntegral k' (algebraMap K Ω (w.coeff n)) := by
            have := poly_coeffs_integral_of_prod_roots (w.map (algebraMap K Ω)).roots hroots_int n
            rw [← hprod, Polynomial.coeff_map] at this
            exact this
          obtain ⟨g, hg_mon, hg_eval⟩ := hintΩ
          have hg_K : Polynomial.aeval (w.coeff n) (g.map e.toRingHom) = 0 := by
            have h2 : (algebraMap K Ω) ((g.map ι).eval (w.coeff n)) = 0 := by
              rw [Polynomial.eval_map, Polynomial.hom_eval₂]
              exact hg_eval
            have h3 : (g.map ι).eval (w.coeff n) = 0 :=
              (map_eq_zero_iff (algebraMap K Ω) (algebraMap K Ω).injective).mp h2
            rw [Polynomial.aeval_def, ← Polynomial.eval_map]
            change ((g.map e.toRingHom).map k.subtype).eval (w.coeff n) = 0
            rw [Polynomial.map_map]
            exact h3
          have hw_int_k : IsIntegral k (w.coeff n) := ⟨g.map e.toRingHom, hg_mon.map _, hg_K⟩
          have hk0_le_k : k₀ ≤ k := fun x hx => isAlgebraic_algebraMap (⟨x, hx⟩ : k₀)
          let _ : Algebra k₀ k := RingHom.toAlgebra (Subfield.inclusion hk0_le_k)
          have _ : IsScalarTower k₀ k K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
          have : Algebra.IsAlgebraic k₀ k := by
            refine ⟨fun y => ?_⟩
            obtain ⟨p0, hp0_ne, hp0_eval⟩ := y.property
            refine ⟨p0, hp0_ne, ?_⟩
            apply Subtype.ext
            change (k.subtype : k →+* K) (Polynomial.aeval y p0) = 0
            rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
            have hcomp : k.subtype.comp (algebraMap k₀ k) = algebraMap k₀ K :=
              RingHom.ext fun _ => rfl
            rw [hcomp]
            exact hp0_eval
          exact hw_int_k.isAlgebraic.restrictScalars k₀
        -- Build w0 : Polynomial k' by lifting each coefficient via e.symm
        let w0 : Polynomial k' :=
          ∑ n ∈ w.support, Polynomial.monomial n (e.symm ⟨w.coeff n, hcoeff_mem n⟩)
        refine ⟨w0, ?_⟩
        ext n
        rw [Polynomial.coeff_map]
        simp only [w0, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
          Finset.sum_ite_eq', Polynomial.mem_support_iff]
        split_ifs with hne
        · change (k.subtype (e (e.symm ⟨w.coeff n, hcoeff_mem n⟩))) = w.coeff n
          rw [e.apply_symm_apply]; rfl
        · rw [map_zero]
          exact (Polynomial.notMem_support_iff.mp hne).symm
      obtain ⟨u0, hu0_map⟩ := hfactor_in_range u1 hu1_mon ⟨v1, hfK_eq⟩
      obtain ⟨v0, hv0_map⟩ := hfactor_in_range v1 hv1_mon ⟨u1, by rw [mul_comm, hfK_eq]⟩
      have hf_fac : f = u0 * v0 := by
        apply Polynomial.map_injective ι hι_inj
        rw [Polynomial.map_mul, hu0_map, hv0_map]
        exact hfK_eq
      have hu0_deg : u0.natDegree = u.natDegree := by
        rw [← Polynomial.natDegree_map_eq_of_injective hι_inj u0, hu0_map]
        exact Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hu0))
      have hv0_deg : v0.natDegree = v.natDegree := by
        rw [← Polynomial.natDegree_map_eq_of_injective hι_inj v0, hv0_map]
        exact Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hv0))
      rcases hf_irr.isUnit_or_isUnit hf_fac with hu0_u | hv0_u
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu0_u; omega
      · have := Polynomial.natDegree_eq_zero_of_isUnit hv0_u; omega
  -- Now form the splitting field E of fK over K (which lives in Type u!)
  let E := fK.SplittingField
  have : IsGalois K E := IsGalois.of_separable_splitting_field hfK_sep
  have hsplits : (fK.map (algebraMap K E)).Splits := Polynomial.SplittingField.splits fK
  have hdeg_pos : 0 < fK.natDegree := by
    rw [hfK_deg, hf_deg]; exact Module.finrank_pos
  have hdeg_ne0 : (fK.map (algebraMap K E)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hfK_mon.ne_zero),
        Polynomial.natDegree_map_eq_of_injective (algebraMap K E).injective fK]
    exact_mod_cast (show fK.natDegree ≠ 0 by omega)
  obtain ⟨β, hβ_root⟩ := hsplits.exists_eval_eq_zero hdeg_ne0
  have hβ_aeval : Polynomial.aeval β fK = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hβ_root
  have hβ_min : minpoly K β = fK := (minpoly.eq_of_irreducible_of_monic hfK_irr hβ_aeval hfK_mon).symm
  have hβ_int : IsIntegral K β := ⟨fK, hfK_mon, hβ_aeval⟩
  have hdvd : Module.finrank k' L ∣ Module.finrank K E := by
    have hmul := Module.finrank_mul_finrank K (IntermediateField.adjoin K ({β} : Set E)) E
    rw [IntermediateField.adjoin.finrank hβ_int, hβ_min, hfK_deg, hf_deg] at hmul
    exact ⟨_, hmul.symm⟩
  intro hp_dvd
  exact hGal E (dvd_trans hp_dvd hdvd)

private lemma nonsingular_system_infinite_typeU (h1 : H1) (h2 : H2) (h3 : H3)
    {K : Type u} [Field K] {p : ℕ} (hp : p.Prime) (hGal : PrimeToAbsoluteGaloisGroup K p)
    (m : ℕ) (g : Fin m → MvPolynomial (Fin (m + 1)) K) (a : Fin (m + 1) → K)
    (ha : ∀ j, MvPolynomial.eval a (g j) = 0)
    (hjac : (Matrix.of fun i j : Fin m =>
      MvPolynomial.eval a (MvPolynomial.pderiv i.castSucc (g j))).det ≠ 0) :
    Set.Infinite {b : Fin (m + 1) → K | ∀ j, MvPolynomial.eval b (g j) = 0} := by
  classical
  -- Collect all finitely many coefficients of g and coordinates of a into S
  let S : Set K := Set.range a ∪ ⋃ j : Fin m, (g j).support.image (fun d => (g j).coeff d)
  have hS_cnt : S.Countable := by
    refine (Set.countable_range a).union (Set.countable_iUnion fun j => ?_)
    exact (Finset.finite_toSet _).countable
  let k₀ : Subfield K := Subfield.closure S
  have : Countable k₀ := countable_subfield_closure hS_cnt
  let k : Subfield K := relativeAlgClosure k₀
  have : Countable k := countable_relativeAlgClosure k₀
  obtain ⟨fNat, hfNat⟩ := exists_injective_nat k
  let k' : Type := Set.range fNat
  let eqk : k ≃ k' := Equiv.ofInjective fNat hfNat
  let : Field k' := eqk.symm.field
  let eRing : k' ≃+* k := eqk.symm.ringEquiv
  let ι : k' →+* K := k.subtype.comp eRing.toRingHom
  have hι_inj : Function.Injective ι := k.subtype.injective.comp eRing.injective
  have hS_le_k : S ⊆ k := by
    intro x hx
    have hx0 : x ∈ k₀ := Subfield.subset_closure hx
    exact isAlgebraic_algebraMap (⟨x, hx0⟩ : k₀)
  have hGal' : PrimeToAbsoluteGaloisGroup k' p :=
    primeToAbsoluteGaloisGroup_of_relAlgClosed k₀ eRing hGal
  -- Lift a and g to k'
  let a' : Fin (m + 1) → k' := fun i =>
    eRing.symm ⟨a i, hS_le_k (Or.inl ⟨i, rfl⟩)⟩
  have ha'_eq : ∀ i, ι (a' i) = a i := by
    intro i
    change (k.subtype (eRing (eRing.symm ⟨a i, _⟩))) = a i
    rw [eRing.apply_symm_apply]; rfl
  let g' : Fin m → MvPolynomial (Fin (m + 1)) k' := fun j =>
    ∑ d ∈ (g j).support.attach,
      MvPolynomial.monomial d.1
        (eRing.symm ⟨(g j).coeff d.1,
          hS_le_k (Or.inr (Set.mem_iUnion.mpr ⟨j, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ d.2)⟩))⟩)
  have hg'_map : ∀ j, MvPolynomial.map ι (g' j) = g j := by
    intro j
    ext d
    simp only [g', map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ (g j).support
    · rw [Finset.sum_eq_single ⟨d, hd⟩]
      · rw [if_pos rfl]
        change k.subtype (eRing (eRing.symm _)) = (g j).coeff d
        rw [eRing.apply_symm_apply]; rfl
      · intro b _ hne
        rw [if_neg (fun h => hne (Subtype.ext h))]
      · intro hnot; exact absurd (Finset.mem_attach _ ⟨d, hd⟩) hnot
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.notMem_support_iff.mp hd).symm
      · intro b _
        rw [if_neg (fun h : b.1 = d => hd (h ▸ b.2))]
  have heval_map_eq : ∀ (v : Fin (m + 1) → k') (q : MvPolynomial (Fin (m + 1)) k'),
      MvPolynomial.eval (ι ∘ v) (MvPolynomial.map ι q) = ι (MvPolynomial.eval v q) := by
    intro v q
    rw [MvPolynomial.eval_map]
    change MvPolynomial.eval₂ ι (ι ∘ v) q = ι (MvPolynomial.eval₂ (RingHom.id k') v q)
    rw [MvPolynomial.hom_eval₂]
    rfl
  have ha' : ∀ j, MvPolynomial.eval a' (g' j) = 0 := by
    intro j
    apply hι_inj
    rw [map_zero, ← heval_map_eq, hg'_map]
    have hfun : ι ∘ a' = a := funext ha'_eq
    rw [hfun]
    exact ha j
  have hjac' : (Matrix.of fun i j : Fin m =>
      MvPolynomial.eval a' (MvPolynomial.pderiv i.castSucc (g' j))).det ≠ 0 := by
    intro hdet0
    apply hjac
    have hmap : ι (Matrix.of fun i j : Fin m =>
        MvPolynomial.eval a' (MvPolynomial.pderiv i.castSucc (g' j))).det = 0 := by
      rw [hdet0, map_zero]
    rw [RingHom.map_det] at hmap
    convert hmap using 2
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    have hpderiv_map : MvPolynomial.map ι (MvPolynomial.pderiv i.castSucc (g' j)) =
        MvPolynomial.pderiv i.castSucc (g j) := by
      rw [← hg'_map j]
      exact (MvPolynomial.pderiv_map).symm
    have hfun : ι ∘ a' = a := funext ha'_eq
    rw [← heval_map_eq, hpderiv_map, hfun]
  have hinf' := nonsingular_system_infinite_type0 h1 h2 h3 k' p hp hGal' m g' a' ha' hjac'
  let push : (Fin (m + 1) → k') → (Fin (m + 1) → K) := fun b' i => ι (b' i)
  have hpush_inj : Function.Injective push := fun b1 b2 h =>
    funext fun i => hι_inj (congrFun h i)
  have hpush_sub : push '' {b' : Fin (m + 1) → k' | ∀ j, MvPolynomial.eval b' (g' j) = 0} ⊆
      {b : Fin (m + 1) → K | ∀ j, MvPolynomial.eval b (g j) = 0} := by
    rintro _ ⟨b', hb', rfl⟩ j
    rw [← hg'_map j]
    change MvPolynomial.eval (ι ∘ b') (MvPolynomial.map ι (g' j)) = 0
    rw [heval_map_eq, hb' j, map_zero]
  exact (hinf'.image hpush_inj.injOn).mono hpush_sub

/-!  Part 5: Scheme -> StandardSmooth -> Slicing -> `Infinite (RationalPoints f)` -/

private lemma pderiv_freeze {K : Type*} [CommRing K] {n m : ℕ} (hmn : m < n)
    (a : Fin n → K) (i : Fin m) (q : MvPolynomial (Fin n) K) :
    let freeze : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin (m + 1)) K :=
      MvPolynomial.aeval fun k : Fin n =>
        if hk : k.1 < m + 1 then MvPolynomial.X ⟨k.1, hk⟩ else MvPolynomial.C (a k)
    MvPolynomial.pderiv i.castSucc (freeze q) =
      freeze (MvPolynomial.pderiv ⟨i.1, by omega⟩ q) := by
  intro freeze
  induction q using MvPolynomial.induction_on with
  | C c => simp [freeze]
  | add p1 p2 ih1 ih2 => simp only [map_add, ih1, ih2]
  | mul_X p k ih =>
    simp only [map_mul, MvPolynomial.pderiv_mul, ih]
    have hXk : MvPolynomial.pderiv i.castSucc (freeze (MvPolynomial.X k)) =
        freeze (MvPolynomial.pderiv ⟨i.1, by omega⟩ (MvPolynomial.X k)) := by
      simp only [freeze, MvPolynomial.aeval_X]
      split_ifs with hk
      · by_cases hik : k.1 = i.1
        · have h1 : (⟨k.1, hk⟩ : Fin (m + 1)) = i.castSucc := Fin.ext hik
          have h2 : k = (⟨i.1, by omega⟩ : Fin n) := Fin.ext hik
          rw [h1, h2, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X,
              Pi.single_eq_same, Pi.single_eq_same, map_one]
        · have h1 : (⟨k.1, hk⟩ : Fin (m + 1)) ≠ i.castSucc := fun heq => hik (congrArg Fin.val heq)
          have h2 : k ≠ (⟨i.1, by omega⟩ : Fin n) := fun heq => hik (congrArg Fin.val heq)
          rw [MvPolynomial.pderiv_X, MvPolynomial.pderiv_X,
              Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, map_zero]
      · have hi : i.1 < m := i.2
        have h2 : k ≠ (⟨i.1, by omega⟩ : Fin n) := fun heq => hk (by
          have hv : k.1 = i.1 := congrArg Fin.val heq
          omega)
        rw [MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_eq_of_ne h2, map_zero]
    rw [hXk, map_add, map_mul, map_mul]

private lemma isLarge_of_system_infinite {K : Type u} [Field K]
    (hsys : ∀ (m : ℕ) (g : Fin m → MvPolynomial (Fin (m + 1)) K) (a : Fin (m + 1) → K),
      (∀ j, MvPolynomial.eval a (g j) = 0) →
      (Matrix.of fun i j : Fin m =>
        MvPolynomial.eval a (MvPolynomial.pderiv i.castSucc (g j))).det ≠ 0 →
      Set.Infinite {b : Fin (m + 1) → K | ∀ j, MvPolynomial.eval b (g j) = 0}) :
    IsLarge K := by
  intro C f hSm hQC hSep hGI hdim ⟨x₀⟩
  -- Unique point of Spec K
  have : Subsingleton (Spec (CommRingCat.of K)) := by
    change Subsingleton (PrimeSpectrum K)
    infer_instance
  let specPt : Spec (CommRingCat.of K) := ⟨⊥, Ideal.isPrime_bot⟩
  let pt : C := x₀.val.base specPt
  -- Extract standard smooth affine open V containing pt
  obtain ⟨U, hU, V, hV, hptV, eUV, hstd⟩ := Smooth.exists_isStandardSmooth f pt
  have hU_top : U = ⊤ := by
    ext z
    exact ⟨fun _ => trivial, fun _ => by
      have hfz : f.base pt ∈ U := eUV hptV
      rwa [Subsingleton.elim z (f.base pt)]⟩
  subst hU_top
  -- Equip S := Γ(C, V) with K-algebra structure and Algebra.IsStandardSmooth K S
  let S := Γ(C, V)
  let isoK : CommRingCat.of K ≅ Γ(Spec (CommRingCat.of K), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).symm
  let structHom : K →+* S := (isoK.hom ≫ f.appLE ⊤ V eUV).hom
  let : Algebra K S := RingHom.toAlgebra structHom
  have hstdK : Algebra.IsStandardSmooth K S := by
    rw [← RingHom.IsStandardSmooth]
    change (isoK.hom ≫ f.appLE ⊤ V eUV).hom.IsStandardSmooth
    have hcomp1 : isoK.hom.hom.IsStandardSmooth := by
      let : Algebra K Γ(Spec (CommRingCat.of K), ⊤) := RingHom.toAlgebra isoK.hom.hom
      have : Algebra.IsStandardSmoothOfRelativeDimension 0 K Γ(Spec (CommRingCat.of K), ⊤) :=
        Algebra.IsStandardSmoothOfRelativeDimension.of_algebraMap_bijective
          isoK.commRingCatIsoToRingEquiv.bijective
      exact this.isStandardSmooth
    exact RingHom.IsStandardSmooth.comp hstd hcomp1
  -- Lift x₀ : Spec K ⟶ C to V.toScheme and obtain K-algebra section φ₀ : S →ₐ[K] K
  have hrange_x₀ : Set.range x₀.val ⊆ Set.range V.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z specPt, Scheme.Opens.range_ι]
    exact hptV
  let x₀V : Spec (CommRingCat.of K) ⟶ V.toScheme := IsOpenImmersion.lift V.ι x₀.val hrange_x₀
  have hx₀V_fac : x₀V ≫ V.ι = x₀.val := IsOpenImmersion.lift_fac V.ι x₀.val hrange_x₀
  let x₀Spec : Spec (CommRingCat.of K) ⟶ Spec S := x₀V ≫ hV.isoSpec.hom
  let φ₀Hom : S ⟶ CommRingCat.of K := Spec.homEquiv x₀Spec
  have hV_comp_f : hV.isoSpec.inv ≫ V.ι ≫ f = Spec.map (CommRingCat.ofHom structHom) := by
    have h1 := IsAffineOpen.SpecMap_appLE_fromSpec f hU hV eUV
    have h2 : hU.fromSpec = Spec.map isoK.hom := by
      have htop : hU.fromSpec = (Spec (CommRingCat.of K)).isoSpec.inv := IsAffineOpen.fromSpec_top
      rw [htop, Scheme.isoSpec_Spec_inv]
      rfl
    have h3 : CommRingCat.ofHom structHom = isoK.hom ≫ f.appLE ⊤ V eUV := rfl
    rw [h3, Spec.map_comp, ← h2, h1]
    rfl
  have hφ₀_id : φ₀Hom.hom.comp structHom = RingHom.id K := by
    have hsec : x₀Spec ≫ Spec.map (CommRingCat.ofHom structHom) = 𝟙 (Spec (CommRingCat.of K)) := by
      dsimp only [x₀Spec]
      rw [Category.assoc, ← hV_comp_f, Iso.hom_inv_id_assoc, ← Category.assoc, hx₀V_fac, x₀.property]
    have h1 : Spec.map (CommRingCat.ofHom structHom ≫ φ₀Hom) = Spec.map (𝟙 (CommRingCat.of K)) := by
      rw [Spec.map_comp, Spec.map_id]
      simpa [φ₀Hom, Spec.homEquiv] using hsec
    have h2 := Spec.map_injective h1
    exact congrArg CommRingCat.Hom.hom h2
  let φ₀ : S →ₐ[K] K :=
    { toRingHom := φ₀Hom.hom
      commutes' := fun r => DFunLike.congr_fun hφ₀_id r }
  -- Unpack SubmersivePresentation K S (Fin n) (Fin m)
  obtain ⟨ι0, σ0, hσ0, hι0, ⟨P0⟩⟩ := hstdK.out
  let _ := Fintype.ofFinite ι0
  let _ := Fintype.ofFinite σ0
  let n : ℕ := Fintype.card ι0
  let m : ℕ := Fintype.card σ0
  let P1 : Algebra.SubmersivePresentation K S (Fin n) (Fin m) :=
    P0.reindex (Fintype.equivFin ι0).symm (Fintype.equivFin σ0).symm
  have hm_le_n : m ≤ n := by
    have := P1.card_relations_le_card_vars_of_isFinite
    simpa [Nat.card_fin] using this
  -- Prove m < n (ruling out relative dimension 0 via IsArtinianRing S vs two primes in V)
  have hm_lt_n : m < n := by
    by_contra hnot
    have hmn : m = n := by omega
    have hdim0 : P1.dimension = 0 := by
      simp [Algebra.Presentation.dimension, hmn]
    have : Algebra.IsStandardSmoothOfRelativeDimension 0 K S :=
      P1.isStandardSmoothOfRelativeDimension hdim0
    have : Algebra.Etale K S :=
      Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mpr inferInstance
    have : Module.Finite K S := Algebra.FormallyUnramified.finite_of_free K S
    have : IsArtinianRing S := isArtinian_of_tower K inferInstance
    -- Meanwhile V contains both closed point pt and generic point η of C, with η ≠ pt
    have : IsIntegral (Spec (CommRingCat.of K)) := inferInstance
    have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton f
    have : IrreducibleSpace C := inferInstance
    have : IsClosedImmersion x₀.val :=
      isClosedImmersion_of_comp_eq_id f x₀.val x₀.property
    have hpt_closed : IsClosed ({pt} : Set C) := by
      have hrange : Set.range x₀.val.base = {pt} := by
        ext z
        constructor
        · rintro ⟨w, rfl⟩; simp [pt, Subsingleton.elim w specPt]
        · rintro rfl; exact ⟨specPt, rfl⟩
      rw [← hrange]
      exact x₀.val.isClosedEmbedding.isClosed_range
    let η : C := genericPoint C
    have hηV : η ∈ V := by
      by_contra hnotV
      have hcl : closure ({η} : Set C) ⊆ (V : Set C)ᶜ :=
        closure_minimal (Set.singleton_subset_iff.mpr hnotV) V.isOpen.isClosed_compl
      rw [genericPoint_spec C] at hcl
      exact hcl (Set.mem_univ pt) hptV
    have hη_ne_pt : η ≠ pt := by
      intro heq
      have hsub : Subsingleton C := by
        refine ⟨fun z1 z2 => ?_⟩
        have hz1 : z1 ∈ closure ({η} : Set C) := by rw [genericPoint_spec C]; trivial
        have hz2 : z2 ∈ closure ({η} : Set C) := by rw [genericPoint_spec C]; trivial
        rw [heq, hpt_closed.closure_eq] at hz1 hz2
        rw [Set.mem_singleton_iff.mp hz1, Set.mem_singleton_iff.mp hz2]
      have hdim0' : topologicalKrullDim C ≤ 0 := topologicalKrullDim_zero_of_discreteTopology C
      rw [hdim] at hdim0'
      exact absurd hdim0' (by decide)
    -- Map ⟨η, hηV⟩ and ⟨pt, hptV⟩ to PrimeSpectrum S via hV.isoSpec.hom
    let pη : PrimeSpectrum S := hV.isoSpec.hom.base ⟨η, hηV⟩
    let ppt : PrimeSpectrum S := hV.isoSpec.hom.base ⟨pt, hptV⟩
    have hp_ne : pη ≠ ppt := by
      intro heq
      have h1 := hV.isoSpec.hom.homeomorph.injective heq
      exact hη_ne_pt (congrArg Subtype.val h1)
    have hp_le : pη ≤ ppt := by
      rw [PrimeSpectrum.le_iff_specializes]
      have hspV : Specializes (⟨η, hηV⟩ : V) ⟨pt, hptV⟩ := by
        rw [specializes_iff_mem_closure]
        have hpt_cl : pt ∈ closure ({η} : Set C) := by rw [genericPoint_spec C]; trivial
        have hind : Topology.IsInducing (Subtype.val : V → C) := Topology.IsInducing.subtypeVal
        rw [hind.closure_eq_preimage_closure_image]
        simpa using hpt_cl
      exact hspV.map hV.isoSpec.hom.base.hom.continuous
    have hpη_max : pη.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime pη.asIdeal
    have hp_eq : pη.asIdeal = ppt.asIdeal := hpη_max.eq_of_le ppt.isPrime.ne_top hp_le
    exact hp_ne (PrimeSpectrum.ext hp_eq)
  -- Permute Fin n so P.map j = Fin.castLE hm_le_n j (i.e. ePerm (Fin.castLE hm_le_n j) = P1.map j)
  have hex_perm : ∃ e : Fin n ≃ Fin n, ∀ j : Fin m, e (Fin.castLE hm_le_n j) = P1.map j := by
    classical
    let pT : Fin n → Prop := fun x => x ∈ Set.range (Fin.castLE hm_le_n)
    let pF : Fin n → Prop := fun x => x ∈ Set.range P1.map
    let eImg : {x : Fin n // pT x} ≃ {x : Fin n // pF x} :=
      (Equiv.ofInjective (Fin.castLE hm_le_n) (Fin.castLE_injective hm_le_n)).symm.trans
        (Equiv.ofInjective P1.map P1.map_inj)
    have hcard_img : Fintype.card {x : Fin n // pT x} = Fintype.card {x : Fin n // pF x} :=
      Fintype.card_congr eImg
    have hcard_comp : Fintype.card {x : Fin n // ¬ pT x} = Fintype.card {x : Fin n // ¬ pF x} := by
      have h1 := Fintype.card_congr (Equiv.sumCompl pT)
      have h2 := Fintype.card_congr (Equiv.sumCompl pF)
      simp only [Fintype.card_sum] at h1 h2
      omega
    let eComp : {x : Fin n // ¬ pT x} ≃ {x : Fin n // ¬ pF x} := Fintype.equivOfCardEq hcard_comp
    let e : Fin n ≃ Fin n :=
      (Equiv.sumCompl pT).symm.trans ((Equiv.sumCongr eImg eComp).trans (Equiv.sumCompl pF))
    refine ⟨e, fun j => ?_⟩
    have hjT : pT (Fin.castLE hm_le_n j) := ⟨j, rfl⟩
    have h1 : (Equiv.sumCompl pT).symm (Fin.castLE hm_le_n j) =
        Sum.inl ⟨Fin.castLE hm_le_n j, hjT⟩ := by
      apply (Equiv.sumCompl pT).injective; simp
    simp only [e, Equiv.trans_apply, h1, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    change (Equiv.ofInjective P1.map P1.map_inj
      ((Equiv.ofInjective (Fin.castLE hm_le_n) (Fin.castLE_injective hm_le_n)).symm
        ⟨Fin.castLE hm_le_n j, hjT⟩)).1 = P1.map j
    have h2 : (Equiv.ofInjective (Fin.castLE hm_le_n) (Fin.castLE_injective hm_le_n)).symm
        ⟨Fin.castLE hm_le_n j, hjT⟩ = j :=
      Equiv.ofInjective_symm_apply _ _
    rw [h2]
    rfl
  obtain ⟨ePerm, hePerm⟩ := hex_perm
  let P : Algebra.SubmersivePresentation K S (Fin n) (Fin m) := P1.reindex ePerm (Equiv.refl _)
  have hP_map : ∀ j : Fin m, P.map j = Fin.castLE hm_le_n j := by
    intro j
    apply ePerm.injective
    rw [hePerm j]
    exact ePerm.apply_symm_apply (P1.map j)
  -- Define a : Fin n -> K and freeze variables >= m + 1
  let a : Fin n → K := fun i => φ₀ (P.val i)
  let freeze : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin (m + 1)) K :=
    MvPolynomial.aeval fun k : Fin n =>
      if hk : k.1 < m + 1 then MvPolynomial.X ⟨k.1, hk⟩ else MvPolynomial.C (a k)
  let a₀ : Fin (m + 1) → K := fun i => a ⟨i.1, by omega⟩
  let g : Fin m → MvPolynomial (Fin (m + 1)) K := fun j => freeze (P.relation j)
  have heval_freeze : ∀ q : MvPolynomial (Fin n) K,
      MvPolynomial.eval a₀ (freeze q) = MvPolynomial.eval a q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [freeze]
    | add p1 p2 ih1 ih2 => simp [ih1, ih2]
    | mul_X p k ih =>
      simp only [map_mul, ih, freeze, MvPolynomial.aeval_X]
      congr 1
      split_ifs with hk
      · simp [MvPolynomial.eval_X, a₀]
      · simp [MvPolynomial.eval_C]
  have ha₀ : ∀ j : Fin m, MvPolynomial.eval a₀ (g j) = 0 := by
    intro j
    rw [heval_freeze]
    have h1 : MvPolynomial.eval a (P.relation j) = φ₀ (MvPolynomial.aeval P.val (P.relation j)) := by
      have : (MvPolynomial.aeval a : MvPolynomial (Fin n) K →ₐ[K] K) =
          φ₀.comp (MvPolynomial.aeval P.val) := by
        ext i; simp [a]
      exact DFunLike.congr_fun this (P.relation j)
    rw [h1, P.aeval_val_relation, map_zero]
  have hjac : (Matrix.of fun i j : Fin m =>
      MvPolynomial.eval a₀ (MvPolynomial.pderiv i.castSucc (g j))).det ≠ 0 := by
    have hmat : (Matrix.of fun i j : Fin m =>
        MvPolynomial.eval a₀ (MvPolynomial.pderiv i.castSucc (g j))) =
        (MvPolynomial.eval a).mapMatrix P.jacobiMatrix := by
      ext i j
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, P.jacobiMatrix_apply, g, hP_map]
      rw [pderiv_freeze hm_lt_n a i (P.relation j), heval_freeze]
      rfl
    rw [hmat, ← RingHom.map_det]
    have hdet_eq : MvPolynomial.eval a P.jacobiMatrix.det = φ₀ P.jacobian := by
      rw [P.jacobian_eq_jacobiMatrix_det]
      have : (MvPolynomial.aeval a : MvPolynomial (Fin n) K →ₐ[K] K) =
          φ₀.comp (MvPolynomial.aeval P.val) := by
        ext i; simp [a]
      exact DFunLike.congr_fun this P.jacobiMatrix.det
    rw [hdet_eq]
    exact (P.jacobian_isUnit.map φ₀).ne_zero
  -- Apply our Type-u non-singular system theorem to get infinitely many b₀ : Fin (m + 1) -> K
  have hinf_sol := hsys m g a₀ ha₀ hjac
  -- Map each solution b₀ to a RationalPoint of f, injectively
  let pad : (Fin (m + 1) → K) → (Fin n → K) := fun b₀ k =>
    if hk : k.1 < m + 1 then b₀ ⟨k.1, hk⟩ else a k
  have heval_pad : ∀ (b₀ : Fin (m + 1) → K) (q : MvPolynomial (Fin n) K),
      MvPolynomial.eval b₀ (freeze q) = MvPolynomial.eval (pad b₀) q := by
    intro b₀ q
    induction q using MvPolynomial.induction_on with
    | C c => simp [freeze]
    | add p1 p2 ih1 ih2 => simp [ih1, ih2]
    | mul_X p k ih =>
      simp only [map_mul, ih, freeze, MvPolynomial.aeval_X]
      congr 1
      split_ifs with hk
      · simp only [MvPolynomial.eval_X, pad, dif_pos hk]
      · simp only [MvPolynomial.eval_C, MvPolynomial.eval_X, pad, dif_neg hk]
  let solSet := {b₀ : Fin (m + 1) → K | ∀ j, MvPolynomial.eval b₀ (g j) = 0}
  let mkAlgHom : solSet → (S →ₐ[K] K) := fun ⟨b₀, hb₀⟩ =>
    let ev : MvPolynomial (Fin n) K →ₐ[K] K := MvPolynomial.aeval (pad b₀)
    have hker : P.ker ≤ RingHom.ker ev.toRingHom := by
      rw [← P.span_range_relation_eq_ker, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      change MvPolynomial.eval (pad b₀) (P.relation j) = 0
      rw [← heval_pad b₀ (P.relation j)]
      exact hb₀ j
    (Ideal.Quotient.liftₐ P.ker ev hker).comp (P.quotientEquiv.restrictScalars K).symm.toAlgHom
  have hmk_val : ∀ (b : solSet) (i : Fin n), mkAlgHom b (P.val i) = pad b.1 i := by
    intro ⟨b₀, hb₀⟩ i
    have hq : ((P.quotientEquiv.restrictScalars K).symm : S →ₐ[K] P.Quotient) (P.val i) =
        Ideal.Quotient.mk P.ker (MvPolynomial.X i) := by
      apply (P.quotientEquiv.restrictScalars K).injective
      change P.quotientEquiv (P.quotientEquiv.symm (P.val i)) =
        P.quotientEquiv (Ideal.Quotient.mk P.ker (MvPolynomial.X i))
      rw [AlgEquiv.apply_symm_apply, P.quotientEquiv_mk, P.algebraMap_apply, MvPolynomial.aeval_X]
    dsimp only [mkAlgHom]
    rw [AlgHom.comp_apply, hq]
    exact MvPolynomial.aeval_X (pad b₀) i
  let mkPt : solSet → RationalPoints f := fun b =>
    let ψ : S ⟶ CommRingCat.of K := CommRingCat.ofHom (mkAlgHom b).toRingHom
    ⟨Spec.map ψ ≫ hV.isoSpec.inv ≫ V.ι, by
      rw [Category.assoc, Category.assoc, hV_comp_f, ← Spec.map_comp]
      have hid : CommRingCat.ofHom structHom ≫ ψ = 𝟙 (CommRingCat.of K) := by
        ext r
        exact (mkAlgHom b).commutes r
      rw [hid, Spec.map_id]⟩
  have hmkPt_inj : Function.Injective mkPt := by
    intro b1 b2 heq
    have h1 : Spec.map (CommRingCat.ofHom (mkAlgHom b1).toRingHom) ≫ hV.isoSpec.inv ≫ V.ι =
        Spec.map (CommRingCat.ofHom (mkAlgHom b2).toRingHom) ≫ hV.isoSpec.inv ≫ V.ι :=
      congrArg Subtype.val heq
    have h2 : Spec.map (CommRingCat.ofHom (mkAlgHom b1).toRingHom) ≫ hV.isoSpec.inv =
        Spec.map (CommRingCat.ofHom (mkAlgHom b2).toRingHom) ≫ hV.isoSpec.inv :=
      (cancel_mono V.ι).mp h1
    have h3 : Spec.map (CommRingCat.ofHom (mkAlgHom b1).toRingHom) =
        Spec.map (CommRingCat.ofHom (mkAlgHom b2).toRingHom) :=
      (cancel_mono hV.isoSpec.inv).mp h2
    have h4 := Spec.map_injective h3
    apply Subtype.ext
    funext i
    have h5 : mkAlgHom b1 (P.val ⟨i.1, by omega⟩) = mkAlgHom b2 (P.val ⟨i.1, by omega⟩) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h4) (P.val ⟨i.1, by omega⟩)
    rw [hmk_val b1, hmk_val b2] at h5
    simp only [pad, dif_pos i.2] at h5
    exact h5
  have : Infinite solSet := hinf_sol.to_subtype
  exact Infinite.of_injective mkPt hmkPt_inj

end Helpers

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2610_41843.main := by
  intro h1 h2 h3 K _ p hp hGal
  exact isLarge_of_system_infinite fun m g a ha hjac =>
    nonsingular_system_infinite_typeU h1 h2 h3 hp hGal m g a ha hjac

end OMA.R_arxiv_2610_41843_R1
