import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open IsDedekindDomain NumberField Ideal
open scoped MatrixGroups PowerSeries Classical Polynomial Polynomial.Bivariate

def H1 : Prop :=
  ∀ (R Ω : Type) [CommRing R] [IsDomain R] [Algebra.IsAlgebraic ℤ R] [Field Ω] [IsAlgClosed Ω]
    (ι : R →+* Ω), Function.Injective ι → ∀ F : R[X][Y],
    F.Monic → Irreducible (F.map (Polynomial.mapRingHom ι)) →
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q] (ρ : R →+* k)
      (T : Type) [Field T] [Algebra k[X] T] [IsFractionRing k[X] T]
      (E : Type) [Field E] [Algebra T E] [FiniteDimensional T E],
      Module.finrank T E < F.natDegree →
      ∀ z : E, Polynomial.aeval z
        ((F.map (Polynomial.mapRingHom ρ)).map (algebraMap k[X] T)) ≠ 0

def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (l : ℕ) [Fact l.Prime], 3 < l →
  let K := AlgebraicClosure ℚ
  ∀ (X : AddSubgroup (Gamma0 m → ZMod l)) [Finite X] (ι : K →+* ℂ),
  let R := fun (x : X) (F : K⟦X⟧) => ∃ u : ℍ → ℂ,
    AnalyticOnNhd ℂ (fun z => u (ofComplex z)) {z : ℂ | 0 < z.im} ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im → u z ≠ 0) ∧
    (∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
    ‖u (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im)) ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
    HasSum (fun n => PowerSeries.coeff n (PowerSeries.map ι F) *
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ n) (u z ^ l)) ∧
    ∀ (a : Gamma0 m) z, u ((a : SL(2, ℤ)) • z) =
    Complex.exp (2 * Real.pi * Complex.I / l) ^ (x.val a).val * u z
  (∀ x, ∃ F, R x F) →
  ∃ (F : X → K⟦X⟧) (u v : ℤ⟦X⟧) (s : Finset K),
  let U := PowerSeries.map (Int.castRingHom K) u
  let V := PowerSeries.map (Int.castRingHom K) v
  let D := Algebra.adjoin K ({U,V} : Set K⟦X⟧)
  let J := fun f g : K⟦X⟧ => ∃ a b : D, a.val ≠ 0 ∧ f * a.val ^ l = g * b.val ^ l
  PowerSeries.coeff 0 u = 0 ∧ PowerSeries.coeff 1 u = 1 ∧
  (∃ p : K[X][Y], p ≠ 0 ∧ p.aevalAeval U V = 0) ∧
  (∀ x, F x ≠ 0 ∧ ∃ a b : D, b.val ≠ 0 ∧ F x * b.val = a.val) ∧
  (∀ x y, J (F x) (F y) → x = y) ∧
  (∀ x, R x (F x)) ∧ (∀ x i, PowerSeries.coeff i (F x) ∈ Algebra.adjoin ℤ (s : Set K)) ∧
  (∀ x y, J (F (x+y)) (F x * F y)) ∧ ∀ x f, R x f → J (F x) f

def H3 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (I : Type) [Finite I],
  let K := AlgebraicClosure ℚ
  let O : Type := integralClosure ℤ K
  ∀ (F : I → K⟦X⟧) (u v : ℤ⟦X⟧),
  let U := PowerSeries.map (Int.castRingHom K) u
  let V := PowerSeries.map (Int.castRingHom K) v
  let D := Algebra.adjoin K ({U,V} : Set K⟦X⟧)
  let J := fun f g : K⟦X⟧ => ∃ a b : D, a.val ≠ 0 ∧ f * a.val ^ l = g * b.val ^ l
  PowerSeries.coeff 0 u = 0 → PowerSeries.coeff 1 u = 1 →
  (∃ p : K[X][Y], p ≠ 0 ∧ p.aevalAeval U V = 0) →
  (∀ x, F x ≠ 0 ∧ ∃ a b : D, b.val ≠ 0 ∧ F x * b.val = a.val) →
  (∀ x y, J (F x) (F y) → x = y) →
  ∃ (C : I → I → O[X][Y]) (B : ℕ),
    (∀ x y, x ≠ y → (C x y).Monic ∧
      Irreducible ((C x y).map (Polynomial.mapRingHom (algebraMap O K)))) ∧
    ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q]
      (A : ValuationSubring K) (π : A →+* k) (T : I → A⟦X⟧),
      (∀ x, PowerSeries.map A.subtype (T x) = F x) →
      ∃ S : Submonoid k⟦X⟧,
      let P := fun f h : k⟦X⟧ => ∃ a b : S, f * a.val ^ l = h * b.val ^ l
      let W := fun x => PowerSeries.map π (T x)
      0 ∉ S ∧ (∀ x, W x ∈ S) ∧
      (∀ x y, x ≠ y → P (W x) (W y) →
        ∃ (ρ : O →+* k) (E : Type) (_ : Field E) (_ : Algebra (RatFunc k) E)
          (_ : FiniteDimensional (RatFunc k) E) (z : E),
          Module.finrank (RatFunc k) E < (C x y).natDegree ∧ Polynomial.aeval z
            (((C x y).map (Polynomial.mapRingHom ρ)).map (algebraMap k[X] (RatFunc k))) = 0) ∧
      ∀ x f, J (F x) (PowerSeries.map A.subtype f) → PowerSeries.map π f ≠ 0 →
        P (W x) (PowerSeries.map π f)

def H4 : Prop :=
  let K := AlgebraicClosure ℚ
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (j : L →+* K) (s : Finset K),
  ∃ B : ℕ, ∀ (q : ℕ), q.Prime → B < q →
    ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
      (_ : Finite (𝓞 L ⧸ Q)),
    let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
    ∃ (k : Type) (_ : Field k) (_ : CharP k q) (σ : k ≃+* k)
      (A : ValuationSubring K) (π : A →+* k) (ζ : A) (h : K ≃+* K),
      IsPrimitiveRoot ζ q ∧ (∀ t, σ t = t ^ q) ∧ (∀ t : L, h (j t) = j (g t)) ∧
      ∀ t ∈ Algebra.adjoin ℤ (s : Set K), ∃ a b c : A,
        A.subtype a = t ∧ A.subtype b = h t ∧ A.subtype c = h.symm t ∧
        π b = σ (π a) ∧ π c = σ.symm (π a)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro spread comparison specialise coefficients m hm l hl h3 L _ _ _ X _ r K j ι R reps equiv
  let O : Type := integralClosure ℤ K
  have hint : Algebra.IsAlgebraic ℤ O :=
    ⟨fun x => (integralClosure.isIntegral (R := ℤ) (A := K) x).isAlgebraic⟩
  have hi : Function.Injective (algebraMap O K) := fun _ _ e => Subtype.ext e
  obtain ⟨F,u,v,s,h0,h1,hv,hF,hJ,hR,hs,ha,he⟩ := comparison m hm l h3 X ι reps
  obtain ⟨C,B,hC,hB⟩ := specialise l X F u v h0 h1 hv hF hJ
  obtain ⟨D,hD⟩ := coefficients L j s
  have pairs (p : X × X) :
      ∃ N : ℕ, ∀ q : ℕ, N < q → p.1 ≠ p.2 →
        ∀ (k : Type) [Field k] [CharP k q] (ρ : O →+* k)
          (E : Type) [Field E] [Algebra (RatFunc k) E] [FiniteDimensional (RatFunc k) E],
        Module.finrank (RatFunc k) E < (C p.1 p.2).natDegree →
        ∀ z : E, Polynomial.aeval z (((C p.1 p.2).map (Polynomial.mapRingHom ρ)).map
          (algebraMap k[X] (RatFunc k))) ≠ 0 := by
    by_cases h : p.1 = p.2
    · exact ⟨0, fun _ _ hn => (hn h).elim⟩
    obtain ⟨hmn,hir⟩ := hC _ _ h
    obtain ⟨N,hN⟩ := @spread O K _ _ hint _ _ (algebraMap O K) hi _ hmn hir
    refine ⟨N, ?_⟩
    intro q hq _ k _ _ ρ E _ _ _
    exact hN q hq k ρ (RatFunc k) E
  choose N hN using pairs
  letI := Fintype.ofFinite X
  refine ⟨max (max B D) (Finset.univ.sup N), ?_⟩
  intro q hq hb Q hQ hvQ fQ g
  obtain ⟨k,fk,ck,σ,A,π,ζ,h,hζ,hσ,hh,ht⟩ := hD q hq (by omega) Q hQ hvQ fQ
  choose a b c hA hP hM hp hm' using
    fun x i => ht (PowerSeries.coeff i (F x)) (hs x i)
  let T := fun x => PowerSeries.mk (a x)
  let W := fun x => PowerSeries.map π (T x)
  have hT (x) : PowerSeries.map A.subtype (T x) = F x := by
    apply PowerSeries.ext
    intro n
    simpa only [T, PowerSeries.coeff_map, PowerSeries.coeff_mk] using hA x n
  obtain ⟨S,hs0,hS,root,agree⟩ := hB q (by omega) k A π T hT
  have hw (x) : W x ≠ 0 := by
    intro e
    have hx : W x ∈ S := hS x
    rw [e] at hx
    exact hs0 hx
  refine ⟨k,fk,ck,σ,A,inferInstance,inferInstance,A.subtype,π,ζ,S,W,hζ,hσ,hs0,hS,
    A.subtype_injective,?_,?_,?_⟩
  · intro x y hpw
    by_contra hxy
    have hn := lt_of_le_of_lt
      (Finset.le_sup (f := N) (Finset.mem_univ (x,y))) ((le_max_right _ _).trans_lt hb)
    obtain ⟨ρ,E,fE,aE,dE,z,hz,heq⟩ := root x y hxy hpw
    exact hN (x,y) q hn hxy k ρ E hz z heq
  · intro x y
    have hxy : W x * W y = PowerSeries.map π (T x * T y) := (map_mul _ _ _).symm
    rw [hxy]
    refine agree (x+y) _ ?_ ?_
    · rw [map_mul, hT, hT]
      exact ha x y
    · rw [← hxy]
      exact mul_ne_zero (hw x) (hw y)
  intro x
  refine ⟨?_,?_,⟨T x, ?_, rfl⟩,?_⟩
  · have e : PowerSeries.map σ.toRingHom (W x) = PowerSeries.map π (PowerSeries.mk (b x)) := by
      apply PowerSeries.ext
      intro n
      simp only [W, T, PowerSeries.coeff_map, PowerSeries.coeff_mk]
      exact (hp x n).symm
    rw [e]
    apply agree
    · apply he
      have eb : PowerSeries.map A.subtype (PowerSeries.mk (b x)) =
          PowerSeries.map h.toRingHom (F x) := by
        apply PowerSeries.ext
        intro n
        simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
        exact hP x n
      rw [eb]
      exact equiv g h hh x _ (hR x)
    · rw [← e]
      exact (map_ne_zero_iff _ (PowerSeries.map_injective σ.toRingHom σ.injective)).mpr (hw x)
  · have e : PowerSeries.map σ.symm.toRingHom (W x) =
        PowerSeries.map π (PowerSeries.mk (c x)) := by
      apply PowerSeries.ext
      intro n
      simp only [W, T, PowerSeries.coeff_map, PowerSeries.coeff_mk]
      exact (hm' x n).symm
    rw [e]
    apply agree
    · apply he
      have ec : PowerSeries.map A.subtype (PowerSeries.mk (c x)) =
          PowerSeries.map h.symm.toRingHom (F x) := by
        apply PowerSeries.ext
        intro n
        simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
        exact hM x n
      have hh' (t : L) : h.symm (j t) = j (g⁻¹ t) := by
        apply h.injective
        rw [h.apply_symm_apply, hh]
        change j t = j (g (g.symm t))
        rw [g.apply_symm_apply]
      rw [ec]
      exact equiv g⁻¹ h.symm hh' x _ (hR x)
    · rw [← e]
      exact (map_ne_zero_iff _ (PowerSeries.map_injective σ.symm.toRingHom σ.symm.injective)).mpr (hw x)
  · rw [hT]
    exact hR x
  · intro V hV hn
    exact agree x V (he x _ hV) hn

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

section

-- Credit: @drdedge

/-!
Specialisation of finite covers of a line.
The auxiliary variables are the coefficients of two possible monic factors.
Bounds for both coordinates are needed since the first coordinate ranges
over a rational function field of unbounded degree.
-/

noncomputable section
namespace KummerSpecialisation

open scoped nonZeroDivisors

section Transfer

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]

open MvPolynomial


variable {R : Type} [CommRing R] [IsDomain R]
    {σ : Type} [Finite σ]

/-- A failed system of polynomial equations with integral coefficients over
a fixed subring of the complex numbers has a nonzero obstruction in that
subring. The chosen complex embedding is preserved. -/
private theorem obstruction (ι : R →+* Ω) (hi : Function.Injective ι)
    (I : Ideal (MvPolynomial σ R))
    (h : ∀ ψ : MvPolynomial σ R →+* Ω, ψ.comp C = ι → ¬ I ≤ RingHom.ker ψ) :
    ∃ r : R, r ≠ 0 ∧ C r ∈ I := by
  let K := FractionRing R
  letI : Algebra (MvPolynomial σ R) (MvPolynomial σ K) := MvPolynomial.algebraMvPolynomial
  let j : K →+* Ω := IsFractionRing.lift hi
  letI : Algebra K Ω := j.toAlgebra
  let α := algebraMap (MvPolynomial σ R) (MvPolynomial σ K)
  let J := I.map α
  have hz : (1 : MvPolynomial σ K) ∈ vanishingIdeal K (zeroLocus Ω J) := by
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    let e := aeval (R := K) x
    have he : (e.toRingHom.comp α).comp C = ι := by
      apply RingHom.ext
      intro r
      change e (α (C r)) = ι r
      rw [show α = MvPolynomial.map (algebraMap R K) from rfl, map_C, aeval_C]
      exact IsFractionRing.lift_algebraMap hi r
    exfalso
    apply h (e.toRingHom.comp α) he
    intro p hp
    exact mem_zeroLocus_iff.mp hx _ (Ideal.mem_map_of_mem α hp)
  rw [vanishingIdeal_zeroLocus_eq_radical] at hz
  obtain ⟨n, hn⟩ := hz
  rw [one_pow] at hn
  have hj : J = ⊤ := (Ideal.eq_top_iff_one J).mpr hn
  let S : Submonoid (MvPolynomial σ R) := R⁰.map C
  have hd : ¬ Disjoint (S : Set (MvPolynomial σ R)) (I : Set (MvPolynomial σ R)) :=
    fun hh => (IsLocalization.map_algebraMap_ne_top_iff_disjoint S
      (MvPolynomial σ K) I).mpr hh hj
  obtain ⟨z, ⟨r, hr, rfl⟩, hz⟩ := Set.not_disjoint_iff.mp hd
  exact ⟨r, mem_nonZeroDivisors_iff_ne_zero.mp hr, hz⟩

/-- For algebraic coefficients the obstruction is confined to finitely
many residue characteristics, uniformly in the chosen residue field. -/
private theorem exclude_specialisation [Algebra.IsAlgebraic ℤ R]
    (ι : R →+* Ω) (hi : Function.Injective ι)
    (I : Ideal (MvPolynomial σ R))
    (h : ∀ ψ : MvPolynomial σ R →+* Ω, ψ.comp C = ι → ¬ I ≤ RingHom.ker ψ) :
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q]
      (ψ : MvPolynomial σ R →+* k), ¬ I ≤ RingHom.ker ψ := by
  obtain ⟨r, hr, hrI⟩ := obstruction ι hi I h
  obtain ⟨a, ha, b, hb⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) r).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hr)
  refine ⟨a.natAbs, ?_⟩
  intro q hq k _ _ ψ hψ
  have h0 : ψ (C r) = 0 := hψ hrI
  have h1 : (a : k) = 0 := by
    have he := congrArg (ψ.comp C) hb
    simpa [h0] using he
  have hdiv := Int.natAbs_dvd_natAbs.mpr ((CharP.intCast_eq_zero_iff k q a).mp h1)
  rw [Int.natAbs_natCast] at hdiv
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr ha) hq hdiv

end Transfer

open Polynomial
open scoped Polynomial.Bivariate

section Bidegree

variable {R S : Type} [CommRing R] [CommRing S]

private theorem transpose_coeff (f : R[X][Y]) (i j : ℕ) :
    ((Bivariate.swap f).coeff j).coeff i = (f.coeff i).coeff j := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => simp only [_root_.map_add, coeff_add, ha, hb]
  | monomial m a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [_root_.map_add, coeff_add, ha, hb]
    | monomial n b =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : m = i <;> by_cases hj : n = j <;>
        simp [coeff_monomial, hi, hj]

private theorem coeff_bound (f : R[X][Y]) (i : ℕ) :
    (f.coeff i).natDegree ≤ (Bivariate.swap f).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← transpose_coeff, coeff_eq_zero_of_natDegree_lt hj, coeff_zero]

private theorem transpose_map (φ : R →+* S) (f : R[X][Y]) :
    Bivariate.swap (f.map (mapRingHom φ)) = (Bivariate.swap f).map (mapRingHom φ) := by
  ext i j
  simp only [transpose_coeff, coeff_map, coe_mapRingHom]

private def box {d n : ℕ} (a : Fin d → Fin n → R) : R[X][Y] :=
  Y ^ d + ∑ i : Fin d, C (∑ j : Fin n, C (a i j) * X ^ j.val) * Y ^ i.val

private theorem box_map {d n : ℕ} (a : Fin d → Fin n → R) (φ : R →+* S) :
    (box a).map (mapRingHom φ) = box (fun i j => φ (a i j)) := by
  simp only [box, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_pow, map_X,
    Polynomial.map_mul, map_C, coe_mapRingHom]

private theorem box_not_unit [IsDomain R] {d n : ℕ} (hd : 0 < d) (a : Fin d → Fin n → R) :
    ¬ IsUnit (box a) := by
  intro hu
  have hc : (box a).coeff d = 1 := by
    rw [box, coeff_add, coeff_X_pow_self, finsetSum_coeff, add_eq_left]
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_C_mul_X_pow, if_neg (ne_of_gt i.isLt)]
  have hb : (box a).natDegree < d := (natDegree_eq_zero_of_isUnit hu).trans_lt hd
  exact one_ne_zero (hc.symm.trans (coeff_eq_zero_of_natDegree_lt hb))

private theorem box_of_monic {f : R[X][Y]} (hf : f.Monic) {n : ℕ}
    (hn : (Bivariate.swap f).natDegree < n) :
    box (fun (i : Fin f.natDegree) (j : Fin n) => (f.coeff i.val).coeff j.val) = f := by
  unfold box
  refine Eq.trans ?_ hf.as_sum.symm
  rw [← Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * Y ^ i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he := (f.coeff i.val).as_sum_range_C_mul_X_pow'
    (lt_of_le_of_lt (coeff_bound f i.val) hn)
  rw [← Fin.sum_univ_eq_sum_range] at he
  rw [← he]

end Bidegree

section Specialisation

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]

variable {R : Type} [CommRing R] [IsDomain R] [Algebra.IsAlgebraic ℤ R]

/-- Fixing the two positive degrees makes failure of irreducibility a
closed condition on a finite collection of coefficient variables. -/
private theorem exclude_box (ι : R →+* Ω) (hi : Function.Injective ι)
    (F : R[X][Y]) (hF : Irreducible (F.map (mapRingHom ι)))
    (d e n : ℕ) :
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q]
      (ρ : R →+* k), 0 < d → 0 < e →
      ∀ (a : Fin d → Fin n → k) (b : Fin e → Fin n → k),
        box a * box b ≠ F.map (mapRingHom ρ) := by
  by_cases hd : 0 < d
  · by_cases he : 0 < e
    · let σ := (Fin d × Fin n) ⊕ (Fin e × Fin n)
      let P := MvPolynomial σ R
      let c : R →+* P := MvPolynomial.C
      let A : Fin d → Fin n → P := fun i j => MvPolynomial.X (.inl (i, j))
      let B : Fin e → Fin n → P := fun i j => MvPolynomial.X (.inr (i, j))
      let D := box A * box B - F.map (mapRingHom c)
      let I := Ideal.span (Set.range fun u : ℕ × ℕ => (D.coeff u.1).coeff u.2)
      have iff_eq (k : Type) [Field k] (ψ : P →+* k) :
          I ≤ RingHom.ker ψ ↔
          box (fun i j => ψ (A i j)) * box (fun i j => ψ (B i j)) =
            F.map (mapRingHom (ψ.comp c)) := by
        have heq : I ≤ RingHom.ker ψ ↔ D.map (mapRingHom ψ) = 0 := by
          unfold I
          rw [Ideal.span_le]
          constructor
          · intro h
            ext i j
            simp only [coeff_map, coe_mapRingHom, coeff_zero]
            exact h ⟨(i,j), rfl⟩
          · intro h z hz
            obtain ⟨⟨i,j⟩, rfl⟩ := hz
            have h' := congrArg (fun f : k[X][Y] => (f.coeff i).coeff j) h
            apply (RingHom.mem_ker (f := ψ)).mpr
            simpa only [coeff_map, coe_mapRingHom, coeff_zero] using h'
        rw [heq]
        simp only [D, Polynomial.map_sub, Polynomial.map_mul, box_map,
          Polynomial.map_map, sub_eq_zero, mapRingHom_comp]
      have no : ∀ ψ : P →+* Ω, ψ.comp c = ι → ¬ I ≤ RingHom.ker ψ := by
        intro ψ hψ hI
        have h := (iff_eq Ω ψ).mp hI
        rw [hψ] at h
        exact (hF.2 h.symm).elim (box_not_unit hd _) (box_not_unit he _)
      obtain ⟨N, hN⟩ := exclude_specialisation ι hi I no
      refine ⟨N, ?_⟩
      intro q hq k _ _ ρ _ _ a b heq
      let z : σ → k := Sum.elim (fun p => a p.1 p.2) (fun p => b p.1 p.2)
      let ψ := MvPolynomial.eval₂Hom ρ z
      apply hN q hq k ψ
      apply (iff_eq k ψ).mpr
      have hc : ψ.comp c = ρ := by
        apply RingHom.ext
        exact fun _ => MvPolynomial.eval₂Hom_C _ _ _
      have ha (i j) : ψ (A i j) = a i j := MvPolynomial.eval₂Hom_X' _ _ _
      have hb (i j) : ψ (B i j) = b i j := MvPolynomial.eval₂Hom_X' _ _ _
      simpa only [hc, ha, hb] using heq
    · exact ⟨0, fun _ _ _ _ _ _ _ he' => (he he').elim⟩
  · exact ⟨0, fun _ _ _ _ _ _ hd' => (hd hd').elim⟩

/-- For a fixed monic absolutely irreducible equation over an algebraic
coefficient ring, all sufficiently large specialisations stay irreducible.
The exceptional bound is independent of the place over the rational prime. -/
theorem spread_irreducible (ι : R →+* Ω) (hi : Function.Injective ι)
    (F : R[X][Y]) (hm : F.Monic) (hF : Irreducible (F.map (mapRingHom ι))) :
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q]
      (ρ : R →+* k), Irreducible (F.map (mapRingHom ρ)) := by
  let n := (Bivariate.swap F).natDegree + 1
  let J := Fin (F.natDegree + 1) × Fin (F.natDegree + 1)
  choose B hB using fun i : J => exclude_box ι hi F hF i.1.val i.2.val n
  refine ⟨Finset.univ.sup B, ?_⟩
  intro q hq k _ _ ρ
  let P := F.map (mapRingHom ρ)
  have hP : P.Monic := hm.map _
  have hp : P.natDegree = F.natDegree := hm.natDegree_map _
  apply hP.irreducible_iff_natDegree.mpr
  constructor
  · intro h
    have hf : F.natDegree = 0 := hp.symm.trans (congrArg natDegree h |>.trans natDegree_one)
    have h1 : F = 1 := hm.natDegree_eq_zero.mp hf
    apply hF.not_isUnit
    rw [h1, Polynomial.map_one]
    exact isUnit_one
  intro f g hf hg heq
  by_contra hne
  obtain ⟨hd, he⟩ := not_or.mp hne
  have hdg : f.natDegree + g.natDegree = F.natDegree :=
    (hf.natDegree_mul hg).symm.trans ((congrArg natDegree heq).trans hp)
  let i : J := (⟨f.natDegree, by omega⟩, ⟨g.natDegree, by omega⟩)
  have hq' : B i < q :=
    lt_of_le_of_lt (Finset.le_sup (f := B) (Finset.mem_univ i)) hq
  have hsp : Bivariate.swap P ≠ 0 := (map_ne_zero_iff _ Bivariate.swap.injective).mpr hP.ne_zero
  have hsn : (Bivariate.swap P).natDegree < n := by
    unfold P
    rw [transpose_map]
    exact Nat.lt_succ_of_le natDegree_map_le
  have hsg : Bivariate.swap f * Bivariate.swap g = Bivariate.swap P := by
    rw [← _root_.map_mul, heq]
  have hfn : (Bivariate.swap f).natDegree < n :=
    lt_of_le_of_lt (natDegree_le_of_dvd ⟨_, hsg.symm⟩ hsp) hsn
  have hgn : (Bivariate.swap g).natDegree < n :=
    lt_of_le_of_lt (natDegree_le_of_dvd ⟨_, hsg.symm.trans (mul_comm _ _)⟩ hsp) hsn
  apply hB i q hq' k ρ (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero he)
    (fun a b => (f.coeff a.val).coeff b.val) (fun a b => (g.coeff a.val).coeff b.val)
  rw [box_of_monic hf hfn, box_of_monic hg hgn]
  exact heq

end Specialisation

section Separation

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]

variable {R : Type} [CommRing R] [IsDomain R] [Algebra.IsAlgebraic ℤ R]

/-- The new variable cannot live in a field whose degree over the line
is smaller than that of the original cover. -/
theorem no_specialised_root (ι : R →+* Ω) (hi : Function.Injective ι)
    (F : R[X][Y]) (hm : F.Monic) (hF : Irreducible (F.map (mapRingHom ι))) :
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q] (ρ : R →+* k)
      (T : Type) [Field T] [Algebra k[X] T] [IsFractionRing k[X] T]
      (E : Type) [Field E] [Algebra T E] [FiniteDimensional T E],
      Module.finrank T E < F.natDegree →
      ∀ z : E, aeval z ((F.map (mapRingHom ρ)).map (algebraMap k[X] T)) ≠ 0 := by
  obtain ⟨B, hB⟩ := spread_irreducible ι hi F hm hF
  refine ⟨B, ?_⟩
  intro q hq k _ _ ρ T _ _ _ E _ _ _ hd z hz
  have hp := hm.map (mapRingHom ρ)
  have hp' := (hp.irreducible_iff_irreducible_map_fraction_map (K := T)).mp (hB q hq k ρ)
  have h := minpoly.eq_of_irreducible_of_monic hp' hz (hp.map _)
  have he := congrArg Polynomial.natDegree h
  rw [hp.natDegree_map, hm.natDegree_map] at he
  exact (not_lt_of_ge (minpoly.natDegree_le (A := T) z)) (hd.trans_eq he)

end Separation
end KummerSpecialisation
end

theorem omaChildProof0 : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro R Ω _ _ _ _ _ ι hi F hm hF
  exact KummerSpecialisation.no_specialised_root ι hi F hm hF

end

section

-- Credit: @drdedge

/-!
# Two integral parameters for the modular function field

The congruence d⁵ = d³ modulo 12, summed over divisors, supplies the
denominator cancellation in 1728Δ = E₄³ - E₆². No coefficient denominator
is discarded. Both regular coordinates are constructed over the integers
by inverting a series with constant term one.
-/

noncomputable section
namespace A1Integral

open UpperHalfPlane ModularForm EisensteinSeries
open scoped MatrixGroups PowerSeries

private def s (k : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => (ArithmeticFunction.sigma k n : ℤ)

private lemma sigma_congruence : ∃ W : ℤ⟦X⟧, s 5 = s 3 + 12 * W := by
  have hp : ∀ x : ZMod 12, x ^ 5 = x ^ 3 := by decide +kernel
  have hd (n : ℕ) : (12 : ℤ) ∣
      (ArithmeticFunction.sigma 5 n : ℤ) - (ArithmeticFunction.sigma 3 n : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp
    rw [Int.cast_sub, sub_eq_zero]
    rw [Int.cast_natCast, Int.cast_natCast]
    simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow]
    exact Finset.sum_congr rfl fun d _ => hp _
  choose w hw using hd
  refine ⟨PowerSeries.mk w, PowerSeries.ext fun n => ?_⟩
  rw [show (12 : ℤ⟦X⟧) = PowerSeries.C (12 : ℤ) by rw [map_ofNat], map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, s, s,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  exact sub_eq_iff_eq_add'.mp (hw n)

private lemma four :
    qExpansion 1 E₄ = 1 + 240 * PowerSeries.map (Int.castRingHom ℂ) (s 3) := by
  refine PowerSeries.ext fun n => ?_
  rw [E_qExpansion_coeff (k := 4) _ ⟨2, rfl⟩,
    show (240 : ℂ⟦X⟧) = PowerSeries.C (240 : ℂ) by rw [map_ofNat],
    map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, s,
    PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst n
    norm_num
  · norm_num [hn, show bernoulli 4 = -1 / 30 by decide +kernel]

private lemma six :
    qExpansion 1 E₆ = 1 - 504 * PowerSeries.map (Int.castRingHom ℂ) (s 5) := by
  refine PowerSeries.ext fun n => ?_
  rw [E_qExpansion_coeff (k := 6) _ ⟨3, rfl⟩,
    show (504 : ℂ⟦X⟧) = PowerSeries.C (504 : ℂ) by rw [map_ofNat],
    map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, s,
    PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst n
    norm_num
  · norm_num [hn, show bernoulli 6 = 1 / 42 by decide +kernel] <;> ring

private lemma discriminant_series :
    1728 * qExpansion 1 discriminant = (qExpansion 1 E₄) ^ 3 - (qExpansion 1 E₆) ^ 2 := by
  have h : (1728 : ℂ) • (CuspForm.discriminant : ℍ → ℂ) =
      (E₄.pow 3 : ℍ → ℂ) - (E₆.pow 2 : ℍ → ℂ) := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, CuspForm.coe_discriminant, Pi.sub_apply,
      ModularForm.coe_pow, Pi.pow_apply, discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hg := congrArg (qExpansion 1) h
  rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (1728 : ℂ)
      CuspForm.discriminant,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL (E₄.pow 3) (E₆.pow 2),
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    PowerSeries.smul_eq_C_mul, map_ofNat] at hg
  exact hg

theorem discriminant_integral :
    ∃ D : ℤ⟦X⟧, PowerSeries.map (Int.castRingHom ℂ) D = qExpansion 1 discriminant ∧
      PowerSeries.constantCoeff D = 0 ∧ PowerSeries.coeff 1 D = 1 := by
  obtain ⟨W,hW⟩ := sigma_congruence
  let D := s 3 + 7 * W + 100 * s 3 ^ 2 + 8000 * s 3 ^ 3 - 147 * s 5 ^ 2
  have hD : PowerSeries.map (Int.castRingHom ℂ) D = qExpansion 1 discriminant := by
    have h1728 : (1728 : ℂ⟦X⟧) ≠ 0 := by
      intro he
      have h0 := congrArg (PowerSeries.constantCoeff (R := ℂ)) he
      rw [map_ofNat, map_zero] at h0
      norm_num at h0
    apply mul_left_cancel₀ h1728
    rw [discriminant_series, four, six]
    dsimp only [D]
    simp only [hW, map_add, map_mul, map_pow, map_ofNat, map_sub]
    ring
  refine ⟨D,hD,?_,?_⟩
  · have h0 : PowerSeries.coeff 0 (qExpansion 1 discriminant) = 0 := by
      simpa using CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant
        one_pos one_mem_strictPeriods_SL
    rw [← hD, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
    simpa using h0
  · have h1 := discriminant_qExpansion_coeff_one
    rw [← hD, PowerSeries.coeff_map] at h1
    simpa using h1

/-- The regular coordinates U = 1/J and V = W/J. The identities are
cross-multiplied to cover the zeros of E₄ without division there. -/
theorem coordinates (m : ℕ) (hm : m ≠ 0) :
    ∃ U V : ℤ⟦X⟧, PowerSeries.coeff 0 U = 0 ∧ PowerSeries.coeff 1 U = 1 ∧
      PowerSeries.coeff 0 V = 1 ∧
      PowerSeries.map (Int.castRingHom ℂ) U * qExpansion 1 E₄ ^ 3 =
        qExpansion 1 discriminant ∧
      PowerSeries.map (Int.castRingHom ℂ) V * qExpansion 1 E₄ ^ 3 =
        (PowerSeries.expand m hm (qExpansion 1 E₄)) ^ 3 := by
  obtain ⟨D,hD,hD0,hD1⟩ := discriminant_integral
  let E : ℤ⟦X⟧ := 1 + 240 * s 3
  have hE : PowerSeries.map (Int.castRingHom ℂ) E = qExpansion 1 E₄ := by
    simp only [E, map_add, map_one, map_mul, map_ofNat, four]
  have hE0 : PowerSeries.constantCoeff E = 1 := by
    simp [E, s]
  have hu : IsUnit (E ^ 3) := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hE0])
  obtain ⟨p,hp⟩ := hu.exists_right_inv
  have hp0 : PowerSeries.constantCoeff p = 1 := by
    simpa [hE0] using congrArg PowerSeries.constantCoeff hp
  have hfactor (Y : ℤ⟦X⟧) :
      PowerSeries.map (Int.castRingHom ℂ) (Y * p) * qExpansion 1 E₄ ^ 3 =
        PowerSeries.map (Int.castRingHom ℂ) Y := by
    rw [← hE, ← map_pow, ← map_mul, mul_assoc, mul_comm p, hp, mul_one]
  refine ⟨D * p, (PowerSeries.expand m hm E) ^ 3 * p, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hD0]
  · norm_num [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, hD0, hD1, hp0]
  · simp [hE0, hp0]
  · exact (hfactor D).trans hD
  · rw [hfactor, map_pow, PowerSeries.map_expand, hE]

end A1Integral
end

/-!
# Rationality of the complex Kummer series

For any analytic representative with exponential cusp bounds, its invariant
power is a rational function in the integral regular coordinates U and V.
We work with cross-multiplied identities on the whole half-plane. The
interpolation denominator is common to all representatives, and it is
proved nonzero using the stabiliser of the second coordinate.
-/

noncomputable section
namespace A1Fractions

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open EisensteinSeries Filter Topology Function Set
open scoped MatrixGroups Manifold PowerSeries

variable {m : ℕ}


def Invariant (m : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ g : Gamma0 m, ∀ z : ℍ, f (g.val • z) = f z


private lemma delta_move (A : SL(2, ℤ)) (z : ℍ) :
    ModularForm.discriminant (A • z) =
      denom A z ^ (12 : ℤ) * ModularForm.discriminant z :=
  SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) CuspForm.discriminant
    (γ := (A : GL (Fin 2) ℝ)) ⟨A, rfl⟩ z

private lemma delta_holo : MDiff ModularForm.discriminant :=
  CuspForm.discriminant.holo'


section Algebraic

open ModularForm
open scoped ModularForm

/-- The two functions used as affine coordinates. -/
def J (z : ℍ) : ℂ := E₄ z ^ 3 / discriminant z

private lemma bpow {F : ℍ → ℂ} (hF : BoundedAtFilter atImInfty F) (n : ℕ) :
    BoundedAtFilter atImInfty (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact const_boundedAtFilter _ (1 : ℂ)
  | succ n ih =>
    rw [pow_succ]
    exact BoundedAtFilter.mul ih hF

private lemma delta_bdd (n : ℕ) : BoundedAtFilter atImInfty (discriminant ^ n) :=
  bpow discriminant_isZeroAtImInfty.isBoundedAtImInfty n

/-- A ring of functions on the half-plane whose growth at infinity can be
cleared by multiplying by a power of the discriminant. -/
private def growth : Subring (ℍ → ℂ) where
  carrier := {F | MDiff F ∧ ∃ n : ℕ, BoundedAtFilter atImInfty (F * discriminant ^ n)}
  zero_mem' := by
    refine ⟨?_, 0, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact differentiableOn_const (0 : ℂ)
    · rw [zero_mul]
      exact const_boundedAtFilter _ (0 : ℂ)
  one_mem' := by
    refine ⟨?_, 0, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact differentiableOn_const (1 : ℂ)
    · rw [one_mul]
      exact delta_bdd 0
  add_mem' := by
    rintro F G ⟨hf, n, hn⟩ ⟨hg, p, hp⟩
    refine ⟨?_, n+p, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact (UpperHalfPlane.mdifferentiable_iff.mp hf).add
        (UpperHalfPlane.mdifferentiable_iff.mp hg)
    · rw [show (F + G) * discriminant ^ (n+p) =
          F * discriminant ^ n * discriminant ^ p +
          G * discriminant ^ p * discriminant ^ n by rw [pow_add]; ring]
      exact BoundedAtFilter.add (BoundedAtFilter.mul hn (delta_bdd _))
        (BoundedAtFilter.mul hp (delta_bdd _))
  neg_mem' := by
    rintro F ⟨hf, n, hn⟩
    refine ⟨?_, n, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact (UpperHalfPlane.mdifferentiable_iff.mp hf).neg
    · rw [neg_mul]
      exact BoundedAtFilter.neg hn
  mul_mem' := by
    rintro F G ⟨hf, n, hn⟩ ⟨hg, p, hp⟩
    refine ⟨?_, n+p, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact (UpperHalfPlane.mdifferentiable_iff.mp hf).mul
        (UpperHalfPlane.mdifferentiable_iff.mp hg)
    · rw [pow_add, mul_mul_mul_comm]
      exact BoundedAtFilter.mul hn hp

private def removeConstant {k : ℤ} (F E : ModularForm 𝒮ℒ k)
    (hE : (qExpansion 1 E).coeff 0 = 1) : CuspForm 𝒮ℒ k :=
  ModularForm.toCuspForm (F - (qExpansion 1 F).coeff 0 • E)
    ((ModularForm.isCuspForm_iff_coeffZero_eq_zero (F - (qExpansion 1 F).coeff 0 • E)).mp
      (ModularForm.sub_smul_isCuspForm F E hE))

set_option maxHeartbeats 1200000 in
private lemma divide_level_one {B : Subalgebra ℂ (ℍ → ℂ)} (hJ : J ∈ B) (n : ℕ)
    (F : ModularForm 𝒮ℒ ((n : ℤ) * 12)) :
    (fun z => F z / discriminant z ^ n) ∈ B := by
  induction n with
  | zero =>
    let G : ModularForm 𝒮ℒ 0 := ModularForm.mcast (by norm_num) F
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const G
    have he : (fun z => F z / discriminant z ^ 0) = algebraMap ℂ (ℍ → ℂ) c := by
      funext z
      rw [pow_zero, div_one]
      exact congrFun hc z
    rw [he]
    exact B.algebraMap_mem c
  | succ n ih =>
    let E : ModularForm 𝒮ℒ (((n + 1 : ℕ) : ℤ) * 12) :=
      ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * (n + 1)))
    have he (z : ℍ) : E z = E₄ z ^ (3 * (n + 1)) := by
      change (E₄.pow (3 * (n + 1))) z = _
      rw [ModularForm.coe_pow, Pi.pow_apply]
    have hE : (qExpansion 1 E).coeff 0 = 1 := by
      have h₄ : (qExpansion 1 E₄).coeff 0 = 1 :=
        EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩
      change (qExpansion 1 (E₄.pow (3 * (n + 1)))).coeff 0 = 1
      rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, h₄, one_pow]
    let c := (qExpansion 1 F).coeff 0
    let G : ModularForm 𝒮ℒ ((n : ℤ) * 12) := ModularForm.mcast (by push_cast; ring)
      (CuspForm.discriminantEquiv (removeConstant F E hE))
    have hg (z : ℍ) : G z = (F z - c * E z) / discriminant z := rfl
    have eq : (fun z => F z / discriminant z ^ (n+1)) =
        (fun z => G z / discriminant z ^ n) +
          algebraMap ℂ (ℍ → ℂ) c * J ^ (n+1) := by
      funext z
      change F z / discriminant z ^ (n+1) =
        G z / discriminant z ^ n + c * J z ^ (n+1)
      rw [hg, he, J, div_pow, ← pow_mul, pow_succ (discriminant z)]
      have hd := discriminant_ne_zero z
      field_simp
      <;> ring
    rw [eq]
    exact B.add_mem (ih G) (B.mul_mem (B.algebraMap_mem c) (B.pow_mem hJ _))

open OnePoint in
private lemma full_mem {B : Subalgebra ℂ (ℍ → ℂ)} (hJ : J ∈ B) {F : ℍ → ℂ}
    (hF : F ∈ growth) (hi : ∀ (A : SL(2, ℤ)) z, F (A • z) = F z) : F ∈ B := by
  obtain ⟨hf,n,hn⟩ := hF
  let G := F * discriminant ^ n
  have hs (A : SL(2, ℤ)) : G ∣[(n : ℤ) * 12] A = G := by
    funext z
    rw [SL_slash_apply]
    change F (A • z) * discriminant (A • z) ^ n * denom A z ^ (-((n : ℤ) * 12)) =
      F z * discriminant z ^ n
    rw [hi, delta_move, mul_pow, _root_.zpow_neg, mul_comm (n : ℤ), _root_.zpow_mul, zpow_natCast]
    have h := denom_ne_zero A z
    field_simp
    <;> ring
  let H : ModularForm 𝒮ℒ ((n : ℤ) * 12) :=
    { toFun := G
      slash_action_eq' := by
        rintro _ ⟨A,rfl⟩
        exact hs A
      holo' := by
        rw [UpperHalfPlane.mdifferentiable_iff]
        exact (UpperHalfPlane.mdifferentiable_iff.mp hf).mul
          ((UpperHalfPlane.mdifferentiable_iff.mp delta_holo).pow _)
      bdd_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [isBoundedAt_iff_forall_SL2Z hc]
        intro A _
        rw [hs]
        exact hn }
  have he : F = fun z => H z / discriminant z ^ n := by
    funext z
    exact (mul_div_cancel_right₀ (F z) (pow_ne_zero n (discriminant_ne_zero z))).symm
  rw [he]
  exact divide_level_one hJ n H


section Generator
variable (m) [NeZero m]

private def dilate (z : ℍ) : ℍ :=
  ⟨m * (z : ℂ), by
    have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
    simpa using mul_pos hm z.im_pos⟩

private lemma dilate_im (z : ℍ) : (dilate m z).im = (m : ℝ) * z.im := by
  change ((m : ℂ) * (z : ℂ)).im = (m : ℝ) * (z : ℂ).im
  rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]

/-- A rational q-expansion which, together with J, separates the function field
of Γ₀(m). The denominator is nonzero throughout the half-plane. -/
def W (z : ℍ) : ℂ := E₄ (dilate m z) ^ 3 / discriminant z

private lemma e_move (A : SL(2, ℤ)) (z : ℍ) :
    E₄ (A • z) = denom A z ^ (4 : ℕ) * E₄ z := by
  have hh : E₄ (A • z) = denom A z ^ (4 : ℤ) * E₄ z :=
    SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) E₄ (γ := (A : GL (Fin 2) ℝ)) ⟨A,rfl⟩ z
  simpa only [zpow_ofNat] using hh

private lemma e_holo : MDiff (fun z => E₄ (dilate m z)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hu : MapsTo (fun z : ℂ => (m : ℂ) * z) {z | 0 < z.im} {z | 0 < z.im} := by
    intro z hz
    change 0 < z.im at hz
    change 0 < ((m : ℂ) * z).im
    simpa using mul_pos (show 0 < (m : ℝ) by exact_mod_cast NeZero.pos m) hz
  have hf : MDiff (E₄ : ℍ → ℂ) := E₄.holo'
  refine ((UpperHalfPlane.mdifferentiable_iff.mp hf).comp (by fun_prop) hu).congr ?_
  intro z hz
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos (hu hz)] <;> rfl

private lemma W_holo : MDiff (W m) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact ((UpperHalfPlane.mdifferentiable_iff.mp (e_holo m)).pow 3).div
    (UpperHalfPlane.mdifferentiable_iff.mp delta_holo)
    (fun z _ => discriminant_ne_zero (ofComplex z))

private lemma entry_denom (A : SL(2, ℤ)) (z : ℍ) :
    denom A z = (A 1 0 : ℂ) * z + A 1 1 := by simp [denom]

private lemma entry_smul (A : SL(2, ℤ)) (z : ℍ) :
    ((A • z : ℍ) : ℂ) = ((A 0 0 : ℂ) * z + A 0 1) / denom A z := by
  rw [coe_specialLinearGroup_apply]
  simp [entry_denom]

private lemma W_invariant : Invariant m (W m) := by
  rintro ⟨A,hA⟩ z
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hA)
  have hd := A.property
  rw [Matrix.det_fin_two, hc] at hd
  let B : SL(2, ℤ) := ⟨!![A 0 0, (m : ℤ) * A 0 1; c, A 1 1], by
    rw [Matrix.det_fin_two_of]
    linear_combination hd⟩
  have hb : denom B (dilate m z) = denom A z := by
    rw [entry_denom, entry_denom, hc]
    change (c : ℂ) * ((m : ℂ) * z) + (A 1 1 : ℂ) = _
    push_cast
    ring
  have he : B • dilate m z = dilate m (A • z) := by
    rw [UpperHalfPlane.ext_iff, entry_smul, hb]
    change ((A 0 0 : ℂ) * ((m : ℂ) * z) + (((m : ℤ) * A 0 1 : ℤ) : ℂ)) / denom A z =
      (m : ℂ) * ((A • z : ℍ) : ℂ)
    rw [entry_smul]
    push_cast
    ring
  change W m (A • z) = W m z
  rw [W, W, ← he, e_move, hb, delta_move, zpow_ofNat, mul_pow, ← pow_mul,
    show (4 : ℕ) * 3 = 12 by rfl, mul_div_mul_left _ _
      (pow_ne_zero _ (denom_ne_zero _ _))]

-- A Bézout reduction of the first column of diag(m,1) A.  Only the
-- lower row of the reducing matrix is required.
private lemma reduce_column (A : SL(2, ℤ)) :
    ∃ (B : SL(2, ℤ)) (t : ℤ), 0 < t ∧ (t = 1 → A ∈ Gamma0 m) ∧
      B 1 0 * (m : ℤ) * A 0 0 + B 1 1 * A 1 0 = 0 ∧
      B 1 0 * (m : ℤ) * A 0 1 + B 1 1 * A 1 1 = t := by
  let x := (m : ℤ) * A 0 0
  let y := A 1 0
  let r : ℤ := Int.gcd x y
  obtain ⟨u,hu⟩ : r ∣ x := Int.gcd_dvd_left _ _
  obtain ⟨v,hv⟩ : r ∣ y := Int.gcd_dvd_right _ _
  let t := u * A 1 1 - v * (m : ℤ) * A 0 1
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  have ht : r * t = (m : ℤ) := by
    change (m : ℤ) * A 0 0 = r * u at hu
    change A 1 0 = r * v at hv
    unfold t
    linear_combination (m : ℤ) * hd - A 1 1 * hu + (m : ℤ) * A 0 1 * hv
  have hm : 0 < (m : ℤ) := by exact_mod_cast NeZero.pos m
  have hr : 0 ≤ r := Int.natCast_nonneg _
  have hp : 0 < r * t := by rw [ht]; exact hm
  have hr' : r ≠ 0 := by
    intro h
    rw [h, zero_mul] at hp
    exact lt_irrefl _ hp
  have ht' : 0 < t := by
    by_contra! h
    exact (mul_nonpos_of_nonneg_of_nonpos hr h).not_gt hp
  let a := Int.gcdA x y
  let b := Int.gcdB x y
  have he : a * u + b * v = 1 := by
    have h : r = x * a + y * b := Int.gcd_eq_gcd_ab x y
    rw [hu, hv] at h
    apply mul_left_cancel₀ hr'
    linear_combination -h
  let B : SL(2, ℤ) := ⟨!![a,b; -v,u], by
    rw [Matrix.det_fin_two_of]
    linear_combination he⟩
  refine ⟨B,t,ht',?_,?_,?_⟩
  · intro h
    rw [h, mul_one] at ht
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    refine ⟨v, ?_⟩
    rw [← ht]
    exact hv
  · change -v * (m : ℤ) * A 0 0 + u * A 1 0 = 0
    change (m : ℤ) * A 0 0 = r * u at hu
    change A 1 0 = r * v at hv
    linear_combination -v * hu + u * hv
  · change -v * (m : ℤ) * A 0 1 + u * A 1 1 = t
    unfold t
    ring

private lemma triangular (A : SL(2, ℤ)) :
    ∃ (B : SL(2, ℤ)) (t : ℤ), 0 < t ∧ (t = 1 → A ∈ Gamma0 m) ∧
      ∀ z : ℍ, denom B (dilate m (A • z)) * denom A z = (t : ℂ) := by
  obtain ⟨B,t,ht,hc,h1,h2⟩ := reduce_column m A
  refine ⟨B,t,ht,hc,fun z => ?_⟩
  have h1' : (B 1 0 : ℂ) * m * A 0 0 + B 1 1 * A 1 0 = 0 := by exact_mod_cast h1
  have h2' : (B 1 0 : ℂ) * m * A 0 1 + B 1 1 * A 1 1 = t := by exact_mod_cast h2
  rw [entry_denom B]
  change ((B 1 0 : ℂ) * ((m : ℂ) * ((A • z : ℍ) : ℂ)) + B 1 1) * denom A z = _
  rw [entry_smul, add_mul, mul_assoc (B 1 0 : ℂ), mul_assoc (m : ℂ),
    div_mul_cancel₀ _ (denom_ne_zero _ _), entry_denom]
  linear_combination (z : ℂ) * h1' + h2'

private lemma e_limit : Tendsto (E₄ : ℍ → ℂ) atImInfty (𝓝 1) := by
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL
  have ha := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hq : (qExpansion 1 E₄).coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩
  have he : cuspFunction 1 E₄ 0 = 1 := by
    rw [cuspFunction_apply_zero one_pos ha hp, ← qExpansion_coeff_zero one_pos ha hp, hq]
  rw [← he]
  exact (ha.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
    (fun z => eq_cuspFunction z one_ne_zero hp)

private lemma W_limit (A : SL(2, ℤ)) :
    ∃ t : ℤ, 0 < t ∧ (t = 1 → A ∈ Gamma0 m) ∧
      Tendsto (fun z : ℍ => W m (A • z) * discriminant z) atImInfty
        (𝓝 (1 / (t : ℂ) ^ 12)) := by
  obtain ⟨B,t,ht,hc,he⟩ := triangular m A
  refine ⟨t,ht,hc,?_⟩
  let v := fun z : ℍ => B • dilate m (A • z)
  have hv (z : ℍ) : (v z).im = (m / (t : ℝ) ^ 2) * z.im := by
    have hprod : Complex.normSq (denom B (dilate m (A • z))) * Complex.normSq (denom A z) =
        (t : ℝ) ^ 2 := by
      rw [← map_mul, he, Complex.normSq_intCast, sq]
    unfold v
    rw [ModularGroup.im_smul_eq_div_normSq, dilate_im,
      ModularGroup.im_smul_eq_div_normSq, ← hprod]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hv' : Tendsto v atImInfty atImInfty := by
    rw [atImInfty, tendsto_comap_iff]
    simp only [Function.comp_def, hv]
    have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
    have htR : 0 < (t : ℝ) := by exact_mod_cast ht
    exact tendsto_comap.const_mul_atTop (div_pos hm (pow_pos htR 2))
  have h0 := ((e_limit.comp hv').pow 3).div_const ((t : ℂ) ^ 12)
  rw [one_pow] at h0
  refine h0.congr (fun z => ?_)
  change E₄ (B • dilate m (A • z)) ^ 3 / (t : ℂ) ^ 12 =
    W m (A • z) * discriminant z
  rw [W, e_move, delta_move, ← he z, zpow_ofNat, mul_pow, ← pow_mul,
    show (4 : ℕ) * 3 = 12 by rfl, mul_pow]
  have hn := denom_ne_zero B (dilate m (A • z))
  have hn' := denom_ne_zero A z
  have hd := discriminant_ne_zero z
  field_simp
  <;> ring

private lemma W_growth (A : SL(2, ℤ)) : (fun z => W m (A • z)) ∈ growth := by
  obtain ⟨t, _, _, ht⟩ := W_limit m A
  refine ⟨(W_holo m).comp (mdifferentiable_smul (g := (A : GL (Fin 2) ℝ))
    (by simp)), 1, ?_⟩
  rw [pow_one]
  exact ht.isBigO_one ℝ

/-- The stabiliser of the second coordinate is precisely Γ₀(m). -/
theorem W_stabilizer (A : SL(2, ℤ)) :
    (∀ z : ℍ, W m (A • z) = W m z) ↔ A ∈ Gamma0 m := by
  refine ⟨fun h => ?_, fun h => W_invariant m ⟨A,h⟩⟩
  obtain ⟨t, ht, hc, hlim⟩ := W_limit m A
  have hscale : Tendsto (dilate m) atImInfty atImInfty := by
    rw [atImInfty, tendsto_comap_iff]
    simp only [Function.comp_def, dilate_im]
    have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
    exact tendsto_comap.const_mul_atTop hm
  have h1 : Tendsto (fun z : ℍ => W m (A • z) * discriminant z) atImInfty (𝓝 1) := by
    have hh := (e_limit.comp hscale).pow 3
    rw [one_pow] at hh
    refine hh.congr (fun z => ?_)
    rw [h, W, div_mul_cancel₀ _ (discriminant_ne_zero z)] <;> rfl
  have hq := tendsto_nhds_unique hlim h1
  have htC : (t : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ht.ne'
  rw [div_eq_iff (pow_ne_zero 12 htC), one_mul] at hq
  have he : t ^ 12 = 1 := by exact_mod_cast hq.symm
  apply hc
  by_contra hne
  exact (one_lt_pow₀ (by omega : 1 < t) (by decide : (12 : ℕ) ≠ 0)).ne' he

end Generator

section Interpolation

open scoped Classical

private abbrev Cosets (m : ℕ) := SL(2, ℤ) ⧸ Gamma0 m

private def rotate (A : SL(2, ℤ)) : (ℍ → ℂ) →+* (ℍ → ℂ) where
  toFun F z := F (A • z)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def branch (m : ℕ) (F : ℍ → ℂ) (i : Cosets m) : ℍ → ℂ :=
  rotate i.out⁻¹ F

private lemma branch_mk {F : ℍ → ℂ} (hF : Invariant m F) (A : SL(2, ℤ)) :
    branch m F (QuotientGroup.mk A) = rotate A⁻¹ F := by
  obtain ⟨g,hg⟩ := QuotientGroup.mk_out_eq_mul (Gamma0 m) A
  unfold branch
  rw [hg, _root_.mul_inv_rev]
  funext z
  change F ((g.val⁻¹ * A⁻¹) • z) = F (A⁻¹ • z)
  rw [mul_smul]
  exact hF g⁻¹ _

private lemma branch_eq {F : ℍ → ℂ} (hF : Invariant m F) :
    branch m F (QuotientGroup.mk 1) = F := by
  rw [branch_mk hF, inv_one]
  funext z
  change F ((1 : SL(2, ℤ)) • z) = F z
  rw [one_smul]

private lemma rotate_branch {F : ℍ → ℂ} (hF : Invariant m F)
    (A : SL(2, ℤ)) (i : Cosets m) :
    rotate A (branch m F i) = branch m F (A⁻¹ • i) := by
  induction i using QuotientGroup.induction_on with
  | _ B =>
    change rotate A (branch m F (QuotientGroup.mk B)) =
      branch m F (QuotientGroup.mk (A⁻¹ * B))
    rw [branch_mk hF, branch_mk hF, _root_.mul_inv_rev, inv_inv]
    funext z
    change F (B⁻¹ • A • z) = F ((B⁻¹ * A) • z)
    rw [mul_smul]

variable (m) [NeZero m]

def coordinateRing : Subalgebra ℂ (ℍ → ℂ) :=
  Algebra.adjoin ℂ ({J, W m} : Set (ℍ → ℂ))

section
variable [Fintype (Cosets m)]

-- Use the unnormalised Lagrange numerator as a polynomial over the ring of
-- functions. Permuting the cosets fixes each coefficient.
private def interpolate (F : ℍ → ℂ) : Polynomial (ℍ → ℂ) :=
  ∑ i : Cosets m, Polynomial.C (branch m F i) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (-branch m (W m) j))

private lemma interpolate_invariant {F : ℍ → ℂ} (hF : Invariant m F) (A : SL(2, ℤ)) :
    (interpolate m F).map (rotate A) = interpolate m F := by
  let e : Equiv.Perm (Cosets m) := MulAction.toPerm A⁻¹
  unfold interpolate
  rw [Polynomial.map_sum]
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  rw [Polynomial.map_mul, Polynomial.map_C, rotate_branch hF, Polynomial.map_prod]
  apply congrArg (fun p => Polynomial.C (branch m F (e i)) * p)
  apply Finset.prod_equiv e
  · intro j
    simp [e.injective.eq_iff]
  · intro j _
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, map_neg,
      rotate_branch (W_invariant m)]
    rfl

private lemma interpolate_growth {F : ℍ → ℂ}
    (hF : ∀ i : Cosets m, branch m F i ∈ growth) (n : ℕ) :
    (interpolate m F).coeff n ∈ growth := by
  let L := Polynomial.lifts growth.subtype
  have hp : interpolate m F ∈ L := by
    unfold interpolate
    apply L.sum_mem
    intro i _
    apply L.mul_mem
    · exact Polynomial.C_mem_lifts growth.subtype ⟨_,hF i⟩
    · apply L.prod_mem
      intro j _
      exact L.add_mem (Polynomial.X_mem_lifts growth.subtype)
        (Polynomial.C_mem_lifts growth.subtype ⟨_, growth.neg_mem (W_growth m j.out⁻¹)⟩)
  obtain ⟨c,hc⟩ := (Polynomial.lifts_iff_coeff_lifts (f := growth.subtype) _).mp hp n
  rw [← hc]
  exact c.property

private lemma interpolate_mem {F : ℍ → ℂ} (hi : Invariant m F)
    (hF : ∀ i : Cosets m, branch m F i ∈ growth) :
    (interpolate m F).eval (W m) ∈ coordinateRing m := by
  have hj : J ∈ coordinateRing m := Algebra.subset_adjoin (by simp)
  have hw : W m ∈ coordinateRing m := Algebra.subset_adjoin (by simp)
  rw [Polynomial.eval_eq_sum_range]
  apply (coordinateRing m).sum_mem
  intro n _
  refine (coordinateRing m).mul_mem (full_mem hj (interpolate_growth m hF n) ?_)
    ((coordinateRing m).pow_mem hw _)
  intro A z
  have he := congrArg (fun p : Polynomial (ℍ → ℂ) => p.coeff n)
    (interpolate_invariant m hi A)
  change ((interpolate m F).map (rotate A)).coeff n = _ at he
  rw [Polynomial.coeff_map] at he
  exact congrFun he z

private def commonFactor : ℍ → ℂ :=
  ∏ j ∈ Finset.univ.erase (QuotientGroup.mk (1 : SL(2, ℤ)) : Cosets m),
    (W m + -branch m (W m) j)

private lemma interpolate_eval {F : ℍ → ℂ} (hi : Invariant m F) :
    (interpolate m F).eval (W m) = F * commonFactor m := by
  let o : Cosets m := QuotientGroup.mk 1
  unfold interpolate
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single_of_mem o (Finset.mem_univ _)]
  · simp only [o, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_add, Polynomial.eval_X, branch_eq hi, commonFactor]
  · intro i _ hio
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hio, Finset.mem_univ _⟩)
    simp only [o, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      branch_eq (W_invariant m), add_neg_cancel]

private lemma commonFactor_ne : commonFactor m ≠ 0 := by
  let o : Cosets m := QuotientGroup.mk 1
  have hh (j : Cosets m) (_ : j ∈ Finset.univ.erase o) : MDiff (W m + -branch m (W m) j) :=
    (growth.add_mem (show W m ∈ growth by
      have h := W_growth m 1
      simpa only [one_smul] using h) (growth.neg_mem (W_growth m j.out⁻¹))).1
  intro hz
  obtain ⟨j,hj,he⟩ := (UpperHalfPlane.prod_eq_zero_iff
    (s := Finset.univ.erase o) (f := fun j => W m + -branch m (W m) j) hh).mp hz
  have heq : W m = branch m (W m) j := sub_eq_zero.mp (by rwa [sub_eq_add_neg])
  have hmem := (W_stabilizer m j.out⁻¹).mp (fun z => congrFun heq.symm z)
  apply (Finset.mem_erase.mp hj).1
  calc
    j = QuotientGroup.mk j.out := (QuotientGroup.out_eq' j).symm
    _ = QuotientGroup.mk 1 := QuotientGroup.eq.mpr (by rw [mul_one]; exact hmem)

end


private lemma common_denominator :
    ∃ D ∈ coordinateRing m, D ≠ 0 ∧ MDiff D ∧
      ∀ F : ℍ → ℂ, Invariant m F →
      (∀ A : SL(2, ℤ), (fun z => F (A • z)) ∈ growth) → F * D ∈ coordinateRing m := by
  letI : Fintype (Cosets m) := Fintype.ofFinite _
  refine ⟨commonFactor m, ?_, commonFactor_ne m, ?_, ?_⟩
  · have h1 : Invariant m 1 := fun _ _ => rfl
    have h := interpolate_mem m h1 (fun _ => growth.one_mem)
    rwa [interpolate_eval m h1, one_mul] at h
  · have hW : W m ∈ growth := by simpa only [one_smul] using W_growth m 1
    have hD : commonFactor m ∈ growth := by
      unfold commonFactor
      exact growth.prod_mem fun j _ =>
        growth.add_mem hW (growth.neg_mem (W_growth m j.out⁻¹))
    exact hD.1
  · intro F hi hF
    have h := interpolate_mem m hi (fun i => hF i.out⁻¹)
    rwa [interpolate_eval m hi] at h

end Interpolation

private lemma growth_of_exponential {F : ℍ → ℂ} (hh : MDiff F)
    (c : ℝ) (hg : ∀ z : ℍ, c < z.im → ‖F z‖ ≤ Real.exp (c * z.im)) :
    F ∈ growth := by
  obtain ⟨n,hn⟩ := exists_nat_gt c
  obtain ⟨e,he,heq⟩ : ∃ e : ℍ → ℂ, Tendsto e atImInfty (𝓝 1) ∧
      ∀ z : ℍ, discriminant z = Periodic.qParam 1 z * e z :=
    ⟨_, tendsto_atImInfty_tprod_one_sub_eta_q_pow, discriminant_eq_q_prod⟩
  have hq : IsBoundedAtImInfty (fun z => F z * Periodic.qParam 1 z ^ n) := by
    refine isBoundedAtImInfty_iff.mpr ⟨1, c+1, fun z hz => ?_⟩
    rw [norm_mul, norm_pow, Periodic.norm_qParam, coe_im, div_one, ← Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_right (hg z (by linarith)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_one_iff, show c * z.im + (n : ℝ) *
      (-2 * Real.pi * z.im) = (c - n * (2 * Real.pi)) * z.im by ring]
    have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hn.le.trans (le_mul_of_one_le_right (by positivity) hπ))) z.im_pos.le
  refine ⟨hh,n,?_⟩
  have h : F * discriminant ^ n =
      (fun z => F z * Periodic.qParam 1 z ^ n) * e ^ n := by
    funext z
    simp only [Pi.mul_apply, Pi.pow_apply, heq, mul_pow, mul_assoc]
  rw [h]
  exact BoundedAtFilter.mul hq (bpow (he.isBigO_one ℝ) n)

private lemma powers_grow {u : ℍ → ℂ} (l : ℕ)
    (hu : AnalyticOnNhd ℂ (fun z => u (ofComplex z)) {z : ℂ | 0 < z.im})
    (hg : ∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖u (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im))
    (A : SL(2, ℤ)) : (fun z => (u ^ l) (A • z)) ∈ growth := by
  have hh : MDiff u := UpperHalfPlane.mdifferentiable_iff.mpr hu.differentiableOn
  have hs : MDiff (fun z : ℍ => u (A • z)) :=
    hh.comp (mdifferentiable_smul (g := (A : GL (Fin 2) ℝ)) (by simp))
  obtain ⟨c,_,hc⟩ := hg (mapGL ℚ A)
  rw [show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl, map_mapGL] at hc
  exact growth.pow_mem (growth_of_exponential hs c hc) l

def Sums (t : ℂ) (F : ℂ⟦X⟧) (a : ℂ) : Prop :=
  HasSum (fun n => PowerSeries.coeff n F * t ^ n) a

private lemma Sums.mul {t : ℂ} {F G : ℂ⟦X⟧} {a b : ℂ}
    (ha : Sums t F a) (hb : Sums t G b) :
    Sums t (F * G) (a * b) := by
  let u := fun n => PowerSeries.coeff n F * t ^ n
  let v := fun n => PowerSeries.coeff n G * t ^ n
  change HasSum u a at ha
  change HasSum v b at hb
  have he : (fun n => PowerSeries.coeff n (F * G) * t ^ n) =
      (fun n : ℕ => ∑ s ∈ Finset.HasAntidiagonal.antidiagonal n, u s.1 * v s.2) := by
    funext n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro s hs
    dsimp only [u, v]
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hs, pow_add, mul_mul_mul_comm]
  have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm
    ha.summable.norm hb.summable.norm).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha.summable.norm
    hb.summable.norm, ha.tsum_eq, hb.tsum_eq] at h
  rwa [Sums, he]

private lemma sums_one (t : ℂ) : Sums t 1 1 := by
  have h := hasSum_single (f := fun n : ℕ => PowerSeries.coeff n (1 : ℂ⟦X⟧) * t ^ n) 0
    (fun n hn => by rw [PowerSeries.coeff_one, if_neg hn, zero_mul])
  simpa [Sums, PowerSeries.coeff_one] using h

private lemma sums_expand (q : ℕ) (hq : q ≠ 0) (t : ℂ) (F : ℂ⟦X⟧) (a : ℂ) :
    Sums t (PowerSeries.expand q hq F) a ↔ Sums (t^q) F a := by
  let H := fun n => PowerSeries.coeff n (PowerSeries.expand q hq F) * t ^ n
  have hi : Function.Injective (fun n : ℕ => q * n) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) h
  have hz : ∀ n ∉ Set.range (fun m : ℕ => q * m), H n = 0 := by
    intro n hn
    have h : ¬ q ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
    dsimp only [H]
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h, zero_mul]
  have he : (H ∘ (fun n : ℕ => q * n)) = fun n => PowerSeries.coeff n F * (t ^ q) ^ n := by
    funext n
    simp only [Function.comp_apply, H, PowerSeries.coeff_expand_mul, pow_mul]
  change HasSum H a ↔ HasSum (fun n => PowerSeries.coeff n F * (t ^ q) ^ n) a
  rw [← hi.hasSum_iff hz, he]


def Expansion (f : ℍ → ℂ) (F : ℂ⟦X⟧) : Prop :=
  ∀ᶠ z : ℍ in atImInfty, Sums (Periodic.qParam 1 z) F (f z)

section Expansions

variable {f g : ℍ → ℂ} {F G : ℂ⟦X⟧}

private lemma Expansion.mul (hf : Expansion f F) (hg : Expansion g G) :
    Expansion (f * g) (F * G) := by
  filter_upwards [hf,hg] with z h k using Sums.mul h k

private lemma Expansion.add (hf : Expansion f F) (hg : Expansion g G) :
    Expansion (f + g) (F + G) := by
  filter_upwards [hf,hg] with z h k
  unfold Sums at h k
  simpa only [Sums, map_add, add_mul, Pi.add_apply] using h.add k

private lemma Expansion.pow (hf : Expansion f F) (n : ℕ) :
    Expansion (f ^ n) (F ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Eventually.of_forall fun _ => sums_one _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hf

private lemma expansion_const (c : ℂ) :
    Expansion (algebraMap ℂ (ℍ → ℂ) c) (algebraMap ℂ ℂ⟦X⟧ c) := by
  refine Eventually.of_forall fun z => ?_
  rw [PowerSeries.algebraMap_apply]
  change Sums _ (PowerSeries.C c) c
  have h := hasSum_single
    (f := fun n : ℕ => PowerSeries.coeff n (PowerSeries.C c) * Periodic.qParam 1 z ^ n)
    0 (fun n hn => by simp [PowerSeries.coeff_C,hn])
  simpa [Sums] using h

-- Extract the constant term by dominated convergence. Discarding a
-- vanishing term and dividing by q lets us repeat at every order.
private lemma first_term (a : ℕ → ℂ)
    (h : ∀ᶠ z : ℍ in atImInfty, HasSum (fun n => a n * Periodic.qParam 1 z ^ n) 0) :
    a 0 = 0 := by
  obtain ⟨w,hw⟩ := h.exists
  let q := fun z : ℍ => Periodic.qParam 1 z
  have ht : Tendsto q atImInfty (𝓝 0) := qParam_tendsto_atImInfty zero_lt_one
  have ht' : ∀ᶠ z : ℍ in atImInfty, ‖q z‖ < ‖q w‖ := by
    have hw' : 0 < ‖q w‖ := norm_pos_iff.mpr (Periodic.qParam_ne_zero _)
    exact ht.norm.eventually (gt_mem_nhds (by simpa using hw'))
  have hl : Tendsto (fun z : ℍ => ∑' n, a n * q z ^ n) atImInfty
      (𝓝 (∑' n, a n * (0 : ℂ) ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun z n => a n * q z ^ n) (g := fun n => a n * (0 : ℂ) ^ n)
      hw.summable.norm (fun n => (ht.pow n).const_mul (a n)) ?_
    filter_upwards [ht'] with z hz n
    change ‖a n * q z ^ n‖ ≤ ‖a n * q w ^ n‖
    rw [norm_mul,norm_mul,norm_pow,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le n) (norm_nonneg _)
  have hz : Tendsto (fun z : ℍ => ∑' n, a n * q z ^ n) atImInfty (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with z he using he.tsum_eq.symm
  have hc : HasSum (fun n => a n * (0 : ℂ) ^ n) (a 0) := by
    simpa using hasSum_single (f := fun n => a n * (0 : ℂ) ^ n) 0
      (fun n hn => by simp [zero_pow hn])
  exact hc.tsum_eq.symm.trans (tendsto_nhds_unique hl hz)

private lemma zero_series (a : ℕ → ℂ)
    (h : ∀ᶠ z : ℍ in atImInfty, HasSum (fun n => a n * Periodic.qParam 1 z ^ n) 0) :
    ∀ i, a i = 0 := by
  have hs (i : ℕ) : ∀ᶠ z : ℍ in atImInfty,
      HasSum (fun n => a (n+i) * Periodic.qParam 1 z ^ n) 0 := by
    induction i with
    | zero => simpa only [Nat.add_zero] using h
    | succ i ih =>
      have h0 := first_term (fun n => a (n+i)) ih
      rw [zero_add] at h0
      filter_upwards [ih] with z hz
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, zero_add, h0, zero_mul,
        sub_zero] at hz
      have hq : Periodic.qParam 1 z ≠ 0 := Periodic.qParam_ne_zero _
      have he (n : ℕ) : n + 1 + i = n + i.succ := by omega
      simpa only [he, pow_succ, ← mul_assoc, mul_inv_cancel_right₀ hq, zero_mul]
        using hz.mul_right (Periodic.qParam 1 z)⁻¹
  intro i
  simpa only [zero_add] using first_term (fun n => a (n+i)) (hs i)

theorem Expansion.unique (hf : Expansion f F) (hg : Expansion f G) : F = G := by
  apply PowerSeries.ext
  have hz : ∀ n, PowerSeries.coeff n F - PowerSeries.coeff n G = 0 := by
    apply zero_series
    filter_upwards [hf,hg] with z h₁ h₂
    unfold Sums at h₁ h₂
    simpa only [sub_mul, sub_self] using h₁.sub h₂
  exact fun n => sub_eq_zero.mp (hz n)

def AtInfinity (f : ℍ → ℂ) (F : ℂ⟦X⟧) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
    HasSum (fun n => PowerSeries.coeff n F *
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ n) (f z)

private lemma expansion_iff : Expansion f F ↔ AtInfinity f F := by
  constructor
  · intro h
    obtain ⟨B,hB⟩ := (atImInfty_mem _).mp h
    refine ⟨max 0 B, le_max_left _ _, fun z hz => ?_⟩
    have h' : Sums (Periodic.qParam 1 z) F (f z) := hB z ((le_max_right 0 B).trans hz.le)
    simpa only [Sums, Periodic.qParam, Complex.ofReal_one, div_one] using h'
  · rintro ⟨B,_,hB⟩
    apply (atImInfty_mem _).mpr
    refine ⟨B+1, fun z hz => ?_⟩
    change Sums (Periodic.qParam 1 z) F (f z)
    simpa only [Sums, Periodic.qParam, Complex.ofReal_one, div_one] using hB z (by linarith)

private lemma Expansion.ne_zero (hf : Expansion f F) (ha : MDiff f) (hne : f ≠ 0) :
    F ≠ 0 := by
  rintro rfl
  have hhigh : ∀ᶠ z : ℍ in atImInfty, f z = 0 := by
    filter_upwards [hf] with z h
    unfold Sums at h
    refine h.unique ?_
    simp
  obtain ⟨B,hB⟩ := (atImInfty_mem _).mp hhigh
  let C := max B 0
  let z : ℂ := ⟨0,C+1⟩
  have hz : C < z.im := by change C < C+1; linarith
  have hz' : 0 < z.im := lt_of_le_of_lt (le_max_right _ _) hz
  have he : f ∘ ofComplex =ᶠ[𝓝 z] 0 := by
    have ev : ∀ᶠ w : ℂ in 𝓝 z, C < w.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
    filter_upwards [ev] with w hw
    have hpos : 0 < w.im := lt_of_le_of_lt (le_max_right _ _) hw
    change f (ofComplex w) = 0
    apply hB
    rw [ofComplex_apply_of_im_pos hpos]
    exact le_trans (le_max_left _ _) hw.le
  have hol : AnalyticOnNhd ℂ (f ∘ ofComplex) {w : ℂ | 0 < w.im} :=
    fun _ hw => (UpperHalfPlane.mdifferentiable_iff.mp ha).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds hw)
  have connected : IsPreconnected {w : ℂ | 0 < w.im} :=
    (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have heq := hol.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    connected (show z ∈ {w : ℂ | 0 < w.im} from hz') he
  apply hne
  funext w
  simpa only [Function.comp_apply, ofComplex_apply, Pi.zero_apply] using heq
    (show (w : ℂ) ∈ {w : ℂ | 0 < w.im} from w.im_pos)

end Expansions

private abbrev E : ℂ⟦X⟧ := qExpansion 1 E₄ ^ 3

private lemma E_nonzero : E ≠ 0 := by
  apply pow_ne_zero
  intro h
  have h₄ : (qExpansion 1 E₄).coeff 0 = 1 := E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩
  rw [h, map_zero] at h₄
  exact zero_ne_one h₄

private lemma delta_expansion : Expansion discriminant (qExpansion 1 discriminant) :=
  Eventually.of_forall fun z =>
    ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL z

private lemma four_expansion : Expansion (E₄ : ℍ → ℂ) (qExpansion 1 E₄) :=
  Eventually.of_forall fun z =>
    ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL z

private lemma shifted_four_expansion [NeZero m] :
    Expansion (fun z => E₄ (dilate m z))
      (PowerSeries.expand m (NeZero.ne m) (qExpansion 1 E₄)) := by
  refine Eventually.of_forall fun z => ?_
  apply (sums_expand m _ _ _ _).mpr
  have he : Periodic.qParam 1 (dilate m z) = Periodic.qParam 1 z ^ m := by
    simp only [Periodic.qParam, dilate, coe_mk, Complex.ofReal_one, div_one,
      ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [← he]
  exact ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL (dilate m z)

-- Multiplying by a power of Δ on the analytic side and E₄³ on the
-- formal side avoids dividing by a function at an interior zero.
private def Link (n : ℕ) (f : ℍ → ℂ) (F : ℂ⟦X⟧) : Prop :=
  Expansion (f * discriminant ^ n) (F * E ^ n)

section LinkProperties

variable {n k : ℕ} {f g : ℍ → ℂ} {F G U V : ℂ⟦X⟧}

private lemma Link.add (h : Link n f F) (h' : Link n g G) :
    Link n (f+g) (F+G) := by
  rw [Link, add_mul, add_mul]
  exact Expansion.add h h'

private lemma Link.mul (h : Link n f F) (h' : Link k g G) :
    Link (n+k) (f*g) (F*G) := by
  rw [Link, pow_add, pow_add, mul_mul_mul_comm f g, mul_mul_mul_comm F G]
  exact Expansion.mul h h'

private lemma Link.pow (h : Link n f F) (k : ℕ) : Link (n*k) (f^k) (F^k) := by
  unfold Link at *
  simpa only [mul_pow, ← pow_mul, Nat.mul_assoc] using h.pow k

private lemma link_J : Link 1 J 1 := by
  have he : J * discriminant = (E₄ : ℍ → ℂ) ^ 3 := by
    funext z
    exact div_mul_cancel₀ _ (discriminant_ne_zero _)
  rw [Link, pow_one, pow_one, one_mul, he]
  exact four_expansion.pow 3

private lemma link_U (hU : U * E = qExpansion 1 discriminant) : Link 1 1 U := by
  rw [Link, pow_one, pow_one, one_mul, hU]
  exact delta_expansion

private lemma link_V [NeZero m]
    (hV : V * E = (PowerSeries.expand m (NeZero.ne m) (qExpansion 1 E₄)) ^ 3) :
    Link 1 (W m) V := by
  have he : W m * discriminant = (fun z => E₄ (dilate m z)) ^ 3 := by
    funext z
    exact div_mul_cancel₀ _ (discriminant_ne_zero _)
  rw [Link, pow_one, pow_one, he, hV]
  exact (shifted_four_expansion (m := m)).pow 3

private lemma link_scalar (c : ℂ) :
    Link 0 (algebraMap ℂ (ℍ → ℂ) c) (algebraMap ℂ ℂ⟦X⟧ c) := by
  simp only [Link, pow_zero, mul_one]
  exact expansion_const c

private lemma Link.left (h : Link n f F) (k : ℕ) : Link (n+k) (f*J^k) F := by
  simpa only [one_mul, one_pow, mul_one] using h.mul (link_J.pow k)

private lemma Link.right (h : Link n f F) (hU : U * E = qExpansion 1 discriminant) (k : ℕ) :
    Link (n+k) f (F*U^k) := by
  simpa only [one_mul, one_pow, mul_one] using h.mul ((link_U hU).pow k)

end LinkProperties

def coordinates (U V : ℂ⟦X⟧) : Subalgebra ℂ ℂ⟦X⟧ :=
  Algebra.adjoin ℂ ({U,V} : Set ℂ⟦X⟧)

section Passage

variable [NeZero m] {U V : ℂ⟦X⟧}
variable (hU : U * E = qExpansion 1 discriminant)
variable (hV : V * E = (PowerSeries.expand m (NeZero.ne m) (qExpansion 1 E₄)) ^ 3)

include hU hV in
private lemma to_formal {f : ℍ → ℂ} (hf : f ∈ coordinateRing m) :
    ∃ n : ℕ, ∃ F ∈ coordinates U V, Link n f F := by
  have hu : U ∈ coordinates U V := Algebra.subset_adjoin (by simp)
  have hv : V ∈ coordinates U V := Algebra.subset_adjoin (by simp)
  let D := coordinates U V
  unfold coordinateRing at hf
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    rcases (show f = J ∨ f = W m by simpa only [mem_insert_iff, mem_singleton_iff] using h)
      with rfl | rfl
    · exact ⟨1,1,D.one_mem,link_J⟩
    · exact ⟨1,V,hv,link_V hV⟩
  | algebraMap c => exact ⟨0,_,D.algebraMap_mem c,link_scalar c⟩
  | add f g _ _ h h' =>
    obtain ⟨n,F,hF,hn⟩ := h
    obtain ⟨k,G,hG,hk⟩ := h'
    have h₁ := hn.right hU k
    have h₂ := hk.right hU n
    rw [Nat.add_comm k n] at h₂
    exact ⟨n+k,_,D.add_mem (D.mul_mem hF (D.pow_mem hu k)) (D.mul_mem hG (D.pow_mem hu n)),
      h₁.add h₂⟩
  | mul f g _ _ h h' =>
    obtain ⟨n,F,hF,hn⟩ := h
    obtain ⟨k,G,hG,hk⟩ := h'
    exact ⟨n+k,_,D.mul_mem hF hG,hn.mul hk⟩

include hU hV in
private lemma to_analytic {F : ℂ⟦X⟧} (hF : F ∈ coordinates U V) :
    ∃ n : ℕ, ∃ f ∈ coordinateRing m, Link n f F := by
  have hj : J ∈ coordinateRing m := Algebra.subset_adjoin (by simp)
  have hw : W m ∈ coordinateRing m := Algebra.subset_adjoin (by simp)
  let D := coordinateRing m
  unfold coordinates at hF
  induction hF using Algebra.adjoin_induction with
  | mem F h =>
    rcases (show F = U ∨ F = V by simpa only [mem_insert_iff, mem_singleton_iff] using h)
      with rfl | rfl
    · exact ⟨1,1,D.one_mem,link_U hU⟩
    · exact ⟨1,W m,hw,link_V hV⟩
  | algebraMap c => exact ⟨0,_,D.algebraMap_mem c,link_scalar c⟩
  | add F G _ _ h h' =>
    obtain ⟨n,f,hf,hn⟩ := h
    obtain ⟨k,g,hg,hk⟩ := h'
    have h₁ := hn.left k
    have h₂ := hk.left n
    rw [Nat.add_comm k n] at h₂
    exact ⟨n+k,_,D.add_mem (D.mul_mem hf (D.pow_mem hj k)) (D.mul_mem hg (D.pow_mem hj n)),
      h₁.add h₂⟩
  | mul F G _ _ h h' =>
    obtain ⟨n,f,hf,hn⟩ := h
    obtain ⟨k,g,hg,hk⟩ := h'
    exact ⟨n+k,_,D.mul_mem hf hg,hn.mul hk⟩

private lemma J_holo : MDiff J := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact ((UpperHalfPlane.mdifferentiable_iff.mp (show MDiff (E₄ : ℍ → ℂ) from
    E₄.holo')).pow 3).div
    (UpperHalfPlane.mdifferentiable_iff.mp delta_holo)
    (fun z _ => discriminant_ne_zero (ofComplex z))

private lemma J_move (A : SL(2, ℤ)) (z : ℍ) : J (A • z) = J z := by
  rw [J, J, e_move, delta_move, zpow_ofNat, mul_pow, ← pow_mul,
    show (4 : ℕ) * 3 = 12 by rfl,
    mul_div_mul_left _ _ (pow_ne_zero _ (denom_ne_zero _ _))]

private lemma coordinate_reg {f : ℍ → ℂ} (hf : f ∈ coordinateRing m) :
    MDiff f ∧ Invariant m f := by
  unfold coordinateRing at hf
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    rcases (show f = J ∨ f = W m by simpa only [mem_insert_iff, mem_singleton_iff] using h)
      with rfl | rfl
    · exact ⟨J_holo,fun g z => J_move g.val z⟩
    · exact ⟨W_holo m,W_invariant m⟩
  | algebraMap c =>
    refine ⟨?_,fun _ _ => rfl⟩
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact differentiableOn_const (c : ℂ)
  | add f g _ _ h k =>
    refine ⟨?_,fun a z => ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact (UpperHalfPlane.mdifferentiable_iff.mp h.1).add
        (UpperHalfPlane.mdifferentiable_iff.mp k.1)
    · rw [Pi.add_apply, Pi.add_apply, h.2 a, k.2 a]
  | mul f g _ _ h k =>
    refine ⟨?_,fun a z => ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact (UpperHalfPlane.mdifferentiable_iff.mp h.1).mul
        (UpperHalfPlane.mdifferentiable_iff.mp k.1)
    · rw [Pi.mul_apply, Pi.mul_apply, h.2 a, k.2 a]

private lemma times_delta {f : ℍ → ℂ} (hf : MDiff f) (n : ℕ) :
    MDiff (f * discriminant ^ n) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact (UpperHalfPlane.mdifferentiable_iff.mp hf).mul
    ((UpperHalfPlane.mdifferentiable_iff.mp delta_holo).pow _)

include hU hV in
theorem realise_pair (a b : coordinates U V) :
    ∃ (A B : ℍ → ℂ) (Q : ℂ⟦X⟧), Q ≠ 0 ∧ MDiff A ∧ MDiff B ∧
      (∀ (g : Gamma0 m) z, A (g.val • z) * B z = A z * B (g.val • z)) ∧
      AtInfinity A (a.val * Q) ∧ AtInfinity B (b.val * Q) := by
  obtain ⟨n,f,hf,hn⟩ := to_analytic hU hV a.property
  obtain ⟨k,g,hg,hk⟩ := to_analytic hU hV b.property
  have hj : J ∈ coordinateRing m := Algebra.subset_adjoin (by simp)
  have h₁ := hn.left k
  have h₂ := hk.left n
  rw [Nat.add_comm k n] at h₂
  obtain ⟨hf',hi⟩ := coordinate_reg ((coordinateRing m).mul_mem hf
    ((coordinateRing m).pow_mem hj k))
  obtain ⟨hg',hi'⟩ := coordinate_reg ((coordinateRing m).mul_mem hg
    ((coordinateRing m).pow_mem hj n))
  refine ⟨_, _, E ^ (n+k), pow_ne_zero _ E_nonzero,
    times_delta hf' (n+k), times_delta hg' (n+k), ?_,
    expansion_iff.mp h₁, expansion_iff.mp h₂⟩
  intro A z
  change ((f * J ^ k) (A.val • z) * discriminant (A.val • z) ^ (n+k)) *
    ((g * J ^ n) z * discriminant z ^ (n+k)) =
    ((f * J ^ k) z * discriminant z ^ (n+k)) *
    ((g * J ^ n) (A.val • z) * discriminant (A.val • z) ^ (n+k))
  rw [hi A,hi' A]
  ring

include hU hV in
private lemma fraction_aux {f : ℍ → ℂ} {F : ℂ⟦X⟧}
    (hi : Invariant m f) (hg : ∀ A : SL(2, ℤ), (fun z => f (A • z)) ∈ growth)
    (hF : Expansion f F) :
    ∃ a b : coordinates U V, b.val ≠ 0 ∧ F * b.val = a.val := by
  obtain ⟨D,hD,hne,hd,hd'⟩ := common_denominator m
  obtain ⟨k,G,hG,hk⟩ := to_formal hU hV hD
  obtain ⟨n,P,hP,hn⟩ := to_formal hU hV (hd' f hi hg)
  have hu : U ∈ coordinates U V := Algebra.subset_adjoin (by simp)
  have h₁ := hk.right hU n
  have h₂ := hn.right hU k
  rw [Nat.add_comm n k] at h₂
  let S := coordinates U V
  refine ⟨⟨P * U ^ k, S.mul_mem hP (S.pow_mem hu k)⟩,
    ⟨G * U ^ n, S.mul_mem hG (S.pow_mem hu n)⟩, ?_, ?_⟩
  · have hD' : D * discriminant ^ (k+n) ≠ 0 := by
      intro he
      apply hne
      funext z
      have h0 := congrFun he z
      rw [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ (discriminant_ne_zero z))
    exact left_ne_zero_of_mul (Expansion.ne_zero h₁ (times_delta hd _) hD')
  · change F * (G * U ^ n) = P * U ^ k
    have h₃ := Expansion.mul hF h₁
    rw [← mul_assoc, ← mul_assoc] at h₃
    exact mul_right_cancel₀ (pow_ne_zero _ E_nonzero) (Expansion.unique h₃ h₂)

include hU hV in
theorem fraction {f : ℍ → ℂ} {F : ℂ⟦X⟧}
    (hi : Invariant m f) (hh : MDiff f)
    (hg : ∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖f (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im))
    (hF : AtInfinity f F) :
    ∃ a b : coordinates U V, b.val ≠ 0 ∧ F * b.val = a.val := by
  apply fraction_aux hU hV hi _ (expansion_iff.mpr hF)
  intro A
  have ha : AnalyticOnNhd ℂ (fun z => f (ofComplex z)) {z : ℂ | 0 < z.im} :=
    fun _ hz => (UpperHalfPlane.mdifferentiable_iff.mp hh).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
  simpa only [pow_one] using powers_grow 1 ha hg A

end Passage

section Orbit

open scoped Polynomial Polynomial.Bivariate Classical

private lemma bieval {A : Type} [CommRing A] [Algebra ℂ A] (x y : A) (p : ℂ[X][Y]) :
    Polynomial.aevalAeval x y p =
      (p.map (Polynomial.aeval (R := ℂ) x).toRingHom).eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,Polynomial.map_add,Polynomial.eval_add,hp,hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalAeval_C,
      Polynomial.aevalAeval_Y, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X] <;> rfl

section
variable (m) [NeZero m] [Fintype (Cosets m)]

private def orbit (f : ℍ → ℂ) : Polynomial (ℍ → ℂ) :=
  ∏ i : Cosets m, (Polynomial.X + Polynomial.C (-branch m f i))

private lemma orbit_invariant {f : ℍ → ℂ} (hi : Invariant m f) (A : SL(2, ℤ)) :
    (orbit m f).map (rotate A) = orbit m f := by
  let e : Equiv.Perm (Cosets m) := MulAction.toPerm A⁻¹
  unfold orbit
  rw [Polynomial.map_prod]
  refine Fintype.prod_equiv e _ _ fun i => ?_
  rw [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,map_neg,rotate_branch hi]
  <;> rfl

private lemma orbit_coeff_growth {f : ℍ → ℂ}
    (hg : ∀ A : SL(2, ℤ), (fun z => f (A • z)) ∈ growth) (n : ℕ) :
    (orbit m f).coeff n ∈ growth := by
  let L := Polynomial.lifts growth.subtype
  have h : orbit m f ∈ L := by
    unfold orbit
    apply L.prod_mem
    intro i _
    exact L.add_mem (Polynomial.X_mem_lifts growth.subtype)
      (Polynomial.C_mem_lifts growth.subtype ⟨_, growth.neg_mem (hg i.out⁻¹)⟩)
  obtain ⟨v,hv⟩ := (Polynomial.lifts_iff_coeff_lifts (f := growth.subtype) _).mp h n
  rw [← hv]
  exact v.property

private lemma orbit_lifts {f : ℍ → ℂ} (hi : Invariant m f)
    (hg : ∀ A : SL(2, ℤ), (fun z => f (A • z)) ∈ growth) :
    orbit m f ∈ Polynomial.lifts (Polynomial.aeval (R := ℂ) J).toRingHom := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  have hJ : J ∈ Algebra.adjoin ℂ ({J} : Set (ℍ → ℂ)) := Algebra.subset_adjoin (by simp)
  apply Algebra.adjoin_mem_exists_aeval ℂ J
  refine full_mem hJ (orbit_coeff_growth m hg n) ?_
  intro A z
  have h := congrArg (fun p : Polynomial (ℍ → ℂ) => p.coeff n) (orbit_invariant m hi A)
  change ((orbit m f).map (rotate A)).coeff n = _ at h
  rw [Polynomial.coeff_map] at h
  exact congrFun h z

private lemma orbit_root {f : ℍ → ℂ} (hi : Invariant m f) :
    (orbit m f).eval f = 0 := by
  unfold orbit
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk (1 : SL(2, ℤ)) : Cosets m))
  rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,branch_eq hi,add_neg_cancel]

end

variable [NeZero m]

private lemma monic_aux {f : ℍ → ℂ} (hi : Invariant m f)
    (hg : ∀ A : SL(2, ℤ), (fun z => f (A • z)) ∈ growth) :
    ∃ p : ℂ[X][Y], p.Monic ∧ Polynomial.aevalAeval J f p = 0 := by
  letI : Fintype (Cosets m) := Fintype.ofFinite _
  have hm : (orbit m f).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _
  obtain ⟨p,hp,_,hp'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (orbit_lifts m hi hg) hm
  exact ⟨p,hp',by rw [bieval,hp,orbit_root m hi]⟩

-- The substitution (J,W) ↦ (1/U,V/U) does not collapse a monic
-- relation. Specialising the first variable to one is unchanged by
-- clearing each extra factor of U, including for sums of unequal degree.
private def project : ℂ[X][Y] →+* ℂ[X] :=
  Polynomial.mapRingHom (Polynomial.evalRingHom 1)

private lemma project_x : project (Polynomial.C Polynomial.X) = 1 := by
  change Polynomial.map (Polynomial.evalRingHom (1 : ℂ))
    (Polynomial.C Polynomial.X) = 1
  simp

private def Chart (m : ℕ) [NeZero m] (U V : ℂ⟦X⟧) (p : ℂ[X][Y]) : Prop :=
  ∃ n : ℕ, ∃ q : ℂ[X][Y], project q = project p ∧
    Link n (Polynomial.aevalAeval J (W m) p) (Polynomial.aevalAeval U V q)

variable {U V : ℂ⟦X⟧} {p q : ℂ[X][Y]}

private lemma Chart.mul (hp : Chart m U V p) (hq : Chart m U V q) :
    Chart m U V (p*q) := by
  obtain ⟨a,r,hr,h⟩ := hp
  obtain ⟨b,s,hs,h'⟩ := hq
  refine ⟨a+b,r*s,by rw [map_mul,map_mul,hr,hs],?_⟩
  rw [map_mul,map_mul]
  exact h.mul h'

private lemma Chart.pow (hp : Chart m U V p) (k : ℕ) :
    Chart m U V (p^k) := by
  obtain ⟨a,r,hr,h⟩ := hp
  refine ⟨a*k,r^k,by rw [map_pow,map_pow,hr],?_⟩
  rw [map_pow,map_pow]
  exact h.pow k

private lemma Chart.add (hp : Chart m U V p) (hq : Chart m U V q)
    (hU : U * E = qExpansion 1 discriminant) : Chart m U V (p+q) := by
  obtain ⟨a,r,hr,h⟩ := hp
  obtain ⟨b,s,hs,h'⟩ := hq
  let x : ℂ[X][Y] := Polynomial.C Polynomial.X
  have hx : project x = 1 := project_x
  refine ⟨a+b,r*x^b + s*x^a,?_,?_⟩
  · simp only [map_add, map_mul, map_pow, hr, hs, hx, one_pow, mul_one]
  · have h₁ := h.right hU b
    have h₂ := h'.right hU a
    rw [Nat.add_comm b a] at h₂
    simp only [map_add, map_mul, map_pow, x, Polynomial.aevalAeval_X]
    exact h₁.add h₂

private lemma chart_all (hU : U * E = qExpansion 1 discriminant)
    (hV : V * E = (PowerSeries.expand m (NeZero.ne m) (qExpansion 1 E₄)) ^ 3)
    (P : ℂ[X][Y]) : Chart m U V P := by
  have hx : Chart m U V (Polynomial.C Polynomial.X) := by
    refine ⟨1,1,by rw [project_x,map_one],?_⟩
    rw [Polynomial.aevalAeval_X,map_one]
    exact link_J
  have hy : Chart m U V Polynomial.X := by
    refine ⟨1,Polynomial.X,rfl,?_⟩
    rw [Polynomial.aevalAeval_Y,Polynomial.aevalAeval_Y]
    exact link_V hV
  have hc (c : ℂ) : Chart m U V (Polynomial.C (Polynomial.C c)) := by
    refine ⟨0,Polynomial.C (Polynomial.C c),rfl,?_⟩
    rw [Polynomial.aevalAeval_C,Polynomial.aevalAeval_C,Polynomial.aeval_C,Polynomial.aeval_C]
    exact link_scalar c
  have hC (A : ℂ[X]) : Chart m U V (Polynomial.C A) := by
    induction A using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [map_add]
      exact hf.add hg hU
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
      exact (hc c).mul (hx.pow k)
  induction P using Polynomial.induction_on' with
  | add f g hf hg => exact hf.add hg hU
  | monomial k A =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    exact (hC A).mul (hy.pow k)

theorem dependent (hU : U * E = qExpansion 1 discriminant)
    (hV : V * E = (PowerSeries.expand m (NeZero.ne m) (qExpansion 1 E₄)) ^ 3) :
    ∃ p : ℂ[X][Y], p ≠ 0 ∧ Polynomial.aevalAeval U V p = 0 := by
  obtain ⟨p,hp,he⟩ := monic_aux (W_invariant m) (W_growth m)
  obtain ⟨n,q,hq,h⟩ := chart_all hU hV p
  refine ⟨q, ?_, ?_⟩
  · intro h0
    have hn : project p ≠ 0 := (hp.map (Polynomial.evalRingHom (1 : ℂ))).ne_zero
    exact hn (by rw [← hq,h0,map_zero])
  · unfold Link at h
    rw [he,zero_mul] at h
    have hz : Expansion 0 0 := by
      exact Eventually.of_forall fun _ => by simp [Sums]
    exact (mul_eq_zero.mp (h.unique hz)).resolve_right (pow_ne_zero _ E_nonzero)

end Orbit

end Algebraic
end A1Fractions
end

noncomputable section
namespace KummerComparison

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open Filter Topology Function
open scoped MatrixGroups PowerSeries Manifold

def Sums (t : ℂ) (F : ℂ⟦X⟧) (a : ℂ) : Prop :=
  HasSum (fun n => PowerSeries.coeff n F * t ^ n) a

private lemma Sums.mul {t : ℂ} {F G : ℂ⟦X⟧} {a b : ℂ}
    (ha : Sums t F a) (hb : Sums t G b) :
    Sums t (F * G) (a * b) := by
  let u := fun n => PowerSeries.coeff n F * t ^ n
  let v := fun n => PowerSeries.coeff n G * t ^ n
  change HasSum u a at ha
  change HasSum v b at hb
  have he : (fun n => PowerSeries.coeff n (F * G) * t ^ n) =
      (fun n : ℕ => ∑ s ∈ Finset.HasAntidiagonal.antidiagonal n, u s.1 * v s.2) := by
    funext n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro s hs
    dsimp only [u, v]
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hs, pow_add, mul_mul_mul_comm]
  have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm
    ha.summable.norm hb.summable.norm).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha.summable.norm
    hb.summable.norm, ha.tsum_eq, hb.tsum_eq] at h
  rwa [Sums, he]

private lemma sums_one (t : ℂ) : Sums t 1 1 := by
  have h := hasSum_single (f := fun n : ℕ => PowerSeries.coeff n (1 : ℂ⟦X⟧) * t ^ n) 0
    (fun n hn => by rw [PowerSeries.coeff_one, if_neg hn, zero_mul])
  simpa [Sums, PowerSeries.coeff_one] using h

private lemma sums_rescale (ξ t : ℂ) (F : ℂ⟦X⟧) (a : ℂ)
    (h : Sums (ξ * t) F a) : Sums t (PowerSeries.rescale ξ F) a := by
  have e : (fun n => PowerSeries.coeff n (PowerSeries.rescale ξ F) * t ^ n) =
      (fun n => PowerSeries.coeff n F * (ξ * t)^n) := by
    funext n
    rw [PowerSeries.coeff_rescale, mul_pow]
    ring
  rwa [Sums, e]

def parameter (z : ℍ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))

def AtInfinity (f : ℍ → ℂ) (F : ℂ⟦X⟧) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, C < z.im → Sums (parameter z) F (f z)

def root (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

def Regular (u : ℍ → ℂ) : Prop :=
  AnalyticOnNhd ℂ (fun z : ℂ => u (ofComplex z)) {z : ℂ | 0 < z.im}

def Nonvanishing (u : ℍ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, C < z.im → u z ≠ 0

def CuspGrowth (u : ℍ → ℂ) : Prop :=
  ∀ g : GL (Fin 2) ℚ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, C < z.im →
    ‖u (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (C * z.im)

private lemma growth_mul {u v : ℍ → ℂ} (hu : CuspGrowth u) (hv : CuspGrowth v) :
    CuspGrowth (fun z => u z * v z) := by
  intro g
  obtain ⟨C, hC, hc⟩ := hu g
  obtain ⟨D, hD, hd⟩ := hv g
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  intro z hz
  rw [_root_.norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (hc z (by linarith)) (hd z (by linarith))
    (norm_nonneg _) (Real.exp_pos _).le

variable {m l : ℕ} [NeZero l]

def Multiplier (x : Gamma0 m → ZMod l) (u : ℍ → ℂ) : Prop :=
  ∀ (a : Gamma0 m) (z : ℍ), u ((a : SL(2, ℤ)) • z) = root l ^ (x a).val * u z

def Represents (x : Gamma0 m → ZMod l) (F : ℂ⟦X⟧) : Prop :=
  ∃ u : ℍ → ℂ, Regular u ∧ Nonvanishing u ∧ CuspGrowth u ∧
    AtInfinity (fun z => u z ^ l) F ∧ Multiplier x u

private lemma root_primitive : IsPrimitiveRoot (root l) l :=
  Complex.isPrimitiveRoot_exp l (NeZero.ne l)

private lemma root_inj {x y : ZMod l} (h : root l ^ x.val = root l ^ y.val) : x = y :=
  ZMod.val_injective l (root_primitive.pow_inj x.val_lt y.val_lt h)

private lemma high (C : ℝ) (hC : 0 ≤ C) : ∃ z : ℍ, C < z.im := by
  refine ⟨⟨⟨0, C + 1⟩, by change 0 < C + 1; linarith⟩, ?_⟩
  change C < C + 1
  linarith

private lemma periodic_of_shift {f : ℍ → ℂ} {d : ℕ}
    (hf : ∀ z : ℍ, f (ModularGroup.T ^ (d : ℤ) • z) = f z) :
    Periodic (f ∘ ofComplex) (d : ℝ) := by
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + (d : ℝ) : ℂ).im := by simpa using hw
    rw [comp_apply, comp_apply, ofComplex_apply_of_im_pos hw', ofComplex_apply_of_im_pos hw]
    have he : (⟨w + (d : ℝ),hw'⟩ : ℍ) =
        ModularGroup.T ^ (d : ℤ) • (⟨w,hw⟩ : ℍ) := by
      rw [modular_T_zpow_smul]
      ext
      simp [add_comm]
    rw [he, hf]
  · have hw' : (w + (d : ℝ) : ℂ).im ≤ 0 := by simpa using le_of_not_gt hw
    simp only [comp_apply, ofComplex_apply_of_im_nonpos hw',
      ofComplex_apply_of_im_nonpos (le_of_not_gt hw)]

private lemma phase_add (x y : ZMod l) :
    root l ^ (x+y).val = root l ^ x.val * root l ^ y.val := by
  rw [← pow_add]
  apply pow_eq_pow_of_modEq _ (root_primitive (l := l)).pow_eq_one
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_add, ZMod.natCast_zmod_val]

private lemma phase_power (x : ZMod l) : (root l ^ x.val) ^ l = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, root_primitive.pow_eq_one, one_pow]

private lemma product {x y : Gamma0 m → ZMod l} {F G : ℂ⟦X⟧}
    (hx : Represents x F) (hy : Represents y G) : Represents (x+y) (F*G) := by
  obtain ⟨u, hu, ⟨C,hC,hc⟩, gu, ⟨A,hA,ha⟩, tu⟩ := hx
  obtain ⟨v, hv, ⟨D,_,hd⟩, gv, ⟨B,_,hb⟩, tv⟩ := hy
  refine ⟨fun z => u z * v z, fun z hz => (hu z hz).mul (hv z hz),
    ⟨max C D, hC.trans (le_max_left _ _), ?_⟩, growth_mul gu gv,
    ⟨max A B, hA.trans (le_max_left _ _), ?_⟩, ?_⟩
  · intro z hz
    exact mul_ne_zero (hc z (max_lt_iff.mp hz).1) (hd z (max_lt_iff.mp hz).2)
  · intro z hz
    dsimp only
    rw [mul_pow]
    exact Sums.mul (ha z (max_lt_iff.mp hz).1) (hb z (max_lt_iff.mp hz).2)
  · intro g z
    dsimp only
    rw [tu g z, tv g z, Pi.add_apply, phase_add, mul_mul_mul_comm]

private def move (C : ℝ) (hC : 0 ≤ C) (z : ℍ) : ℍ :=
  ⟨(C : ℂ) * Complex.I + (z : ℂ), by simpa using add_pos_of_nonneg_of_pos hC z.im_pos⟩

private lemma moved (C : ℝ) (hC : 0 ≤ C) (z : ℍ) : (move C hC z).im = C + z.im := by
  change ((C : ℂ) * Complex.I + (z : ℂ)).im = _
  simp

private lemma shifted {h C : ℝ} (hC : 0 ≤ C) {F : ℂ⟦X⟧} {u : ℍ → ℂ}
    (hf : ∀ z : ℍ, C < z.im → Sums (Periodic.qParam h z) F (u z)) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ z : ℍ,
      Sums (Periodic.qParam h z) (PowerSeries.rescale t F) (u (move C hC z)) := by
  let t := Periodic.qParam h ((C : ℂ) * Complex.I)
  refine ⟨t, Complex.exp_ne_zero _, fun z => sums_rescale _ _ _ _ ?_⟩
  have eq : t * Periodic.qParam h z = Periodic.qParam h (move C hC z) := by
    dsimp only [t, Periodic.qParam, move]
    rw [mul_add, add_div, Complex.exp_add]
  rw [eq]
  exact hf _ (by rw [moved]; linarith [z.im_pos])

private lemma sums_zero {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C) {F : ℂ⟦X⟧}
    (hf : ∀ z : ℍ, C < z.im → Sums (Periodic.qParam h z) F 0) : F = 0 := by
  obtain ⟨t, ht, hs⟩ := shifted hC (u := fun _ => 0) hf
  have hper : Periodic ((0 : ℍ → ℂ) ∘ ofComplex) h := fun _ => rfl
  have hd : MDiff (0 : ℍ → ℂ) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact differentiableOn_const _
  have ha := analyticAt_cuspFunction_zero hh hper hd zero_form_isBoundedAtImInfty
  letI : FunLike (ℍ → ℂ) ℍ ℂ := ⟨id, fun _ _ e => e⟩
  apply PowerSeries.ext
  intro n
  have hsum : ∀ z : ℍ, HasSum (fun k : ℕ =>
      PowerSeries.coeff k (PowerSeries.rescale t F) • Periodic.qParam h z ^ k)
      ((0 : ℍ → ℂ) z) := hs
  have eq := UpperHalfPlane.qExpansion_coeff_unique (F := ℍ → ℂ)
    (0 : ℍ → ℂ) hh ha hsum n
  change PowerSeries.coeff n (PowerSeries.rescale t F) =
    PowerSeries.coeff n (qExpansion h (0 : ℍ → ℂ)) at eq
  rw [qExpansion_zero, map_zero, PowerSeries.coeff_rescale] at eq
  rw [map_zero]
  exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ ht)

private lemma bounded_root {u : ℍ → ℂ} {F : ℂ⟦X⟧}
    (hf : AtInfinity (fun z => u z ^ l) F) : IsBoundedAtImInfty u := by
  obtain ⟨C, hC, h⟩ := hf
  have h' : ∀ z : ℍ, C < z.im → Sums (Periodic.qParam 1 z) F (u z ^ l) := by
    simpa only [Periodic.qParam, Complex.ofReal_one, div_one, parameter] using h
  obtain ⟨t, _, hs⟩ := shifted hC (u := fun z => u z ^ l) h'
  have hb : IsBoundedAtImInfty (fun z => u (move C hC z) ^ l) :=
    isBoundedAtImInfty_of_hasSum_qExpansion (h := 1)
      (c := fun n => PowerSeries.coeff n (PowerSeries.rescale t F)) zero_lt_one hs
  obtain ⟨M, A, hM⟩ := isBoundedAtImInfty_iff.mp hb
  refine isBoundedAtImInfty_iff.mpr ⟨max M 1, C + max A 1, ?_⟩
  intro z hz
  have hi : ((z : ℂ) - (C : ℂ) * Complex.I).im = z.im - C := by simp
  let w : ℍ := ⟨(z : ℂ) - (C : ℂ) * Complex.I, by
    rw [hi]; linarith [le_max_right A (1 : ℝ)]⟩
  have hw : A ≤ w.im := by
    change A ≤ ((z : ℂ) - (C : ℂ) * Complex.I).im
    rw [hi]; linarith [le_max_left A (1 : ℝ)]
  have eq : move C hC w = z := by
    apply UpperHalfPlane.ext
    change (C : ℂ) * Complex.I + ((z : ℂ) - (C : ℂ) * Complex.I) = (z : ℂ)
    ring
  have hle := hM w hw
  rw [eq, norm_pow] at hle
  rcases le_total ‖u z‖ 1 with small | large
  · exact small.trans (le_max_right _ _)
  · exact (le_self_pow₀ large (NeZero.ne l)).trans (hle.trans (le_max_left _ _))

private lemma mdiff {u : ℍ → ℂ} (hu : Regular u) : MDiff u :=
  UpperHalfPlane.mdifferentiable_iff.mpr fun z hz => (hu z hz).differentiableAt.differentiableWithinAt

private lemma Sums.pow {t : ℂ} {F : ℂ⟦X⟧} {a : ℂ} (h : Sums t F a) (n : ℕ) :
    Sums t (F ^ n) (a ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using sums_one t
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

def Fractions (m : ℕ) (D : Subalgebra ℂ ℂ⟦X⟧) : Prop :=
  ∀ (f : ℍ → ℂ) F, (∀ (a : Gamma0 m) z, f (a.val • z) = f z) →
    MDiff f → CuspGrowth f → AtInfinity f F → ∃ a b : D, b.val ≠ 0 ∧ F * b.val = a.val

def Clear (m : ℕ) (D : Subalgebra ℂ ℂ⟦X⟧) : Prop :=
  ∀ a b : D, ∃ (A B : ℍ → ℂ) (E : ℂ⟦X⟧), E ≠ 0 ∧ MDiff A ∧ MDiff B ∧
    (∀ (g : Gamma0 m) z, A (g.val • z) * B z = A z * B (g.val • z)) ∧
    AtInfinity A (a.val * E) ∧ AtInfinity B (b.val * E)

def Rel (l : ℕ) (D : Subalgebra ℂ ℂ⟦X⟧) (f g : ℂ⟦X⟧) : Prop :=
  ∃ a b : D, a.val ≠ 0 ∧ f * a.val ^ l = g * b.val ^ l

variable {D : Subalgebra ℂ ℂ⟦X⟧}

private lemma regular {u : ℍ → ℂ} (hu : MDiff u) : Regular u := fun z hz =>
  (UpperHalfPlane.mdifferentiable_iff.mp hu).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)

private lemma AtInfinity.mul {F G : ℂ⟦X⟧} {f g : ℍ → ℂ} (hf : AtInfinity f F)
    (hg : AtInfinity g G) : AtInfinity (f * g) (F * G) := by
  obtain ⟨A,ha,H⟩ := hf
  obtain ⟨B,_,K⟩ := hg
  exact ⟨max A B, ha.trans (le_max_left _ _), fun z hz =>
    Sums.mul (H z (max_lt_iff.mp hz).1) (K z (max_lt_iff.mp hz).2)⟩

private lemma AtInfinity.pow {F : ℂ⟦X⟧} {f : ℍ → ℂ} (hf : AtInfinity f F) (n : ℕ) :
    AtInfinity (f ^ n) (F ^ n) := by
  obtain ⟨A,ha,H⟩ := hf
  exact ⟨A, ha, fun z hz => Sums.pow (H z hz) n⟩

private lemma AtInfinity.same_series {F G : ℂ⟦X⟧} {f : ℍ → ℂ} (hf : AtInfinity f F)
    (hg : AtInfinity f G) : F = G := by
  obtain ⟨A, ha, H⟩ := hf
  obtain ⟨B, _, K⟩ := hg
  apply sub_eq_zero.mp
  apply sums_zero zero_lt_one (ha.trans (le_max_left A B))
  intro z hz
  have h := H z (max_lt_iff.mp hz).1
  have k := K z (max_lt_iff.mp hz).2
  unfold Sums at h k ⊢
  simpa only [Periodic.qParam, Complex.ofReal_one, div_one, parameter,
    map_sub, sub_mul, sub_self] using h.sub k

private lemma AtInfinity.same_function {F : ℂ⟦X⟧} {u v : ℍ → ℂ}
    (hf : AtInfinity u F) (hg : AtInfinity v F) (hu : Regular u) (hv : Regular v) :
    u = v := by
  obtain ⟨A, ha, H⟩ := hf
  obtain ⟨B, _, K⟩ := hg
  have hd := ha.trans (le_max_left A B)
  obtain ⟨a, h⟩ := high (max A B) hd
  have he : (fun z : ℂ => u (ofComplex z)) =ᶠ[𝓝 (a : ℂ)] (fun z => v (ofComplex z)) := by
    have ev : ∀ᶠ z : ℂ in 𝓝 (a : ℂ), max A B < z.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds h
    filter_upwards [ev] with z hz
    have hz' : max A B < (ofComplex z).im := by
      rw [ofComplex_apply_of_im_pos (hd.trans_lt hz)]
      exact hz
    exact HasSum.unique (H _ (max_lt_iff.mp hz').1) (K _ (max_lt_iff.mp hz').2)
  have hconn : IsPreconnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have eq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hu hv hconn
    (show (a : ℂ) ∈ {z : ℂ | 0 < z.im} from a.im_pos) he
  funext z
  simpa only [ofComplex_apply] using eq (show (z : ℂ) ∈ {w : ℂ | 0 < w.im} from z.im_pos)

private lemma AtInfinity.function_ne {F : ℂ⟦X⟧} {f : ℍ → ℂ}
    (hf : AtInfinity f F) (hn : F ≠ 0) : f ≠ 0 := by
  intro h
  rw [h] at hf
  exact hn (hf.same_series ⟨0, le_rfl, fun z _ => by simp [Sums]⟩)

private lemma Represents.nonzero {x : Gamma0 m → ZMod l} {F : ℂ⟦X⟧}
    (h : Represents x F) : F ≠ 0 := by
  obtain ⟨u, _, ⟨C,hC,hc⟩, _, ⟨A, _, ha⟩, _⟩ := h
  obtain ⟨z,hz⟩ := high (max C A) (hC.trans (le_max_left _ _))
  intro he
  have h := ha z (max_lt_iff.mp hz).2
  rw [he] at h
  exact pow_ne_zero l (hc z (max_lt_iff.mp hz).1) (HasSum.unique h (by simp [Sums]))

private lemma CuspGrowth.pow {u : ℍ → ℂ} (hu : CuspGrowth u) (n : ℕ) :
    CuspGrowth (u ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact fun _ => ⟨0, le_rfl, fun z _ => by simp⟩
  | succ n ih =>
    rw [pow_succ]
    exact growth_mul ih hu

private lemma Represents.fraction {x : Gamma0 m → ZMod l} {F : ℂ⟦X⟧}
    (hx : Represents x F) (fr : Fractions m D) : ∃ a b : D, b.val ≠ 0 ∧ F * b.val = a.val := by
  obtain ⟨u, hu, _, gu, hf, tu⟩ := hx
  apply fr (u ^ l) F _ _ (gu.pow l) hf
  · intro a z
    rw [Pi.pow_apply, tu a z, mul_pow, phase_power, one_mul, Pi.pow_apply]
  · exact mdiff (fun z hz => (hu z hz).pow _)

private lemma same_to_rel {x : Gamma0 m → ZMod l} {F G : ℂ⟦X⟧}
    (fr : Fractions m D) (hx : Represents x F) (hy : Represents x G) :
    Rel l D F G := by
  obtain ⟨a, b, hb, hG⟩ := hy.fraction fr
  have ha : a.val ≠ 0 := hG ▸ mul_ne_zero hy.nonzero hb
  obtain ⟨u, hu, _, gu, hf, tu⟩ := hx
  obtain ⟨v, hv, _, gv, hg, tv⟩ := hy
  let w := u * v ^ (l - 1)
  have hl : l - 1 + 1 = l := Nat.sub_add_cancel (NeZero.pos l)
  have hi (a : Gamma0 m) (z : ℍ) : w (a.val • z) = w z := by
    simp only [w, Pi.mul_apply, Pi.pow_apply, tu a, tv a, mul_pow]
    rw [mul_mul_mul_comm, ← pow_succ', hl, phase_power, one_mul]
  have hw : MDiff w := mdiff (fun z hz => (hu z hz).mul ((hv z hz).pow _))
  have gw : CuspGrowth w := growth_mul gu (gv.pow _)
  have bw : IsBoundedAtImInfty w := (boundedAtImInftySubalgebra ℂ).mul_mem
    (bounded_root hf) ((boundedAtImInftySubalgebra ℂ).pow_mem (bounded_root hg) _)
  have per : Periodic (w ∘ ofComplex) (1 : ℝ) := by
    have hp : ∀ z : ℍ, w (ModularGroup.T ^ ((1 : ℕ) : ℤ) • z) = w z := by
      intro z
      rw [Nat.cast_one, zpow_one]
      exact hi ⟨ModularGroup.T, Gamma0_mem.mpr (by simp [ModularGroup.T])⟩ z
    simpa only [Nat.cast_one] using periodic_of_shift (d := 1) hp
  let H := qExpansion 1 w
  have hH : AtInfinity w H := by
    refine ⟨0, le_rfl, fun z _ => ?_⟩
    simpa only [H, Sums, parameter, smul_eq_mul, Periodic.qParam, Complex.ofReal_one, div_one]
      using UpperHalfPlane.hasSum_qExpansion zero_lt_one per hw bw z
  have he : H ^ l = F * G ^ (l-1) := by
    have heq : w ^ l = u ^ l * (v ^ l) ^ (l-1) := by
      unfold w
      rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    have h := hH.pow l
    rw [heq] at h
    exact h.same_series (hf.mul (hg.pow _))
  obtain ⟨c, d, hd, hc⟩ := fr w H hi hw gw hH
  refine ⟨a * d, c * b, mul_ne_zero ha hd, ?_⟩
  change F * (a.val * d.val) ^ l = G * (c.val * b.val) ^ l
  have key : F * G ^ l = G * H ^ l := by
    rw [he, mul_left_comm G, ← pow_succ', hl]
  rw [← hG, ← hc, mul_pow, mul_pow, mul_pow, mul_pow]
  linear_combination (b.val ^ l * d.val ^ l) * key

private lemma root_ratio {f g : ℍ → ℂ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ l) (hf : MDiff f) (hg : MDiff g)
    (hp : f ^ l = g ^ l) : ∃ c : ℂ, ∀ z, f z = c * g z := by
  let D := fun (i : ℕ) (z : ℍ) => f z - ζ ^ i * g z
  have hD (i : ℕ) : MDiff (D i) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (UpperHalfPlane.mdifferentiable_iff.mp hf).sub
      ((differentiableOn_const _).mul (UpperHalfPlane.mdifferentiable_iff.mp hg))
  have hz : ∏ i ∈ Finset.range l, D i = 0 := by
    funext z
    rw [Finset.prod_apply, Pi.zero_apply]
    have he : f z ^ l = g z ^ l := congrFun hp z
    by_cases hg0 : g z = 0
    · have hf0 : f z = 0 := by
        rw [hg0, zero_pow (NeZero.ne l)] at he
        exact (pow_eq_zero_iff (NeZero.ne l)).mp he
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (NeZero.pos l))
      simp [D, hf0, hg0]
    · have hr : (f z / g z) ^ l = 1 := by
        rw [div_pow, he, div_self (pow_ne_zero _ hg0)]
      obtain ⟨i, hi, hi'⟩ := hζ.eq_pow_of_pow_eq_one hr
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (sub_eq_zero.mpr
        ((div_eq_iff hg0).mp hi'.symm))
  obtain ⟨i, _, hi⟩ := (UpperHalfPlane.prod_eq_zero_iff
    (s := Finset.range l) (f := D) (fun i _ => hD i)).mp hz
  exact ⟨ζ ^ i, fun z => sub_eq_zero.mp (congrFun hi z)⟩

private lemma rel_to_same {x y : Gamma0 m → ZMod l} {F G : ℂ⟦X⟧}
    (cl : Clear m D) (hx : Represents x F) (hy : Represents y G) (rel : Rel l D F G) :
    x = y := by
  obtain ⟨a, b, ha, he⟩ := rel
  have hb : b.val ≠ 0 := by
    intro eq
    rw [eq, zero_pow (NeZero.ne l), mul_zero] at he
    exact mul_ne_zero hx.nonzero (pow_ne_zero l ha) he
  obtain ⟨A, B, E, hE, hA, hB, hAB, hAE, hBE⟩ := cl a b
  have hF := hx.nonzero
  obtain ⟨u, hu, _, _, hf, tu⟩ := hx
  obtain ⟨v, hv, _, _, hg, tv⟩ := hy
  have pu : AtInfinity ((u * A) ^ l) (F * (a.val * E) ^ l) := by
    rw [mul_pow]
    exact hf.mul (hAE.pow l)
  have pv : AtInfinity ((v * B) ^ l) (G * (b.val * E) ^ l) := by
    rw [mul_pow]
    exact hg.mul (hBE.pow l)
  have e : F * (a.val * E) ^ l = G * (b.val * E) ^ l := by
    rw [mul_pow, mul_pow, ← mul_assoc, ← mul_assoc, he]
  have h₁ : Regular (u * A) := fun z hz => (hu z hz).mul (regular hA z hz)
  have h₂ : Regular (v * B) := fun z hz => (hv z hz).mul (regular hB z hz)
  have hp : (u * A) ^ l = (v * B) ^ l :=
    pu.same_function (by rw [e]; exact pv)
      (fun z hz => (h₁ z hz).pow _) (fun z hz => (h₂ z hz).pow _)
  obtain ⟨c, hc⟩ := root_ratio root_primitive (mdiff h₁) (mdiff h₂) hp
  have un : u * A ≠ 0 := by
    intro h
    have nz := pu.function_ne (mul_ne_zero hF (pow_ne_zero l (mul_ne_zero ha hE)))
    rw [h, zero_pow (NeZero.ne l)] at nz
    exact nz rfl
  have bn := hBE.function_ne (mul_ne_zero hb hE)
  funext g
  let t : ℍ → ℂ := fun z => B (g.val • z)
  have dt : MDiff t := hB.comp
    (UpperHalfPlane.mdifferentiable_smul (g := (g.val : GL (Fin 2) ℝ)) (by simp))
  have tn : t ≠ 0 := by
    intro ht
    apply bn
    funext z
    have hh : B (g.val • (g.val⁻¹ • z)) = 0 := congrFun ht (g.val⁻¹ • z)
    simpa only [smul_inv_smul, Pi.zero_apply] using hh
  have exists_z : ∃ z, ((u * A) * t) z ≠ 0 := by
    by_contra! h
    exact tn (((UpperHalfPlane.mul_eq_zero_iff (mdiff h₁) dt).mp (funext h)).resolve_left un)
  obtain ⟨z, hz⟩ := exists_z
  apply root_inj
  apply mul_right_cancel₀ hz
  have e₁ := hc (g.val • z)
  have e₂ := hc z
  simp only [Pi.mul_apply, tu g, tv g] at e₁ e₂
  change root l ^ (x g).val * (u z * A z * B (g.val • z)) =
    root l ^ (y g).val * (u z * A z * B (g.val • z))
  calc
    _ = (root l ^ (x g).val * u z * A (g.val • z)) * B z := by
      rw [mul_assoc (u z), ← hAB g z]
      ring
    _ = _ := by rw [e₁, e₂]; ring

theorem comparison (m l : ℕ) [Fact l.Prime] (D : Subalgebra ℂ ℂ⟦X⟧)
    (fr : Fractions m D) (cl : Clear m D) :
    (∀ (x : Gamma0 m → ZMod l) F, Represents x F →
      F ≠ 0 ∧ ∃ a b : D, b.val ≠ 0 ∧ F * b.val = a.val) ∧
    (∀ (x y : Gamma0 m → ZMod l) F G, Represents x F → Represents y G →
      (Rel l D F G ↔ x = y)) ∧
    (∀ (x y : Gamma0 m → ZMod l) F G H,
      Represents (x+y) H → Represents x F → Represents y G → Rel l D H (F*G)) := by
  refine ⟨fun _ _ hx => ⟨hx.nonzero, hx.fraction fr⟩, ?_, ?_⟩
  · intro x y F G hx hy
    exact ⟨rel_to_same cl hx hy, fun e => same_to_rel fr hx (e.symm ▸ hy)⟩
  · intro x y F G H hh hx hy
    exact same_to_rel fr hh (product hx hy)

end KummerComparison
end

/-!
Descent to algebraic coefficients for equations between regular expansions.
An inverse of a selected nonzero coefficient must be specialised as well.
-/

noncomputable section
namespace KummerConstants

open Polynomial
open scoped Polynomial.Bivariate PowerSeries Classical

section Coordinates

variable {R S : Type} [CommRing R] [CommRing S]

def chart (u v : R⟦X⟧) := Algebra.adjoin R ({u,v} : Set R⟦X⟧)

def equation (u v f g : R⟦X⟧) (l : ℕ) : Prop :=
  ∃ a b : chart u v, a.val ≠ 0 ∧ f * a.val ^ l = g * b.val ^ l

theorem map_evaluation (φ : R →+* S) (u v : R⟦X⟧) (p : R[X][Y]) :
    PowerSeries.map φ (p.aevalAeval u v) =
      (p.map (mapRingHom φ)).aevalAeval (PowerSeries.map φ u) (PowerSeries.map φ v) := by
  let f := (PowerSeries.map φ).comp (aevalAeval (R := R) u v).toRingHom
  let g := (aevalAeval (R := S) (PowerSeries.map φ u) (PowerSeries.map φ v)).toRingHom.comp
    (mapRingHom (mapRingHom φ))
  have h : f = g := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro a
        simp [f,g,aevalAeval_C,PowerSeries.algebraMap_eq]
      · simp [f,g,aevalAeval_X]
    · simp [f,g,aevalAeval_Y]
  exact RingHom.congr_fun h p

theorem in_chart (u v : R⟦X⟧) (p : R[X][Y]) :
    p.aevalAeval u v ∈ chart u v := by
  have hu : u ∈ chart u v := Algebra.subset_adjoin (by simp)
  have hv : v ∈ chart u v := Algebra.subset_adjoin (by simp)
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [_root_.map_add]
    exact add_mem ha hb
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow,
      aevalAeval_Y, aevalAeval_C]
    refine mul_mem ?_ (pow_mem hv _)
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [_root_.map_add]
      exact add_mem ha hb
    | monomial m b =>
      rw [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow, aeval_X, aeval_C]
      exact mul_mem ((chart u v).algebraMap_mem b) (pow_mem hu _)

theorem present {u v : R⟦X⟧} (a : chart u v) :
    ∃ p : R[X][Y], p.aevalAeval u v = a.val := by
  have h : chart u v ≤ (aevalAeval (R := R) u v).range := by
    apply Algebra.adjoin_le
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨C X, aevalAeval_X _ _⟩
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact ⟨Y, aevalAeval_Y _ _⟩
  exact h a.property

def parameters (p : R[X][Y]) : Finset R := p.coeffs.biUnion Polynomial.coeffs

theorem lift_parameters (φ : S →+* R) (p : R[X][Y])
    (h : ∀ x ∈ parameters p, x ∈ Set.range φ) :
    ∃ q : S[X][Y], q.map (mapRingHom φ) = p := by
  apply (mem_lifts p).mp
  apply (lifts_iff_coeffs_subset_range p).mpr
  intro f hf
  apply (mem_lifts f).mp
  apply (lifts_iff_coeffs_subset_range f).mpr
  intro x hx
  exact h x (Finset.mem_biUnion.mpr ⟨f,hf,hx⟩)

theorem map_equation (φ : R →+* S) (hi : Function.Injective φ)
    {u v f g : R⟦X⟧} {l : ℕ} (h : equation u v f g l) :
    equation (PowerSeries.map φ u) (PowerSeries.map φ v)
      (PowerSeries.map φ f) (PowerSeries.map φ g) l := by
  obtain ⟨a,b,ha,he⟩ := h
  have sub (c : chart u v) :
      PowerSeries.map φ c.val ∈ chart (PowerSeries.map φ u) (PowerSeries.map φ v) := by
    obtain ⟨p,hp⟩ := present c
    rw [← hp, map_evaluation]
    exact in_chart _ _ _
  refine ⟨⟨_,sub a⟩,⟨_,sub b⟩,
    (_root_.map_ne_zero_iff _ (PowerSeries.map_injective φ hi)).mpr ha,?_⟩
  simpa only [_root_.map_mul, _root_.map_pow] using congrArg (PowerSeries.map φ) he

end Coordinates

section Descent

variable {K Ω : Type} [Field K] [IsAlgClosed K] [Field Ω]

set_option synthInstance.maxHeartbeats 100000 in
/-- Specialise the finitely many parameters with a chosen coefficient kept
nonzero. No extension of a homomorphism to all of the larger field is used. -/
private theorem specialise (ι : K →+* Ω) (s : Finset Ω) (w : Ω) (hw : w ≠ 0) :
    ∃ (S : Type) (_ : CommRing S) (i : K →+* S) (j : S →+* Ω) (e : S →+* K),
      Function.Injective j ∧ j.comp i = ι ∧ e.comp i = RingHom.id K ∧
      (∀ a ∈ s, a ∈ Set.range j) ∧ ∀ x, j x = w → e x ≠ 0 := by
  letI : Algebra K Ω := ι.toAlgebra
  let S := Algebra.adjoin K (↑(insert w⁻¹ s) : Set Ω)
  letI : Algebra.FiniteType K S :=
    Algebra.FiniteType.adjoin_of_finite (R := K) (Finset.finite_toSet _)
  obtain ⟨m,hm⟩ := Ideal.exists_maximal S
  letI := Ideal.Quotient.field m
  haveI : Module.Finite K (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (S ⧸ m)
  let e : S →ₐ[K] K := (IsAlgClosed.lift : (S ⧸ m) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K m)
  refine ⟨S,inferInstance,algebraMap K S,S.val.toRingHom,e.toRingHom,
    fun _ _ h => Subtype.ext h,?_,?_,?_,?_⟩
  · exact RingHom.ext fun _ => rfl
  · exact RingHom.ext fun x => e.commutes x
  · intro a ha
    exact ⟨⟨a,Algebra.subset_adjoin (Finset.mem_insert_of_mem ha)⟩,rfl⟩
  intro x hx
  let y : S := ⟨w⁻¹,Algebra.subset_adjoin (Finset.mem_insert_self _ _)⟩
  have he : x * y = 1 := by
    apply Subtype.ext
    change S.val.toRingHom x * w⁻¹ = 1
    rw [hx, mul_inv_cancel₀ hw]
  exact (IsUnit.map e.toRingHom (isUnit_iff_exists_inv.mpr ⟨y,he⟩)).ne_zero

private theorem map_lift {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {i : R →+* S} {j : S →+* T} {φ : R →+* T} (h : j.comp i = φ) (u : R⟦X⟧) :
    PowerSeries.map j (PowerSeries.map i u) = PowerSeries.map φ u := by
  rw [← RingHom.comp_apply, ← PowerSeries.map_comp, h]

private theorem map_retract {R S : Type} [CommRing R] [CommRing S]
    {i : R →+* S} {e : S →+* R} (h : e.comp i = RingHom.id R) (u : R⟦X⟧) :
    PowerSeries.map e (PowerSeries.map i u) = u := map_lift h u

private theorem some_coeff {R : Type} [CommRing R] {f : R⟦X⟧} (hf : f ≠ 0) :
    ∃ n : ℕ, PowerSeries.coeff n f ≠ 0 := by
  by_contra! h
  exact hf (PowerSeries.ext fun n => by rw [h, _root_.map_zero])

set_option maxHeartbeats 650000 in
theorem descend_equation (ι : K →+* Ω) (u v f g : K⟦X⟧) (l : ℕ)
    (h : equation (PowerSeries.map ι u) (PowerSeries.map ι v)
      (PowerSeries.map ι f) (PowerSeries.map ι g) l) : equation u v f g l := by
  obtain ⟨a,b,ha,hab⟩ := h
  obtain ⟨n,hn⟩ := some_coeff ha
  obtain ⟨p,hp⟩ := present a
  obtain ⟨q,hq⟩ := present b
  obtain ⟨S,sS,i,j,e,hj,hji,hei,hs,hw⟩ :=
    specialise ι (parameters p ∪ parameters q) _ hn
  obtain ⟨p',hp'⟩ := lift_parameters j p fun x hx => hs x (Finset.mem_union_left _ hx)
  obtain ⟨q',hq'⟩ := lift_parameters j q fun x hx => hs x (Finset.mem_union_right _ hx)
  let A := p'.aevalAeval (PowerSeries.map i u) (PowerSeries.map i v)
  let B := q'.aevalAeval (PowerSeries.map i u) (PowerSeries.map i v)
  have hA : PowerSeries.map j A = a.val := by
    unfold A
    rw [map_evaluation,hp',map_lift hji,map_lift hji,hp]
  have hB : PowerSeries.map j B = b.val := by
    unfold B
    rw [map_evaluation,hq',map_lift hji,map_lift hji,hq]
  have heq : PowerSeries.map i f * A ^ l = PowerSeries.map i g * B ^ l := by
    apply PowerSeries.map_injective j hj
    rw [_root_.map_mul,_root_.map_pow,hA,_root_.map_mul,_root_.map_pow,hB,
      map_lift hji,map_lift hji]
    exact hab
  have ha' : PowerSeries.map e A ∈ chart u v := by
    unfold A
    rw [map_evaluation,map_retract hei,map_retract hei]
    exact in_chart _ _ _
  have hb' : PowerSeries.map e B ∈ chart u v := by
    unfold B
    rw [map_evaluation,map_retract hei,map_retract hei]
    exact in_chart _ _ _
  refine ⟨⟨_,ha'⟩,⟨_,hb'⟩,?_,?_⟩
  · intro hzero
    apply hw (PowerSeries.coeff n A) (congrArg (PowerSeries.coeff n) hA)
    change PowerSeries.coeff n (PowerSeries.map e A) = 0
    rw [show PowerSeries.map e A = 0 from hzero, _root_.map_zero]
  · have ht := congrArg (PowerSeries.map e) heq
    rw [_root_.map_mul,_root_.map_pow,_root_.map_mul,_root_.map_pow,
      map_retract hei,map_retract hei] at ht
    exact ht

theorem fraction_iff {R : Type} [CommRing R] (u v f : R⟦X⟧) :
    (∃ a b : chart u v, b.val ≠ 0 ∧ f * b.val = a.val) ↔ equation u v f 1 1 := by
  constructor
  · rintro ⟨a,b,hb,he⟩
    exact ⟨b,a,hb,by simpa only [pow_one, one_mul] using he⟩
  · rintro ⟨b,a,hb,he⟩
    exact ⟨a,b,hb,by simpa only [pow_one, one_mul] using he⟩

theorem descend_fraction (ι : K →+* Ω) (u v f : K⟦X⟧)
    (h : ∃ a b : chart (PowerSeries.map ι u) (PowerSeries.map ι v),
      b.val ≠ 0 ∧ PowerSeries.map ι f * b.val = a.val) :
    ∃ a b : chart u v, b.val ≠ 0 ∧ f * b.val = a.val := by
  apply (fraction_iff u v f).mpr
  apply descend_equation ι
  rw [_root_.map_one]
  exact (fraction_iff _ _ _).mp h

theorem descend_dependence (ι : K →+* Ω) (u v : K⟦X⟧)
    (h : ∃ p : Polynomial (Polynomial Ω), p ≠ 0 ∧ p.aevalAeval (PowerSeries.map ι u)
      (PowerSeries.map ι v) = 0) :
    ∃ p : K[X][Y], p ≠ 0 ∧ p.aevalAeval u v = 0 := by
  obtain ⟨p,hp,he⟩ := h
  have hne : ∃ m n : ℕ, (p.coeff m).coeff n ≠ 0 := by
    by_contra! h0
    apply hp
    ext m n
    rw [h0, coeff_zero, coeff_zero]
  obtain ⟨m,n,hn⟩ := hne
  obtain ⟨S,sS,i,j,e,hj,hji,hei,hs,hw⟩ := specialise ι (parameters p) _ hn
  obtain ⟨p',hp'⟩ := lift_parameters j p hs
  have hz : p'.aevalAeval (PowerSeries.map i u) (PowerSeries.map i v) = 0 := by
    apply PowerSeries.map_injective j hj
    rw [map_evaluation,hp',map_lift hji,map_lift hji,he,_root_.map_zero]
  refine ⟨p'.map (mapRingHom e), ?_, ?_⟩
  · intro h0
    have hj' := congrArg (fun f : Polynomial (Polynomial Ω) => (f.coeff m).coeff n) hp'
    have he' := congrArg (fun f : K[X][Y] => (f.coeff m).coeff n) h0
    simp only [coeff_map,coe_mapRingHom,coeff_zero] at hj' he'
    exact hw _ hj' he'
  · have h' := congrArg (PowerSeries.map e) hz
    rw [map_evaluation,map_retract hei,map_retract hei,_root_.map_zero] at h'
    exact h'

end Descent

section CoefficientRing

variable {K : Type} [Field K]

private theorem from_chart (S : Subalgebra ℤ K) (u v : ℤ⟦X⟧) (p : K[X][Y])
    (hp : ∀ t ∈ parameters p, t ∈ S) (n : ℕ) :
    PowerSeries.coeff n (p.aevalAeval (PowerSeries.map (Int.castRingHom K) u)
      (PowerSeries.map (Int.castRingHom K) v)) ∈ S := by
  let j := S.val.toRingHom
  obtain ⟨p',hp'⟩ := lift_parameters j p fun x hx => ⟨⟨x,hp x hx⟩,rfl⟩
  let a := p'.aevalAeval (PowerSeries.map (Int.castRingHom S) u)
    (PowerSeries.map (Int.castRingHom S) v)
  have hj : j.comp (Int.castRingHom S) = Int.castRingHom K := Subsingleton.elim _ _
  have he : PowerSeries.map j a = p.aevalAeval (PowerSeries.map (Int.castRingHom K) u)
      (PowerSeries.map (Int.castRingHom K) v) := by
    unfold a
    rw [map_evaluation,hp',map_lift hj,map_lift hj]
  rw [← he,PowerSeries.coeff_map]
  exact (PowerSeries.coeff n a).property

/-- Removing a denominator in a formal expansion needs just the inverse
of its first nonzero coefficient. The denominator may vanish at the cusp. -/
theorem divide_coefficients (S : Subalgebra ℤ K) (f b : K⟦X⟧) (r : ℕ)
    (hr : PowerSeries.coeff r b ≠ 0)
    (hz : ∀ j < r, PowerSeries.coeff j b = 0)
    (hs : (PowerSeries.coeff r b)⁻¹ ∈ S)
    (hb : ∀ n, PowerSeries.coeff n b ∈ S)
    (ha : ∀ n, PowerSeries.coeff n (f * b) ∈ S) :
    ∀ n, PowerSeries.coeff n f ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let s := Finset.HasAntidiagonal.antidiagonal (n+r)
    have hm : (n,r) ∈ s := Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    have h := ha (n+r)
    rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hm] at h
    have hu : (∑ p ∈ s.erase (n,r),
        PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 b) ∈ S := by
      apply S.sum_mem
      intro p hp
      obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hp
      have hpr : p.1 + p.2 = n + r := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hi : p.1 < n
      · exact mul_mem (ih _ hi) (hb _)
      have hj : p.2 < r := by
        by_contra hge
        exact hne (Prod.ext (by omega) (by omega))
      rw [hz _ hj,mul_zero]
      exact zero_mem _
    have hc : PowerSeries.coeff n f * PowerSeries.coeff r b ∈ S := by
      simpa only [s,add_sub_cancel_right] using sub_mem h hu
    simpa only [mul_assoc,mul_inv_cancel₀ hr,mul_one] using mul_mem hc hs

theorem finite_coefficients (u v : ℤ⟦X⟧) (f : K⟦X⟧)
    (h : ∃ a b : chart (PowerSeries.map (Int.castRingHom K) u)
        (PowerSeries.map (Int.castRingHom K) v), b.val ≠ 0 ∧ f * b.val = a.val) :
    ∃ s : Finset K, ∀ i, PowerSeries.coeff i f ∈ Algebra.adjoin ℤ (s : Set K) := by
  obtain ⟨a,b,hb,he⟩ := h
  obtain ⟨p,hp⟩ := present a
  obtain ⟨q,hq⟩ := present b
  have hn := some_coeff hb
  let n := Nat.find hn
  let t := (PowerSeries.coeff n b.val)⁻¹
  let s := insert t (parameters p ∪ parameters q)
  let S := Algebra.adjoin ℤ (s : Set K)
  refine ⟨s, divide_coefficients S f b.val n (Nat.find_spec hn) ?_ ?_ ?_ ?_⟩
  · intro j hj
    exact Classical.not_not.mp (Nat.find_min hn hj)
  · exact Algebra.subset_adjoin (Finset.mem_insert_self _ _)
  · intro i
    rw [← hq]
    apply from_chart
    intro x hx
    exact Algebra.subset_adjoin (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))
  · intro i
    rw [he,← hp]
    apply from_chart
    intro x hx
    exact Algebra.subset_adjoin (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))

theorem family_coefficients {I : Type} [Finite I] (u v : ℤ⟦X⟧) (f : I → K⟦X⟧)
    (h : ∀ x, ∃ a b : chart (PowerSeries.map (Int.castRingHom K) u)
        (PowerSeries.map (Int.castRingHom K) v), b.val ≠ 0 ∧ f x * b.val = a.val) :
    ∃ s : Finset K, ∀ x i, PowerSeries.coeff i (f x) ∈ Algebra.adjoin ℤ (s : Set K) := by
  letI := Fintype.ofFinite I
  choose s hs using fun x => finite_coefficients u v (f x) (h x)
  refine ⟨Finset.univ.biUnion s, ?_⟩
  intro x i
  have hsub : (s x : Set K) ⊆ (↑(Finset.univ.biUnion s) : Set K) :=
    fun _ hu => Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hu⟩
  exact Algebra.adjoin_mono hsub (hs x i)

end CoefficientRing

end KummerConstants
end

open KummerConstants
open scoped PowerSeries Polynomial Polynomial.Bivariate Classical

set_option maxHeartbeats 1200000 in
theorem omaChildProof1 : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  unfold OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2
  intro m hm l hl _ K X fX ι R reps
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  letI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  obtain ⟨u,v,h0,h1,_,hU,hV⟩ := A1Integral.coordinates m (NeZero.ne m)
  let U := PowerSeries.map (Int.castRingHom K) u
  let V := PowerSeries.map (Int.castRingHom K) v
  have base (w : ℤ⟦X⟧) :
      PowerSeries.map ι (PowerSeries.map (Int.castRingHom K) w) =
      PowerSeries.map (Int.castRingHom ℂ) w := by
    rw [← RingHom.comp_apply, ← PowerSeries.map_comp,
      show ι.comp (Int.castRingHom K) = Int.castRingHom ℂ from Subsingleton.elim _ _]
  rw [← base u] at hU
  rw [← base v] at hV
  let D := chart (PowerSeries.map ι U) (PowerSeries.map ι V)
  obtain ⟨fr,sep,add⟩ := KummerComparison.comparison m l D
    (fun _ _ hi hh hg hF => A1Fractions.fraction (m := m) hU hV hi hh hg hF)
    (fun a b => A1Fractions.realise_pair (m := m) hU hV a b)
  choose F hF using reps
  have rep (x : X) (f : K⟦X⟧) (hf : R x f) :
      KummerComparison.Represents x.val (PowerSeries.map ι f) := hf
  have hx (x : X) := rep x _ (hF x)
  have hfract (x : X) : ∃ a b : chart U V, b.val ≠ 0 ∧ F x * b.val = a.val :=
    descend_fraction ι U V (F x) (fr x.val _ (hx x)).2
  obtain ⟨s,hs⟩ := family_coefficients u v F hfract
  refine ⟨F,u,v,s,h0,h1,?_,?_,?_,hF,hs,?_,?_⟩
  · exact descend_dependence ι U V (A1Fractions.dependent (m := m) hU hV)
  · intro x
    refine ⟨?_,hfract x⟩
    intro e
    apply (fr x.val _ (hx x)).1
    rw [e,map_zero]
  · intro x y h
    apply Subtype.ext
    apply (sep x.val y.val _ _ (hx x) (hx y)).mp
    exact map_equation ι ι.injective (u := U) (v := V) (f := F x) (g := F y) (l := l) h
  · intro x y
    apply descend_equation ι U V
    rw [map_mul]
    exact add x.val y.val _ _ _ (hx (x+y)) (hx x) (hx y)
  intro x f hf
  apply descend_equation ι U V
  exact (sep x.val x.val _ _ (hx x) (rep x f hf)).mpr rfl

end

section

-- Credit: @drdedge

/-!
# A function field generated by two regular parameters

A nonzero series with zero constant coefficient is transcendental over
the coefficient field. A second series satisfying one polynomial equation
therefore gives a finite extension of the rational function field.
-/

noncomputable section
namespace A1Tower

open scoped Polynomial Polynomial.Bivariate PowerSeries
open Polynomial

private lemma transcendental_series {k : Type} [Field k] (u : k⟦X⟧)
    (h0 : PowerSeries.coeff 0 u = 0) (h1 : PowerSeries.coeff 1 u = 1) :
    Transcendental k u := by
  have hu : u ≠ 0 := by
    intro hu
    rw [hu, _root_.map_zero] at h1
    exact zero_ne_one h1
  let f : k⟦X⟧ →ₐ[k] k :=
    { (PowerSeries.constantCoeff : k⟦X⟧ →+* k) with
      commutes' := fun r => by simp [PowerSeries.algebraMap_apply] }
  have hfu : f u = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
    exact h0
  rintro ⟨p, hp, he⟩
  obtain ⟨q, hq, hq0⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  rw [hq, _root_.map_mul, _root_.map_pow, _root_.map_sub, aeval_X, aeval_C, _root_.map_zero, sub_zero] at he
  have he' := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hu)
  have h := congrArg f he'
  rw [← aeval_algHom_apply, hfu, coe_aeval_eq_eval, _root_.map_zero] at h
  exact hq0 (dvd_iff_isRoot.mpr h)

private lemma embed {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    (u : A) (hu : Transcendental k u) :
    ∃ _ : Algebra (RatFunc k) (FractionRing A), ∀ p : k[X],
      algebraMap (RatFunc k) (FractionRing A) (algebraMap k[X] (RatFunc k) p) =
        algebraMap A (FractionRing A) (aeval u p) := by
  let i := (algebraMap A (FractionRing A)).comp (aeval (R := k) u).toRingHom
  have hi : Function.Injective i :=
    (IsFractionRing.injective A (FractionRing A)).comp (transcendental_iff_injective.mp hu)
  let j : RatFunc k →+* FractionRing A := IsFractionRing.lift hi
  refine ⟨j.toAlgebra, fun p => ?_⟩
  exact IsFractionRing.lift_algebraMap (K := RatFunc k) hi p

theorem base {k : Type} [Field k] (u : k⟦X⟧)
    (h0 : PowerSeries.coeff 0 u = 0) (h1 : PowerSeries.coeff 1 u = 1) :
    ∃ _ : Algebra (RatFunc k) (FractionRing k⟦X⟧), ∀ p : k[X],
      algebraMap (RatFunc k) (FractionRing k⟦X⟧) (algebraMap k[X] (RatFunc k) p) =
        algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (Polynomial.aeval u p) :=
  embed u (transcendental_series u h0 h1)

private lemma eval_in_subalgebra {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {S : Subalgebra K A} (x y : S) (p : K[X][Y]) :
    (p.aevalAeval x y).val = p.aevalAeval x.val y.val := by
  change S.val (p.aevalAeval x y) = p.aevalAeval (S.val x) (S.val y)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [_root_.map_add, _root_.map_add, _root_.map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [_root_.map_mul, _root_.map_pow, aevalAeval_C, aevalAeval_Y, aeval_algHom_apply]

private lemma eval_in_field {K A N : Type} [Field K] [CommRing A] [Algebra K A] [Field N]
    [Algebra (RatFunc K) N] (j : A →+* N) (x y : A)
    (hj : ∀ p : K[X], algebraMap (RatFunc K) N (algebraMap K[X] (RatFunc K) p) =
      j (aeval x p)) (p : K[X][Y]) :
    aeval (j y) (p.map (algebraMap K[X] (RatFunc K))) = j (p.aevalAeval x y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, _root_.map_add, _root_.map_add, _root_.map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      _root_.map_mul, _root_.map_pow, aeval_C, aeval_X, hj, aevalAeval_C, aevalAeval_Y]

set_option maxHeartbeats 1200000 in
theorem tower {K : Type} [Field K] (u v : K⟦X⟧)
    (h0 : PowerSeries.coeff 0 u = 0) (h1 : PowerSeries.coeff 1 u = 1)
    (hv : ∃ p : K[X][Y], p ≠ 0 ∧ p.aevalAeval u v = 0) :
    let D := Algebra.adjoin K ({u,v} : Set K⟦X⟧)
    let N := FractionRing D
    ∃ (_ : Algebra (RatFunc K) N) (_ : FiniteDimensional (RatFunc K) N),
      ∀ p : K[X], ∃ hp : Polynomial.aeval u p ∈ D,
        algebraMap (RatFunc K) N (algebraMap K[X] (RatFunc K) p) =
          algebraMap D N ⟨Polynomial.aeval u p,hp⟩ := by
  let D := Algebra.adjoin K ({u,v} : Set K⟦X⟧)
  let N := FractionRing D
  let x : D := ⟨u, Algebra.subset_adjoin (by simp)⟩
  let y : D := ⟨v, Algebra.subset_adjoin (by simp)⟩
  have hx : Transcendental K x :=
    Subalgebra.transcendental_iff_transcendental_val.mpr (transcendental_series u h0 h1)
  obtain ⟨a, ha⟩ := embed x hx
  letI : Algebra (RatFunc K) N := a
  let j := algebraMap D N
  have hj (p : K[X]) : algebraMap (RatFunc K) N (algebraMap K[X] (RatFunc K) p) =
      j (aeval x p) := ha p
  have hy : IsAlgebraic (RatFunc K) (j y) := by
    obtain ⟨p,hp,hpv⟩ := hv
    have he : p.aevalAeval x y = 0 :=
      Subtype.ext ((eval_in_subalgebra x y p).trans hpv)
    refine ⟨p.map (algebraMap K[X] (RatFunc K)), ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff
        (IsFractionRing.injective K[X] (RatFunc K))).mpr hp
    · rw [eval_in_field j x y hj p, he, _root_.map_zero]
  let E := IntermediateField.adjoin (RatFunc K) ({j y} : Set N)
  haveI : FiniteDimensional (RatFunc K) E :=
    IntermediateField.adjoin.finiteDimensional hy.isIntegral
  have hmem (p : K[X]) : j (aeval x p) ∈ E := by
    rw [← hj]
    exact E.algebraMap_mem _
  have hD (z : D) : j z ∈ E := by
    rcases z with ⟨t, ht⟩
    change t ∈ Algebra.adjoin K ({u,v} : Set K⟦X⟧) at ht
    induction ht using Algebra.adjoin_induction with
    | mem t ht =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl
      · have h := hmem X
        rw [aeval_X] at h
        exact h
      · exact IntermediateField.subset_adjoin (RatFunc K) _ (Set.mem_singleton (j y))
    | algebraMap r =>
      have h := hmem (C r)
      rw [aeval_C] at h
      exact h
    | add s t hs ht ih ik =>
      change j ((⟨s,hs⟩ : D) + ⟨t,ht⟩) ∈ E
      rw [_root_.map_add]
      exact E.add_mem ih ik
    | mul s t hs ht ih ik =>
      change j ((⟨s,hs⟩ : D) * ⟨t,ht⟩) ∈ E
      rw [_root_.map_mul]
      exact E.mul_mem ih ik
  have hfin : FiniteDimensional (RatFunc K) N := by
    apply FiniteDimensional.of_surjective E.val.toLinearMap
    intro t
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective D t
    exact ⟨⟨_, E.div_mem (hD p) (hD q)⟩, rfl⟩
  refine ⟨a, hfin, fun p => ?_⟩
  have he : (aeval x p).val = aeval u p := (aeval_algHom_apply D.val x p).symm
  refine ⟨he ▸ (aeval x p).property, ?_⟩
  exact (hj p).trans (congrArg j (Subtype.ext he))

end A1Tower

namespace KummerPrimitive

open Polynomial
open scoped Polynomial.Bivariate IntermediateField

/-- Passing from a localisation to its field of fractions does not require
the intermediate ring to be a field. -/
private lemma transFraction (R S T : Type) [CommRing R] [CommRing S] [Field T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [IsFractionRing S T] (M : Submonoid R) [IsLocalization M S]
    (hi : Function.Injective (algebraMap R S)) : IsFractionRing R T := by
  haveI : FaithfulSMul R T := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq R S T]
    exact (IsFractionRing.injective S T).comp hi
  have clearDenom (x : S) : ∃ a b : R,
      algebraMap S T x = algebraMap R T a / algebraMap R T b := by
    obtain ⟨⟨a,b⟩, e⟩ := IsLocalization.surj M x
    change x * algebraMap R S b.val = algebraMap R S a at e
    refine ⟨a, b.val, ?_⟩
    rw [IsScalarTower.algebraMap_apply R S T, IsScalarTower.algebraMap_apply R S T,
      eq_div_iff ((IsLocalization.map_units S b).map (algebraMap S T)).ne_zero,
      ← map_mul, e]
  apply IsFractionRing.of_field
  intro t
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective S t
  obtain ⟨a, b, hx⟩ := clearDenom x
  obtain ⟨c, d, hy⟩ := clearDenom y
  exact ⟨a*d, b*c, by rw [hx, hy, div_div_div_eq, map_mul, map_mul]⟩

/-- Integral scaling preserves the simple extension and its degree. -/
private lemma primitiveIntegral (R T E : Type)
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field T] [CharZero T] [Field E]
    [Algebra R T] [IsFractionRing R T] [Algebra T E] [FiniteDimensional T E] :
    ∃ (x : E) (P : R[X]), P.Monic ∧ P.map (algebraMap R T) = minpoly T x ∧
      P.natDegree = Module.finrank T E := by
  letI : Algebra R E := ((algebraMap T E).comp (algebraMap R T)).toAlgebra
  haveI : IsScalarTower R T E := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨y, hy⟩ := Field.exists_primitive_element T E
  have alg : IsAlgebraic R y :=
    (IsFractionRing.isAlgebraic_iff R T E).mpr (IsAlgebraic.of_finite T y)
  obtain ⟨r, hr, hr'⟩ := alg.exists_integral_multiple
  let x := r • y
  have hx : T⟮x⟯ = ⊤ := by
    apply top_unique
    rw [← hy, IntermediateField.adjoin_simple_le_iff]
    have hn : algebraMap R E r ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply R T E]
      exact (map_ne_zero_iff _ (algebraMap T E).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective R T)).mpr hr)
    have hu : algebraMap R E r ∈ T⟮x⟯ := by
      rw [IsScalarTower.algebraMap_apply R T E]
      exact IntermediateField.algebraMap_mem _ _
    have hv : x ∈ T⟮x⟯ := IntermediateField.mem_adjoin_simple_self T x
    have hv' := T⟮x⟯.mul_mem (T⟮x⟯.inv_mem hu) hv
    simpa only [x, Algebra.smul_def, inv_mul_cancel_left₀ hn] using hv'
  have hi : IsIntegral R x := hr'
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' T hi
  refine ⟨x, minpoly R x, minpoly.monic hi, eq.symm, ?_⟩
  rw [← (Field.primitive_element_iff_minpoly_natDegree_eq T x).mp hx, eq,
    (minpoly.monic hi).natDegree_map]

/-- A radical of prime degree gives a primitive equation of degree
strictly larger than that of the original extension. -/
private lemma radicalEquation
    (R T N : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field T] [CharZero T]
    [Field N] [Algebra R T] [IsFractionRing R T] [Algebra T N] [FiniteDimensional T N]
    (l : ℕ) (hl : l.Prime) (a : N) (ha : ∀ z : N, z ^ l ≠ a) :
    ∃ (P : R[X]) (g h : N[X]), P.Monic ∧ Irreducible (P.map (algebraMap R T)) ∧
      Module.finrank T N < P.natDegree ∧ ∀ z : N, aeval (g.eval z)
        (P.map (algebraMap R T)) = h.eval z * (z ^ l - a) := by
  let Q : N[X] := X ^ l - C a
  have irr : Irreducible Q := X_pow_sub_C_irreducible_of_prime hl ha
  letI : Fact (Irreducible Q) := ⟨irr⟩
  have mon : Q.Monic := monic_X_pow_sub_C a hl.ne_zero
  haveI : FiniteDimensional N (AdjoinRoot Q) := mon.finite_adjoinRoot
  haveI : FiniteDimensional T (AdjoinRoot Q) :=
    FiniteDimensional.trans T N (AdjoinRoot Q)
  obtain ⟨x, P, hm, hP, hd⟩ := primitiveIntegral R T (AdjoinRoot Q)
  obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective x
  have dvd : Q ∣ ((minpoly T x).map (algebraMap T N)).comp g := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, aeval_comp,
      AdjoinRoot.aeval_eq, hg, aeval_map_algebraMap, minpoly.aeval]
  obtain ⟨h, hh⟩ := dvd
  refine ⟨P, g, h, hm, ?_, ?_, ?_⟩
  · rw [hP]
    exact minpoly.irreducible (IsIntegral.of_finite T x)
  · have hq : Module.finrank N (AdjoinRoot Q) = l := by
      rw [PowerBasis.finrank (AdjoinRoot.powerBasis irr.ne_zero),
        AdjoinRoot.powerBasis_dim, show Q.natDegree = l from natDegree_X_pow_sub_C]
    rw [hd, ← Module.finrank_mul_finrank T N (AdjoinRoot Q), hq]
    exact lt_mul_of_one_lt_right Module.finrank_pos hl.one_lt
  · intro z
    rw [hP, aeval_def, ← eval_map, ← eval_comp, hh, eval_mul]
    simp only [Q, eval_sub, eval_pow, eval_X, eval_C, mul_comm]

private lemma integralPolynomial (O K : Type) [CommRing O] [IsDomain O]
    [IsIntegrallyClosed O] [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
    (N : Type) [Field N] [Algebra (RatFunc K) N] [FiniteDimensional (RatFunc K) N]
    (l : ℕ) (hl : l.Prime) (a : N) (ha : ∀ z : N, z ^ l ≠ a) :
    ∃ (P : O[X][Y]) (g h : N[X]), P.Monic ∧
      Irreducible (P.map (Polynomial.mapRingHom (algebraMap O K))) ∧
      Module.finrank (RatFunc K) N < P.natDegree ∧
      ∀ z : N, aeval (g.eval z)
        ((P.map (Polynomial.mapRingHom (algebraMap O K))).map
          (algebraMap K[X] (RatFunc K))) = h.eval z * (z ^ l - a) := by
  letI : Algebra O[X] K[X] := Polynomial.algebra O K
  haveI : IsScalarTower O[X] K[X] (RatFunc K) := inferInstance
  haveI : IsLocalization ((nonZeroDivisors O).map Polynomial.C) K[X] :=
    Polynomial.isLocalization (nonZeroDivisors O) K
  haveI : IsFractionRing O[X] (RatFunc K) :=
    transFraction O[X] K[X] (RatFunc K) ((nonZeroDivisors O).map Polynomial.C)
      (Polynomial.map_injective (algebraMap O K) (IsFractionRing.injective O K))
  obtain ⟨P, g, h, hm, irr, hd, he⟩ := radicalEquation O[X] (RatFunc K) N l hl a ha
  have eq : (P.map (Polynomial.mapRingHom (algebraMap O K))).map
      (algebraMap K[X] (RatFunc K)) = P.map (algebraMap O[X] (RatFunc K)) := by
    rw [Polynomial.map_map, IsScalarTower.algebraMap_eq O[X] K[X] (RatFunc K)] <;> rfl
  refine ⟨P, g, h, hm, ?_, hd, ?_⟩
  · apply ((hm.map (Polynomial.mapRingHom (algebraMap O K))).irreducible_iff_irreducible_map_fraction_map
      (K := RatFunc K)).mpr
    rw [eq]
    exact irr
  · rw [eq]
    exact he

theorem primitive :
    let K := AlgebraicClosure ℚ
    let O : Type := integralClosure ℤ K
    ∀ (N : Type) [Field N] [Algebra (RatFunc K) N] [FiniteDimensional (RatFunc K) N]
      (l : ℕ) [Fact l.Prime] (a : N), (∀ z : N, z ^ l ≠ a) →
    ∃ (C : O[X][Y]) (g h : N[X]), C.Monic ∧
      Irreducible (C.map (Polynomial.mapRingHom (algebraMap O K))) ∧
      Module.finrank (RatFunc K) N < C.natDegree ∧
      ∀ z : N, Polynomial.aeval (g.eval z)
        ((C.map (Polynomial.mapRingHom (algebraMap O K))).map
          (algebraMap K[X] (RatFunc K))) = h.eval z * (z ^ l - a) := by
  intro K O

  haveI : IsAlgClosure ℚ K := by
    have h : @IsAlgClosure ℚ K _ _ (AlgebraicClosure.instAlgebra ℚ) _ := inferInstance
    exact h
  haveI : Algebra.IsAlgebraic ℤ K := ⟨fun x =>
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic x)⟩
  haveI : IsFractionRing O K :=
    integralClosure.isFractionRing_of_algebraic (A := ℤ) (L := K)
      (fun _ hx => (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective ℤ K)).mp hx)
  haveI : IsIntegrallyClosed O :=
    (IsIntegrallyClosed.integralClosure_eq_bot_iff K).mp (integralClosure_idem (R := ℤ))
  intro N _ _ _ l hl a ha
  exact integralPolynomial O K N l hl.out a ha

end KummerPrimitive

/-!
Fractions at the generic point of a fibre. The first relation is the graph
of reduction where the denominator retains a nonzero expansion. The global
monoid only uses fractions in the two-coordinate function field.
-/

noncomputable section
namespace Fibre

open scoped PowerSeries Classical

abbrev SeriesField (K : Type) [Field K] := FractionRing K⟦X⟧

abbrev into {K : Type} [Field K] : K⟦X⟧ →+* SeriesField K :=
  algebraMap K⟦X⟧ (SeriesField K)

variable {K k N : Type} [Field K] [Field k] [Field N] {A : Type} [CommRing A]

lemma into_injective : Function.Injective (into (K := K)) := IsFractionRing.injective _ _

lemma into_ne {f : K⟦X⟧} (hf : f ≠ 0) : into f ≠ 0 :=
  (map_ne_zero_iff _ into_injective).mpr hf

def Rel (i : A →+* K) (π : A →+* k) (x : SeriesField K) (y : SeriesField k) : Prop :=
  ∃ a b : A⟦X⟧, PowerSeries.map π b ≠ 0 ∧
    x * into (PowerSeries.map i b) = into (PowerSeries.map i a) ∧
    y * into (PowerSeries.map π b) = into (PowerSeries.map π a)

variable {i : A →+* K} {π : A →+* k} {x x' : SeriesField K} {y y' : SeriesField k}

namespace Rel

lemma lift (i : A →+* K) (π : A →+* k) (a : A⟦X⟧) :
    Rel i π (into (PowerSeries.map i a)) (into (PowerSeries.map π a)) :=
  ⟨a,1,by simp,by simp,by simp⟩

lemma zero : Rel i π 0 0 := by simpa using lift i π 0
lemma one : Rel i π 1 1 := by simpa using lift i π 1

lemma add (h : Rel i π x y) (h' : Rel i π x' y') : Rel i π (x+x') (y+y') := by
  obtain ⟨a,b,hb,hx,hy⟩ := h
  obtain ⟨c,d,hd,hx',hy'⟩ := h'
  refine ⟨a*d+b*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · simp only [map_add,map_mul]
    rw [← hx,← hx']
    ring
  · simp only [map_add,map_mul]
    rw [← hy,← hy']
    ring

lemma mul (h : Rel i π x y) (h' : Rel i π x' y') : Rel i π (x*x') (y*y') := by
  obtain ⟨a,b,hb,hx,hy⟩ := h
  obtain ⟨c,d,hd,hx',hy'⟩ := h'
  refine ⟨a*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · simp only [map_mul]
    rw [mul_mul_mul_comm,hx,hx']
  · simp only [map_mul]
    rw [mul_mul_mul_comm,hy,hy']

lemma neg (h : Rel i π x y) : Rel i π (-x) (-y) := by
  obtain ⟨a,b,hb,hx,hy⟩ := h
  exact ⟨-a,b,hb,by rw [neg_mul,hx,map_neg,map_neg],by rw [neg_mul,hy,map_neg,map_neg]⟩

lemma sub (h : Rel i π x y) (h' : Rel i π x' y') : Rel i π (x-x') (y-y') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma pow (h : Rel i π x y) (n : ℕ) : Rel i π (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma preserves_zero (h : Rel i π x y) (hi : Function.Injective i) (hx : x = 0) : y = 0 := by
  obtain ⟨a,b,hb,hxa,hy⟩ := h
  rw [hx,zero_mul] at hxa
  have ha : a = 0 := by
    apply PowerSeries.map_injective i hi
    apply into_injective
    rw [hxa.symm,map_zero,map_zero]
  rw [ha,map_zero,map_zero] at hy
  exact (mul_eq_zero.mp hy).resolve_right (into_ne hb)

lemma unique (h : Rel i π x y) (h' : Rel i π x y') (hi : Function.Injective i) : y = y' :=
  sub_eq_zero.mp ((h.sub h').preserves_zero hi (sub_self _))

lemma inv (h : Rel i π x y) (hi : Function.Injective i) (hy : y ≠ 0) :
    Rel i π x⁻¹ y⁻¹ := by
  have hx : x ≠ 0 := fun he => hy (h.preserves_zero hi he)
  obtain ⟨a,b,hb,hxa,hya⟩ := h
  have ha : PowerSeries.map π a ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hya
    exact mul_ne_zero hy (into_ne hb) hya
  exact ⟨b,a,ha,by rw [← hxa,inv_mul_cancel_left₀ hx],
    by rw [← hya,inv_mul_cancel_left₀ hy]⟩

lemma div (h : Rel i π x y) (h' : Rel i π x' y') (hi : Function.Injective i) (hy : y' ≠ 0) :
    Rel i π (x/x') (y/y') := by
  simpa only [div_eq_mul_inv] using h.mul (h'.inv hi hy)

end Rel

def regular (i : A →+* K) (π : A →+* k) (j : N →+* SeriesField K) :
    Submonoid k⟦X⟧ where
  carrier := {f | f ≠ 0 ∧ ∃ x, Rel i π (j x) (into f)}
  one_mem' := ⟨one_ne_zero,1,by rw [map_one,map_one]; exact Rel.one⟩
  mul_mem' := by
    rintro a b ⟨ha,x,hx⟩ ⟨hb,y,hy⟩
    exact ⟨mul_ne_zero ha hb,x*y,by rw [map_mul,map_mul]; exact hx.mul hy⟩

lemma regular_no_zero (i : A →+* K) (π : A →+* k) (j : N →+* SeriesField K) :
    (0 : k⟦X⟧) ∉ regular i π j := fun h => h.1 rfl

lemma regular_lift {j : N →+* SeriesField K} {f : A⟦X⟧}
    (hf : PowerSeries.map π f ≠ 0) {x : N} (hx : j x = into (PowerSeries.map i f)) :
    PowerSeries.map π f ∈ regular i π j :=
  ⟨hf,x,by rw [hx]; exact Rel.lift i π f⟩

lemma ratio {j : N →+* SeriesField K} {f g : k⟦X⟧} {l : ℕ}
    (hi : Function.Injective i) (hg : g ≠ 0)
    (h : ∃ a b : regular i π j, f * a.val ^ l = g * b.val ^ l) :
    ∃ (t : N) (w : SeriesField k), Rel i π (j t) w ∧ w ^ l = into f / into g := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨ha,x,hx⟩ := a.property
  obtain ⟨_,y,hy⟩ := b.property
  refine ⟨y/x,into b.val / into a.val,?_,?_⟩
  · rw [map_div₀]
    exact hy.div hx hi (into_ne ha)
  · rw [div_pow,div_eq_div_iff (pow_ne_zero _ (into_ne ha)) (into_ne hg),mul_comm]
    simpa only [map_mul,map_pow] using congrArg into h.symm

section Evaluation

open scoped Polynomial Polynomial.Bivariate

private lemma map_int_series {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (u : ℤ⟦X⟧) : PowerSeries.map f (PowerSeries.map (Int.castRingHom R) u) =
      PowerSeries.map (Int.castRingHom S) u := by
  rw [← RingHom.comp_apply,← PowerSeries.map_comp,
    show f.comp (Int.castRingHom R) = Int.castRingHom S from Subsingleton.elim _ _]

lemma rel_line {R : Type} [CommRing R] (t : R →+* A) (i : A →+* K) (π : A →+* k)
    (u : ℤ⟦X⟧) (p : R[X]) :
    Rel i π (into (Polynomial.aeval (PowerSeries.map (Int.castRingHom K) u)
        (p.map (i.comp t))))
      (into (Polynomial.aeval (PowerSeries.map (Int.castRingHom k) u)
        (p.map (π.comp t)))) := by
  have hu := Rel.lift i π (PowerSeries.map (Int.castRingHom A) u)
  rw [map_int_series,map_int_series] at hu
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.map_add,map_add]
    exact hf.add hg
  | monomial n a =>
    have hc := Rel.lift i π (PowerSeries.C (t a))
    rw [PowerSeries.map_C,PowerSeries.map_C] at hc
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
      PowerSeries.algebraMap_eq,RingHom.comp_apply]
    exact hc.mul (hu.pow n)

lemma rel_polynomial {R : Type} [CommRing R]
    [Algebra (RatFunc K) N] [Algebra (RatFunc k) (SeriesField k)]
    (j : N →+* SeriesField K) (u : ℤ⟦X⟧)
    (hj : ∀ p : K[X], j (algebraMap (RatFunc K) N (algebraMap K[X] (RatFunc K) p)) =
      into (Polynomial.aeval (PowerSeries.map (Int.castRingHom K) u) p))
    (hk : ∀ p : k[X], algebraMap (RatFunc k) (SeriesField k) (algebraMap k[X] (RatFunc k) p) =
      into (Polynomial.aeval (PowerSeries.map (Int.castRingHom k) u) p))
    (t : R →+* A) (C : R[X][Y]) {z : N} (hz : Rel i π (j z) y) :
    Rel i π (j (Polynomial.aeval z ((C.map (Polynomial.mapRingHom (i.comp t))).map
      (algebraMap K[X] (RatFunc K)))))
      (Polynomial.aeval y ((C.map (Polynomial.mapRingHom (π.comp t))).map
        (algebraMap k[X] (RatFunc k)))) := by
  induction C using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.map_add,map_add]
    exact hf.add hg
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C,Polynomial.coe_mapRingHom,map_mul,map_pow,
      Polynomial.aeval_C,Polynomial.aeval_X,hj,hk]
    exact (rel_line t i π u a).mul (hz.pow n)

end Evaluation
end Fibre
end

noncomputable section

namespace Fibre

open scoped PowerSeries Classical

variable {K k : Type} [Field K] [Field k]

def coords (K : Type) [Field K] (u v : ℤ⟦X⟧) : Subalgebra K K⟦X⟧ :=
  Algebra.adjoin K ({PowerSeries.map (Int.castRingHom K) u,
    PowerSeries.map (Int.castRingHom K) v} : Set K⟦X⟧)

def includeField (D : Subalgebra K K⟦X⟧) : FractionRing D →+* SeriesField K :=
  IsFractionRing.lift (g := into.comp D.val.toRingHom)
    (into_injective.comp (fun _ _ h => Subtype.ext h))

lemma includeField_apply (D : Subalgebra K K⟦X⟧) (x : D) :
    includeField D (algebraMap D (FractionRing D) x) = into x.val :=
  IsFractionRing.lift_algebraMap _ _

def limited (f : K⟦X⟧) : Prop :=
  ∃ M : Submodule ℤ K, M.FG ∧ ∀ n, PowerSeries.coeff n f ∈ M

lemma limited_int (K : Type) [Field K] (u : ℤ⟦X⟧) :
    limited (PowerSeries.map (Int.castRingHom K) u) := by
  refine ⟨Submodule.span ℤ {(1 : K)},Submodule.fg_span_singleton _,?_⟩
  intro n
  rw [PowerSeries.coeff_map,Submodule.mem_span_singleton]
  exact ⟨PowerSeries.coeff n u,by simp⟩

lemma limited_const (a : K) : limited (algebraMap K K⟦X⟧ a) := by
  refine ⟨Submodule.span ℤ {a},Submodule.fg_span_singleton _,?_⟩
  intro n
  rw [PowerSeries.algebraMap_eq,PowerSeries.coeff_C]
  split
  · exact Submodule.mem_span_singleton_self _
  · exact zero_mem _

lemma limited_chart {u v : ℤ⟦X⟧} {f : K⟦X⟧} (h : f ∈ coords K u v) : limited f := by
  unfold coords at h
  induction h using Algebra.adjoin_induction with
  | mem a ha =>
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact limited_int _ _
    · obtain rfl := Set.mem_singleton_iff.mp ha
      exact limited_int _ _
  | algebraMap a => exact limited_const a
  | add a b _ _ ha hb =>
    obtain ⟨M,hM,hma⟩ := ha
    obtain ⟨N,hN,hnb⟩ := hb
    refine ⟨M ⊔ N,hM.sup hN,?_⟩
    intro n
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,hma n,_,hnb n,rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨M,hM,hma⟩ := ha
    obtain ⟨N,hN,hnb⟩ := hb
    refine ⟨M * N,hM.mul hN,?_⟩
    intro n
    rw [PowerSeries.coeff_mul]
    exact Submodule.sum_mem _ fun _ _ => Submodule.mul_mem_mul (hma _) (hnb _)

/-- The nonzero generator can be chosen among the original entries, even
when infinitely many occur. This is what prevents both multipliers from
disappearing on reduction. -/
lemma normalise (A : ValuationSubring K) (s : Set K)
    (hf : (Submodule.span ℤ s).FG) (hn : ∃ x ∈ s, x ≠ 0) :
    ∃ d : K, d ≠ 0 ∧ (∀ x ∈ s, d*x ∈ A) ∧ ∃ x ∈ s, d*x = 1 := by
  obtain ⟨x,hx,h0⟩ := hn
  obtain ⟨t,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).mp hf
  obtain ⟨c,hc,hv⟩ := Finset.exists_max_image (insert x t) A.valuation
    ⟨x, Finset.mem_insert_self _ _⟩
  have hc0 : c ≠ 0 := by
    obtain ⟨r,hr⟩ := (A.valuation_le_iff x c).mp (hv _ (Finset.mem_insert_self _ _))
    intro hz
    apply h0
    rw [← hr,hz,mul_zero]
  have hc' : c ∈ s := by
    rcases Finset.mem_insert.mp hc with rfl | h
    · exact hx
    · exact ht h
  refine ⟨c⁻¹, inv_ne_zero hc0, ?_,c,hc',inv_mul_cancel₀ hc0⟩
  intro y hy
  have hy' : y ∈ Submodule.span ℤ (t : Set K) := by
    rw [← he]
    exact Submodule.subset_span hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r,hr⟩ := (A.valuation_le_iff z c).mp (hv _ (Finset.mem_insert_of_mem hz))
    rw [← hr,mul_left_comm,inv_mul_cancel₀ hc0,mul_one]
    exact r.property
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact add_mem hx hy
  | smul n x _ hx =>
    rw [mul_smul_comm]
    exact zsmul_mem hx _

private lemma lift_series (A : ValuationSubring K) (f : K⟦X⟧)
    (hf : ∀ n, PowerSeries.coeff n f ∈ A) :
    ∃ a : A⟦X⟧, PowerSeries.map A.subtype a = f := by
  refine ⟨PowerSeries.mk fun n => ⟨PowerSeries.coeff n f,hf n⟩,?_⟩
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk] <;> rfl

private lemma survives {A : ValuationSubring K} (π : A →+* k)
    (f : A⟦X⟧) (n : ℕ) (h : PowerSeries.coeff n (PowerSeries.map A.subtype f) = 1) :
    PowerSeries.map π f ≠ 0 := by
  have hn : PowerSeries.coeff n f = 1 := by
    apply A.subtype_injective
    rw [map_one]
    exact h
  intro he
  have hi := congrArg (PowerSeries.coeff n) he
  rw [PowerSeries.coeff_map,hn,map_one,map_zero] at hi
  exact one_ne_zero hi

lemma simultaneous (A : ValuationSubring K) (π : A →+* k)
    {f g : K⟦X⟧} (hf : limited f) (hg : limited g) (hne : f ≠ 0) :
    ∃ (d : K) (a b : A⟦X⟧), d ≠ 0 ∧
      PowerSeries.map A.subtype a = PowerSeries.C d * f ∧
      PowerSeries.map A.subtype b = PowerSeries.C d * g ∧
      (PowerSeries.map π a ≠ 0 ∨ PowerSeries.map π b ≠ 0) := by
  let s := Set.range (fun n => PowerSeries.coeff n f) ∪
    Set.range (fun n => PowerSeries.coeff n g)
  obtain ⟨M,hM,hf⟩ := hf
  obtain ⟨N,hN,hg⟩ := hg
  have hfg : (Submodule.span ℤ s).FG := by
    apply (hM.sup hN).of_le
    apply Submodule.span_le.mpr
    rintro z (⟨n,rfl⟩|⟨n,rfl⟩)
    · exact Submodule.mem_sup_left (hf n)
    · exact Submodule.mem_sup_right (hg n)
  have hn : ∃ x ∈ s, x ≠ 0 := by
    by_contra! h
    apply hne
    apply PowerSeries.ext
    intro n
    rw [map_zero]
    exact h _ (Or.inl ⟨n,rfl⟩)
  obtain ⟨d,hd,hmem,x,hx,he⟩ := normalise A s hfg hn
  obtain ⟨a,ha⟩ := lift_series A (PowerSeries.C d * f) fun n => by
    rw [PowerSeries.coeff_C_mul]
    exact hmem _ (Or.inl ⟨n,rfl⟩)
  obtain ⟨b,hb⟩ := lift_series A (PowerSeries.C d * g) fun n => by
    rw [PowerSeries.coeff_C_mul]
    exact hmem _ (Or.inr ⟨n,rfl⟩)
  refine ⟨d,a,b,hd,ha,hb,?_⟩
  rcases hx with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact Or.inl (survives π a n (by rw [ha,PowerSeries.coeff_C_mul]; exact he))
  · exact Or.inr (survives π b n (by rw [hb,PowerSeries.coeff_C_mul]; exact he))

lemma regular_of_chart {A : ValuationSubring K} {π : A →+* k} {u v : ℤ⟦X⟧}
    (a : A⟦X⟧) (ha : PowerSeries.map π a ≠ 0)
    (h : PowerSeries.map A.subtype a ∈ coords K u v) :
    PowerSeries.map π a ∈ regular A.subtype π (includeField (coords K u v)) := by
  apply regular_lift ha
  exact includeField_apply _ ⟨_,h⟩

/-- Neither valuation nor denominator bounds depend on the second
representative. This covers the Hecke norms varying with the prime. -/
lemma agreement (A : ValuationSubring K) (π : A →+* k) (u v : ℤ⟦X⟧)
    (l : ℕ) {f g : A⟦X⟧} (hf : PowerSeries.map π f ≠ 0) (hg : PowerSeries.map π g ≠ 0)
    (h : ∃ a b : coords K u v, a.val ≠ 0 ∧
      PowerSeries.map A.subtype f * a.val ^ l = PowerSeries.map A.subtype g * b.val ^ l)
    (hl : l ≠ 0) :
    ∃ a b : regular A.subtype π (includeField (coords K u v)),
      PowerSeries.map π f * a.val ^ l = PowerSeries.map π g * b.val ^ l := by
  obtain ⟨a,b,ha,he⟩ := h
  obtain ⟨d,a',b',_,ha',hb',hn⟩ := simultaneous A π
    (limited_chart a.property) (limited_chart b.property) ha
  have h' : f * a' ^ l = g * b' ^ l := by
    apply PowerSeries.map_injective A.subtype A.subtype_injective
    rw [map_mul,map_pow,ha',map_mul,map_pow,hb',mul_pow,mul_pow,
      mul_left_comm (PowerSeries.map A.subtype f),
      mul_left_comm (PowerSeries.map A.subtype g),he]
  have eq := congrArg (PowerSeries.map π) h'
  rw [map_mul,map_pow,map_mul,map_pow] at eq
  have han : PowerSeries.map π a' ≠ 0 := by
    intro h0
    have hbn := hn.resolve_left (not_not.mpr h0)
    rw [h0,zero_pow hl,mul_zero] at eq
    exact mul_ne_zero hg (pow_ne_zero l hbn) eq.symm
  have hbn : PowerSeries.map π b' ≠ 0 := by
    intro h0
    rw [h0,zero_pow hl,mul_zero] at eq
    exact mul_ne_zero hf (pow_ne_zero l han) eq
  have mema : PowerSeries.map A.subtype a' ∈ coords K u v := by
    rw [ha']
    exact mul_mem ((coords K u v).algebraMap_mem d) a.property
  have memb : PowerSeries.map A.subtype b' ∈ coords K u v := by
    rw [hb']
    exact mul_mem ((coords K u v).algebraMap_mem d) b.property
  exact ⟨⟨_,regular_of_chart a' han mema⟩,⟨_,regular_of_chart b' hbn memb⟩,eq⟩

end Fibre

namespace Fibre

open scoped PowerSeries Classical Polynomial

variable {K : Type} [Field K]

lemma valuation_integral (A : ValuationSubring K) {t : K} (h : IsIntegral ℤ t) : t ∈ A := by
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (show IsIntegral A t from h.tower_top)
  rw [← hx]
  exact x.property

def integral_map (A : ValuationSubring K) : integralClosure ℤ K →+* A :=
  (algebraMap (integralClosure ℤ K) K).codRestrict A.toSubring fun x => valuation_integral A x.property

lemma integral_map_eq (A : ValuationSubring K) :
    A.subtype.comp (integral_map A) = algebraMap (integralClosure ℤ K) K :=
  RingHom.ext fun _ => rfl

private lemma small_unit {k : Type} [Field k] {q n : ℕ} [CharP k q]
    (A : ValuationSubring K) (π : A →+* k) (hn : n ≠ 0) (hqn : n < q) :
    IsUnit (n : A) := by
  have hp : q.Prime := (CharP.char_is_prime_or_zero k q).resolve_right (by omega)
  haveI : CharP (IsLocalRing.ResidueField A) q := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    rw [← map_natCast (IsLocalRing.residue A)]
    by_contra h
    have hu := ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h).map π
    exact hu.ne_zero (by rw [map_natCast,CharP.cast_eq_zero k q])
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [map_natCast]
  exact fun e => Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) hqn
    ((CharP.cast_eq_zero_iff _ q n).mp e)

variable [hAlg : Algebra.IsAlgebraic ℤ K]

private lemma integral_finite (s : Finset K) :
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q]
      (A : ValuationSubring K) (_ : A →+* k), ∀ t ∈ s, t ∈ A := by
  choose n a hn ha using fun t : K =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) t).exists_nsmul_eq (integralClosure ℤ K)
  refine ⟨s.sup n, ?_⟩
  intro q hq k _ _ A π t ht
  obtain ⟨d,hd⟩ := (small_unit A π (hn t)
    ((Finset.le_sup (f := n) ht).trans_lt hq)).exists_right_inv
  have hd' : (n t : K) * A.subtype d = 1 := by
    simpa only [map_mul,map_one,map_natCast] using congrArg A.subtype hd
  have he : (n t : K) * t ∈ A := by
    rw [← nsmul_eq_mul,ha]
    exact valuation_integral A (a t).property
  have h : (n t : K) * t * A.subtype d ∈ A := mul_mem he d.property
  rwa [mul_right_comm,hd',one_mul] at h

private lemma lift_limited (f : K⟦X⟧) (hf : limited f) :
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q]
      (A : ValuationSubring K) (π : A →+* k),
      ∃ a : A⟦X⟧, PowerSeries.map A.subtype a = f ∧ (f ≠ 0 → PowerSeries.map π a ≠ 0) := by
  by_cases h0 : f = 0
  · refine ⟨0,?_⟩
    intro q hq k _ _ A π
    exact ⟨0,by rw [map_zero,h0],fun h => (h h0).elim⟩
  obtain ⟨M,⟨s,hs⟩,h⟩ := hf
  have hn : ∃ n, PowerSeries.coeff n f ≠ 0 := by
    by_contra! he
    exact h0 (PowerSeries.ext fun n => by rw [he,map_zero])
  obtain ⟨n,hn⟩ := hn
  obtain ⟨B,hB⟩ := integral_finite (insert (PowerSeries.coeff n f)⁻¹ s)
  refine ⟨B,?_⟩
  intro q hq k _ _ A π
  have hi := hB q hq k A π
  have sub (x : K) (hx : x ∈ M) : x ∈ A := by
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem _ hx => exact hi _ (Finset.mem_insert_of_mem hx)
    | zero => exact zero_mem _
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | smul _ _ _ hx => exact zsmul_mem hx _
  obtain ⟨a,ha⟩ := lift_series A f fun i => sub _ (h i)
  refine ⟨a,ha,?_⟩
  intro _ hz
  let b : A := ⟨(PowerSeries.coeff n f)⁻¹,hi _ (Finset.mem_insert_self _ _)⟩
  have heb : PowerSeries.coeff n a * b = 1 := by
    apply A.subtype_injective
    rw [map_mul,map_one,← PowerSeries.coeff_map,ha]
    exact mul_inv_cancel₀ hn
  have he := congrArg π heb
  rw [map_mul,map_one,← PowerSeries.coeff_map,hz,map_zero,zero_mul] at he
  exact zero_ne_one he

lemma eventually_reduce {u v : ℤ⟦X⟧} (x : FractionRing (coords K u v)) :
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q]
      (A : ValuationSubring K) (π : A →+* k),
      ∃ y : SeriesField k, Rel A.subtype π (includeField (coords K u v) x) y ∧
        (x ≠ 0 → y ≠ 0) := by
  let D := coords K u v
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A := D) (K := FractionRing D) x
  obtain ⟨B,hB⟩ := lift_limited a.val (limited_chart a.property)
  obtain ⟨C,hC⟩ := lift_limited b.val (limited_chart b.property)
  refine ⟨max B C,?_⟩
  intro q hq k _ _ A π
  obtain ⟨r,hr,hra⟩ := hB q (by omega) k A π
  obtain ⟨s,hs,hsb⟩ := hC q (by omega) k A π
  have hn := into_ne (hsb (fun e => (mem_nonZeroDivisors_iff_ne_zero.mp hb) (Subtype.ext e)))
  refine ⟨into (PowerSeries.map π r) / into (PowerSeries.map π s),?_,?_⟩
  · rw [map_div₀,includeField_apply,includeField_apply,← hr,← hs]
    exact (Rel.lift A.subtype π r).div (Rel.lift A.subtype π s) A.subtype_injective hn
  · intro hx
    apply div_ne_zero _ hn
    apply into_ne
    apply hra
    intro e
    apply hx
    rw [show a = 0 from Subtype.ext e,map_zero,zero_div]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 100000 in
lemma eventually_eval {u v : ℤ⟦X⟧} (p : (FractionRing (coords K u v))[X]) :
    let j := includeField (coords K u v)
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q]
      (A : ValuationSubring K) (π : A →+* k)
      (x : FractionRing (coords K u v)) (y : SeriesField k), Rel A.subtype π (j x) y →
      ∃ w : SeriesField k, Rel A.subtype π (j (p.eval x)) w := by
  intro j
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨B,hB⟩ := hp
    obtain ⟨C,hC⟩ := hr
    refine ⟨max B C,?_⟩
    intro q hq k _ _ A π x y h
    obtain ⟨b,hb⟩ := hB q (by omega) k A π x y h
    obtain ⟨c,hc⟩ := hC q (by omega) k A π x y h
    rw [Polynomial.eval_add, map_add j]
    exact ⟨b+c,hb.add hc⟩
  | monomial n a =>
    obtain ⟨B,hB⟩ := eventually_reduce a
    refine ⟨B,?_⟩
    intro q hq k _ _ A π x y h
    obtain ⟨b,hb,_⟩ := hB q hq k A π
    rw [Polynomial.eval_monomial, map_mul j, map_pow j]
    exact ⟨b * y ^ n,hb.mul (h.pow n)⟩

end Fibre

namespace Fibre

open Polynomial
open scoped Polynomial.Bivariate PowerSeries nonZeroDivisors Classical

variable {K k N : Type} [Field K] [Field k] [Field N]

/-- Clear denominators only in the rational parameter. -/
private lemma short_relation [Algebra (RatFunc K) N] [FiniteDimensional (RatFunc K) N]
    (x : N) :
    ∃ p : K[X][Y], p ≠ 0 ∧ p.natDegree ≤ Module.finrank (RatFunc K) N ∧
      aeval x (p.map (algebraMap K[X] (RatFunc K))) = 0 := by
  let f := minpoly (RatFunc K) x
  let p := IsLocalization.integerNormalization (nonZeroDivisors K[X]) f
  have h : f ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have hp : p ≠ 0 := fun he => h (IsFractionRing.integerNormalization_eq_zero_iff.mp he)
  refine ⟨p,hp,?_,?_⟩
  · have hs : p.support ⊆ f.support := IsLocalization.integerNormalization_support _ f
    exact (le_natDegree_of_mem_supp _ (hs (natDegree_mem_support_of_nonzero hp))).trans
      (minpoly.natDegree_le (A := RatFunc K) x)
  · rw [aeval_def,eval₂_map]
    exact IsLocalization.integerNormalization_eval₂_eq_zero _ _ f
      (minpoly.aeval (RatFunc K) x)

private lemma finite_entries (p : K[X][Y]) :
    (Set.range fun z : ℕ × ℕ => (p.coeff z.1).coeff z.2).Finite := by
  let t := insert 0 (p.coeffs.biUnion Polynomial.coeffs)
  apply t.finite_toSet.subset
  rintro x ⟨⟨m,n⟩,rfl⟩
  by_cases hn : (p.coeff m).coeff n = 0
  · exact Finset.mem_insert.mpr (Or.inl hn)
  have hm : p.coeff m ≠ 0 := fun he => hn (by rw [he,coeff_zero])
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨_,coeff_mem_coeffs hm,
    coeff_mem_coeffs hn⟩)

/-- Normalisation of an equation in two variables preserves a nonzero
coefficient and cannot increase the degree in the root variable. -/
private lemma normalise_polynomial (A : ValuationSubring K) (π : A →+* k)
    (p : K[X][Y]) (hp : p ≠ 0) :
    ∃ (d : K) (r : A[X][Y]), r.map (mapRingHom A.subtype) = C (C d) * p ∧
      r.map (mapRingHom π) ≠ 0 ∧ r.natDegree ≤ p.natDegree := by
  let s := Set.range fun z : ℕ × ℕ => (p.coeff z.1).coeff z.2
  have hn : ∃ x ∈ s, x ≠ 0 := by
    by_contra! h
    apply hp
    ext m n
    rw [coeff_zero,coeff_zero]
    exact h _ ⟨(m,n),rfl⟩
  obtain ⟨d,_,hd,x,⟨⟨m,n⟩,rfl⟩,he⟩ := normalise A s (Submodule.fg_span (finite_entries p)) hn
  have hl : C (C d) * p ∈ lifts (mapRingHom A.subtype) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    apply (mem_lifts _).mp
    apply (lifts_iff_coeff_lifts _).mpr
    intro j
    rw [coeff_C_mul,coeff_C_mul]
    exact ⟨⟨_, hd _ ⟨(i,j),rfl⟩⟩,rfl⟩
  obtain ⟨r,hr⟩ := (mem_lifts _).mp hl
  refine ⟨d,r,hr,?_,?_⟩
  · have hm : (r.coeff m).coeff n = 1 := by
      apply A.subtype_injective
      have hc := congrArg (fun f : K[X][Y] => (f.coeff m).coeff n) hr
      simp only [coeff_map,coe_mapRingHom,coeff_C_mul] at hc
      exact hc.trans (he.trans (_root_.map_one _).symm)
    intro hz
    have hc := congrArg (fun f : k[X][Y] => (f.coeff m).coeff n) hz
    simp only [coeff_map,coe_mapRingHom,hm,_root_.map_one,coeff_zero] at hc
    exact one_ne_zero hc
  · have hi : Function.Injective (mapRingHom A.subtype) :=
      Polynomial.map_injective _ A.subtype_injective
    rw [← natDegree_map_eq_of_injective hi,hr]
    exact natDegree_C_mul_le _ _

/-- Every element of the globally defined residue field has bounded degree
over the reduced parameter. This bound also applies to high-degree or
prime-dependent choices of the two multipliers. -/
lemma transferred_degree [Algebra (RatFunc K) N] [FiniteDimensional (RatFunc K) N]
    [Algebra (RatFunc k) (SeriesField k)]
    (j : N →+* SeriesField K) (u : ℤ⟦X⟧)
    (hj : ∀ p : K[X], j (algebraMap (RatFunc K) N (algebraMap K[X] (RatFunc K) p)) =
      into (aeval (PowerSeries.map (Int.castRingHom K) u) p))
    (hk : ∀ p : k[X], algebraMap (RatFunc k) (SeriesField k) (algebraMap k[X] (RatFunc k) p) =
      into (aeval (PowerSeries.map (Int.castRingHom k) u) p))
    (A : ValuationSubring K) (π : A →+* k) {x : N} {y : SeriesField k}
    (h : Rel A.subtype π (j x) y) :
    ∃ p : (RatFunc k)[X], p ≠ 0 ∧ p.natDegree ≤ Module.finrank (RatFunc K) N ∧
      aeval y p = 0 := by
  obtain ⟨p,hp,hd,hx⟩ := short_relation (K := K) x
  obtain ⟨d,r,hr,hn,hdr⟩ := normalise_polynomial A π p hp
  have ht := rel_polynomial j u hj hk (RingHom.id A) r h
  rw [RingHom.comp_id,RingHom.comp_id] at ht
  refine ⟨(r.map (mapRingHom π)).map (algebraMap k[X] (RatFunc k)),
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective _ _)).mpr hn,
    natDegree_map_le.trans (natDegree_map_le.trans (hdr.trans hd)),?_⟩
  apply ht.preserves_zero A.subtype_injective
  rw [hr,Polynomial.map_mul,_root_.map_mul,hx,mul_zero,_root_.map_zero]

lemma finite_root {T M : Type} [Field T] [Field M] [Algebra T M]
    {y : M} {p f : T[X]} (hp : p ≠ 0) (hy : aeval y p = 0)
    (hf : aeval y f = 0) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra T E) (_ : FiniteDimensional T E) (z : E),
      Module.finrank T E ≤ p.natDegree ∧ aeval z f = 0 := by
  have ha : IsAlgebraic T y := ⟨p,hp,hy⟩
  let g := minpoly T y
  haveI : Fact (Irreducible g) := ⟨minpoly.irreducible ha.isIntegral⟩
  have hg : g ≠ 0 := minpoly.ne_zero ha.isIntegral
  letI : FiniteDimensional T (AdjoinRoot g) := (AdjoinRoot.powerBasis hg).finite
  refine ⟨AdjoinRoot g,inferInstance,inferInstance,inferInstance,AdjoinRoot.root g,?_,?_⟩
  · rw [(AdjoinRoot.powerBasis hg).finrank, AdjoinRoot.powerBasis_dim]
    exact natDegree_le_of_dvd (minpoly.dvd T y hy) hp
  · rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero]
    exact minpoly.dvd T y hf

end Fibre

namespace Fibre

open scoped Polynomial Polynomial.Bivariate PowerSeries Classical

abbrev Integers (K : Type) [Field K] : Type := integralClosure ℤ K
abbrev Cover (K : Type) [Field K] : Type := (Integers K)[X][Y]

variable {K : Type} [Field K]

def ShortRoot (C : Cover K) (k : Type) [Field k] : Prop :=
  ∃ (ρ : Integers K →+* k) (E : Type) (_ : Field E) (_ : Algebra (RatFunc k) E)
    (_ : FiniteDimensional (RatFunc k) E) (z : E),
    Module.finrank (RatFunc k) E < C.natDegree ∧ Polynomial.aeval z
      ((C.map (Polynomial.mapRingHom ρ)).map (algebraMap k[X] (RatFunc k))) = 0

lemma parameter (k : Type) [Field k] (u : ℤ⟦X⟧)
    (h0 : PowerSeries.coeff 0 u = 0) (h1 : PowerSeries.coeff 1 u = 1) :
    ∃ _ : Algebra (RatFunc k) (SeriesField k), ∀ p : k[X],
      algebraMap (RatFunc k) (SeriesField k) (algebraMap k[X] (RatFunc k) p) =
        into (Polynomial.aeval (PowerSeries.map (Int.castRingHom k) u) p) := by
  apply A1Tower.base
  · rw [PowerSeries.coeff_map,h0,map_zero]
  · rw [PowerSeries.coeff_map,h1,map_one]

variable {u v : ℤ⟦X⟧}

lemma dimension (K : Type) [Field K] (u v : ℤ⟦X⟧)
    (h0 : PowerSeries.coeff 0 u = 0) (h1 : PowerSeries.coeff 1 u = 1)
    (hv : ∃ p : K[X][Y], p ≠ 0 ∧ p.aevalAeval (PowerSeries.map (Int.castRingHom K) u)
      (PowerSeries.map (Int.castRingHom K) v) = 0) :
    let D := coords K u v
    let N := FractionRing D
    ∃ (_ : Algebra (RatFunc K) N) (_ : FiniteDimensional (RatFunc K) N),
      ∀ p : K[X], includeField D (algebraMap (RatFunc K) N (algebraMap K[X] (RatFunc K) p)) =
        into (Polynomial.aeval (PowerSeries.map (Int.castRingHom K) u) p) := by
  obtain ⟨e,he,hp⟩ := A1Tower.tower (PowerSeries.map (Int.castRingHom K) u)
    (PowerSeries.map (Int.castRingHom K) v) (by rw [PowerSeries.coeff_map,h0,map_zero])
    (by rw [PowerSeries.coeff_map,h1,map_one]) hv
  refine ⟨e,he,?_⟩
  intro p
  obtain ⟨hm,h⟩ := hp p
  exact (congrArg (includeField (coords K u v)) h).trans
    (includeField_apply (coords K u v) ⟨_,hm⟩)

/- The root of a quotient in characteristic p need not lift as a root.
Lift its two multipliers, then specialise a polynomial identity valid for
every value of the parameter. -/
set_option maxHeartbeats 950000 in
lemma specialise_cover [hAlg : Algebra.IsAlgebraic ℤ K]
    [Algebra (RatFunc K) (FractionRing (coords K u v))]
    [FiniteDimensional (RatFunc K) (FractionRing (coords K u v))]
    (h0 : PowerSeries.coeff 0 u = 0) (h1 : PowerSeries.coeff 1 u = 1)
    (hj : ∀ p : K[X], includeField (coords K u v)
      (algebraMap (RatFunc K) (FractionRing (coords K u v)) (algebraMap K[X] (RatFunc K) p)) =
      into (Polynomial.aeval (PowerSeries.map (Int.castRingHom K) u) p))
    (l : ℕ) (x : FractionRing (coords K u v)) (C : Cover K)
    (g h : (FractionRing (coords K u v))[X])
    (hd : Module.finrank (RatFunc K) (FractionRing (coords K u v)) < C.natDegree)
    (cert : ∀ z : FractionRing (coords K u v), Polynomial.aeval (g.eval z)
        ((C.map (Polynomial.mapRingHom (algebraMap (Integers K) K))).map
          (algebraMap K[X] (RatFunc K))) = h.eval z * (z ^ l - x)) :
    let j := includeField (coords K u v)
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q]
      (A : ValuationSubring K) (π : A →+* k)
      (t : FractionRing (coords K u v)) (w : SeriesField k),
      Rel A.subtype π (j t) w → Rel A.subtype π (j x) (w ^ l) → ShortRoot C k := by
  intro j
  obtain ⟨B,hB⟩ := eventually_eval g
  obtain ⟨D,hD⟩ := eventually_eval h
  refine ⟨max B D,?_⟩
  intro q hq k _ _ A π t w ht hx
  obtain ⟨e,hk⟩ := parameter k u h0 h1
  letI : Algebra (RatFunc k) (SeriesField k) := e
  obtain ⟨b,hb⟩ := hB q (by omega) k A π t w ht
  obtain ⟨d,hd'⟩ := hD q (by omega) k A π t w ht
  have he := rel_polynomial j u hj hk (integral_map A) C hb
  rw [integral_map_eq,cert,map_mul,map_sub,map_pow] at he
  have hz := he.unique (hd'.mul ((ht.pow l).sub hx)) A.subtype_injective
  rw [sub_self,mul_zero] at hz
  obtain ⟨p,hp,hpd,hpy⟩ := transferred_degree j u hj hk A π hb
  obtain ⟨E,fE,aE,dE,z,hr,hrz⟩ := finite_root hp hpy hz
  exact ⟨π.comp (integral_map A),E,fE,aE,dE,z,hr.trans_lt (hpd.trans_lt hd),hrz⟩

lemma field_value (D : Subalgebra K K⟦X⟧) (f : K⟦X⟧)
    (h : ∃ a b : D, b.val ≠ 0 ∧ f * b.val = a.val) :
    ∃ x, includeField D x = into f := by
  obtain ⟨a,b,hb,he⟩ := h
  refine ⟨algebraMap D (FractionRing D) a / algebraMap D (FractionRing D) b,?_⟩
  rw [map_div₀,includeField_apply,includeField_apply,div_eq_iff (into_ne hb),← map_mul,he]

lemma of_power (D : Subalgebra K K⟦X⟧) (l : ℕ)
    {f g : K⟦X⟧} {x y : FractionRing D}
    (hx : includeField D x = into f) (hy : includeField D y = into g)
    (hg : g ≠ 0) (z : FractionRing D) (hz : z ^ l = x / y) :
    ∃ a b : D, a.val ≠ 0 ∧ f * a.val ^ l = g * b.val ^ l := by
  obtain ⟨b,a,ha,rfl⟩ := IsFractionRing.div_surjective D z
  have hn : a.val ≠ 0 := fun e => (mem_nonZeroDivisors_iff_ne_zero.mp ha) (Subtype.ext e)
  have h := congrArg (includeField D) hz
  simp only [map_pow,map_div₀,includeField_apply,hx,hy] at h
  rw [div_pow, div_eq_div_iff (pow_ne_zero l (into_ne hn)) (into_ne hg)] at h
  refine ⟨a,b,hn,?_⟩
  apply into_injective
  rw [map_mul,map_pow,map_mul,map_pow,← h,mul_comm]

abbrev Base := AlgebraicClosure ℚ

def Absolute (C : Cover Base) : Prop :=
  C.Monic ∧ Irreducible (C.map (Polynomial.mapRingHom (algebraMap (Integers Base) Base)))

lemma integer_algebraic : Algebra.IsAlgebraic ℤ Base := by
  haveI : IsAlgClosure ℚ Base := by
    have h : @IsAlgClosure ℚ Base _ _ (AlgebraicClosure.instAlgebra ℚ) _ := inferInstance
    exact h
  exact ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ Base).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)⟩

set_option maxHeartbeats 950000 in
lemma for_pair
    [Algebra (RatFunc Base) (FractionRing (coords Base u v))]
    [FiniteDimensional (RatFunc Base) (FractionRing (coords Base u v))]
    (h0 : PowerSeries.coeff 0 u = 0) (h1 : PowerSeries.coeff 1 u = 1)
    (hj : ∀ p : Base[X], includeField (coords Base u v)
      (algebraMap (RatFunc Base) (FractionRing (coords Base u v))
        (algebraMap Base[X] (RatFunc Base) p)) =
      into (Polynomial.aeval (PowerSeries.map (Int.castRingHom Base) u) p))
    (l : ℕ) [Fact l.Prime] (a b : FractionRing (coords Base u v))
    (hne : ∀ t, t ^ l ≠ a / b) :
    let j := includeField (coords Base u v)
    ∃ (C : Cover Base) (B : ℕ), Absolute C ∧
      ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q]
        (A : ValuationSubring Base) (π : A →+* k) (f g : k⟦X⟧),
        g ≠ 0 → Rel A.subtype π (j a) (into f) → Rel A.subtype π (j b) (into g) →
        (∃ r s : regular A.subtype π j, f * r.val ^ l = g * s.val ^ l) → ShortRoot C k := by
  intro j
  haveI : Algebra.IsAlgebraic ℤ Base := integer_algebraic
  obtain ⟨C,g,h,hm,hir,hd,hc⟩ := KummerPrimitive.primitive _ l (a/b) hne
  obtain ⟨B,hB⟩ := specialise_cover (K := Base) (hAlg := integer_algebraic) h0 h1 hj l (a/b) C g h hd hc
  refine ⟨C,B,⟨hm,hir⟩,?_⟩
  intro q hq k _ _ A π F G hG hF hG' hp
  obtain ⟨t,w,ht,hw⟩ := ratio A.subtype_injective hG hp
  apply hB q hq k A π t w ht
  rw [hw,map_div₀]
  exact hF.div hG' A.subtype_injective (into_ne hG)

set_option maxHeartbeats 1400000 in
theorem family {I : Type} [Finite I] (l : ℕ) [Fact l.Prime]
    (u v : ℤ⟦X⟧) (h0 : PowerSeries.coeff 0 u = 0) (h1 : PowerSeries.coeff 1 u = 1)
    (hv : ∃ p : Base[X][Y], p ≠ 0 ∧ p.aevalAeval (PowerSeries.map (Int.castRingHom Base) u)
      (PowerSeries.map (Int.castRingHom Base) v) = 0)
    (F : I → Base⟦X⟧)
    (hF : ∀ x, F x ≠ 0 ∧ ∃ a b : coords Base u v, b.val ≠ 0 ∧ F x * b.val = a.val)
    (hJ : ∀ x y, (∃ a b : coords Base u v, a.val ≠ 0 ∧
      F x * a.val ^ l = F y * b.val ^ l) → x = y) :
    let j := includeField (coords Base u v)
    ∃ (C : I → I → Cover Base) (B : ℕ),
      (∀ x y, x ≠ y → Absolute (C x y)) ∧
      ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q]
        (A : ValuationSubring Base) (π : A →+* k) (T : I → A⟦X⟧),
      (∀ x, PowerSeries.map A.subtype (T x) = F x) →
      let W := fun x => PowerSeries.map π (T x)
      (∀ x, W x ∈ regular A.subtype π j) ∧
      ∀ x y, x ≠ y → (∃ a b : regular A.subtype π j,
        W x * a.val ^ l = W y * b.val ^ l) → ShortRoot (C x y) k := by
  intro j
  haveI : Algebra.IsAlgebraic ℤ Base := integer_algebraic
  obtain ⟨e,he,hj⟩ := dimension Base u v h0 h1 hv
  letI : Algebra (RatFunc Base) (FractionRing (coords Base u v)) := e
  letI : FiniteDimensional (RatFunc Base) (FractionRing (coords Base u v)) := he
  choose f hf using fun x => field_value (coords Base u v) (F x) (hF x).2
  have hne (x : I) : f x ≠ 0 := by
    intro hz
    apply into_ne (hF x).1
    rw [← hf,hz,map_zero]
  let M := {p : I × I // p.1 ≠ p.2}
  have no (p : M) : ∀ z, z ^ l ≠ f p.val.1 / f p.val.2 := by
    intro z hz
    apply p.property
    exact hJ _ _ (of_power _ l (hf _) (hf _) (hF p.val.2).1 z hz)
  choose C B hB using fun p : M =>
    for_pair (u := u) (v := v) h0 h1 hj l (f p.val.1) (f p.val.2) (no p)
  choose D hD using fun x => eventually_reduce (K := Base) (hAlg := integer_algebraic) (f x)
  let P := fun x y : I => if h : x ≠ y then C ⟨(x,y),h⟩ else 0
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite M
  refine ⟨P,max (Finset.univ.sup B) (Finset.univ.sup D),?_,?_⟩
  · intro x y h
    simp only [P,dif_pos h]
    exact (hB ⟨(x,y),h⟩).1
  intro q hq k _ _ A π T hT W
  have hr (x) : Rel A.subtype π (j (f x)) (into (W x)) := by
    change Rel A.subtype π (includeField (coords Base u v) (f x)) _
    rw [hf,← hT]
    exact Rel.lift A.subtype π (T x)
  have hw (x) : W x ≠ 0 := by
    have hdx := (Finset.le_sup (f := D) (Finset.mem_univ x)).trans_lt
      ((le_max_right _ _).trans_lt hq)
    obtain ⟨y,hy,hy0⟩ := hD x q hdx k A π
    intro hz
    apply hy0 (hne x)
    rw [hy.unique (hr x) A.subtype_injective,hz,map_zero]
  refine ⟨fun x => ⟨hw x, f x, hr x⟩,?_⟩
  intro x y hxy hp
  let p : M := ⟨(x,y),hxy⟩
  have hbp := (Finset.le_sup (f := B) (Finset.mem_univ p)).trans_lt
    ((le_max_left _ _).trans_lt hq)
  simp only [P,dif_pos hxy]
  exact (hB p).2 q hbp k A π (W x) (W y) (hw y) (hr x) (hr y) hp

end Fibre

set_option maxHeartbeats 800000 in
theorem omaChildProof2 : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  unfold OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3
  intro l hl I hI K O F u v U V D J h0 h1 hv hF hsep
  obtain ⟨C,B,hC,hB⟩ := Fibre.family l u v h0 h1 hv F hF hsep
  refine ⟨C,B,hC,?_⟩
  intro q hq k fk ck A π T hT
  obtain ⟨hw,root⟩ := hB q hq k A π T hT
  let j := Fibre.includeField (Fibre.coords K u v)
  refine ⟨Fibre.regular A.subtype π j,Fibre.regular_no_zero _ _ _,hw,root,?_⟩
  intro x f he hf
  exact Fibre.agreement A π u v l (f := T x) (hw x).1 hf
    (by rw [hT]; exact he) (Fact.out : l.Prime).ne_zero

end

end

section

-- Credit: @drdedge

/-!
# Compatible arithmetic Frobenius elements

The profinite decomposition group acts onto the automorphisms of the
residue field. A lift in the absolute group therefore works on every
finite subfield at once. At a finite Galois layer, the norms of finitely
many nonzero differences give an explicit bound for ramification.
-/

namespace CompatibleFrobenius

open Ideal NumberField
open scoped Classical Pointwise

abbrev A := AlgebraicClosure ℚ
abbrev G := Gal(A/ℚ)

private lemma closure_galois : IsGalois ℚ A := by
  haveI : IsAlgClosure ℚ A := by
    have h : @IsAlgClosure ℚ A _ _ (AlgebraicClosure.instAlgebra ℚ) _ := inferInstance
    exact h
  exact ⟨⟩

private lemma invariant : Algebra.IsInvariant ℤ (𝓞 A) G := by
  haveI : IsGalois ℚ A := closure_galois
  refine ⟨fun x hx => ?_⟩
  have fixed (s : G) : s (x : A) = (x : A) :=
    congrArg (algebraMap (𝓞 A) A) (hx s)
  obtain ⟨q,hq⟩ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (x : A)).mpr fixed
  have hint : IsIntegral ℤ q := by
    apply (isIntegral_algebraMap_iff (R := ℤ) (algebraMap ℚ A).injective).mp
    rw [hq]
    exact RingOfIntegers.isIntegral_coe x
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  refine ⟨n, RingOfIntegers.ext ?_⟩
  rw [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply ℤ ℚ A, hn]
  exact hq

private lemma action [TopologicalSpace (𝓞 A)] [DiscreteTopology (𝓞 A)] :
    ContinuousSMul G (𝓞 A) := by
  haveI : IsGalois ℚ A := closure_galois
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro x
  have h : (MulAction.stabilizer G x : Set G) =
      (MulAction.stabilizer G (x : A) : Set G) := by
    ext s
    change s • x = x ↔ s (x : A) = (x : A)
    exact RingOfIntegers.ext_iff
  rw [h]
  exact stabilizer_isOpen_of_isIntegral (K := ℚ) (x : A)

set_option maxHeartbeats 1200000 in
theorem lift {l : ℕ} (hl : l.Prime) (P : Ideal (𝓞 A)) [P.IsPrime]
    [P.LiesOver (span {(l:ℤ)})] : ∃ s : G, IsArithFrobAt ℤ s P := by
  haveI : IsGalois ℚ A := closure_galois
  haveI : Fact l.Prime := ⟨hl⟩
  let p : Ideal ℤ := span {(l:ℤ)}
  haveI : p.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp hl).irreducible
  haveI : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P p
  letI : Field (ℤ ⧸ p) := Ideal.Quotient.field p
  letI : Field (𝓞 A ⧸ P) := Ideal.Quotient.field P
  letI : Fintype (ℤ ⧸ p) :=
    Fintype.ofEquiv (ZMod l) (Int.quotientSpanNatEquivZMod l).symm.toEquiv
  letI : TopologicalSpace (𝓞 A) := ⊥
  haveI : DiscreteTopology (𝓞 A) := ⟨rfl⟩
  haveI : ContinuousSMul G (𝓞 A) := action
  haveI : Algebra.IsInvariant ℤ (𝓞 A) G := invariant
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ p) (𝓞 A ⧸ P)
  obtain ⟨s,hs⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) p P F
  refine ⟨s.val, ?_⟩
  intro x
  change s.val • x - x ^ Nat.card (ℤ ⧸ P.under ℤ) ∈ P
  rw [← Ideal.Quotient.eq, map_pow, ← P.over_def p, Nat.card_eq_fintype_card]
  exact DFunLike.congr_fun hs (Ideal.Quotient.mk P x)

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem restrict [Algebra L A] [IsScalarTower ℚ L A]
    {s : G} {P : Ideal (𝓞 A)} (h : IsArithFrobAt ℤ s P) :
    IsArithFrobAt ℤ (s.restrictNormal L) (P.under (𝓞 L)) := by
  intro x
  have he : algebraMap (𝓞 L) (𝓞 A) (s.restrictNormal L • x) =
      s • algebraMap (𝓞 L) (𝓞 A) x :=
    RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes s L (x : L))
  change s.restrictNormal L • x - x ^ Nat.card (ℤ ⧸ (P.under (𝓞 L)).under ℤ) ∈ P.under (𝓞 L)
  rw [Ideal.under_under, Ideal.mem_under, map_sub, map_pow, he]
  exact h _

private lemma moved {s : Gal(L/ℚ)} (hs : s ≠ 1) : ∃ x : 𝓞 L, s • x ≠ x := by
  by_contra! h
  apply hs
  ext z
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) (K := L) z
  have fix (a : 𝓞 L) : s (algebraMap (𝓞 L) L a) = algebraMap (𝓞 L) L a :=
    congrArg (algebraMap (𝓞 L) L) (h a)
  rw [map_div₀, fix, fix, AlgEquiv.one_apply]

theorem unramified :
    ∃ b : ℕ, ∀ l > b, ∀ (Q : Ideal (𝓞 L)) [Q.LiesOver (span {(l:ℤ)})],
      ∀ s ∈ Q.inertia Gal(L/ℚ), s = 1 := by
  classical
  let H := {s : Gal(L/ℚ) // s ≠ 1}
  letI : Fintype H := Fintype.ofFinite H
  choose x hx using fun s : H => moved L s.property
  let N (s : H) := Ideal.absNorm (span {s.val • x s - x s})
  have pos (s : H) : 0 < N s := by
    apply Nat.pos_of_ne_zero
    unfold N
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot, sub_eq_zero]
    exact hx s
  refine ⟨Finset.univ.sup N, ?_⟩
  intro l hl Q hQ s hs
  by_contra h
  let g : H := ⟨s,h⟩
  have hdiv : l ∣ Ideal.absNorm Q := by
    have h' := Int.absNorm_under_dvd_absNorm Q
    rw [← Q.over_def (span {(l:ℤ)})] at h'
    simpa using h'
  have hd : Ideal.absNorm Q ∣ N g := by
    apply Ideal.absNorm_dvd_absNorm_of_le
    exact (Ideal.span_singleton_le_iff_mem _).mpr (hs (x g))
  exact (not_le.mpr hl) ((Nat.le_of_dvd (pos g) (hdiv.trans hd)).trans
    (Finset.le_sup (f := N) (Finset.mem_univ g)))

end CompatibleFrobenius

namespace ArithmeticExpansions
open CompatibleFrobenius Ideal NumberField
open scoped nonZeroDivisors Classical

private theorem centred (P : Ideal (𝓞 A)) [P.IsPrime] :
    ∃ (V : ValuationSubring A) (r : 𝓞 A →+* V),
      (∀ x : 𝓞 A, V.subtype (r x) = algebraMap (𝓞 A) A x) ∧
      ∀ x ∈ P, IsLocalRing.residue V (r x) = 0 := by
  let D := Localization.AtPrime P
  have units (x : P.primeCompl) : IsUnit (algebraMap (𝓞 A) A x.val) := by
    apply isUnit_iff_ne_zero.mpr
    exact RingOfIntegers.coe_ne_zero_iff.mpr (fun he => x.property (by rw [he]; exact P.zero_mem))
  let f : D →+* A := IsLocalization.lift units
  obtain ⟨V,hV,hf⟩ := IsLocalRing.exists_factor_valuationRing f
  let j : D →+* V := f.codRestrict V.toSubring hV
  let r := j.comp (algebraMap (𝓞 A) D)
  refine ⟨V,r,?_,?_⟩
  · intro x
    exact IsLocalization.lift_eq units x
  intro x hx
  by_contra hn
  have hu : IsUnit (j (algebraMap (𝓞 A) D x)) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn
  have hn' : IsUnit (algebraMap (𝓞 A) D x) := hf.1 _ hu
  exact ((IsLocalization.AtPrime.isUnit_to_map_iff D P x).mp hn') hx

private theorem denominators :
    ∀ t : A, ∃ (n : ℕ) (x : 𝓞 A), n ≠ 0 ∧ (n : A) * t = algebraMap (𝓞 A) A x := by
  haveI : Algebra.IsAlgebraic ℚ A := by
    convert AlgebraicClosure.isAlgebraic ℚ using 1 <;> first | rfl | exact Subsingleton.elim _ _
  letI : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ ℤ⁰
  letI : Algebra.IsAlgebraic ℤ A := Algebra.IsAlgebraic.trans ℤ ℚ A
  intro t
  obtain ⟨n,x,hn,h⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) t).exists_nsmul_eq (𝓞 A)
  exact ⟨n,x,hn,by rwa [nsmul_eq_mul] at h⟩

private theorem generators {q : ℕ} {k : Type} [Field k] [CharP k q]
    (V : ValuationSubring A) (r : 𝓞 A →+* V)
    (hr : ∀ x, V.subtype (r x) = algebraMap (𝓞 A) A x)
    (π : V →+* k) (hπ : ∀ x : V, π x ≠ 0 → IsUnit x)
    (σ : k ≃+* k) (h : G)
    (hf : ∀ x : 𝓞 A, π (r (h • x)) = σ (π (r x)))
    (t : A) (n : ℕ) (x : 𝓞 A) (hn : n ≠ 0) (hqn : n < q)
    (he : (n : A) * t = algebraMap (𝓞 A) A x) :
    ∃ a b c : V,
      V.subtype a = t ∧ V.subtype b = h t ∧ V.subtype c = h.symm t ∧
      π b = σ (π a) ∧ π c = σ.symm (π a) := by
  have hn0 : (n : k) ≠ 0 := fun e =>
    Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) hqn ((CharP.cast_eq_zero_iff k q n).mp e)
  obtain ⟨d,hd⟩ := (hπ (n : V) (by rwa [map_natCast])).exists_right_inv
  have hd0 : (n : A) * V.subtype d = 1 := by
    simpa only [map_mul, map_natCast, map_one] using congrArg V.subtype hd
  have hd1 : (n : k) * π d = 1 := by
    simpa only [map_mul, map_natCast, map_one] using congrArg π hd
  have hdσ (τ : k ≃+* k) : τ (π d) = π d := by
    apply mul_left_cancel₀ hn0
    exact (by simpa only [map_mul, map_natCast, map_one] using congrArg τ hd1 : 
      (n : k) * τ (π d) = 1).trans hd1.symm
  have hm (s : G) : V.subtype (r (s • x) * d) = s t := by
    have hs : algebraMap (𝓞 A) A (s • x) = s (algebraMap (𝓞 A) A x) := rfl
    rw [map_mul, hr, hs, ← he, map_mul, map_natCast, mul_right_comm, hd0, one_mul]
  have hi : π (r (h⁻¹ • x)) = σ.symm (π (r x)) := by
    apply σ.injective
    rw [σ.apply_symm_apply, ← hf, smul_inv_smul]
  refine ⟨r x * d, r (h • x) * d, r (h⁻¹ • x) * d,
    ?_,hm h,hm h⁻¹,?_,?_⟩
  · rw [map_mul, hr, ← he, mul_right_comm, hd0, one_mul]
  · rw [map_mul, hf, map_mul, map_mul, hdσ]
  · rw [map_mul, hi, map_mul, map_mul, hdσ]

private theorem extend {k : Type} [Field k] (V : ValuationSubring A)
    (π : V →+* k) (σ : k ≃+* k) (h : G) (s : Finset A)
    (hs : ∀ t ∈ s, ∃ a b c : V,
      V.subtype a = t ∧ V.subtype b = h t ∧ V.subtype c = h.symm t ∧
      π b = σ (π a) ∧ π c = σ.symm (π a)) :
    ∀ t ∈ Algebra.adjoin ℤ (s : Set A), ∃ a b c : V,
      V.subtype a = t ∧ V.subtype b = h t ∧ V.subtype c = h.symm t ∧
      π b = σ (π a) ∧ π c = σ.symm (π a) := by
  intro t ht
  induction ht using Algebra.adjoin_induction with
  | mem t ht => exact hs t ht
  | algebraMap n => exact ⟨n,n,n,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,c,ha,hb,hc,hp,hq⟩ := hx
    obtain ⟨a',b',c',ha',hb',hc',hp',hq'⟩ := hy
    refine ⟨a+a',b+b',c+c',?_⟩
    simp only [map_add,ha,hb,hc,hp,hq,ha',hb',hc',hp',hq',and_self]
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,c,ha,hb,hc,hp,hq⟩ := hx
    obtain ⟨a',b',c',ha',hb',hc',hp',hq'⟩ := hy
    refine ⟨a*a',b*b',c*c',?_⟩
    simp only [map_mul,ha,hb,hc,hp,hq,ha',hb',hc',hp',hq',and_self]

end ArithmeticExpansions

open ArithmeticExpansions CompatibleFrobenius Ideal NumberField

set_option maxHeartbeats 1400000 in
theorem omaChildProof3 : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  unfold OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4
  intro K L fL nL gL j s
  letI : Algebra L A := j.toAlgebra
  letI : IsScalarTower ℚ L A := IsScalarTower.of_algebraMap_eq fun t => by
    change algebraMap ℚ A t = j (algebraMap ℚ L t)
    simp
  choose n x hn hx using denominators
  obtain ⟨B,hB⟩ := CompatibleFrobenius.unramified L
  refine ⟨max B (s.sup n), ?_⟩
  intro q hq hbig Q hQ hover hfin g
  letI : Fact q.Prime := ⟨hq⟩
  let p : Ideal ℤ := span {(q:ℤ)}
  haveI : p.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  haveI : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q p
  obtain ⟨P,hP,hPQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 A) Q
  haveI : P.IsPrime := hP.isPrime
  haveI : P.LiesOver p := Ideal.LiesOver.trans P Q p
  obtain ⟨h,hf⟩ := CompatibleFrobenius.lift hq P
  have hr : h.restrictNormal L = g := by
    apply mul_inv_eq_one.mp
    apply hB q (by omega) Q
    have hc := CompatibleFrobenius.restrict L hf
    rw [← P.over_def Q] at hc
    exact IsArithFrobAt.mul_inv_mem_inertia hc
      (IsArithFrobAt.arithFrobAt ℤ Gal(L/ℚ) Q)
  have hj (t : L) : h (j t) = j (g t) := by
    change h (algebraMap L A t) = algebraMap L A (g t)
    rw [← hr, AlgEquiv.restrictNormal_commutes]
  obtain ⟨V,r,hval,hres⟩ := centred P
  let k := AlgebraicClosure (IsLocalRing.ResidueField V)
  let π : V →+* k :=
    (algebraMap (IsLocalRing.ResidueField V) k).comp (IsLocalRing.residue V)
  have hz (y : 𝓞 A) (hy : y ∈ P) : π (r y) = 0 := by
    unfold π
    rw [RingHom.comp_apply, hres _ hy, map_zero]

  have hπ (y : V) (hy : π y ≠ 0) : IsUnit y := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    intro h0
    apply hy
    unfold π
    rw [RingHom.comp_apply, h0, map_zero]
  haveI : CharP k q := by
    apply (CharP.charP_iff_prime_eq_zero hq).mpr
    have hqp : (q : ℤ) ∈ P.under ℤ := by
      rw [← P.over_def p]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hqP : (q : 𝓞 A) ∈ P := by
      rw [Ideal.mem_under] at hqp
      simpa using hqp
    simpa using hz _ hqP
  let σ := frobeniusEquiv k q
  have hp (y : 𝓞 A) : π (r (h • y)) = σ (π (r y)) := by
    have hc : h • y - y ^ Nat.card (ℤ ⧸ P.under ℤ) ∈ P := hf y
    rw [← P.over_def p] at hc
    unfold p at hc
    rw [Int.card_ideal_quot] at hc
    have hx' := hz _ hc
    rw [map_sub, map_pow, map_sub, map_pow, sub_eq_zero] at hx'
    exact hx'
  haveI : NeZero q := ⟨hq.ne_zero⟩
  haveI : NeZero (q : A) := ⟨Nat.cast_ne_zero.mpr hq.ne_zero⟩
  obtain ⟨z,hz'⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A q
  have hζ : IsPrimitiveRoot (r hz'.toInteger) q := by
    apply IsPrimitiveRoot.of_map_of_injective (f := V.subtype) _ V.subtype_injective
    rw [hval]
    exact hz'
  refine ⟨k,inferInstance,inferInstance,σ,V,π,r hz'.toInteger,h.toRingEquiv,
    hζ,fun _ => rfl,hj,?_⟩
  apply ArithmeticExpansions.extend V π σ h s
  intro t ht
  have htn : n t < q := lt_of_le_of_lt (Finset.le_sup (f := n) ht)
    ((le_max_right _ _).trans_lt hbig)
  exact generators V r hval π hπ σ h hp t (n t) (x t) (hn t) htn (hx t)

end

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 :=
  OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2 _root_.omaChildProof3
