-- Author: Xavier Butler (with AI research assistance).
import OMAReductions.R_ERH_extended_riemann_hypothesis_R5_H2_R1
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.ExistsRamified
import Mathlib.NumberTheory.RamificationInertia.HilbertTheory
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PowerSeries.Basic

namespace OMA.R_ERH_extended_riemann_hypothesis_R5_H2_R1_H2_R1

open NumberField IsDedekindDomain IntermediateField Classical
open scoped nonZeroDivisors Pointwise



private abbrev Ω : Type := AlgebraicClosure ℚ

section CyclotomicSubfields

/-- The `n`-th cyclotomic subfield of `Ω = AlgebraicClosure ℚ`. -/
private noncomputable def cyc (n : ℕ) : IntermediateField ℚ Ω :=
  IntermediateField.adjoin ℚ {ζ : Ω | ζ ^ n = 1}

private lemma exists_primitiveRoot_omega (n : ℕ) [NeZero n] :
    ∃ ζ : Ω, IsPrimitiveRoot ζ n := by
  have hdeg : (Polynomial.cyclotomic n Ω).degree ≠ 0 :=
    (Polynomial.degree_cyclotomic_pos n Ω (NeZero.pos n)).ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n Ω) hdeg
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff (n := n) (μ := ζ)).mp hζ⟩

private instance isCyclotomicExtension_cyc (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (cyc n) where
  exists_isPrimitiveRoot := by
    intro a ha _
    rw [Set.mem_singleton_iff] at ha
    subst ha
    obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_omega a
    have hmem : ζ ∈ cyc a := IntermediateField.subset_adjoin ℚ _ hζ.pow_eq_one
    refine ⟨⟨ζ, hmem⟩, ?_⟩
    exact (IsPrimitiveRoot.map_iff_of_injective (cyc a).val.injective).mp hζ
  adjoin_roots := by
    intro x
    let S : Set (cyc n) := {b : cyc n | ∃ a ∈ ({n} : Set ℕ), a ≠ 0 ∧ b ^ a = 1}
    let A : Subalgebra ℚ (cyc n) := Algebra.adjoin ℚ S
    have hmem_A : x ∈ A := by
      have hx : (x : Ω) ∈ (IntermediateField.adjoin ℚ {ζ : Ω | ζ ^ n = 1}).toSubalgebra := x.2
      rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic] at hx
      · have hle : Algebra.adjoin ℚ {ζ : Ω | ζ ^ n = 1} ≤ A.map (cyc n).val := by
          rw [Algebra.adjoin_le_iff]
          intro ζ hζ
          have hmem : ζ ∈ cyc n := IntermediateField.subset_adjoin ℚ _ hζ
          refine ⟨⟨ζ, hmem⟩, Algebra.subset_adjoin ?_, rfl⟩
          exact ⟨n, rfl, NeZero.ne n, Subtype.ext (by simpa using hζ)⟩
        rcases hle hx with ⟨w, hw, hwx⟩
        have : w = x := Subtype.ext hwx
        rwa [← this]
      · intro z hz
        refine ⟨Polynomial.X ^ n - 1, ?_, ?_⟩
        · exact Polynomial.X_pow_sub_C_ne_zero (NeZero.pos n) (1 : ℚ)
        · have hz' : z ^ n = 1 := hz
          simp [hz']
    exact hmem_A

private instance numberField_cyc (n : ℕ) [NeZero n] : NumberField (cyc n) :=
  IsCyclotomicExtension.numberField {n} ℚ (cyc n)

private instance isGalois_cyc (n : ℕ) [NeZero n] : IsGalois ℚ (cyc n) :=
  IsCyclotomicExtension.isGalois {n} ℚ (cyc n)

private lemma cyc_le_cyc_of_dvd {a b : ℕ} (hab : a ∣ b) : cyc a ≤ cyc b := by
  rw [cyc, IntermediateField.adjoin_le_iff]
  intro ζ hζ
  rcases hab with ⟨k, rfl⟩
  apply IntermediateField.subset_adjoin
  change ζ ^ (a * k) = 1
  rw [pow_mul, hζ, one_pow]

private lemma sup_le_cyc {K₁ K₂ : IntermediateField ℚ Ω} {a b : ℕ}
    (h₁ : K₁ ≤ cyc a) (h₂ : K₂ ≤ cyc b) :
    K₁ ⊔ K₂ ≤ cyc (a * b) :=
  sup_le (h₁.trans (cyc_le_cyc_of_dvd (dvd_mul_right a b)))
    (h₂.trans (cyc_le_cyc_of_dvd (dvd_mul_left b a)))

private lemma finset_sup_le_cyc {ι : Type*} (s : Finset ι) (K : ι → IntermediateField ℚ Ω)
    (h : ∀ i ∈ s, ∃ n : ℕ, 0 < n ∧ K i ≤ cyc n) :
    ∃ n : ℕ, 0 < n ∧ s.sup K ≤ cyc n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, one_pos, ?_⟩
    simp
  | insert a s ha ih =>
    obtain ⟨na, hna, hKa⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨ns, hns, hKs⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨na * ns, Nat.mul_pos hna hns, ?_⟩
    rw [Finset.sup_insert]
    exact sup_le_cyc hKa hKs

private lemma zmod_two_pow_units_pow_eq_one (r : ℕ) (hr : 1 ≤ r) (u : (ZMod (2 ^ (r + 2)))ˣ) :
    u ^ (2 ^ r) = 1 := by
  suffices h : ∀ k : ℕ, ∀ a : ℕ, Odd a → 2 ^ (k + 3) ∣ a ^ (2 ^ (k + 1)) - 1 by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    have ha_cop : Nat.Coprime (u.val.val) (2 ^ (m + 1 + 2)) := by
      have hu : IsUnit ((u.val.val : ZMod (2 ^ (m + 1 + 2)))) := by
        rw [ZMod.natCast_zmod_val]; exact u.isUnit
      exact (ZMod.isUnit_iff_coprime _ _).mp hu
    have hodd : Odd u.val.val := by
      have h2 : ¬ 2 ∣ u.val.val := by
        intro h2
        have h2p : 2 ∣ 2 ^ (m + 1 + 2) := dvd_pow_self 2 (by omega)
        have := Nat.dvd_gcd h2 h2p
        rw [ha_cop.gcd_eq_one] at this
        omega
      exact Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
    have hdvd := h m u.val.val hodd
    have hge : 1 ≤ u.val.val ^ (2 ^ (m + 1)) :=
      Nat.one_le_pow _ _ (by obtain ⟨t, ht⟩ := hodd; omega)
    have hcast : ((u.val.val ^ (2 ^ (m + 1)) - 1 : ℕ) : ZMod (2 ^ (m + 1 + 2))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (by simpa [show m + 1 + 2 = m + 3 by omega] using hdvd)
    rw [Nat.cast_sub hge, Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one, sub_eq_zero] at hcast
    exact hcast
  intro k
  induction k with
  | zero =>
    rintro a ⟨t, rfl⟩
    have h1 : (2 * t + 1) ^ 2 - 1 = 4 * t * (t + 1) := by
      have : (2 * t + 1) ^ 2 = 4 * t * (t + 1) + 1 := by ring
      omega
    rw [pow_one, h1]
    rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact ⟨s * (2 * s + 1), by ring⟩
    · exact ⟨(2 * s + 1) * (s + 1), by ring⟩
  | succ k ih =>
    intro a ha
    have h1 := ih a ha
    have hge : 1 ≤ a ^ (2 ^ (k + 1)) :=
      Nat.one_le_pow _ _ (by obtain ⟨t, ht⟩ := ha; omega)
    have heven : 2 ∣ a ^ (2 ^ (k + 1)) + 1 := by
      have hodd' : Odd (a ^ (2 ^ (k + 1))) := ha.pow
      obtain ⟨t, ht⟩ := hodd'
      exact ⟨t + 1, by omega⟩
    have hsq : a ^ (2 ^ (k + 2)) - 1 = (a ^ (2 ^ (k + 1)) - 1) * (a ^ (2 ^ (k + 1)) + 1) := by
      have : a ^ (2 ^ (k + 2)) = (a ^ (2 ^ (k + 1))) ^ 2 := by
        rw [← pow_mul, ← pow_succ]
      rw [this]
      zify [hge, Nat.one_le_pow 2 _ hge]
      ring
    rw [hsq, show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]
    exact mul_dvd_mul h1 heven

/-- Lifting the exponent for `1 + q` when `q` is an odd prime:
`(1 + q) ^ (q ^ k) = 1 + m * q ^ (k + 1)` with `¬ q ∣ m`. -/
private lemma lte_one_add_prime (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    ∀ k : ℕ, ∃ m : ℕ, ¬ q ∣ m ∧ (1 + q) ^ (q ^ k) = 1 + m * q ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, hq.not_dvd_one, by ring⟩
  | succ k ih =>
    obtain ⟨m, hm, hmk⟩ := ih
    rw [pow_succ, pow_mul, hmk]
    have hbin : (1 + m * q ^ (k + 1)) ^ q =
        ∑ j ∈ Finset.range (q + 1), (m * q ^ (k + 1)) ^ j * q.choose j := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ => by simp
    have hsplit : (1 + m * q ^ (k + 1)) ^ q =
        1 + m * q ^ (k + 1) * q +
        ∑ x ∈ Finset.range (q - 1), (m * q ^ (k + 1)) ^ (x + 2) * q.choose (x + 2) := by
      rw [hbin, Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, mul_one]
      have h2 : ∑ x ∈ Finset.range q, (m * q ^ (k + 1)) ^ (x + 1) * q.choose (x + 1) =
          (∑ x ∈ Finset.range (q - 1), (m * q ^ (k + 1)) ^ (x + 2) * q.choose (x + 2)) +
          m * q ^ (k + 1) * q := by
        have hqpos : 1 ≤ q := hq.one_le
        have hsum := Finset.sum_range_succ'
          (fun x => (m * q ^ (k + 1)) ^ (x + 1) * q.choose (x + 1)) (q - 1)
        rw [Nat.sub_add_cancel hqpos] at hsum
        simpa [pow_one, Nat.choose_one_right] using hsum
      linarith
    have hrest : q ^ (k + 3) ∣ ∑ x ∈ Finset.range (q - 1),
        (m * q ^ (k + 1)) ^ (x + 2) * q.choose (x + 2) := by
      refine Finset.dvd_sum fun x hx => ?_
      have hxlt : x < q - 1 := Finset.mem_range.mp hx
      by_cases hxq : x + 2 = q
      · rw [hxq, mul_pow, ← pow_mul]
        have hge : k + 3 ≤ (k + 1) * q := by
          have hq3 : 3 ≤ q := by have := hq.two_le; omega
          nlinarith
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow q hge) _) _
      · have hlt : x + 2 < q := by omega
        have hdvd_choose : q ∣ q.choose (x + 2) := hq.dvd_choose_self (by omega) hlt
        have hpow : q ^ (k + 2) ∣ (m * q ^ (k + 1)) ^ (x + 2) := by
          rw [mul_pow, ← pow_mul]
          have hge : k + 2 ≤ (k + 1) * (x + 2) := by nlinarith
          exact dvd_mul_of_dvd_right (pow_dvd_pow q hge) _
        have hmul := mul_dvd_mul hpow hdvd_choose
        simpa [pow_succ] using hmul
    obtain ⟨t, ht⟩ := hrest
    refine ⟨m + t * q, ?_, ?_⟩
    · intro hd
      exact hm ((Nat.dvd_add_left (dvd_mul_left q t)).mp hd)
    · rw [hsplit, ht, pow_succ, pow_succ]
      ring

end CyclotomicSubfields

section AbelianReduction

/-- Every nontrivial element of a finite abelian group avoids a subgroup whose quotient is
cyclic of prime-power order. -/
private lemma exists_subgroup_quotient_prime_pow_cyclic {G : Type*} [CommGroup G] [Finite G]
    (g : G) (hg : g ≠ 1) :
    ∃ (H : Subgroup G) (q r : ℕ), q.Prime ∧ 0 < r ∧ g ∉ H ∧
      IsCyclic (G ⧸ H) ∧ Nat.card (G ⧸ H) = q ^ r := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨ι, _, n, hn, ⟨φ⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have hne : φ g ≠ 1 := fun h0 => hg (φ.injective (by simpa using h0))
  have hex : ∃ i : ι, φ g i ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hne
    ext i
    exact hall i
  obtain ⟨i, hi⟩ := hex
  have hni_ne : n i ≠ 0 := by have := hn i; omega
  have : NeZero (n i) := ⟨hni_ne⟩
  let x : ZMod (n i) := Multiplicative.toAdd (φ g i)
  have hx0 : x ≠ 0 := fun hx => hi (by simpa [x] using hx)
  have hndvd : ¬ n i ∣ x.val := by
    intro hd
    apply hx0
    have : (x.val : ZMod (n i)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    simpa [ZMod.natCast_zmod_val] using this
  -- Pick a prime power q^r ∣ n i such that q^r ∤ x.val
  have hqex' : ∃ q r : ℕ, q.Prime ∧ 0 < r ∧ q ^ r ∣ n i ∧ ¬ q ^ r ∣ x.val := by
    by_contra hall
    push Not at hall
    apply hndvd
    refine (Nat.dvd_iff_prime_pow_dvd_dvd x.val (n i)).mpr fun q r hq hqr => ?_
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · exact hall q r hq hr hqr
  obtain ⟨q, r, hq, hr, hqrdvd, hqrndvd⟩ := hqex'
  have : NeZero (q ^ r) := ⟨pow_ne_zero r hq.ne_zero⟩
  let castM : Multiplicative (ZMod (n i)) →* Multiplicative (ZMod (q ^ r)) :=
    AddMonoidHom.toMultiplicative (ZMod.castHom hqrdvd (ZMod (q ^ r)))
  let ψ : G →* Multiplicative (ZMod (q ^ r)) :=
    castM.comp ((Pi.evalMonoidHom (fun j : ι => Multiplicative (ZMod (n j))) i).comp φ.toMonoidHom)
  let H : Subgroup G := ψ.ker
  have hgH : g ∉ H := by
    intro hm
    have h0 : ZMod.castHom hqrdvd (ZMod (q ^ r)) x = 0 := hm
    have h1 : (x.val : ZMod (q ^ r)) = 0 := by
      have := congrArg (ZMod.castHom hqrdvd (ZMod (q ^ r))) (ZMod.natCast_zmod_val x)
      rw [map_natCast] at this
      exact this.trans h0
    exact hqrndvd ((ZMod.natCast_eq_zero_iff _ _).mp h1)
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨z, hz⟩ := ZMod.castHom_surjective hqrdvd (Multiplicative.toAdd y)
    refine ⟨φ.symm (Pi.mulSingle i (Multiplicative.ofAdd z)), ?_⟩
    simp [ψ, castM, hz]
  have heq : (G ⧸ H) ≃* Multiplicative (ZMod (q ^ r)) :=
    QuotientGroup.quotientKerEquivOfSurjective ψ hsurj
  have hcard : Nat.card (G ⧸ H) = q ^ r := by
    rw [Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative]
    exact ZMod.card (q ^ r)
  have hcyc : IsCyclic (G ⧸ H) := by
    have : IsCyclic (Multiplicative (ZMod (q ^ r))) :=
      ⟨⟨Multiplicative.ofAdd 1, fun y => by
        refine ⟨(Multiplicative.toAdd y).val, ?_⟩
        dsimp only
        rw [← ofAdd_zsmul, zsmul_one]
        simp⟩⟩
    exact isCyclic_of_surjective heq.symm.toMonoidHom heq.symm.surjective
  exact ⟨H, q, r, hq, hr, hgH, hcyc, hcard⟩

/-- Reduction of Kronecker-Weber inside `Ω` to cyclic prime-power extensions of `ℚ`. -/
private lemma le_cyc_of_cyclic_prime_pow
    (hprime : ∀ (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] [IsGalois ℚ K]
      (q r : ℕ), q.Prime → 0 < r → IsCyclic (K ≃ₐ[ℚ] K) → Module.finrank ℚ K = q ^ r →
      ∃ n : ℕ, 0 < n ∧ K ≤ cyc n)
    (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (hab : ∀ g h : K ≃ₐ[ℚ] K, g * h = h * g) :
    ∃ n : ℕ, 0 < n ∧ K ≤ cyc n := by
  classical
  let _ : CommGroup (K ≃ₐ[ℚ] K) := { (inferInstance : Group (K ≃ₐ[ℚ] K)) with mul_comm := hab }
  have : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite _
  let s : Finset (K ≃ₐ[ℚ] K) := Finset.univ.filter (fun g => g ≠ 1)
  have hchoose : ∀ g : K ≃ₐ[ℚ] K, g ≠ 1 →
      ∃ (H : Subgroup (K ≃ₐ[ℚ] K)) (q r : ℕ), q.Prime ∧ 0 < r ∧ g ∉ H ∧
        IsCyclic ((K ≃ₐ[ℚ] K) ⧸ H) ∧ Nat.card ((K ≃ₐ[ℚ] K) ⧸ H) = q ^ r :=
    fun g hg => exists_subgroup_quotient_prime_pow_cyclic g hg
  let Hsub : (g : K ≃ₐ[ℚ] K) → Subgroup (K ≃ₐ[ℚ] K) := fun g =>
    if h : g ≠ 1 then (hchoose g h).choose else ⊤
  let sub : (g : K ≃ₐ[ℚ] K) → IntermediateField ℚ Ω := fun g =>
    (IntermediateField.fixedField (Hsub g)).map (IntermediateField.val K)
  have hsub_cyc : ∀ g ∈ s, ∃ n : ℕ, 0 < n ∧ sub g ≤ cyc n := by
    intro g hg
    have hg1 : g ≠ 1 := (Finset.mem_filter.mp hg).2
    have hH_eq : Hsub g = (hchoose g hg1).choose := dif_pos hg1
    obtain ⟨q, r, hq, hr, _, hcycQ, hcardQ⟩ := (hchoose g hg1).choose_spec
    rw [← hH_eq] at hcycQ hcardQ
    let F : IntermediateField ℚ K := IntermediateField.fixedField (Hsub g)
    have : (Hsub g).Normal := Subgroup.normal_of_isMulCommutative (Hsub g)
    have : IsGalois ℚ F := IsGalois.of_fixedField_normal_subgroup (Hsub g)
    let F' : IntermediateField ℚ Ω := F.map (IntermediateField.val K)
    let eF : F ≃ₐ[ℚ] F' := IntermediateField.equivMap F (IntermediateField.val K)
    have : FiniteDimensional ℚ F' := Module.Finite.equiv eF.toLinearEquiv
    have : IsGalois ℚ F' := IsGalois.of_algEquiv eF
    let eG : ((K ≃ₐ[ℚ] K) ⧸ Hsub g) ≃* (F ≃ₐ[ℚ] F) := IsGalois.normalAutEquivQuotient (Hsub g)
    have : IsCyclic (F' ≃ₐ[ℚ] F') := by
      let eAut : (F ≃ₐ[ℚ] F) ≃* (F' ≃ₐ[ℚ] F') := AlgEquiv.autCongr eF
      exact isCyclic_of_surjective (eAut.toMonoidHom.comp eG.toMonoidHom)
        (eAut.surjective.comp eG.surjective)
    have hfin : Module.finrank ℚ F' = q ^ r := by
      rw [← LinearEquiv.finrank_eq eF.toLinearEquiv, ← IsGalois.card_aut_eq_finrank ℚ F,
        ← Nat.card_congr eG.toEquiv, hcardQ]
    exact hprime F' q r hq hr inferInstance hfin
  obtain ⟨n, hn, hsup⟩ := finset_sup_le_cyc s sub hsub_cyc
  refine ⟨n, hn, le_trans ?_ hsup⟩
  have hbot : (⨅ g ∈ s, Hsub g) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    by_contra hx1
    have hxs : x ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩
    have hmem : x ∈ Hsub x := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx x) hxs
    rw [show Hsub x = (hchoose x hx1).choose from dif_pos hx1] at hmem
    exact (hchoose x hx1).choose_spec.choose_spec.choose_spec.2.2.1 hmem
  have htop : (⨆ g ∈ s, IntermediateField.fixedField (Hsub g)) = ⊤ := by
    let U : IntermediateField ℚ K := ⨆ g ∈ s, IntermediateField.fixedField (Hsub g)
    have hfix : U.fixingSubgroup = ⊥ := by
      rw [eq_bot_iff, ← hbot]
      refine le_iInf₂ fun g hg => ?_
      have hle : IntermediateField.fixedField (Hsub g) ≤ U :=
        le_iSup₂ (f := fun g (_ : g ∈ s) => IntermediateField.fixedField (Hsub g)) g hg
      have hanti := IntermediateField.fixingSubgroup_antitone hle
      rwa [IntermediateField.fixingSubgroup_fixedField] at hanti
    have hff := congrArg IntermediateField.fixedField hfix
    rw [IsGalois.fixedField_fixingSubgroup, IntermediateField.fixedField_bot] at hff
    exact hff
  intro x hx
  have hxK : (⟨x, hx⟩ : K) ∈ (⨆ g ∈ s, IntermediateField.fixedField (Hsub g)) := by
    rw [htop]; trivial
  have hle_comap : (⨆ g ∈ s, IntermediateField.fixedField (Hsub g)) ≤
      (s.sup sub).comap (IntermediateField.val K) := by
    refine iSup₂_le fun g hg y hy => ?_
    have hle_g : sub g ≤ s.sup sub := Finset.le_sup hg
    exact hle_g ⟨y, hy, rfl⟩
  exact hle_comap hxK

end AbelianReduction

section RamificationAndTameInertia

/-- Every finite intermediate field of `Ω/ℚ` is a number field. -/
private instance numberField_intermediate (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] :
    NumberField K := {}

/-- Helper: `IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K)` for finite Galois `K : IntermediateField ℚ Ω`. -/
private lemma isGaloisGroup_ringOfIntegers (K : IntermediateField ℚ Ω)
    [FiniteDimensional ℚ K] [IsGalois ℚ K] :
    IsGaloisGroup (K ≃ₐ[ℚ] K) ℤ (𝓞 K) :=
  IsGaloisGroup.of_isFractionRing (K ≃ₐ[ℚ] K) ℤ (𝓞 K) ℚ K

/-- `K` is unramified at the rational prime `p`. -/
private def IsUnramAt (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] (p : ℕ) : Prop :=
  Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)})

private lemma ideal_span_prime_isMaximal (p : ℕ) (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsMaximal :=
  have : Fact p.Prime := ⟨hp⟩
  Int.ideal_span_isMaximal_of_prime p

private lemma ideal_span_prime_ne_bot (p : ℕ) (hp : p.Prime) :
    Ideal.span {(p : ℤ)} ≠ ⊥ := by
  rw [ne_eq, Ideal.span_singleton_eq_bot]
  exact Int.natCast_ne_zero.mpr hp.ne_zero

private lemma exists_prime_over_nat (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K]
    (p : ℕ) (hp : p.Prime) :
    ∃ (P : Ideal (𝓞 K)), P.IsMaximal ∧ P.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hm : (Ideal.span {(p : ℤ)}).IsMaximal := ideal_span_prime_isMaximal p hp
  have hp_prime : (Ideal.span {(p : ℤ)}).IsPrime := hm.isPrime
  obtain ⟨⟨P, hPp, hPl⟩⟩ := (inferInstance : Nonempty ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)))
  have hPmax : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P (Ideal.span {(p : ℤ)})
  exact ⟨P, hPmax, hPl⟩

private lemma isUnramAt_iff_ramificationIdxIn_eq_one (K : IntermediateField ℚ Ω)
    [FiniteDimensional ℚ K] [IsGalois ℚ K] (p : ℕ) (hp : p.Prime) :
    IsUnramAt K p ↔ (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) = 1 := by
  have hm : (Ideal.span {(p : ℤ)}).IsMaximal := ideal_span_prime_isMaximal p hp
  have hp_prime : (Ideal.span {(p : ℤ)}).IsPrime := hm.isPrime
  have : IsGaloisGroup (K ≃ₐ[ℚ] K) ℤ (𝓞 K) := isGaloisGroup_ringOfIntegers K
  rw [IsUnramAt, Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  constructor
  · intro h
    obtain ⟨P, hPmax, hPl⟩ := exists_prime_over_nat K p hp
    have : P.IsPrime := hPmax.isPrime
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) P (K ≃ₐ[ℚ] K)]
    exact h P hPl
  · intro h P hPp hPl
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) P (K ≃ₐ[ℚ] K)]
    exact h

private lemma card_inertia_eq_ramificationIdxIn_nat (K : IntermediateField ℚ Ω)
    [FiniteDimensional ℚ K] [IsGalois ℚ K] (p : ℕ) (hp : p.Prime)
    (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    Nat.card (Ideal.inertia (K ≃ₐ[ℚ] K) P) = (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) := by
  have hm : (Ideal.span {(p : ℤ)}).IsMaximal := ideal_span_prime_isMaximal p hp
  have hp_prime : (Ideal.span {(p : ℤ)}).IsPrime := hm.isPrime
  have : IsGaloisGroup (K ≃ₐ[ℚ] K) ℤ (𝓞 K) := isGaloisGroup_ringOfIntegers K
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := ideal_span_prime_ne_bot p hp
  have : Finite (ℤ ⧸ Ideal.span {(p : ℤ)}) := Ring.HasFiniteQuotients.finiteQuotient hne
  exact Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(p : ℤ)}) P

private lemma exists_not_isUnramAt_of_ne_one (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K]
    (h : Module.finrank ℚ K ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ ¬ IsUnramAt K p :=
  NumberField.exists_not_isUnramifiedIn (K := K) (𝒪 := 𝓞 K) h

private lemma ramified_primes_finite (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] :
    {p : ℕ | p.Prime ∧ ¬ IsUnramAt K p}.Finite := by
  have hdiscr : (NumberField.discr K).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)
  refine Set.Finite.subset (Nat.divisors (NumberField.discr K).natAbs).finite_toSet ?_
  intro p ⟨hp, hram⟩
  rw [Finset.mem_coe, Nat.mem_divisors]
  refine ⟨?_, hdiscr⟩
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ NumberField.discr K := by
    by_contra hndvd
    exact hram ((NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) hp_int).mp hndvd)
  exact Int.natCast_dvd.mp hdvd

private lemma isUnramAt_of_le_aux (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] (p : ℕ)
    (hL : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)})) :
    Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) := by
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q => by
    change (q : L) = algebraMap K L (q : K)
    rw [map_ratCast]
  let inclO : 𝓞 K →+* 𝓞 L := RingOfIntegers.mapRingHom (IsScalarTower.toAlgHom ℚ K L)
  let _ : Algebra (𝓞 K) (𝓞 L) := inclO.toAlgebra
  have : IsScalarTower ℤ (𝓞 K) (𝓞 L) := IsScalarTower.of_algebraMap_eq fun n => by
    apply Subtype.ext; simp
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) := fun a b hab => by
    apply Subtype.ext
    exact (algebraMap K L).injective (congrArg Subtype.val hab)
  have : FaithfulSMul (𝓞 K) (𝓞 L) :=
    (faithfulSMul_iff_algebraMap_injective (𝓞 K) (𝓞 L)).mpr hinj
  have : Module.IsTorsionFree (𝓞 K) (𝓞 L) :=
    (Module.isTorsionFree_iff_faithfulSMul (R := 𝓞 K) (A := 𝓞 L)).mpr inferInstance
  have : Algebra.IsIntegral (𝓞 K) (𝓞 L) := Algebra.IsIntegral.tower_top ℤ
  have : Module.Finite (𝓞 K) (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 L)
  intro P hPp hPl
  obtain ⟨⟨Q, hQp, hQover⟩⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 L)))
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans Q P (Ideal.span {(p : ℤ)})
  have : Algebra.IsUnramifiedAt ℤ Q := hL Q hQp inferInstance
  exact Algebra.IsUnramifiedAt.of_liesOver ℤ P Q

private lemma isUnramAt_of_le {K L : IntermediateField ℚ Ω} [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ L] (hKL : K ≤ L) (p : ℕ)
    (hL : IsUnramAt L p) : IsUnramAt K p := by
  let _ : Algebra K L := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  exact isUnramAt_of_le_aux K L p hL

private lemma isUnramAt_cyc_of_not_dvd (n : ℕ) [NeZero n] (p : ℕ) (hp : p.Prime) (hnd : ¬ p ∣ n) :
    IsUnramAt (cyc n) p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isUnramAt_iff_ramificationIdxIn_eq_one (cyc n) p hp]
  exact IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p (cyc n) hnd

/-- Tower multiplicativity of `ramificationIdxIn` for `K ≤ L` finite Galois over `ℚ`. -/
private lemma ramificationIdxIn_mul_of_tower (K L : Type) [Field K] [Field L] [NumberField K]
    [NumberField L] [IsGalois ℚ K] [IsGalois ℚ L] [Algebra K L]
    (p : ℕ) (hp : p.Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ Module.finrank K L ∧
      (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) * d =
        (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L) := by
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q => by
    change (q : L) = algebraMap K L (q : K)
    rw [map_ratCast]
  have : FiniteDimensional K L := FiniteDimensional.right ℚ K L
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  let inclO : 𝓞 K →+* 𝓞 L := RingOfIntegers.mapRingHom (IsScalarTower.toAlgHom ℚ K L)
  let _ : Algebra (𝓞 K) (𝓞 L) := inclO.toAlgebra
  have : IsScalarTower ℤ (𝓞 K) (𝓞 L) := IsScalarTower.of_algebraMap_eq fun n => by
    apply Subtype.ext; simp
  have : IsScalarTower (𝓞 K) (𝓞 L) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsGaloisGroup (K ≃ₐ[ℚ] K) ℤ (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing (K ≃ₐ[ℚ] K) ℤ (𝓞 K) ℚ K
  have : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
  have : Algebra.IsIntegral (𝓞 K) (𝓞 L) := Algebra.IsIntegral.tower_top ℤ
  have : IsGaloisGroup (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) := fun a b hab => by
    apply Subtype.ext; exact (algebraMap K L).injective (congrArg Subtype.val hab)
  have : FaithfulSMul (𝓞 K) (𝓞 L) :=
    (faithfulSMul_iff_algebraMap_injective (𝓞 K) (𝓞 L)).mpr hinj
  have : Module.IsTorsionFree (𝓞 K) (𝓞 L) :=
    (Module.isTorsionFree_iff_faithfulSMul (R := 𝓞 K) (A := 𝓞 L)).mpr inferInstance
  have : Module.Finite (𝓞 K) (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 L)
  have hm : (Ideal.span {(p : ℤ)}).IsMaximal := ideal_span_prime_isMaximal p hp
  have hp_prime : (Ideal.span {(p : ℤ)}).IsPrime := hm.isPrime
  obtain ⟨⟨PK, hPKp, hPKl⟩⟩ := (inferInstance : Nonempty ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)))
  have : Algebra.IsIntegral (𝓞 K) (𝓞 L) := Algebra.IsIntegral.tower_top ℤ
  have hne : Nonempty (PK.primesOver (𝓞 L)) := inferInstance
  have htower := Ideal.ramificationIdxIn_mul_ramificationIdxIn (A := ℤ) (B := 𝓞 K)
    (p := Ideal.span {(p : ℤ)}) PK (K ≃ₐ[ℚ] K) (𝓞 L) (L ≃ₐ[ℚ] L) (L ≃ₐ[K] L)
  refine ⟨PK.ramificationIdxIn (𝓞 L), Nat.pos_of_ne_zero (Ideal.ramificationIdxIn_ne_zero (L ≃ₐ[K] L)),
    ?_, htower⟩
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    PK (𝓞 L) (L ≃ₐ[K] L)
  rw [IsGalois.card_aut_eq_finrank K L] at hfund
  have : PK.IsMaximal := have : (Ideal.span {(p : ℤ)}).IsMaximal := ideal_span_prime_isMaximal p hp
    Ideal.IsMaximal.of_liesOver_isMaximal PK (Ideal.span {(p : ℤ)})
  have h1 : 1 ≤ (PK.primesOver (𝓞 L)).ncard :=
    Nat.pos_of_ne_zero (IsDedekindDomain.primesOver_ncard_ne_zero _ _)
  have h2 : 1 ≤ PK.inertiaDegIn (𝓞 L) :=
    Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero (L ≃ₐ[K] L))
  calc PK.ramificationIdxIn (𝓞 L)
      = 1 * (PK.ramificationIdxIn (𝓞 L) * 1) := by ring
    _ ≤ (PK.primesOver (𝓞 L)).ncard * (PK.ramificationIdxIn (𝓞 L) * PK.inertiaDegIn (𝓞 L)) := by
        gcongr
    _ = Module.finrank K L := hfund

private lemma ramificationIdxIn_mul_of_le {K L : IntermediateField ℚ Ω}
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ L] [IsGalois ℚ K] [IsGalois ℚ L]
    (hKL : K ≤ L) (p : ℕ) (hp : p.Prime) :
    ∃ d : ℕ, 0 < d ∧ d * Module.finrank ℚ K ≤ Module.finrank ℚ L ∧
      (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) * d =
        (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L) := by
  let _ : Algebra K L := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨d, hd_pos, hd_le, htower⟩ := ramificationIdxIn_mul_of_tower K L p hp
  refine ⟨d, hd_pos, ?_, htower⟩
  have hmul : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  calc d * Module.finrank ℚ K
      ≤ Module.finrank K L * Module.finrank ℚ K := Nat.mul_le_mul_right _ hd_le
    _ = Module.finrank ℚ L := by rw [mul_comm, hmul]

private lemma isGalois_sup (K₁ K₂ : IntermediateField ℚ Ω) [IsGalois ℚ K₁] [IsGalois ℚ K₂] :
    IsGalois ℚ ↥(K₁ ⊔ K₂) := by
  have hN1 : @Normal ℚ ↥K₁ _ _ K₁.algebra' := by
    convert (inferInstance : Normal ℚ ↥K₁); exact Subsingleton.elim _ _
  have hN2 : @Normal ℚ ↥K₂ _ _ K₂.algebra' := by
    convert (inferInstance : Normal ℚ ↥K₂); exact Subsingleton.elim _ _
  have hN : @Normal ℚ ↥(K₁ ⊔ K₂) _ _ (K₁ ⊔ K₂).algebra' :=
    @IntermediateField.normal_sup ℚ Ω _ _ _ K₁ K₂ hN1 hN2
  have : Normal ℚ ↥(K₁ ⊔ K₂) := by
    convert hN; exact Subsingleton.elim _ _
  exact {}

/-- If `K₁` and `K₂` are finite Galois over `ℚ`, then `Gal((K₁ ⊔ K₂)/ℚ)` embeds into
`Gal(K₁/ℚ) × Gal(K₂/ℚ)` via restriction, compatibly with the inclusions `K₁, K₂ → K₁ ⊔ K₂`. -/
private lemma exists_gal_sup_embed (K₁ K₂ : IntermediateField ℚ Ω)
    [FiniteDimensional ℚ K₁] [FiniteDimensional ℚ K₂]
    [IsGalois ℚ K₁] [IsGalois ℚ K₂] :
    have : FiniteDimensional ℚ ↥(K₁ ⊔ K₂) := IntermediateField.finiteDimensional_sup K₁ K₂
    ∃ (res₁ : (↥(K₁ ⊔ K₂) ≃ₐ[ℚ] ↥(K₁ ⊔ K₂)) →* (K₁ ≃ₐ[ℚ] K₁))
      (res₂ : (↥(K₁ ⊔ K₂) ≃ₐ[ℚ] ↥(K₁ ⊔ K₂)) →* (K₂ ≃ₐ[ℚ] K₂)),
      Function.Injective (MonoidHom.prod res₁ res₂) ∧
      (∀ (σ : ↥(K₁ ⊔ K₂) ≃ₐ[ℚ] ↥(K₁ ⊔ K₂)) (x : K₁),
        IntermediateField.inclusion le_sup_left (res₁ σ x) = σ (IntermediateField.inclusion le_sup_left x)) ∧
      (∀ (σ : ↥(K₁ ⊔ K₂) ≃ₐ[ℚ] ↥(K₁ ⊔ K₂)) (x : K₂),
        IntermediateField.inclusion le_sup_right (res₂ σ x) = σ (IntermediateField.inclusion le_sup_right x)) := by
  have : FiniteDimensional ℚ ↥(K₁ ⊔ K₂) := IntermediateField.finiteDimensional_sup K₁ K₂
  have : IsGalois ℚ ↥(K₁ ⊔ K₂) := isGalois_sup K₁ K₂
  let L := K₁ ⊔ K₂
  let incl₁ : K₁ →ₐ[ℚ] L := IntermediateField.inclusion le_sup_left
  let incl₂ : K₂ →ₐ[ℚ] L := IntermediateField.inclusion le_sup_right
  let K₁' : IntermediateField ℚ L := incl₁.fieldRange
  let K₂' : IntermediateField ℚ L := incl₂.fieldRange
  let e₁ : K₁ ≃ₐ[ℚ] K₁' := AlgEquiv.ofInjectiveField incl₁
  let e₂ : K₂ ≃ₐ[ℚ] K₂' := AlgEquiv.ofInjectiveField incl₂
  have : IsGalois ℚ K₁' := IsGalois.of_algEquiv e₁
  have : IsGalois ℚ K₂' := IsGalois.of_algEquiv e₂
  let res₁ : (L ≃ₐ[ℚ] L) →* (K₁ ≃ₐ[ℚ] K₁) :=
    (AlgEquiv.autCongr e₁.symm).toMonoidHom.comp (AlgEquiv.restrictNormalHom K₁')
  let res₂ : (L ≃ₐ[ℚ] L) →* (K₂ ≃ₐ[ℚ] K₂) :=
    (AlgEquiv.autCongr e₂.symm).toMonoidHom.comp (AlgEquiv.restrictNormalHom K₂')
  have hspec₁ : ∀ (σ : L ≃ₐ[ℚ] L) (x : K₁), incl₁ (res₁ σ x) = σ (incl₁ x) := fun σ x => by
    have hx := AlgEquiv.restrictNormal_commutes σ K₁' (e₁ x)
    have h1 : (e₁ (res₁ σ x) : L) = (σ.restrictNormal K₁' (e₁ x) : L) := by
      change (e₁ (e₁.symm (σ.restrictNormal K₁' (e₁ x))) : L) = _
      rw [e₁.apply_symm_apply]
    exact h1.trans hx
  have hspec₂ : ∀ (σ : L ≃ₐ[ℚ] L) (x : K₂), incl₂ (res₂ σ x) = σ (incl₂ x) := fun σ x => by
    have hx := AlgEquiv.restrictNormal_commutes σ K₂' (e₂ x)
    have h1 : (e₂ (res₂ σ x) : L) = (σ.restrictNormal K₂' (e₂ x) : L) := by
      change (e₂ (e₂.symm (σ.restrictNormal K₂' (e₂ x))) : L) = _
      rw [e₂.apply_symm_apply]
    exact h1.trans hx
  refine ⟨res₁, res₂, ?_, hspec₁, hspec₂⟩
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have h1 : res₁ σ = 1 := congrArg Prod.fst hσ
  have h2 : res₂ σ = 1 := congrArg Prod.snd hσ
  have hfix₁ : ∀ x : K₁, σ (incl₁ x) = incl₁ x := fun x => by
    rw [← hspec₁, h1, AlgEquiv.one_apply]
  have hfix₂ : ∀ x : K₂, σ (incl₂ x) = incl₂ x := fun x => by
    rw [← hspec₂, h2, AlgEquiv.one_apply]
  let F : IntermediateField ℚ Ω :=
    (IntermediateField.fixedField (Subgroup.zpowers σ)).map L.val
  have hle_of : ∀ (K : IntermediateField ℚ Ω) (hKL : K ≤ L),
      (∀ x : K, σ (IntermediateField.inclusion hKL x) = IntermediateField.inclusion hKL x) →
      K ≤ F := fun K hKL hfix z hz => by
    refine ⟨⟨z, hKL hz⟩, ?_, rfl⟩
    intro ⟨τ, hτ⟩
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
    change (σ ^ m) (IntermediateField.inclusion hKL ⟨z, hz⟩) = IntermediateField.inclusion hKL ⟨z, hz⟩
    clear hτ
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, AlgEquiv.mul_apply, hfix, ih]
    | pred n ih =>
      rw [zpow_sub_one, AlgEquiv.mul_apply]
      have hinv : σ⁻¹ (IntermediateField.inclusion hKL ⟨z, hz⟩) = IntermediateField.inclusion hKL ⟨z, hz⟩ := by
        have h1 : σ.symm (σ (IntermediateField.inclusion hKL ⟨z, hz⟩)) =
            σ.symm (IntermediateField.inclusion hKL ⟨z, hz⟩) := congrArg σ.symm (hfix ⟨z, hz⟩)
        rw [AlgEquiv.symm_apply_apply] at h1
        exact h1.symm
      rw [hinv, ih]
  have hsup : L ≤ F := sup_le (hle_of K₁ le_sup_left hfix₁) (hle_of K₂ le_sup_right hfix₂)
  ext x
  obtain ⟨y, hy, hyx⟩ := hsup x.2
  have : y = x := Subtype.ext hyx
  subst this
  have h1 : σ y = y := hy ⟨σ, Subgroup.mem_zpowers σ⟩
  exact congrArg (fun z : L => (z : Ω)) h1

/-- Restriction of an inertia element in `L` to a subfield `K ≤ L` lands in the inertia group of `K`. -/
private lemma restrict_mem_inertia {K L : IntermediateField ℚ Ω}
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ L] [IsGalois ℚ K] [IsGalois ℚ L]
    (hKL : K ≤ L) (p : ℕ) (hp : p.Prime)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [hQl : Q.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : L ≃ₐ[ℚ] L) (hσ : σ ∈ Ideal.inertia (L ≃ₐ[ℚ] L) Q)
    (τ : K ≃ₐ[ℚ] K)
    (hτ : ∀ x : K, IntermediateField.inclusion hKL (τ x) = σ (IntermediateField.inclusion hKL x)) :
    τ ^ ((Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K)) = 1 := by
  let incl : K →ₐ[ℚ] L := IntermediateField.inclusion hKL
  let inclO : 𝓞 K →+* 𝓞 L := RingOfIntegers.mapRingHom incl
  let PK : Ideal (𝓞 K) := Q.comap inclO
  have hPKp : PK.IsPrime := Ideal.comap_isPrime inclO Q
  have hPKl : PK.LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.liesOver_iff]
    have hcomp : inclO.comp (algebraMap ℤ (𝓞 K)) = algebraMap ℤ (𝓞 L) := by
      ext n; simp [inclO, RingOfIntegers.mapRingHom]
    change Ideal.span {(p : ℤ)} = Ideal.comap (algebraMap ℤ (𝓞 K)) (Q.comap inclO)
    rw [Ideal.comap_comap, hcomp]
    exact hQl.over
  have hPKmax : PK.IsMaximal := by
    have : (Ideal.span {(p : ℤ)}).IsMaximal := ideal_span_prime_isMaximal p hp
    exact Ideal.IsMaximal.of_liesOver_isMaximal PK (Ideal.span {(p : ℤ)})
  have hmem : τ ∈ Ideal.inertia (K ≃ₐ[ℚ] K) PK := by
    intro a
    change inclO (τ • a - a) ∈ Q
    have heq : inclO (τ • a - a) = σ • (inclO a) - inclO a := by
      apply Subtype.ext
      change incl (τ (a : K) - (a : K)) = σ (incl (a : K)) - incl (a : K)
      rw [map_sub]
      exact congrArg (· - incl (a : K)) (hτ (a : K))
    rw [heq]
    exact hσ (inclO a)
  rw [← card_inertia_eq_ramificationIdxIn_nat K p hp PK]
  have : Fintype (Ideal.inertia (K ≃ₐ[ℚ] K) PK) := Fintype.ofFinite _
  have h1 : (⟨τ, hmem⟩ : Ideal.inertia (K ≃ₐ[ℚ] K) PK) ^
      Nat.card (Ideal.inertia (K ≃ₐ[ℚ] K) PK) = 1 := by
    rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
  exact congrArg Subtype.val h1

/-- If `K₁` and `K₂` are finite Galois over `ℚ` and both unramified at `p`, then `K₁ ⊔ K₂` is
unramified at `p`. -/
private lemma isUnramAt_sup {K₁ K₂ : IntermediateField ℚ Ω}
    [FiniteDimensional ℚ K₁] [FiniteDimensional ℚ K₂]
    [FiniteDimensional ℚ ↥(K₁ ⊔ K₂)]
    [IsGalois ℚ K₁] [IsGalois ℚ K₂] (p : ℕ) (hp : p.Prime)
    (h₁ : IsUnramAt K₁ p) (h₂ : IsUnramAt K₂ p) :
    IsUnramAt (K₁ ⊔ K₂) p := by
  have : IsGalois ℚ ↥(K₁ ⊔ K₂) := isGalois_sup K₁ K₂
  rw [isUnramAt_iff_ramificationIdxIn_eq_one (K₁ ⊔ K₂) p hp]
  obtain ⟨P, hPmax, hPl⟩ := exists_prime_over_nat (K₁ ⊔ K₂) p hp
  rw [← card_inertia_eq_ramificationIdxIn_nat (K₁ ⊔ K₂) p hp P, Nat.card_eq_one_iff_unique]
  obtain ⟨res₁, res₂, hinj, hspec₁, hspec₂⟩ := exists_gal_sup_embed K₁ K₂
  have h1_ram : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K₁) = 1 :=
    (isUnramAt_iff_ramificationIdxIn_eq_one K₁ p hp).mp h₁
  have h2_ram : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K₂) = 1 :=
    (isUnramAt_iff_ramificationIdxIn_eq_one K₂ p hp).mp h₂
  have htriv : ∀ σ : Ideal.inertia (↥(K₁ ⊔ K₂) ≃ₐ[ℚ] ↥(K₁ ⊔ K₂)) P, σ = 1 := by
    intro ⟨σ, hσ⟩
    apply Subtype.ext
    apply hinj
    have hr1 := restrict_mem_inertia le_sup_left p hp P σ hσ (res₁ σ) (hspec₁ σ)
    have hr2 := restrict_mem_inertia le_sup_right p hp P σ hσ (res₂ σ) (hspec₂ σ)
    rw [h1_ram, pow_one] at hr1
    rw [h2_ram, pow_one] at hr2
    apply Prod.ext
    · simpa using hr1
    · simpa using hr2
  exact ⟨⟨fun a b => (htriv a).trans (htriv b).symm⟩, ⟨⟨1, one_mem _⟩⟩⟩

/-- In a Dedekind domain `R`, for any nonzero prime ideal `P` and nonzero ideal `I`,
there exists a unique `m : ℕ` with `P ^ m ∣ I` and `¬ P ^ (m + 1) ∣ I`. -/
private lemma exists_exact_pow_dvd {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [P.IsPrime] (hPbot : P ≠ ⊥)
    {I : Ideal R} (hIbot : I ≠ ⊥) :
    ∃ m : ℕ, P ^ m ∣ I ∧ ¬ P ^ (m + 1) ∣ I := by
  have hPprime : Prime P := (Ideal.prime_iff_isPrime hPbot).mpr inferInstance
  have hex : ∃ n : ℕ, ¬ P ^ (n + 1) ∣ I := by
    by_contra hall
    push Not at hall
    have hle : I ≤ ⨅ n : ℕ, P ^ n := by
      refine le_iInf fun n => ?_
      cases n with
      | zero => simp
      | succ n => exact Ideal.dvd_iff_le.mp (hall n)
    -- Every nonzero ideal in a Dedekind domain has finitely many prime factors; count gives a bound
    let c := (UniqueFactorizationMonoid.normalizedFactors I).count P
    have hc : ¬ P ^ (c + 1) ∣ I := by
      intro hd
      have hd' := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero (c + 1) hPbot) hIbot).mp hd
      have hcount := Multiset.count_le_of_le P hd'
      have hpow_nf : (UniqueFactorizationMonoid.normalizedFactors (P ^ (c + 1))).count P = c + 1 := by
        rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
        have hP_nf : (UniqueFactorizationMonoid.normalizedFactors P).count P = 1 := by
          rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hPprime.irreducible]
          have hnorm : normalize P = P := by
            obtain ⟨u, hu⟩ := normalize_associated P
            have hu1 : (u : Ideal R) = 1 := by
              rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp u.isUnit
            rw [hu1, mul_one] at hu; exact hu
          rw [hnorm, Multiset.count_singleton_self]
        rw [hP_nf, mul_one]
      omega
    exact hc (hall c)
  classical
  let m := Nat.find hex
  refine ⟨m, ?_, Nat.find_spec hex⟩
  cases hm : m with
  | zero => simp
  | succ k =>
    have hlt : k < m := by omega
    have hnot := Nat.find_min hex hlt
    push Not at hnot
    exact hnot

/-- In a Dedekind domain `R`, if `P` is a nonzero prime ideal and `π ∈ P \ P^2`, then
`P^m = span {π^m} ⊔ P^(m+1)` for every `m : ℕ`. -/
private lemma pow_eq_span_pow_sup_pow_succ {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [P.IsPrime] (hPbot : P ≠ ⊥) (hPtop : P ≠ ⊤)
    {π : R} (hπ : π ∈ P) (hπ2 : π ∉ P ^ 2) (m : ℕ) :
    P ^ m = Ideal.span {π ^ m} ⊔ P ^ (m + 1) := by
  have hPprime : Prime P := (Ideal.prime_iff_isPrime hPbot).mpr inferInstance
  have hle : Ideal.span {π ^ m} ⊔ P ^ (m + 1) ≤ P ^ m := by
    refine sup_le ?_ (Ideal.pow_le_pow_right (Nat.le_succ m))
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_mem_pow hπ m
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have hJ_dvd : J ∣ P := by
    have h1 : P ^ m * J ∣ P ^ m * P := by
      rw [← hJ, ← pow_succ]; exact Ideal.dvd_iff_le.mpr le_sup_right
    exact (mul_dvd_mul_iff_left (pow_ne_zero m hPbot)).mp h1
  rcases hPprime.irreducible.dvd_iff.mp hJ_dvd with hJu | hJass
  · have hJ1 : J = 1 := by rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp hJu
    rw [hJ, hJ1, mul_one]
  · exfalso
    have hJP : J = P := by
      obtain ⟨u, hu⟩ := hJass
      have hu1 : (u : Ideal R) = 1 := by
        rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp u.isUnit
      rw [hu1, mul_one] at hu; exact hu.symm
    have hπm_mem : π ^ m ∈ P ^ (m + 1) := by
      have hspan_le : Ideal.span {π ^ m} ≤ P ^ (m + 1) := by
        calc Ideal.span {π ^ m} ≤ Ideal.span {π ^ m} ⊔ P ^ (m + 1) := le_sup_left
          _ = P ^ m * P := by rw [hJ, hJP]
          _ = P ^ (m + 1) := (pow_succ P m).symm
      exact hspan_le (Ideal.mem_span_singleton_self _)
    have hπne : Ideal.span {π} ≠ ⊥ := by
      intro h0
      exact hπ2 ((Ideal.span_singleton_eq_bot.mp h0) ▸ zero_mem _)
    have hnormP : normalize P = P := by
      obtain ⟨u, hu⟩ := normalize_associated P
      have hu1 : (u : Ideal R) = 1 := by
        rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp u.isUnit
      rw [hu1, mul_one] at hu; exact hu
    have hP_count1 : (UniqueFactorizationMonoid.normalizedFactors P).count P = 1 := by
      rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hPprime.irreducible, hnormP,
        Multiset.count_singleton_self]
    have hπ_count : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π})).count P = 1 := by
      have hd1 : P ∣ Ideal.span {π} := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hπ)
      have hge1 : 1 ≤ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π})).count P := by
        have := Multiset.count_le_of_le P
          ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hPbot hπne).mp hd1)
        omega
      have hlt2 : ¬ 2 ≤ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π})).count P := by
        intro h2
        have hP2_le : UniqueFactorizationMonoid.normalizedFactors (P ^ 2) ≤
            UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π}) := by
          rw [UniqueFactorizationMonoid.normalizedFactors_pow,
            UniqueFactorizationMonoid.normalizedFactors_irreducible hPprime.irreducible, hnormP,
            Multiset.le_iff_count]
          intro a
          by_cases ha : a = P
          · subst ha; simp [h2]
          · simp [ha]
        have hd2 : P ^ 2 ∣ Ideal.span {π} :=
          (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
            (pow_ne_zero 2 hPbot) hπne).mpr hP2_le
        exact hπ2 (Ideal.dvd_iff_le.mp hd2 (Ideal.mem_span_singleton_self _))
      omega
    have hdm : P ^ (m + 1) ∣ Ideal.span {π} ^ m := by
      rw [Ideal.span_singleton_pow]
      exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hπm_mem)
    have hle_nf := Multiset.count_le_of_le P
      ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero (m + 1) hPbot) (pow_ne_zero m hπne)).mp hdm)
    rw [UniqueFactorizationMonoid.normalizedFactors_pow, UniqueFactorizationMonoid.normalizedFactors_pow,
      Multiset.count_nsmul, Multiset.count_nsmul, hP_count1, hπ_count, mul_one, mul_one] at hle_nf
    omega

/-- In a Dedekind domain, `a * b ∈ P ^ n` with `a ∉ P` implies `b ∈ P ^ n`. -/
private lemma mem_pow_of_mul_mem_pow_of_notMem {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [P.IsPrime] (hPbot : P ≠ ⊥) {a b : R} {n : ℕ}
    (ha : a ∉ P) (hab : a * b ∈ P ^ n) : b ∈ P ^ n := by
  have hmax : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hPbot
  have hsup_top : Ideal.span {a} ⊔ P = ⊤ := by
    by_contra hne_top
    have heq : P = Ideal.span {a} ⊔ P := hmax.eq_of_le hne_top le_sup_right
    have hle : Ideal.span {a} ≤ P := heq ▸ le_sup_left
    exact ha (hle (Ideal.mem_span_singleton_self a))
  have hcop : IsCoprime (Ideal.span {a}) (P ^ n) :=
    (Ideal.isCoprime_iff_sup_eq.mpr hsup_top).pow_right
  obtain ⟨u, hu, v, hv, huv⟩ := Ideal.isCoprime_iff_exists.mp hcop
  have h1 : b = u * b + v * b := by
    have := congrArg (· * b) huv
    simpa [add_mul] using this.symm
  rw [h1]
  refine add_mem ?_ (Ideal.mul_mem_right b _ hv)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hu
  have heq : a * c * b = c * (a * b) := by ring
  rw [heq]
  exact Ideal.mul_mem_left _ c hab

/-- Existence of a uniformizer `π ∈ P \ P ^ 2` for any nonzero prime ideal `P` of a Dedekind domain. -/
private lemma exists_uniformizer {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) [P.IsPrime] (hPbot : P ≠ ⊥) (hPtop : P ≠ ⊤) :
    ∃ π ∈ P, π ∉ P ^ 2 := by
  by_contra hall
  push Not at hall
  have hle : P ≤ P ^ 2 := hall
  have hge : P ^ 2 ≤ P := Ideal.pow_le_self (by omega)
  have heq : P * P = P * 1 := by rw [← sq, le_antisymm hge hle, mul_one]
  have hP1 : P = 1 := mul_left_cancel₀ hPbot heq
  exact hPtop (by simpa [Ideal.one_eq_top] using hP1)

private lemma smul_mem_pow_of_stabilizer {G R : Type*} [Group G] [CommRing R] [MulSemiringAction G R]
    {P : Ideal R} {σ : G} (hσ : σ ∈ MulAction.stabilizer G P) (m : ℕ) {x : R} (hx : x ∈ P ^ m) :
    σ • x ∈ P ^ m := by
  have hPeq : σ • P = P := hσ
  have hpow : σ • (P ^ m) = P ^ m := by
    clear hx
    induction m with
    | zero =>
      rw [pow_zero]
      exact Ideal.ext fun z => by
        simp [Ideal.one_eq_top, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    | succ m ih =>
      rw [pow_succ, smul_mul', ih, hPeq]
  rw [← hpow]
  exact Ideal.smul_mem_pointwise_smul σ x (P ^ m) hx

/-- Tame inertia of an abelian Galois extension `K/ℚ` at a prime `p` is cyclic of order dividing `p - 1`. -/
private lemma tame_inertia_cyclic_dvd_sub_one (K : IntermediateField ℚ Ω)
    [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (hab : ∀ g h : K ≃ₐ[ℚ] K, g * h = h * g)
    (p : ℕ) (hp : p.Prime)
    (P : Ideal (𝓞 K)) [hPmax : P.IsMaximal] [hPl : P.LiesOver (Ideal.span {(p : ℤ)})]
    (htame : ¬ p ∣ Nat.card (Ideal.inertia (K ≃ₐ[ℚ] K) P)) :
    IsCyclic (Ideal.inertia (K ≃ₐ[ℚ] K) P) ∧
      Nat.card (Ideal.inertia (K ≃ₐ[ℚ] K) P) ∣ p - 1 := by
  classical
  have hPp : P.IsPrime := hPmax.isPrime
  have hPbot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (ideal_span_prime_ne_bot p hp) P
  have hPtop : P ≠ ⊤ := hPmax.ne_top
  obtain ⟨π, hπ, hπ2⟩ := exists_uniformizer P hPbot hPtop
  have hspanP : P = Ideal.span {π} ⊔ P ^ 2 := by
    simpa [pow_one] using pow_eq_span_pow_sup_pow_succ hPbot hPtop hπ hπ2 1
  let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let I := Ideal.inertia (K ≃ₐ[ℚ] K) P
  have hex_a : ∀ σ : I, ∃ a : 𝓞 K, σ.1 • π - a * π ∈ P ^ 2 := by
    intro σ
    have hstab : σ.1 ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) P := Ideal.inertia_le_stabilizer P σ.2
    have hmemP : σ.1 • π ∈ P := by
      simpa using smul_mem_pow_of_stabilizer hstab 1 (by simpa using hπ)
    rw [hspanP] at hmemP
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmemP
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hu
    refine ⟨a, ?_⟩
    have : σ.1 • π - a * π = v := by rw [← huv, mul_comm π a]; ring
    rwa [this]
  have ha_uniq : ∀ (a b : 𝓞 K), (a - b) * π ∈ P ^ 2 →
      Ideal.Quotient.mk P a = Ideal.Quotient.mk P b := by
    intro a b hab'
    rw [Ideal.Quotient.eq]
    by_contra hnot
    exact hπ2 (mem_pow_of_mul_mem_pow_of_notMem hPbot hnot hab')
  have ha_ne_zero : ∀ (σ : I) (a : 𝓞 K), σ.1 • π - a * π ∈ P ^ 2 →
      Ideal.Quotient.mk P a ≠ 0 := by
    intro σ a ha h0
    have haP : a ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hprod : a * π ∈ P ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul haP hπ
    have hσπ : σ.1 • π ∈ P ^ 2 := by simpa using add_mem ha hprod
    have hstab_inv : σ.1⁻¹ ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) P :=
      inv_mem (Ideal.inertia_le_stabilizer P σ.2)
    have := smul_mem_pow_of_stabilizer hstab_inv 2 hσπ
    rw [inv_smul_smul] at this
    exact hπ2 this
  let θfun : I → (𝓞 K ⧸ P)ˣ := fun σ =>
    Units.mk0 (Ideal.Quotient.mk P (hex_a σ).choose) (ha_ne_zero σ _ (hex_a σ).choose_spec)
  have hθ_spec : ∀ (σ : I) (a : 𝓞 K), σ.1 • π - a * π ∈ P ^ 2 →
      (θfun σ : 𝓞 K ⧸ P) = Ideal.Quotient.mk P a := by
    intro σ a ha
    change Ideal.Quotient.mk P (hex_a σ).choose = Ideal.Quotient.mk P a
    refine ha_uniq _ _ ?_
    have h2 : ((hex_a σ).choose - a) * π = (σ.1 • π - a * π) - (σ.1 • π - (hex_a σ).choose * π) := by
      ring
    rw [h2]
    exact sub_mem ha (hex_a σ).choose_spec
  let θ : I →* (𝓞 K ⧸ P)ˣ :=
    { toFun := θfun
      map_one' := by
        apply Units.ext
        rw [Units.val_one, hθ_spec 1 1 (by simp)]
        simp
      map_mul' := fun σ τ => by
        apply Units.ext
        rw [Units.val_mul]
        set a := (hex_a σ).choose
        set b := (hex_a τ).choose
        have ha := (hex_a σ).choose_spec
        have hb := (hex_a τ).choose_spec
        have hstab : σ.1 ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) P := Ideal.inertia_le_stabilizer P σ.2
        have h1 : σ.1 • (τ.1 • π - b * π) ∈ P ^ 2 := smul_mem_pow_of_stabilizer hstab 2 hb
        rw [smul_sub, smul_mul', ← mul_smul] at h1
        have h2 : (σ.1 • b - b) * (σ.1 • π) ∈ P ^ 2 := by
          rw [sq]
          exact Ideal.mul_mem_mul (σ.2 b)
            (by simpa using smul_mem_pow_of_stabilizer hstab 1 (by simpa using hπ))
        have h3 : b * (σ.1 • π - a * π) ∈ P ^ 2 := Ideal.mul_mem_left _ b ha
        have hcomb : (σ * τ).1 • π - (a * b) * π ∈ P ^ 2 := by
          have heq : (σ.1 * τ.1) • π - (a * b) * π =
              ((σ.1 * τ.1) • π - (σ.1 • b) * (σ.1 • π)) +
              (σ.1 • b - b) * (σ.1 • π) + b * (σ.1 • π - a * π) := by ring
          change (σ.1 * τ.1) • π - (a * b) * π ∈ P ^ 2
          rw [heq]
          exact add_mem (add_mem h1 h2) h3
        rw [hθ_spec (σ * τ) (a * b) hcomb, map_mul, hθ_spec σ a ha, hθ_spec τ b hb] }
  have hθ_inj : Function.Injective θ := by
    rw [injective_iff_map_eq_one]
    intro σ hσ1
    have hπ_fix : σ.1 • π - π ∈ P ^ 2 := by
      set a := (hex_a σ).choose
      have ha_spec : σ.1 • π - a * π ∈ P ^ 2 := (hex_a σ).choose_spec
      have h1 : Ideal.Quotient.mk P a = 1 := by
        simpa [θ, θfun, a] using congrArg Units.val hσ1
      have ha1 : a - 1 ∈ P := Ideal.Quotient.eq.mp (by simpa using h1)
      have h2 : (a - 1) * π ∈ P ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul ha1 hπ
      have heq : σ.1 • π - π = (σ.1 • π - a * π) + (a - 1) * π := by ring
      rw [heq]
      exact add_mem ha_spec h2
    have hpow_fix : ∀ m : ℕ, σ.1 • (π ^ m) - π ^ m ∈ P ^ (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstab : σ.1 ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) P := Ideal.inertia_le_stabilizer P σ.2
        have heq : σ.1 • (π ^ (m + 1)) - π ^ (m + 1) =
            (σ.1 • π) * (σ.1 • (π ^ m) - π ^ m) + (σ.1 • π - π) * π ^ m := by
          rw [pow_succ', smul_mul']; ring
        rw [heq]
        refine add_mem ?_ ?_
        · rw [pow_succ']
          exact Ideal.mul_mem_mul (by simpa using smul_mem_pow_of_stabilizer hstab 1 (by simpa using hπ)) ih
        · have hpeq : P ^ (m + 1 + 1) = P ^ 2 * P ^ m := by
            rw [← pow_add]; congr 1; omega
          rw [hpeq]
          exact Ideal.mul_mem_mul hπ_fix (Ideal.pow_mem_pow hπ m)
    by_contra hσne1
    have hne_val : σ.1 ≠ 1 := fun h => hσne1 (Subtype.ext h)
    have hex_x : ∃ x : 𝓞 K, σ.1 • x ≠ x := by
      by_contra hall
      push Not at hall
      apply hne_val
      ext z
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) z
      have hmap : ∀ c : 𝓞 K, σ.1 (algebraMap (𝓞 K) K c) = algebraMap (𝓞 K) K c := fun c => by
        have := congrArg (algebraMap (𝓞 K) K) (hall c)
        exact this
      simp [map_div₀, hmap]
    obtain ⟨x, hx⟩ := hex_x
    set y : 𝓞 K := σ.1 • x - x
    have hy0 : y ≠ 0 := sub_ne_zero.mpr hx
    have hspan_ne : Ideal.span {y} ≠ ⊥ := fun h => hy0 (Ideal.span_singleton_eq_bot.mp h)
    obtain ⟨m, hm_dvd, hm1_ndvd⟩ := exists_exact_pow_dvd hPbot hspan_ne
    have hym : y ∈ P ^ m := Ideal.dvd_iff_le.mp hm_dvd (Ideal.mem_span_singleton_self y)
    have hym1 : y ∉ P ^ (m + 1) := fun h =>
      hm1_ndvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h))
    have hσy : σ.1 • y - y ∈ P ^ (m + 1) := by
      rw [pow_eq_span_pow_sup_pow_succ hPbot hPtop hπ hπ2 m] at hym
      obtain ⟨u, hu, r, hr, hur⟩ := Submodule.mem_sup.mp hym
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hu
      have hy_eq : y = c * π ^ m + r := by rw [← hur, mul_comm]
      have hstab : σ.1 ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) P := Ideal.inertia_le_stabilizer P σ.2
      have h1 : σ.1 • (c * π ^ m) - c * π ^ m ∈ P ^ (m + 1) := by
        have heq : σ.1 • (c * π ^ m) - c * π ^ m =
            (σ.1 • c - c) * (σ.1 • (π ^ m)) + c * (σ.1 • (π ^ m) - π ^ m) := by
          rw [smul_mul']; ring
        rw [heq]
        refine add_mem ?_ (Ideal.mul_mem_left _ c (hpow_fix m))
        rw [pow_succ']
        exact Ideal.mul_mem_mul (σ.2 c) (smul_mem_pow_of_stabilizer hstab m (Ideal.pow_mem_pow hπ m))
      have h2 : σ.1 • r - r ∈ P ^ (m + 1) := sub_mem (smul_mem_pow_of_stabilizer hstab (m + 1) hr) hr
      rw [hy_eq, smul_add]
      have heq : (σ.1 • (c * π ^ m) + σ.1 • r) - (c * π ^ m + r) =
          (σ.1 • (c * π ^ m) - c * π ^ m) + (σ.1 • r - r) := by ring
      rw [heq]
      exact add_mem h1 h2
    have hiter : ∀ j : ℕ, (σ.1 ^ j) • x - x - (j : 𝓞 K) * y ∈ P ^ (m + 1) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hstab : σ.1 ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) P := Ideal.inertia_le_stabilizer P σ.2
        have hstep1 : σ.1 • ((σ.1 ^ j) • x - x - (j : 𝓞 K) * y) ∈ P ^ (m + 1) :=
          smul_mem_pow_of_stabilizer hstab (m + 1) ih
        have hnat : σ.1 • (j : 𝓞 K) = (j : 𝓞 K) := by
          clear ih hstep1
          induction j with
          | zero => simp
          | succ k ihk => simp [smul_add, ihk]
        have heq : (σ.1 ^ (j + 1)) • x - x - ((j + 1 : ℕ) : 𝓞 K) * y =
            σ.1 • ((σ.1 ^ j) • x - x - (j : 𝓞 K) * y) + (j : 𝓞 K) * (σ.1 • y - y) := by
          rw [pow_succ', mul_smul, smul_sub, smul_sub, smul_mul', hnat]
          push_cast
          simp only [y]
          ring
        rw [heq]
        exact add_mem hstep1 (Ideal.mul_mem_left _ _ hσy)
    let ord := orderOf σ
    have hord_dvd : ord ∣ Nat.card I := orderOf_dvd_natCard σ
    have hp_ndvd_ord : ¬ p ∣ ord := fun hd => htame (hd.trans hord_dvd)
    have hord_pow : (σ.1 ^ ord) • x = x := by
      have h2 : σ.1 ^ ord = 1 := congrArg Subtype.val (pow_orderOf_eq_one σ)
      rw [h2, one_smul]
    have hord_mem : (ord : 𝓞 K) * y ∈ P ^ (m + 1) := by
      have h := hiter ord
      rw [hord_pow, sub_self, zero_sub] at h
      exact neg_mem_iff.mp h
    have hord_not_P : (ord : 𝓞 K) ∉ P := by
      intro hmem
      have hunder : (ord : ℤ) ∈ P.under ℤ := by
        change algebraMap ℤ (𝓞 K) (ord : ℤ) ∈ P
        simpa using hmem
      rw [← hPl.over] at hunder
      obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hunder
      exact hp_ndvd_ord (Int.natCast_dvd_natCast.mp ⟨k, hk⟩)
    exact hym1 (mem_pow_of_mul_mem_pow_of_notMem hPbot hord_not_P hord_mem)
  have hI_cyc : IsCyclic I := by
    have : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hPbot
    exact isCyclic_of_injective_ringHom ((Units.coeHom (𝓞 K ⧸ P)).comp θ)
      (Units.val_injective.comp hθ_inj)
  have hθ_pow : ∀ σ : I, (θ σ) ^ (p - 1) = 1 := by
    have : IsGaloisGroup (K ≃ₐ[ℚ] K) ℤ (𝓞 K) := isGaloisGroup_ringOfIntegers K
    have hm : (Ideal.span {(p : ℤ)}).IsMaximal := ideal_span_prime_isMaximal p hp
    let _ : Field (ℤ ⧸ Ideal.span {(p : ℤ)}) := Ideal.Quotient.field _
    have : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hPbot
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (ℤ ⧸ Ideal.span {(p : ℤ)}) p := ringChar.of_eq (Int.ringChar_idealQuot p)
    have : CharP (𝓞 K ⧸ P) p :=
      charP_of_injective_algebraMap (algebraMap (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 K ⧸ P)).injective p
    have : Finite (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
      Ring.HasFiniteQuotients.finiteQuotient (ideal_span_prime_ne_bot p hp)
    have : Fintype (ℤ ⧸ Ideal.span {(p : ℤ)}) := Fintype.ofFinite _
    have hcard_base : Fintype.card (ℤ ⧸ Ideal.span {(p : ℤ)}) = p := by
      rw [← Nat.card_eq_fintype_card, Int.card_ideal_quot]
    let frobAut : (𝓞 K ⧸ P) ≃ₐ[ℤ ⧸ Ideal.span {(p : ℤ)}] (𝓞 K ⧸ P) :=
      FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 K ⧸ P)
    obtain ⟨⟨τ, hτstab⟩, hτfrob⟩ := Ideal.Quotient.stabilizerHom_surjective (K ≃ₐ[ℚ] K)
      (Ideal.span {(p : ℤ)}) P frobAut
    have hτ_act : ∀ x : 𝓞 K, Ideal.Quotient.mk P (τ • x) = (Ideal.Quotient.mk P x) ^ p := by
      intro x
      have h1 := congrArg (fun f : (𝓞 K ⧸ P) ≃ₐ[ℤ ⧸ Ideal.span {(p : ℤ)}] (𝓞 K ⧸ P) =>
        f (Ideal.Quotient.mk P x)) hτfrob
      rw [Ideal.Quotient.stabilizerHom_apply] at h1
      change Ideal.Quotient.mk P (τ • x) = (Ideal.Quotient.mk P x) ^ Fintype.card (ℤ ⧸ Ideal.span {(p : ℤ)}) at h1
      rwa [hcard_base] at h1
    intro σ
    set a := (hex_a σ).choose
    have ha := (hex_a σ).choose_spec
    have hτinv_stab : τ⁻¹ ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) P := inv_mem hτstab
    have hπ'_mem : τ⁻¹ • π ∈ P := by
      simpa using smul_mem_pow_of_stabilizer hτinv_stab 1 (by simpa using hπ)
    rw [hspanP] at hπ'_mem
    obtain ⟨u, hu, r, hr, hur⟩ := Submodule.mem_sup.mp hπ'_mem
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hu
    have hπ'_eq : τ⁻¹ • π = c * π + r := by rw [← hur, mul_comm]
    have hσ_π' : σ.1 • (τ⁻¹ • π) - a * (τ⁻¹ • π) ∈ P ^ 2 := by
      have hstabσ : σ.1 ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) P := Ideal.inertia_le_stabilizer P σ.2
      rw [hπ'_eq, smul_add, smul_mul', mul_add]
      have heq : (σ.1 • c * σ.1 • π + σ.1 • r) - (a * (c * π) + a * r) =
          (σ.1 • c - c) * (σ.1 • π) + c * (σ.1 • π - a * π) + (σ.1 • r - a * r) := by ring
      rw [heq]
      refine add_mem (add_mem ?_ (Ideal.mul_mem_left _ c ha))
        (sub_mem (smul_mem_pow_of_stabilizer hstabσ 2 hr) (Ideal.mul_mem_left _ a hr))
      rw [sq]
      exact Ideal.mul_mem_mul (σ.2 c) (by simpa using smul_mem_pow_of_stabilizer hstabσ 1 (by simpa using hπ))
    have hconj : (τ * σ.1 * τ⁻¹) • π - (τ • a) * π ∈ P ^ 2 := by
      have h1 := smul_mem_pow_of_stabilizer hτstab 2 hσ_π'
      rw [smul_sub, smul_mul', ← mul_smul, ← mul_smul, smul_inv_smul] at h1
      simpa [mul_assoc] using h1
    have hcomm : τ * σ.1 * τ⁻¹ = σ.1 := by rw [hab τ σ.1, mul_assoc, mul_inv_cancel, mul_one]
    rw [hcomm] at hconj
    have hθ_eq : (θ σ : 𝓞 K ⧸ P) = (θ σ : 𝓞 K ⧸ P) ^ p := by
      have h1 : (θ σ : 𝓞 K ⧸ P) = Ideal.Quotient.mk P (τ • a) := hθ_spec σ (τ • a) hconj
      have h2 : (θ σ : 𝓞 K ⧸ P) = Ideal.Quotient.mk P a := hθ_spec σ a ha
      rw [h2, ← hτ_act, ← h1, h2]
    have hpow_u : (θ σ) ^ p = θ σ := Units.ext (by simpa [Units.val_pow_eq_pow_val] using hθ_eq.symm)
    have hmul : (θ σ) ^ (p - 1) * (θ σ) = 1 * (θ σ) := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_le, hpow_u, one_mul]
    exact mul_right_cancel hmul
  refine ⟨hI_cyc, ?_⟩
  obtain ⟨g, hg⟩ := hI_cyc
  have hord : orderOf g = Nat.card I := by
    rw [← Nat.card_zpowers, show Subgroup.zpowers g = ⊤ from eq_top_iff.mpr fun x _ => hg x]
    exact Nat.card_congr (Equiv.Set.univ I)
  rw [← hord]
  refine orderOf_dvd_of_pow_eq_one ?_
  apply hθ_inj
  rw [map_pow, map_one]
  exact hθ_pow g

/-- For a prime `p` and `e ∣ p - 1`, there exists a Galois subfield `C ≤ cyc p` of degree `e`,
totally ramified at `p` (`e_p(C) = e`) and unramified at all primes `ℓ ≠ p`. -/
private lemma exists_cyc_prime_subfield (p e : ℕ) (hp : p.Prime) (he : e ∣ p - 1) :
    ∃ (C : IntermediateField ℚ Ω),
      C ≤ cyc p ∧
      ∃ (_ : FiniteDimensional ℚ C) (_ : IsGalois ℚ C),
        Module.finrank ℚ C = e ∧
        (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 C) = e ∧
        (∀ g h : C ≃ₐ[ℚ] C, g * h = h * g) ∧
        (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → IsUnramAt C ℓ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let G := (cyc p) ≃ₐ[ℚ] (cyc p)
  let eG : G ≃* (ZMod p)ˣ := IsCyclotomicExtension.Rat.galEquivZMod p (cyc p)
  have hGcyc : IsCyclic G :=
    isCyclic_of_surjective eG.symm.toMonoidHom eG.symm.surjective
  have hGcard : Nat.card G = p - 1 := by
    rw [Nat.card_congr eG.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp]
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he (Nat.sub_pos_of_lt hp.one_lt)
  obtain ⟨d, hd⟩ := he
  obtain ⟨g, hg⟩ := hGcyc
  have hgord : orderOf g = p - 1 := by
    rw [← hGcard, ← Nat.card_zpowers, show Subgroup.zpowers g = ⊤ from eq_top_iff.mpr fun x _ => hg x]
    exact Nat.card_congr (Equiv.Set.univ G)
  let H : Subgroup G := Subgroup.zpowers (g ^ e)
  have hHcard : Nat.card H = d := by
    rw [Nat.card_zpowers, orderOf_pow, hgord, hd, Nat.gcd_eq_right (dvd_mul_right e d),
      Nat.mul_div_cancel_left d he_pos]
  have hGcomm : ∀ a b : G, a * b = b * a := fun a b =>
    eG.injective (by rw [map_mul, map_mul, mul_comm])
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hGcomm }
  have hHnorm : H.Normal := Subgroup.normal_of_isMulCommutative H
  let F : IntermediateField ℚ (cyc p) := IntermediateField.fixedField H
  have : IsGalois ℚ F := IsGalois.of_fixedField_normal_subgroup H
  let C : IntermediateField ℚ Ω := F.map (cyc p).val
  have hCle : C ≤ cyc p := fun x ⟨y, _, hy⟩ => hy ▸ y.2
  let eF : F ≃ₐ[ℚ] C := IntermediateField.equivMap F (cyc p).val
  have : FiniteDimensional ℚ C := Module.Finite.equiv eF.toLinearEquiv
  have : IsGalois ℚ C := IsGalois.of_algEquiv eF
  have htop_dim : Module.finrank ℚ (cyc p) = p - 1 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ (cyc p), hGcard]
  have hCdim : Module.finrank ℚ C = e := by
    have hmul := Module.finrank_mul_finrank ℚ F (cyc p)
    have hFC : Module.finrank F (cyc p) = d := by
      rw [IntermediateField.finrank_fixedField_eq_card, hHcard]
    rw [hFC, htop_dim, hd] at hmul
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hd; have := hp.one_lt; omega
    have hFdim : Module.finrank ℚ F = e := by nlinarith
    rwa [← LinearEquiv.finrank_eq eF.toLinearEquiv]
  have hram_p : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 C) = e := by
    obtain ⟨d', hd'_pos, hd'_le, htower⟩ := ramificationIdxIn_mul_of_le hCle p hp
    have htop_ram : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 (cyc p)) = p - 1 := by
      have : IsCyclotomicExtension {p ^ (0 + 1)} ℚ (cyc p) := by
        simpa [pow_one] using (inferInstance : IsCyclotomicExtension {p} ℚ (cyc p))
      have := IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_prime_pow p 0 (cyc p)
      simpa using this
    rw [htop_ram, hd] at htower
    rw [hCdim, htop_dim, hd] at hd'_le
    have hle_d : d' ≤ d := Nat.le_of_mul_le_mul_right (by simpa [mul_comm] using hd'_le) he_pos
    have hle_C : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 C) ≤ e := by
      have hm : (Ideal.span {(p : ℤ)}).IsMaximal := ideal_span_prime_isMaximal p hp
      have hp_prime : (Ideal.span {(p : ℤ)}).IsPrime := hm.isPrime
      have : IsGaloisGroup (C ≃ₐ[ℚ] C) ℤ (𝓞 C) := isGaloisGroup_ringOfIntegers C
      have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
        (Ideal.span {(p : ℤ)}) (𝓞 C) (C ≃ₐ[ℚ] C)
      rw [IsGalois.card_aut_eq_finrank ℚ C, hCdim] at hfund
      have h1 : 1 ≤ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 C)).ncard :=
        Nat.pos_of_ne_zero (IsDedekindDomain.primesOver_ncard_ne_zero _ _)
      have h2 : 1 ≤ (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 C) :=
        Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero (C ≃ₐ[ℚ] C))
      calc (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 C)
          = 1 * ((Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 C) * 1) := by ring
        _ ≤ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 C)).ncard *
            ((Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 C) *
              (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 C)) := by gcongr
        _ = e := hfund
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hd; have := hp.one_lt; omega
    nlinarith only [htower, hle_C, hle_d, hd'_pos, hd_pos]
  have hCab : ∀ a b : C ≃ₐ[ℚ] C, a * b = b * a := by
    let φ : G →* (C ≃ₐ[ℚ] C) :=
      (AlgEquiv.autCongr eF).toMonoidHom.comp
        ((IsGalois.normalAutEquivQuotient H).toMonoidHom.comp (QuotientGroup.mk' H))
    have hsurj : Function.Surjective φ :=
      ((AlgEquiv.autCongr eF).surjective.comp
        (IsGalois.normalAutEquivQuotient H).surjective).comp QuotientGroup.mk_surjective
    intro a b
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    rw [← map_mul, ← map_mul, hGcomm a' b']
  refine ⟨C, hCle, inferInstance, inferInstance, hCdim, hram_p, hCab, fun ℓ hℓ hℓp => ?_⟩
  have hnd : ¬ ℓ ∣ p := fun h => hℓp ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp h)
  exact isUnramAt_of_le hCle ℓ (isUnramAt_cyc_of_not_dvd p ℓ hℓ hnd)

/-- The fixed field of the inertia group at `p` in an abelian Galois extension `L/ℚ` is unramified at `p`. -/
private lemma ramificationIdxIn_fixedField_inertia_eq_one (K' L : Type) [Field K'] [Field L]
    [NumberField K'] [NumberField L] [IsGalois ℚ K'] [IsGalois ℚ L] [Algebra K' L]
    (p : ℕ) (hp : p.Prime)
    (Q : Ideal (𝓞 L)) [hQmax : Q.IsMaximal] [hQl : Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hfix : ∀ σ ∈ Ideal.inertia (L ≃ₐ[ℚ] L) Q, ∀ x : K', σ (algebraMap K' L x) = algebraMap K' L x) :
    (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K') = 1 := by
  have : IsScalarTower ℚ K' L := IsScalarTower.of_algebraMap_eq fun q => by
    change (q : L) = algebraMap K' L (q : K'); rw [map_ratCast]
  have : FiniteDimensional K' L := FiniteDimensional.right ℚ K' L
  have : IsGalois K' L := IsGalois.tower_top_of_isGalois ℚ K' L
  let inclO : 𝓞 K' →+* 𝓞 L := RingOfIntegers.mapRingHom (IsScalarTower.toAlgHom ℚ K' L)
  let _ : Algebra (𝓞 K') (𝓞 L) := inclO.toAlgebra
  have : IsScalarTower ℤ (𝓞 K') (𝓞 L) := IsScalarTower.of_algebraMap_eq fun n => by
    apply Subtype.ext; simp
  have : IsScalarTower (𝓞 K') (𝓞 L) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral (𝓞 K') (𝓞 L) := Algebra.IsIntegral.tower_top ℤ
  have : IsGaloisGroup (K' ≃ₐ[ℚ] K') ℤ (𝓞 K') :=
    IsGaloisGroup.of_isFractionRing (K' ≃ₐ[ℚ] K') ℤ (𝓞 K') ℚ K'
  have : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
  have : IsGaloisGroup (L ≃ₐ[K'] L) (𝓞 K') (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[K'] L) (𝓞 K') (𝓞 L) K' L
  have hinj : Function.Injective (algebraMap (𝓞 K') (𝓞 L)) := fun a b hab => by
    apply Subtype.ext; exact (algebraMap K' L).injective (congrArg Subtype.val hab)
  have : FaithfulSMul (𝓞 K') (𝓞 L) :=
    (faithfulSMul_iff_algebraMap_injective (𝓞 K') (𝓞 L)).mpr hinj
  have : Module.IsTorsionFree (𝓞 K') (𝓞 L) :=
    (Module.isTorsionFree_iff_faithfulSMul (R := 𝓞 K') (A := 𝓞 L)).mpr inferInstance
  have : Module.Finite (𝓞 K') (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ _ _
  let PK' : Ideal (𝓞 K') := Q.comap inclO
  have hPK'p : PK'.IsPrime := Ideal.comap_isPrime inclO Q
  have hPK'l : PK'.LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.liesOver_iff]
    have hcomp : inclO.comp (algebraMap ℤ (𝓞 K')) = algebraMap ℤ (𝓞 L) := by
      ext n; simp [inclO, RingOfIntegers.mapRingHom]
    change Ideal.span {(p : ℤ)} = Ideal.comap (algebraMap ℤ (𝓞 K')) (Q.comap inclO)
    rw [Ideal.comap_comap, hcomp]
    exact hQl.over
  have hQoverK' : Q.LiesOver PK' := ⟨rfl⟩
  have hm : (Ideal.span {(p : ℤ)}).IsMaximal := ideal_span_prime_isMaximal p hp
  have hp_prime : (Ideal.span {(p : ℤ)}).IsPrime := hm.isPrime
  have hne : Nonempty (PK'.primesOver (𝓞 L)) := ⟨⟨Q, hQmax.isPrime, hQoverK'⟩⟩
  have htower := Ideal.ramificationIdxIn_mul_ramificationIdxIn (A := ℤ) (B := 𝓞 K')
    (p := Ideal.span {(p : ℤ)}) PK' (K' ≃ₐ[ℚ] K') (𝓞 L) (L ≃ₐ[ℚ] L) (L ≃ₐ[K'] L)
  have hne_p : Ideal.span {(p : ℤ)} ≠ ⊥ := ideal_span_prime_ne_bot p hp
  have : Finite (ℤ ⧸ Ideal.span {(p : ℤ)}) := Ring.HasFiniteQuotients.finiteQuotient hne_p
  rw [← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[ℚ] L) (Ideal.span {(p : ℤ)}) Q] at htower
  have hne_PK' : PK' ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hne_p PK'
  have : Finite (𝓞 K' ⧸ PK') := Ring.HasFiniteQuotients.finiteQuotient hne_PK'
  have hcard_rel := Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[K'] L) PK' Q
  let toRel : Ideal.inertia (L ≃ₐ[ℚ] L) Q → Ideal.inertia (L ≃ₐ[K'] L) Q := fun ⟨σ, hσ⟩ =>
    ⟨{ σ with commutes' := hfix σ hσ }, fun a => hσ a⟩
  have htoRel_inj : Function.Injective toRel := fun a b hab => by
    apply Subtype.ext
    ext z
    exact congrArg (fun f : Ideal.inertia (L ≃ₐ[K'] L) Q => f.1 z) hab
  have hrel_ge : Nat.card (Ideal.inertia (L ≃ₐ[ℚ] L) Q) ≤ PK'.ramificationIdxIn (𝓞 L) := by
    rw [← hcard_rel]
    exact Nat.card_le_card_of_injective toRel htoRel_inj
  have hpos : 0 < Nat.card (Ideal.inertia (L ≃ₐ[ℚ] L) Q) := Nat.card_pos
  nlinarith only [htower, hrel_ge, hpos]

private lemma isUnramAt_inertia_fixedField (L : IntermediateField ℚ Ω)
    [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (hab : ∀ g h : L ≃ₐ[ℚ] L, g * h = h * g)
    (p : ℕ) (hp : p.Prime)
    (Q : Ideal (𝓞 L)) [hQmax : Q.IsMaximal] [hQl : Q.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ (_ : FiniteDimensional ℚ ↥((IntermediateField.fixedField (Ideal.inertia (L ≃ₐ[ℚ] L) Q)).map L.val))
      (_ : IsGalois ℚ ↥((IntermediateField.fixedField (Ideal.inertia (L ≃ₐ[ℚ] L) Q)).map L.val)),
      IsUnramAt ((IntermediateField.fixedField (Ideal.inertia (L ≃ₐ[ℚ] L) Q)).map L.val) p ∧
      Module.finrank ℚ ↥((IntermediateField.fixedField (Ideal.inertia (L ≃ₐ[ℚ] L) Q)).map L.val) *
        Nat.card (Ideal.inertia (L ≃ₐ[ℚ] L) Q) = Module.finrank ℚ L ∧
      (∀ g h : ↥((IntermediateField.fixedField (Ideal.inertia (L ≃ₐ[ℚ] L) Q)).map L.val) ≃ₐ[ℚ]
        ↥((IntermediateField.fixedField (Ideal.inertia (L ≃ₐ[ℚ] L) Q)).map L.val), g * h = h * g) := by
  let IL := Ideal.inertia (L ≃ₐ[ℚ] L) Q
  let _ : CommGroup (L ≃ₐ[ℚ] L) := { (inferInstance : Group (L ≃ₐ[ℚ] L)) with mul_comm := hab }
  have : IL.Normal := Subgroup.normal_of_isMulCommutative IL
  let K' : IntermediateField ℚ Ω := (IntermediateField.fixedField IL).map L.val
  let K'L : IntermediateField ℚ L := IntermediateField.fixedField IL
  have : IsGalois ℚ K'L := IsGalois.of_fixedField_normal_subgroup IL
  let eK' : K'L ≃ₐ[ℚ] K' := IntermediateField.equivMap K'L L.val
  have : FiniteDimensional ℚ K' := Module.Finite.equiv eK'.toLinearEquiv
  have : IsGalois ℚ K' := IsGalois.of_algEquiv eK'
  have hK'leL : K' ≤ L := fun x ⟨y, _, hy⟩ => hy ▸ y.2
  have hdim_mul : Module.finrank ℚ K' * Nat.card IL = Module.finrank ℚ L := by
    rw [← LinearEquiv.finrank_eq eK'.toLinearEquiv]
    have h1 := Module.finrank_mul_finrank ℚ K'L L
    rwa [IntermediateField.finrank_fixedField_eq_card] at h1
  have hK'ab : ∀ g h : K' ≃ₐ[ℚ] K', g * h = h * g := by
    let eQ : ((L ≃ₐ[ℚ] L) ⧸ IL) ≃* (K'L ≃ₐ[ℚ] K'L) := IsGalois.normalAutEquivQuotient IL
    let eAut : (K'L ≃ₐ[ℚ] K'L) ≃* (K' ≃ₐ[ℚ] K') := AlgEquiv.autCongr eK'
    have hsurj := (eAut.surjective.comp eQ.surjective).comp QuotientGroup.mk_surjective
    intro g h
    obtain ⟨g', rfl⟩ := hsurj g
    obtain ⟨h', rfl⟩ := hsurj h
    change eAut (eQ (QuotientGroup.mk g')) * eAut (eQ (QuotientGroup.mk h')) =
      eAut (eQ (QuotientGroup.mk h')) * eAut (eQ (QuotientGroup.mk g'))
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_mul, hab g' h']
  have hunram : IsUnramAt K' p := by
    rw [isUnramAt_iff_ramificationIdxIn_eq_one K' p hp]
    let _ : Algebra K' L := (IntermediateField.inclusion hK'leL).toRingHom.toAlgebra
    refine ramificationIdxIn_fixedField_inertia_eq_one K' L p hp Q fun σ hσ x => ?_
    obtain ⟨y, hy, hyx⟩ := x.2
    have hy_eq : IntermediateField.inclusion hK'leL x = y := Subtype.ext hyx.symm
    change σ (IntermediateField.inclusion hK'leL x) = IntermediateField.inclusion hK'leL x
    rw [hy_eq]
    exact hy ⟨σ, hσ⟩
  exact ⟨inferInstance, inferInstance, hunram, hdim_mul, hK'ab⟩

/-- Elimination of all ramified primes `p ≠ q` for any finite abelian `q`-power extension `K/ℚ`. -/
private lemma reduce_to_ramified_only_at_q
    (hq_only : ∀ (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] [IsGalois ℚ K]
      (q : ℕ), q.Prime → (∀ g h : K ≃ₐ[ℚ] K, g * h = h * g) →
      (∃ s : ℕ, Module.finrank ℚ K = q ^ s) →
      (∀ p : ℕ, p.Prime → p ≠ q → IsUnramAt K p) →
      ∃ n : ℕ, 0 < n ∧ K ≤ cyc n)
    (q : ℕ) (hq : q.Prime) :
    ∀ (k : ℕ) (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] [IsGalois ℚ K],
      (∀ g h : K ≃ₐ[ℚ] K, g * h = h * g) →
      (∃ s : ℕ, Module.finrank ℚ K = q ^ s) →
      Set.ncard {p : ℕ | p.Prime ∧ p ≠ q ∧ ¬ IsUnramAt K p} ≤ k →
      ∃ n : ℕ, 0 < n ∧ K ≤ cyc n := by
  intro k
  induction k with
  | zero =>
    intro K _ _ hab hpow hcard
    have hfin : {p : ℕ | p.Prime ∧ p ≠ q ∧ ¬ IsUnramAt K p}.Finite :=
      (ramified_primes_finite K).subset fun p ⟨hp, _, hr⟩ => ⟨hp, hr⟩
    have hempty : {p : ℕ | p.Prime ∧ p ≠ q ∧ ¬ IsUnramAt K p} = ∅ :=
      (Set.ncard_eq_zero hfin).mp (Nat.eq_zero_of_le_zero hcard)
    refine hq_only K q hq hab hpow fun p hp hpq => ?_
    by_contra hram
    have hmem : p ∈ ({p : ℕ | p.Prime ∧ p ≠ q ∧ ¬ IsUnramAt K p} : Set ℕ) := ⟨hp, hpq, hram⟩
    rw [hempty] at hmem
    exact hmem
  | succ k ih =>
    intro K _ _ hab ⟨s, hs⟩ hcard
    by_cases hempty : {p : ℕ | p.Prime ∧ p ≠ q ∧ ¬ IsUnramAt K p} = ∅
    · refine hq_only K q hq hab ⟨s, hs⟩ fun p hp hpq => ?_
      by_contra hram
      have hmem : p ∈ ({p : ℕ | p.Prime ∧ p ≠ q ∧ ¬ IsUnramAt K p} : Set ℕ) := ⟨hp, hpq, hram⟩
      rw [hempty] at hmem
      exact hmem
    obtain ⟨p, hp, hpq, hram⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨P, hPmax, hPl⟩ := exists_prime_over_nat K p hp
    let e := (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K)
    have he_eq : e = Nat.card (Ideal.inertia (K ≃ₐ[ℚ] K) P) :=
      (card_inertia_eq_ramificationIdxIn_nat K p hp P).symm
    have he_dvd_qpow : e ∣ q ^ s := by
      rw [he_eq, ← hs, ← IsGalois.card_aut_eq_finrank ℚ K]
      exact Subgroup.card_subgroup_dvd_card (Ideal.inertia (K ≃ₐ[ℚ] K) P)
    have htameK : ¬ p ∣ Nat.card (Ideal.inertia (K ≃ₐ[ℚ] K) P) := by
      intro hd
      rw [← he_eq] at hd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (hd.trans he_dvd_qpow)))
    have he_dvd_p1 : e ∣ p - 1 := by
      rw [he_eq]
      exact (tame_inertia_cyclic_dvd_sub_one K hab p hp P htameK).2
    obtain ⟨Cp, hCp_cyc, hCp_fin, hCp_gal, hCp_dim, hCp_ram, hCp_ab, hCp_unram⟩ :=
      exists_cyc_prime_subfield p e hp he_dvd_p1
    let L : IntermediateField ℚ Ω := K ⊔ Cp
    have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K Cp
    have : IsGalois ℚ L := isGalois_sup K Cp
    obtain ⟨resK, resC, hemb_inj, hspecK, hspecC⟩ := exists_gal_sup_embed K Cp
    let embG := MonoidHom.prod resK resC
    have hLab : ∀ g h : L ≃ₐ[ℚ] L, g * h = h * g := fun g h =>
      hemb_inj (Prod.ext (by change resK (g * h) = resK (h * g); rw [map_mul, map_mul, hab])
        (by change resC (g * h) = resC (h * g); rw [map_mul, map_mul, hCp_ab]))
    obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hq).mp he_dvd_qpow
    have hLpow : ∃ u : ℕ, Module.finrank ℚ L = q ^ u := by
      have hdvd : Nat.card (L ≃ₐ[ℚ] L) ∣ Nat.card ((K ≃ₐ[ℚ] K) × (Cp ≃ₐ[ℚ] Cp)) := by
        rw [← Nat.card_range_of_injective hemb_inj]
        exact Subgroup.card_subgroup_dvd_card embG.range
      rw [IsGalois.card_aut_eq_finrank ℚ L, Nat.card_prod,
        IsGalois.card_aut_eq_finrank ℚ K, IsGalois.card_aut_eq_finrank ℚ Cp,
        hs, hCp_dim, ht, ← pow_add] at hdvd
      obtain ⟨u', _, hu'⟩ := (Nat.dvd_prime_pow hq).mp hdvd
      exact ⟨u', hu'⟩
    obtain ⟨Q, hQmax, hQl⟩ := exists_prime_over_nat L p hp
    let IL := Ideal.inertia (L ≃ₐ[ℚ] L) Q
    have htameL : ¬ p ∣ Nat.card IL := by
      intro hd
      obtain ⟨u, hu⟩ := hLpow
      have hIL_dvd : Nat.card IL ∣ q ^ u := by
        rw [← hu, ← IsGalois.card_aut_eq_finrank ℚ L]
        exact Subgroup.card_subgroup_dvd_card IL
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (hd.trans hIL_dvd)))
    have hIL_cyc : IsCyclic IL := (tame_inertia_cyclic_dvd_sub_one L hLab p hp Q htameL).1
    have hIL_exp : ∀ σ : IL, σ ^ e = 1 := by
      intro ⟨σ, hσ⟩
      apply Subtype.ext
      apply hemb_inj
      change embG (σ ^ e) = embG 1
      rw [map_pow, map_one]
      have hK_pow : (resK σ) ^ e = 1 :=
        restrict_mem_inertia le_sup_left p hp Q σ hσ (resK σ) (hspecK σ)
      have hC_pow : (resC σ) ^ e = 1 := by
        rw [← hCp_ram]
        exact restrict_mem_inertia le_sup_right p hp Q σ hσ (resC σ) (hspecC σ)
      apply Prod.ext
      · change (resK σ) ^ e = 1; exact hK_pow
      · change (resC σ) ^ e = 1; exact hC_pow
    have hIL_le : Nat.card IL ≤ e := by
      obtain ⟨g, hg⟩ := hIL_cyc
      have hord : orderOf g = Nat.card IL := by
        rw [← Nat.card_zpowers, show Subgroup.zpowers g = ⊤ from eq_top_iff.mpr fun x _ => hg x]
        exact Nat.card_congr (Equiv.Set.univ IL)
      rw [← hord]
      have he_pos : 0 < e := by rw [he_eq]; exact Nat.card_pos
      exact Nat.le_of_dvd he_pos (orderOf_dvd_of_pow_eq_one (hIL_exp g))
    have hIL_ge : e ≤ Nat.card IL := by
      obtain ⟨d', hd'_pos, _, htower⟩ := ramificationIdxIn_mul_of_le (K := Cp) (L := L) le_sup_right p hp
      rw [hCp_ram, ← card_inertia_eq_ramificationIdxIn_nat L p hp Q] at htower
      nlinarith only [htower, hd'_pos]
    have hIL_eq : Nat.card IL = e := le_antisymm hIL_le hIL_ge
    let K' : IntermediateField ℚ Ω := (IntermediateField.fixedField IL).map L.val
    have hK'leL : K' ≤ L := fun x ⟨y, _, hy⟩ => hy ▸ y.2
    obtain ⟨hK'_fin, hK'_gal, hK'_unram_p, hK'_dim_mul, hK'_ab⟩ :=
      isUnramAt_inertia_fixedField L hLab p hp Q
    have hdisj : K' ⊔ Cp = L := by
      have hinf_bot : K' ⊓ Cp = ⊥ := by
        have : FiniteDimensional ℚ ↥(K' ⊓ Cp) := by
          let _ : Algebra ↥(K' ⊓ Cp) K' := (IntermediateField.inclusion inf_le_left).toRingHom.toAlgebra
          have : IsScalarTower ℚ ↥(K' ⊓ Cp) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
          exact Module.Finite.left ℚ ↥(K' ⊓ Cp) K'
        have hdim1 : Module.finrank ℚ ↥(K' ⊓ Cp) = 1 := by
          by_contra hne1
          obtain ⟨ℓ, hℓ, hℓram⟩ := exists_not_isUnramAt_of_ne_one (K' ⊓ Cp) hne1
          by_cases hℓp : ℓ = p
          · subst hℓp
            exact hℓram (isUnramAt_of_le inf_le_left ℓ hK'_unram_p)
          · exact hℓram (isUnramAt_of_le inf_le_right ℓ (hCp_unram ℓ hℓ hℓp))
        exact IntermediateField.finrank_eq_one_iff.mp hdim1
      -- Since K' ⊓ Cp = ⊥, the restriction resC : IL → Gal(Cp/ℚ) is surjective, hence bijective!
      -- Equivalently, IL ⊓ ker(resC) = ⊥, so K' ⊔ Cp = L!
      let resC_IL : IL →* (Cp ≃ₐ[ℚ] Cp) := resC.comp IL.subtype
      have hresC_surj : Function.Surjective resC_IL := by
        -- Fixed field of resC_IL.range in Cp lies in K' ⊓ Cp = ⊥, so resC_IL.range = ⊤
        let Ffix : IntermediateField ℚ Cp := IntermediateField.fixedField resC_IL.range
        have hFfix_le : Ffix.map Cp.val ≤ K' ⊓ Cp := by
          rintro x ⟨y, hy, rfl⟩
          refine ⟨?_, y.2⟩
          -- y is fixed by resC σ for all σ ∈ IL, so inclC y ∈ fixedField IL!
          refine ⟨IntermediateField.inclusion le_sup_right y, fun ⟨σ, hσ⟩ => ?_, rfl⟩
          change σ (IntermediateField.inclusion le_sup_right y) = IntermediateField.inclusion le_sup_right y
          rw [← hspecC σ y]
          congr 1
          exact hy ⟨resC σ, ⟨⟨σ, hσ⟩, rfl⟩⟩
        rw [hinf_bot] at hFfix_le
        have hFfix_bot : Ffix = ⊥ := by
          rw [eq_bot_iff]
          intro y hy
          have hmem : (y : Ω) ∈ (⊥ : IntermediateField ℚ Ω) := hFfix_le ⟨y, hy, rfl⟩
          obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
          exact IntermediateField.mem_bot.mpr ⟨q, Subtype.ext hq⟩
        have hrange_top : resC_IL.range = ⊤ := by
          have := congrArg IntermediateField.fixingSubgroup hFfix_bot
          rw [IntermediateField.fixingSubgroup_fixedField, IntermediateField.fixingSubgroup_bot] at this
          exact this
        intro τ
        have hmem : τ ∈ resC_IL.range := hrange_top ▸ trivial
        exact hmem
      have hcard_Cp : Nat.card (Cp ≃ₐ[ℚ] Cp) = Nat.card IL := by
        rw [IsGalois.card_aut_eq_finrank ℚ Cp, hCp_dim, hIL_eq]
      have : Fintype IL := Fintype.ofFinite _
      have : Fintype (Cp ≃ₐ[ℚ] Cp) := Fintype.ofFinite _
      have hresC_inj : Function.Injective resC_IL :=
        ((Fintype.bijective_iff_surjective_and_card resC_IL).mpr ⟨hresC_surj, by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hcard_Cp.symm⟩).1
      -- Now K' ⊔ Cp = L: take fixing subgroup of (K' ⊔ Cp) inside L; any σ fixing K' and Cp lies in IL ∩ ker resC = 1!
      apply le_antisymm (sup_le hK'leL le_sup_right)
      let M : IntermediateField ℚ L := (K' ⊔ Cp).comap L.val
      have hMfix : M.fixingSubgroup = ⊥ := by
        rw [eq_bot_iff]
        intro σ hσ
        rw [Subgroup.mem_bot]
        have hσIL : σ ∈ IL := by
          have hle_fix : IntermediateField.fixedField IL ≤ M := fun y hy =>
            (le_sup_left : K' ≤ K' ⊔ Cp) ⟨y, hy, rfl⟩
          have hanti := IntermediateField.fixingSubgroup_antitone hle_fix
          rw [IntermediateField.fixingSubgroup_fixedField] at hanti
          exact hanti hσ
        have hσC : resC σ = 1 := by
          ext y
          have hyM : IntermediateField.inclusion le_sup_right y ∈ M :=
            (le_sup_right : Cp ≤ K' ⊔ Cp) y.2
          have hfixy : σ (IntermediateField.inclusion le_sup_right y) =
              IntermediateField.inclusion le_sup_right y :=
            hσ ⟨IntermediateField.inclusion le_sup_right y, hyM⟩
          have h1 := hspecC σ y
          have h2 : IntermediateField.inclusion le_sup_right (resC σ y) =
              IntermediateField.inclusion le_sup_right y := h1.trans hfixy
          exact congrArg Subtype.val ((IntermediateField.inclusion le_sup_right).injective h2)
        have h1 : resC_IL ⟨σ, hσIL⟩ = resC_IL 1 := by simpa [resC_IL] using hσC
        exact congrArg Subtype.val (hresC_inj h1)
      have hMtop : M = ⊤ := by
        have := congrArg IntermediateField.fixedField hMfix
        rwa [IsGalois.fixedField_fixingSubgroup, IntermediateField.fixedField_bot] at this
      intro x hx
      have hxM : (⟨x, hx⟩ : L) ∈ M := hMtop ▸ trivial
      exact hxM
    have hK'_pow : ∃ u' : ℕ, Module.finrank ℚ K' = q ^ u' := by
      rcases hLpow with ⟨u, hu⟩
      have hdvd : Module.finrank ℚ K' ∣ q ^ u :=
        ⟨Nat.card IL, hu.symm.trans hK'_dim_mul.symm⟩
      rcases (Nat.dvd_prime_pow hq).mp hdvd with ⟨m, _, hm⟩
      exact ⟨m, hm⟩
    have hK'_sub : {ℓ : ℕ | ℓ.Prime ∧ ℓ ≠ q ∧ ¬ IsUnramAt K' ℓ} ⊆
        {ℓ : ℕ | ℓ.Prime ∧ ℓ ≠ q ∧ ¬ IsUnramAt K ℓ} \ {p} := by
      rintro ℓ ⟨hℓ, hℓq, hℓram⟩
      refine ⟨⟨hℓ, hℓq, ?_⟩, ?_⟩
      · intro hKu
        have hℓp : ℓ ≠ p := fun h => hℓram (h ▸ hK'_unram_p)
        have hLu : IsUnramAt L ℓ := isUnramAt_sup ℓ hℓ hKu (hCp_unram ℓ hℓ hℓp)
        exact hℓram (isUnramAt_of_le hK'leL ℓ hLu)
      · intro hℓp
        exact hℓram (Set.mem_singleton_iff.mp hℓp ▸ hK'_unram_p)
    have hK'_card : Set.ncard {ℓ : ℕ | ℓ.Prime ∧ ℓ ≠ q ∧ ¬ IsUnramAt K' ℓ} ≤ k := by
      have hfinK : {ℓ : ℕ | ℓ.Prime ∧ ℓ ≠ q ∧ ¬ IsUnramAt K ℓ}.Finite :=
        (ramified_primes_finite K).subset fun ℓ ⟨hℓ, _, hr⟩ => ⟨hℓ, hr⟩
      have hmem : p ∈ ({ℓ : ℕ | ℓ.Prime ∧ ℓ ≠ q ∧ ¬ IsUnramAt K ℓ} : Set ℕ) := ⟨hp, hpq, hram⟩
      have hle1 := Set.ncard_le_ncard hK'_sub (hfinK.sdiff)
      rw [Set.ncard_sdiff_singleton_of_mem hmem] at hle1
      omega
    obtain ⟨n', hn', hK'_cyc⟩ := ih K' hK'_ab hK'_pow hK'_card
    refine ⟨n' * p, Nat.mul_pos hn' hp.pos, ?_⟩
    have hKL : K ≤ K' ⊔ Cp := hdisj.symm ▸ le_sup_left
    exact hKL.trans (sup_le_cyc hK'_cyc hCp_cyc)

end RamificationAndTameInertia

section TwoPowerCase

/-- A finite abelian `q`-group with no quotient of order `q^2` and exponent dividing `q` is cyclic. -/
private lemma isCyclic_of_no_prime_sq_quotient {G : Type*} [CommGroup G] [Finite G]
    (q : ℕ) (hq : q.Prime)
    (hpow : ∃ m : ℕ, Nat.card G = q ^ m)
    (hno : ∀ H : Subgroup G, H.index = q ^ 2 → ∃ g : G ⧸ H, g ^ q ≠ 1) :
    IsCyclic G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨ι, _, n, hn, ⟨φ⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have hcard_prod : Nat.card G = ∏ i : ι, n i := by
    rw [Nat.card_congr φ.toEquiv, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : NeZero (n i) := ⟨by have := hn i; omega⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hq_dvd : ∀ i : ι, q ∣ n i := by
    intro i
    obtain ⟨m, hm⟩ := hpow
    have hdvd : n i ∣ q ^ m := by
      rw [← hm, hcard_prod]
      exact Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hq).mp hdvd
    have ha_pos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, pow_zero] at ha
      have := hn i
      omega
    rw [ha]
    exact dvd_pow_self q ha_pos.ne'
  by_cases hcard_le : Fintype.card ι ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le with h0 | h1
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
      refine ⟨1, fun g => ⟨0, ?_⟩⟩
      simp only [zpow_zero]
      apply φ.injective
      ext i
      exact IsEmpty.elim this i
    · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp h1
      have : NeZero (n i₀) := ⟨by have := hn i₀; omega⟩
      let gen : G := φ.symm (fun i => if h : i = i₀ then h ▸ Multiplicative.ofAdd (1 : ZMod (n i₀)) else 1)
      refine ⟨gen, fun g => ?_⟩
      let k : ℕ := (Multiplicative.toAdd (φ g i₀)).val
      refine ⟨(k : ℤ), ?_⟩
      change gen ^ (k : ℤ) = g
      rw [zpow_natCast]
      apply φ.injective
      funext i
      have hi : i = i₀ := hi₀ i
      subst hi
      rw [map_pow, Pi.pow_apply, MulEquiv.apply_symm_apply]
      dsimp only
      rw [dif_pos rfl]
      change Multiplicative.ofAdd ((k : ℕ) • (1 : ZMod (n i))) = φ g i
      simp [k, nsmul_eq_mul]
  · have htwo : 1 < Fintype.card ι := by omega
    obtain ⟨i₁, i₂, hne⟩ := Fintype.one_lt_card_iff.mp htwo
    have : NeZero q := ⟨hq.ne_zero⟩
    have : NeZero (n i₁) := ⟨by have := hn i₁; omega⟩
    have : NeZero (n i₂) := ⟨by have := hn i₂; omega⟩
    let p₁ : G →* Multiplicative (ZMod q) :=
      (AddMonoidHom.toMultiplicative (ZMod.castHom (hq_dvd i₁) (ZMod q))).comp
        ((Pi.evalMonoidHom (fun j : ι => Multiplicative (ZMod (n j))) i₁).comp φ.toMonoidHom)
    let p₂ : G →* Multiplicative (ZMod q) :=
      (AddMonoidHom.toMultiplicative (ZMod.castHom (hq_dvd i₂) (ZMod q))).comp
        ((Pi.evalMonoidHom (fun j : ι => Multiplicative (ZMod (n j))) i₂).comp φ.toMonoidHom)
    let ψ : G →* Multiplicative (ZMod q) × Multiplicative (ZMod q) := MonoidHom.prod p₁ p₂
    have hsurj : Function.Surjective ψ := by
      intro ⟨y₁, y₂⟩
      obtain ⟨z₁, hz₁⟩ := ZMod.castHom_surjective (hq_dvd i₁) (Multiplicative.toAdd y₁)
      obtain ⟨z₂, hz₂⟩ := ZMod.castHom_surjective (hq_dvd i₂) (Multiplicative.toAdd y₂)
      let f : ∀ j : ι, Multiplicative (ZMod (n j)) := fun j =>
        if h1 : j = i₁ then h1 ▸ Multiplicative.ofAdd z₁
        else if h2 : j = i₂ then h2 ▸ Multiplicative.ofAdd z₂
        else 1
      refine ⟨φ.symm f, ?_⟩
      apply Prod.ext
      · change Multiplicative.ofAdd (ZMod.castHom (hq_dvd i₁) (ZMod q) (Multiplicative.toAdd (φ (φ.symm f) i₁))) = y₁
        rw [MulEquiv.apply_symm_apply]
        simp [f, hz₁]
      · change Multiplicative.ofAdd (ZMod.castHom (hq_dvd i₂) (ZMod q) (Multiplicative.toAdd (φ (φ.symm f) i₂))) = y₂
        rw [MulEquiv.apply_symm_apply]
        simp [f, hne.symm, hz₂]
    let eQ : (G ⧸ ψ.ker) ≃* Multiplicative (ZMod q) × Multiplicative (ZMod q) :=
      QuotientGroup.quotientKerEquivOfSurjective ψ hsurj
    have hidx : ψ.ker.index = q ^ 2 := by
      rw [Subgroup.index_eq_card, Nat.card_congr eQ.toEquiv, Nat.card_prod,
        Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card, sq]
    obtain ⟨g, hg⟩ := hno ψ.ker hidx
    exfalso
    apply hg
    apply eQ.injective
    rw [map_pow, map_one]
    rcases eQ g with ⟨a, b⟩
    apply Prod.ext
    · change Multiplicative.ofAdd (q • Multiplicative.toAdd a) = 1
      simp [nsmul_eq_mul]
    · change Multiplicative.ofAdd (q • Multiplicative.toAdd b) = 1
      simp [nsmul_eq_mul]

/-- Monotonicity of `ℚ`-dimension for finite intermediate fields of `Ω`. -/
private lemma finrank_le_of_le {K L : IntermediateField ℚ Ω}
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ L] (hKL : K ≤ L) :
    Module.finrank ℚ K ≤ Module.finrank ℚ L := by
  let _ : Algebra K L := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hmul := Module.finrank_mul_finrank ℚ K L
  have hpos : 0 < Module.finrank K L := Module.finrank_pos
  nlinarith only [hmul, hpos]

/-- Every quadratic subfield `E` of `Ω` contains a non-rational square root `z` of a nonzero
squarefree integer `d`. -/
private lemma exists_sqfree_int_of_quadratic (E : IntermediateField ℚ Ω) [FiniteDimensional ℚ E]
    (hdim : Module.finrank ℚ E = 2) :
    ∃ (d : ℤ) (z : Ω), d ≠ 0 ∧ (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 2 ∣ d)) ∧
      z ∈ E ∧ z ∉ (⊥ : IntermediateField ℚ Ω) ∧ z ^ 2 = (d : Ω) := by
  classical
  have : Algebra.IsAlgebraic ℚ Ω := AlgebraicClosure.isAlgebraic ℚ
  have hEne : E ≠ ⊥ := by
    intro hbot
    rw [hbot] at hdim
    have h1 : Module.finrank ℚ ↥(⊥ : IntermediateField ℚ Ω) = 1 :=
      IntermediateField.finrank_eq_one_iff.mpr rfl
    omega
  have hex_x : ∃ x ∈ E, x ∉ (⊥ : IntermediateField ℚ Ω) := by
    by_contra hall
    push Not at hall
    exact hEne (le_antisymm (fun x hx => hall x hx) bot_le)
  obtain ⟨x, hxE, hxbot⟩ := hex_x
  have hx_int : IsIntegral ℚ x := IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic x)
  let f : Polynomial ℚ := minpoly ℚ x
  have hf_monic : f.Monic := minpoly.monic hx_int
  have hdeg_le : f.natDegree ≤ 2 := by
    have hle : IntermediateField.adjoin ℚ ({x} : Set Ω) ≤ E :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hxE)
    have : FiniteDimensional ℚ ↥(IntermediateField.adjoin ℚ ({x} : Set Ω)) :=
      IntermediateField.adjoin.finiteDimensional hx_int
    have hdim_ad : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ ({x} : Set Ω)) = f.natDegree :=
      IntermediateField.adjoin.finrank hx_int
    let _ : Algebra ↥(IntermediateField.adjoin ℚ ({x} : Set Ω)) E :=
      (IntermediateField.inclusion hle).toRingHom.toAlgebra
    have : IsScalarTower ℚ ↥(IntermediateField.adjoin ℚ ({x} : Set Ω)) E :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : FiniteDimensional ↥(IntermediateField.adjoin ℚ ({x} : Set Ω)) E :=
      Module.Finite.of_restrictScalars_finite ℚ _ _
    have hmul := Module.finrank_mul_finrank ℚ ↥(IntermediateField.adjoin ℚ ({x} : Set Ω)) E
    have hpos : 0 < Module.finrank ↥(IntermediateField.adjoin ℚ ({x} : Set Ω)) E :=
      Module.finrank_pos
    rw [hdim_ad, hdim] at hmul
    nlinarith only [hmul, hpos]
  have hdeg_ge : 2 ≤ f.natDegree := by
    by_contra hlt
    have hpos : 0 < f.natDegree := minpoly.natDegree_pos hx_int
    have hdeg1 : f.natDegree = 1 := by omega
    have hfx : Polynomial.aeval x f = 0 := minpoly.aeval ℚ x
    have hf_eq : f = Polynomial.X + Polynomial.C (f.coeff 0) := by
      ext n
      rcases n with _ | _ | n
      · simp
      · simp [Polynomial.coeff_X, Polynomial.coeff_C, ← hdeg1, hf_monic.leadingCoeff]
        omega
      · simp [Polynomial.coeff_X,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n + 2)]
    rw [hf_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hfx
    have hx_eq : x = algebraMap ℚ Ω (-f.coeff 0) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left hfx
    exact hxbot (IntermediateField.mem_bot.mpr ⟨-f.coeff 0, hx_eq.symm⟩)
  have hdeg2 : f.natDegree = 2 := le_antisymm hdeg_le hdeg_ge
  let b : ℚ := f.coeff 1
  let c : ℚ := f.coeff 0
  have hf_eq2 : f = Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c := by
    ext n
    rcases n with _ | _ | _ | n
    · simp [c]
    · simp [b]
    · have h21 : 1 ≠ f.natDegree := by omega
      have h20 : f.natDegree ≠ 0 := by omega
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
        ← hdeg2, hf_monic.leadingCoeff, h21, h20]
    · simp [Polynomial.coeff_X_pow,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n + 3)]
  have hfx2 : x ^ 2 + algebraMap ℚ Ω b * x + algebraMap ℚ Ω c = 0 := by
    have h0 := minpoly.aeval ℚ x
    change Polynomial.aeval x f = 0 at h0
    rw [hf_eq2] at h0
    simpa [map_add, map_mul, map_pow] using h0
  let y : Ω := x + algebraMap ℚ Ω (b / 2)
  have hyE : y ∈ E := E.add_mem hxE (E.algebraMap_mem (b / 2))
  have hybot : y ∉ (⊥ : IntermediateField ℚ Ω) := by
    intro hyb
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hyb
    apply hxbot
    refine IntermediateField.mem_bot.mpr ⟨r - b / 2, ?_⟩
    rw [map_sub, hr]
    simp [y]
  let q : ℚ := b ^ 2 / 4 - c
  have hy_sq : y ^ 2 = algebraMap ℚ Ω q := by
    have h1 : y ^ 2 = x ^ 2 + algebraMap ℚ Ω b * x + algebraMap ℚ Ω (b ^ 2 / 4) := by
      have h2 : (2 : Ω) * algebraMap ℚ Ω (b / 2) = algebraMap ℚ Ω b := by
        rw [show (2 : Ω) = algebraMap ℚ Ω 2 by simp, ← map_mul]
        congr 1; ring
      have h3 : algebraMap ℚ Ω (b / 2) ^ 2 = algebraMap ℚ Ω (b ^ 2 / 4) := by
        rw [← map_pow]; congr 1; ring
      calc y ^ 2 = x ^ 2 + (2 * algebraMap ℚ Ω (b / 2)) * x + algebraMap ℚ Ω (b / 2) ^ 2 := by
            simp only [y]; ring
        _ = x ^ 2 + algebraMap ℚ Ω b * x + algebraMap ℚ Ω (b ^ 2 / 4) := by rw [h2, h3]
    rw [h1, show q = b ^ 2 / 4 - c from rfl, map_sub]
    linear_combination hfx2
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, map_zero, sq_eq_zero_iff] at hy_sq
    exact hybot (hy_sq ▸ zero_mem _)
  have hex_int : ∃ k : ℕ, 0 < k ∧ ∃ d : ℤ, d.natAbs = k ∧
      ∃ z ∈ E, z ∉ (⊥ : IntermediateField ℚ Ω) ∧ z ^ 2 = (d : Ω) := by
    let d0 : ℤ := q.num * (q.den : ℤ)
    have hd0_ne : d0 ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hq_ne) (Int.natCast_ne_zero.mpr q.den_nz)
    let z0 : Ω := ((q.den : ℚ) : Ω) * y
    have hz0E : z0 ∈ E := E.mul_mem (E.algebraMap_mem (q.den : ℚ)) hyE
    have hz0bot : z0 ∉ (⊥ : IntermediateField ℚ Ω) := by
      intro hz0b
      obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hz0b
      apply hybot
      refine IntermediateField.mem_bot.mpr ⟨r / (q.den : ℚ), ?_⟩
      rw [map_div₀, hr]
      have hden_ne : ((q.den : ℚ) : Ω) ≠ 0 := by exact_mod_cast q.den_nz
      simp [z0]
    have hz0_sq : z0 ^ 2 = (d0 : Ω) := by
      have hmul_sq : z0 ^ 2 = algebraMap ℚ Ω ((q.den : ℚ) ^ 2 * q) := by
        simp only [z0, mul_pow, hy_sq, map_mul, map_pow]; rfl
      rw [hmul_sq]
      have hrat : (q.den : ℚ) ^ 2 * q = (d0 : ℚ) := by
        have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        calc (q.den : ℚ) ^ 2 * q = (q.den : ℚ) ^ 2 * ((q.num : ℚ) / (q.den : ℚ)) := by
              rw [Rat.num_div_den q]
          _ = (d0 : ℚ) := by
              simp only [d0, Int.cast_mul, Int.cast_natCast]
              field_simp [hden0]
      rw [hrat]
      simp
    exact ⟨d0.natAbs, Int.natAbs_pos.mpr hd0_ne, d0, rfl, z0, hz0E, hz0bot, hz0_sq⟩
  obtain ⟨hk_pos, d, hd_abs, z, hzE, hzbot, hz_sq⟩ := Nat.find_spec hex_int
  have hd_ne : d ≠ 0 := Int.natAbs_ne_zero.mp (hd_abs.symm ▸ hk_pos.ne')
  have hd_sqfree : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 2 ∣ d) := by
    intro p hp hdvd
    obtain ⟨d', hd'⟩ := hdvd
    have hd'_ne : d' ≠ 0 := fun h0 => hd_ne (by rw [hd', h0, mul_zero])
    have hlt : d'.natAbs < Nat.find hex_int := by
      rw [← hd_abs, hd', Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have hp2 : 2 ≤ p := hp.two_le
      have h1 : 1 < p ^ 2 := by nlinarith only [hp2]
      have hpos' : 0 < d'.natAbs := Int.natAbs_pos.mpr hd'_ne
      nlinarith only [h1, hpos']
    have hp_ne : (p : Ω) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    let z' : Ω := z / (p : Ω)
    have hpE : (p : Ω) ∈ E := IntermediateField.natCast_mem E p
    have hz'E : z' ∈ E := E.div_mem hzE hpE
    have hz'bot : z' ∉ (⊥ : IntermediateField ℚ Ω) := by
      intro hb
      obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hb
      apply hzbot
      refine IntermediateField.mem_bot.mpr ⟨r * (p : ℚ), ?_⟩
      rw [map_mul, hr]
      simp [z', hp_ne]
    have hz'_sq : z' ^ 2 = (d' : Ω) := by
      have h1 : z' ^ 2 = z ^ 2 / (p : Ω) ^ 2 := div_pow z (p : Ω) 2
      rw [h1, hz_sq, hd', Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      field_simp [hp_ne]
    exact Nat.find_min hex_int hlt ⟨Int.natAbs_pos.mpr hd'_ne, d', rfl, z', hz'E, hz'bot, hz'_sq⟩
  exact ⟨d, z, hd_ne, hd_sqfree, hzE, hzbot, hz_sq⟩

/-- Any real quadratic subfield of `Ω` unramified at all odd primes is generated by a square root
of `2`. -/
private lemma quadratic_real_unique_ramified_only_at_two
    (emb : Ω →ₐ[ℚ] ℂ) (E : IntermediateField ℚ Ω) [FiniteDimensional ℚ E]
    (hdim : Module.finrank ℚ E = 2)
    (hunram : ∀ p : ℕ, p.Prime → p ≠ 2 → IsUnramAt E p)
    (hreal : ∀ x ∈ E, star (emb x) = emb x) :
    ∃ z ∈ E, z ^ 2 = (2 : Ω) ∧ E = IntermediateField.adjoin ℚ {z} := by
  classical
  have : Algebra.IsAlgebraic ℚ Ω := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨d, z, hd_ne, hd_sqfree, hzE, hzbot, hz_sq⟩ := exists_sqfree_int_of_quadratic E hdim
  have hno_odd : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ ((p : ℤ) ∣ d) := by
    intro p hp hp2 hdvd
    obtain ⟨d', hd'⟩ := hdvd
    have hndvd' : ¬ ((p : ℤ) ∣ d') := fun ⟨d'', hd''⟩ =>
      hd_sqfree p hp ⟨d'', by rw [hd', hd'']; ring⟩
    let zE : E := ⟨z, hzE⟩
    have hzE_sq : zE ^ 2 = (d : E) := Subtype.ext (by simpa [zE] using hz_sq)
    have hzE_int : IsIntegral ℤ zE := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C d, Polynomial.monic_X_pow_sub_C d (by norm_num), ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      simp [hzE_sq]
    let zO : 𝓞 E := ⟨zE, hzE_int⟩
    have hzO_sq : zO ^ 2 = (d : 𝓞 E) := Subtype.ext (by change zE ^ 2 = (d : E); exact hzE_sq)
    obtain ⟨P, hPmax, hPl⟩ := exists_prime_over_nat E p hp
    have : P.IsPrime := hPmax.isPrime
    have hp_mem_P : (p : 𝓞 E) ∈ P := by
      have h1 : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span rfl
      rw [hPl.over] at h1
      simpa using h1
    have hzO_mem_P : zO ∈ P := by
      have hsqP : zO ^ 2 ∈ P := by
        rw [hzO_sq, hd', Int.cast_mul, Int.cast_natCast]
        exact P.mul_mem_right (d' : 𝓞 E) hp_mem_P
      exact (hPmax.isPrime.mem_or_mem (by simpa [pow_two] using hsqP)).elim id id
    have hd_mem_P2 : (d : 𝓞 E) ∈ P ^ 2 := by
      rw [← hzO_sq, pow_two, pow_two]
      exact Ideal.mul_mem_mul hzO_mem_P hzO_mem_P
    have hcop : IsCoprime (p : ℤ) d' :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr hndvd'
    obtain ⟨u, v, huv⟩ := hcop
    have hp_mem_P2 : (p : 𝓞 E) ∈ P ^ 2 := by
      have h1 : (p : 𝓞 E) = (u : 𝓞 E) * (p : 𝓞 E) ^ 2 + (v : 𝓞 E) * (d : 𝓞 E) := by
        have h2 : (p : ℤ) = u * (p : ℤ) ^ 2 + v * d := by
          rw [hd']
          calc (p : ℤ) = (p : ℤ) * 1 := (mul_one _).symm
            _ = (p : ℤ) * (u * (p : ℤ) + v * d') := by rw [huv]
            _ = u * (p : ℤ) ^ 2 + v * ((p : ℤ) * d') := by ring
        exact_mod_cast h2
      rw [h1]
      exact (P ^ 2).add_mem
        ((P ^ 2).mul_mem_left (u : 𝓞 E) (by rw [pow_two, pow_two]; exact Ideal.mul_mem_mul hp_mem_P hp_mem_P))
        ((P ^ 2).mul_mem_left (v : 𝓞 E) hd_mem_P2)
    have hmap_le : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 E)) ≤ P ^ 2 := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, rfl, rfl⟩
      simpa using hp_mem_P2
    have hunr := hunram p hp hp2
    rw [IsUnramAt, Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one] at hunr
    have hram1 : P.ramificationIdx ℤ = 1 := hunr P hPl
    have hmap_ne : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 E)) ≠ ⊥ := by
      intro hbot
      have hmem0 : (p : 𝓞 E) ∈ (⊥ : Ideal (𝓞 E)) := by
        rw [← hbot]
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
      rw [Ideal.mem_bot] at hmem0
      exact hp.ne_zero (Nat.cast_eq_zero.mp hmem0)
    have hPne : P ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.mem_bot] at hp_mem_P
      exact hp.ne_zero (Nat.cast_eq_zero.mp hp_mem_P)
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      (Ideal.span {(p : ℤ)}) P hmap_ne] at hram1
    have hdvd_ideal : P ^ 2 ∣ (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 E)) :=
      Ideal.dvd_iff_le.mpr hmap_le
    have hP2_ne : P ^ 2 ≠ ⊥ := pow_ne_zero 2 hPne
    have hle_fac := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hP2_ne hmap_ne).mp hdvd_ideal
    have hPprime : Prime P := (Ideal.prime_iff_isPrime hPne).mpr inferInstance
    have hcount_le : (UniqueFactorizationMonoid.normalizedFactors (P ^ 2)).count P ≤
        (UniqueFactorizationMonoid.normalizedFactors
          ((Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 E)))).count P :=
      Multiset.count_le_of_le P hle_fac
    have hcount2 : (UniqueFactorizationMonoid.normalizedFactors (P ^ 2)).count P = 2 := by
      rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hPprime.irreducible,
        normalize_eq, Multiset.count_singleton_self]
    omega
  have hd_abs_dvd2 : d.natAbs ∣ 2 := by
    have honly2 : ∀ p : ℕ, p.Prime → p ∣ d.natAbs → p = 2 := by
      intro p hp hdvd
      by_contra hp2
      exact hno_odd p hp hp2 (Int.natCast_dvd.mpr hdvd)
    have h4 : ¬ 4 ∣ d.natAbs := fun h =>
      hd_sqfree 2 Nat.prime_two (Int.natCast_dvd.mpr (by simpa using h))
    refine (Nat.dvd_iff_prime_pow_dvd_dvd 2 d.natAbs).mpr fun p a hp hpa => ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have hp_dvd : p ∣ d.natAbs := (dvd_pow_self p ha.ne').trans hpa
      have hp2 : p = 2 := honly2 p hp hp_dvd
      subst hp2
      have ha1 : a = 1 := by
        by_contra hne1
        have hge2 : 2 ≤ a := by omega
        exact h4 ((Nat.pow_dvd_pow 2 hge2).trans hpa)
      rw [ha1, pow_one]
  have hd_nonneg : 0 ≤ d := by
    have hrz : star (emb z) = emb z := hreal z hzE
    have him : (emb z).im = 0 := by
      have h1 : (star (emb z)).im = (emb z).im := congrArg Complex.im hrz
      simp only [Complex.star_def, Complex.conj_im] at h1
      linarith
    have hsq_re : ((emb z) ^ 2).re = (emb z).re ^ 2 := by
      simp [sq, Complex.mul_re, him]
    have hsq_d : (emb z) ^ 2 = (d : ℂ) := by
      rw [← map_pow, hz_sq, map_intCast]
    have hd_re : (d : ℝ) = (emb z).re ^ 2 := by
      have := congrArg Complex.re hsq_d
      rw [hsq_re, Complex.intCast_re] at this
      exact this.symm
    have : (0 : ℝ) ≤ (d : ℝ) := by rw [hd_re]; exact sq_nonneg _
    exact_mod_cast this
  have hd_ne1 : d ≠ 1 := by
    intro hd1
    rw [hd1, Int.cast_one] at hz_sq
    have h0 : (z - 1) * (z + 1) = 0 := by linear_combination hz_sq
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact hzbot ((sub_eq_zero.mp h1) ▸ one_mem _)
    · exact hzbot ((eq_neg_of_add_eq_zero_left h2) ▸ neg_mem (one_mem _))
  have hd_eq2 : d = 2 := by
    have hle : d.natAbs ≤ 2 := Nat.le_of_dvd (by norm_num) hd_abs_dvd2
    omega
  rw [hd_eq2, Int.cast_ofNat] at hz_sq
  refine ⟨z, hzE, hz_sq, ?_⟩
  have hz_int : IsIntegral ℚ z := IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic z)
  have hle : IntermediateField.adjoin ℚ ({z} : Set Ω) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hzE)
  have : FiniteDimensional ℚ ↥(IntermediateField.adjoin ℚ ({z} : Set Ω)) :=
    IntermediateField.adjoin.finiteDimensional hz_int
  have hdim_ad_ne1 : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ ({z} : Set Ω)) ≠ 1 := by
    intro h1
    have hbot := IntermediateField.finrank_eq_one_iff.mp h1
    have hzmem : z ∈ IntermediateField.adjoin ℚ ({z} : Set Ω) :=
      IntermediateField.subset_adjoin ℚ _ rfl
    rw [hbot] at hzmem
    exact hzbot hzmem
  let _ : Algebra ↥(IntermediateField.adjoin ℚ ({z} : Set Ω)) E :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower ℚ ↥(IntermediateField.adjoin ℚ ({z} : Set Ω)) E :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional ↥(IntermediateField.adjoin ℚ ({z} : Set Ω)) E :=
    Module.Finite.of_restrictScalars_finite ℚ _ _
  have hmul := Module.finrank_mul_finrank ℚ ↥(IntermediateField.adjoin ℚ ({z} : Set Ω)) E
  rw [hdim] at hmul
  have hpos_ad : 0 < Module.finrank ℚ ↥(IntermediateField.adjoin ℚ ({z} : Set Ω)) := Module.finrank_pos
  have hpos_rel : 0 < Module.finrank ↥(IntermediateField.adjoin ℚ ({z} : Set Ω)) E := Module.finrank_pos
  have hrel1 : Module.finrank ↥(IntermediateField.adjoin ℚ ({z} : Set Ω)) E = 1 := by
    have : 2 ≤ Module.finrank ℚ ↥(IntermediateField.adjoin ℚ ({z} : Set Ω)) := by omega
    nlinarith only [hmul, this, hpos_rel]
  have hdim_eq : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ ({z} : Set Ω)) =
      Module.finrank ℚ E := by
    rw [hdim]; nlinarith only [hmul, hrel1]
  exact (IntermediateField.eq_of_le_of_finrank_eq hle hdim_eq).symm

/-- Complex conjugation induces an involution on any finite Galois subfield `L` of `Ω`. -/
private lemma exists_conj_aut (emb : Ω →ₐ[ℚ] ℂ) (L : IntermediateField ℚ Ω)
    [FiniteDimensional ℚ L] [IsGalois ℚ L] :
    ∃ conjL : L ≃ₐ[ℚ] L, conjL * conjL = 1 ∧ ∀ x : L, emb (conjL x) = star (emb x) := by
  classical
  let f : L →ₐ[ℚ] ℂ := emb.comp L.val
  let cC : ℂ ≃ₐ[ℚ] ℂ :=
    { starRingEnd ℂ with
      invFun := starRingEnd ℂ
      left_inv := star_star
      right_inv := star_star
      commutes' := fun q => by simp }
  let f' : L →ₐ[ℚ] ℂ := cC.toAlgHom.comp f
  have hrange : ∀ x : L, ∃ y : L, f y = f' x := by
    intro x
    let p : Polynomial ℚ := minpoly ℚ x
    have hx_int : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    have hmonic : p.Monic := minpoly.monic hx_int
    have hsplits : (p.map (algebraMap ℚ L)).Splits := Normal.splits (inferInstance : Normal ℚ L) x
    have hprodL : p.map (algebraMap ℚ L) =
        ((p.map (algebraMap ℚ L)).roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
      hsplits.eq_prod_roots_of_monic (hmonic.map (algebraMap ℚ L))
    have hmapf : (p.map (algebraMap ℚ L)).map f.toRingHom = p.map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
      ext q; simp [f]
    have hprodC : p.map (algebraMap ℚ ℂ) =
        ((p.map (algebraMap ℚ L)).roots.map fun r => Polynomial.X - Polynomial.C (f r)).prod := by
      conv_lhs => rw [← hmapf, hprodL]
      rw [Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun r _ => ?_
      simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have hroot : (p.map (algebraMap ℚ ℂ)).eval (f' x) = 0 := by
      rw [Polynomial.eval_map_algebraMap]
      change Polynomial.aeval (cC (f x)) p = 0
      rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero, map_zero]
    rw [hprodC, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hroot
    obtain ⟨q, hq_mem, hq0⟩ := Multiset.mem_map.mp hroot
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hq_mem
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
    exact ⟨r, hq0.symm⟩
  let gFun : L → L := fun x => Classical.choose (hrange x)
  have hgSpec : ∀ x : L, f (gFun x) = f' x := fun x => Classical.choose_spec (hrange x)
  have hfinj : Function.Injective f := f.injective
  let gAlg : L →ₐ[ℚ] L :=
    { toFun := gFun
      map_one' := hfinj (by rw [hgSpec, map_one, map_one])
      map_mul' := fun x y => hfinj (by rw [hgSpec, map_mul, map_mul, hgSpec, hgSpec])
      map_zero' := hfinj (by rw [hgSpec, map_zero, map_zero])
      map_add' := fun x y => hfinj (by rw [hgSpec, map_add, map_add, hgSpec, hgSpec])
      commutes' := fun q => hfinj (by
        rw [hgSpec]
        change cC (f (algebraMap ℚ L q)) = f (algebraMap ℚ L q)
        rw [AlgHom.commutes, AlgEquiv.commutes]) }
  have hinv : gAlg.comp gAlg = AlgHom.id ℚ L := by
    apply AlgHom.ext
    intro x
    apply hfinj
    change f (gFun (gFun x)) = f x
    rw [hgSpec]
    change cC (f (gFun x)) = f x
    rw [hgSpec]
    change star (star (f x)) = f x
    exact star_star (f x)
  let conjL : L ≃ₐ[ℚ] L := AlgEquiv.ofAlgHom gAlg gAlg hinv hinv
  refine ⟨conjL, ?_, ?_⟩
  · apply AlgEquiv.ext
    intro x
    exact AlgHom.congr_fun hinv x
  · intro x
    exact hgSpec x

/-- A totally real finite abelian Galois subfield `Lp` of `Ω` unramified outside `2` has no
`ℤ/2 × ℤ/2` Galois quotient. -/
private lemma real_no_zmod_two_sq (emb : Ω →ₐ[ℚ] ℂ) (Lp : IntermediateField ℚ Ω)
    [FiniteDimensional ℚ Lp] [IsGalois ℚ Lp]
    (hLp_unram : ∀ p : ℕ, p.Prime → p ≠ 2 → IsUnramAt Lp p)
    (hLp_real : ∀ x ∈ Lp, star (emb x) = emb x) :
    ∀ (H : Subgroup (Lp ≃ₐ[ℚ] Lp)) [H.Normal], H.index = 2 ^ 2 →
      ∃ g : (Lp ≃ₐ[ℚ] Lp) ⧸ H, g ^ 2 ≠ 1 := by
  classical
  intro H _ hidx
  by_contra hall
  push Not at hall
  let Q := (Lp ≃ₐ[ℚ] Lp) ⧸ H
  have hQcard : Nat.card Q = 4 := by
    rw [← Subgroup.index_eq_card]; simpa using hidx
  have : Fintype Q := Fintype.ofFinite Q
  have hex1 : ∃ a : Q, a ≠ 1 := by
    by_contra h
    push Not at h
    have : Nat.card Q ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      have : Subsingleton Q := ⟨fun x y => (h x).trans (h y).symm⟩
      exact Fintype.card_le_one_iff_subsingleton.mpr this
    omega
  obtain ⟨a, ha1⟩ := hex1
  have hex2 : ∃ b : Q, b ≠ 1 ∧ b ≠ a := by
    by_contra h
    push Not at h
    have hcard_le2 : Fintype.card Q ≤ 2 := by
      have hsub : (Finset.univ : Finset Q) ⊆ {1, a} := fun x _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hx1 : x = 1
        · exact Or.inl hx1
        · exact Or.inr (h x hx1)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Nat.card_eq_fintype_card] at hQcard
    omega
  obtain ⟨b, hb1, hba⟩ := hex2
  let A : Subgroup Q := Subgroup.zpowers a
  let B : Subgroup Q := Subgroup.zpowers b
  have hA_card : Nat.card A = 2 := by
    rw [Nat.card_zpowers]
    have hdvd : orderOf a ∣ 2 := orderOf_dvd_of_pow_eq_one (hall a)
    have hne1 : orderOf a ≠ 1 := fun h => ha1 (orderOf_eq_one_iff.mp h)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact absurd h1 hne1
    · exact h2
  have hB_card : Nat.card B = 2 := by
    rw [Nat.card_zpowers]
    have hdvd : orderOf b ∣ 2 := orderOf_dvd_of_pow_eq_one (hall b)
    have hne1 : orderOf b ≠ 1 := fun h => hb1 (orderOf_eq_one_iff.mp h)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact absurd h1 hne1
    · exact h2
  have hAB_ne : A ≠ B := by
    intro heq
    have haB : a ∈ B := heq ▸ Subgroup.mem_zpowers a
    obtain ⟨k, hk⟩ := haB
    have hord : orderOf b = 2 := by rw [← Nat.card_zpowers]; exact hB_card
    have ha_eq : b ^ (k % (2 : ℤ)) = a := by
      have h1 : b ^ k = a := hk
      rwa [← zpow_mod_orderOf, hord] at h1
    have hmod : k % (2 : ℤ) = 0 ∨ k % (2 : ℤ) = 1 := by omega
    rcases hmod with h0 | h1
    · rw [h0, zpow_zero] at ha_eq; exact ha1 ha_eq.symm
    · rw [h1, zpow_one] at ha_eq; exact hba ha_eq
  let H₁ : Subgroup (Lp ≃ₐ[ℚ] Lp) := A.comap (QuotientGroup.mk' H)
  let H₂ : Subgroup (Lp ≃ₐ[ℚ] Lp) := B.comap (QuotientGroup.mk' H)
  have hH12_ne : H₁ ≠ H₂ := by
    intro heq
    apply hAB_ne
    ext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    change g ∈ H₁ ↔ g ∈ H₂
    rw [heq]
  have hidx1 : H₁.index = 2 := by
    rw [Subgroup.index_comap_of_surjective A QuotientGroup.mk_surjective]
    have hmul := A.card_mul_index
    rw [hA_card, hQcard] at hmul
    omega
  have hidx2 : H₂.index = 2 := by
    rw [Subgroup.index_comap_of_surjective B QuotientGroup.mk_surjective]
    have hmul := B.card_mul_index
    rw [hB_card, hQcard] at hmul
    omega
  let E₁ : IntermediateField ℚ Ω := (IntermediateField.fixedField H₁).map Lp.val
  let E₂ : IntermediateField ℚ Ω := (IntermediateField.fixedField H₂).map Lp.val
  have hE1_le : E₁ ≤ Lp := fun x ⟨y, _, hy⟩ => hy ▸ y.2
  have hE2_le : E₂ ≤ Lp := fun x ⟨y, _, hy⟩ => hy ▸ y.2
  let e1 : IntermediateField.fixedField H₁ ≃ₐ[ℚ] E₁ := IntermediateField.equivMap _ Lp.val
  let e2 : IntermediateField.fixedField H₂ ≃ₐ[ℚ] E₂ := IntermediateField.equivMap _ Lp.val
  have : FiniteDimensional ℚ E₁ := Module.Finite.equiv e1.toLinearEquiv
  have : FiniteDimensional ℚ E₂ := Module.Finite.equiv e2.toLinearEquiv
  have hE1_dim : Module.finrank ℚ E₁ = 2 := by
    rw [← LinearEquiv.finrank_eq e1.toLinearEquiv]
    have hmul := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField H₁) Lp
    rw [IntermediateField.finrank_fixedField_eq_card, ← IsGalois.card_aut_eq_finrank ℚ Lp] at hmul
    have h2 := H₁.card_mul_index
    rw [hidx1] at h2
    have hpos : 0 < Nat.card H₁ := Nat.card_pos
    nlinarith only [hmul, h2, hpos]
  have hE2_dim : Module.finrank ℚ E₂ = 2 := by
    rw [← LinearEquiv.finrank_eq e2.toLinearEquiv]
    have hmul := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField H₂) Lp
    rw [IntermediateField.finrank_fixedField_eq_card, ← IsGalois.card_aut_eq_finrank ℚ Lp] at hmul
    have h2 := H₂.card_mul_index
    rw [hidx2] at h2
    have hpos : 0 < Nat.card H₂ := Nat.card_pos
    nlinarith only [hmul, h2, hpos]
  obtain ⟨z₁, _, hz₁2, hE1_eq⟩ := quadratic_real_unique_ramified_only_at_two emb E₁ hE1_dim
    (fun p hp hp2 => isUnramAt_of_le hE1_le p (hLp_unram p hp hp2))
    (fun x hx => hLp_real x (hE1_le hx))
  obtain ⟨z₂, _, hz₂2, hE2_eq⟩ := quadratic_real_unique_ramified_only_at_two emb E₂ hE2_dim
    (fun p hp hp2 => isUnramAt_of_le hE2_le p (hLp_unram p hp hp2))
    (fun x hx => hLp_real x (hE2_le hx))
  have hE12_eq : E₁ = E₂ := by
    rw [hE1_eq, hE2_eq]
    have h0 : (z₁ - z₂) * (z₁ + z₂) = 0 := by linear_combination hz₁2 - hz₂2
    rcases mul_eq_zero.mp h0 with hsub | hadd
    · rw [sub_eq_zero.mp hsub]
    · have hz1 : z₁ = -z₂ := eq_neg_of_add_eq_zero_left hadd
      rw [hz1]
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact neg_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton z₂))
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        have hmem : -z₂ ∈ IntermediateField.adjoin ℚ ({-z₂} : Set Ω) :=
          IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton (-z₂))
        simpa using neg_mem hmem
  have hfix_eq : IntermediateField.fixedField H₁ = IntermediateField.fixedField H₂ := by
    ext y
    constructor
    · intro hy
      have hmem : (y : Ω) ∈ E₂ := hE12_eq ▸ ⟨y, hy, rfl⟩
      obtain ⟨y', hy', hy'y⟩ := hmem
      have : y' = y := Subtype.ext hy'y
      rwa [← this]
    · intro hy
      have hmem : (y : Ω) ∈ E₁ := hE12_eq.symm ▸ ⟨y, hy, rfl⟩
      obtain ⟨y', hy', hy'y⟩ := hmem
      have : y' = y := Subtype.ext hy'y
      rwa [← this]
  apply hH12_ne
  have := congrArg IntermediateField.fixingSubgroup hfix_eq
  rwa [IntermediateField.fixingSubgroup_fixedField, IntermediateField.fixingSubgroup_fixedField] at this

/-- Kronecker-Weber for abelian `2`-power extensions ramified only at `2`. -/
private lemma kw_two_power (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (hab : ∀ g h : K ≃ₐ[ℚ] K, g * h = h * g)
    (hpow : ∃ r : ℕ, Module.finrank ℚ K = 2 ^ r)
    (hunram : ∀ p : ℕ, p.Prime → p ≠ 2 → IsUnramAt K p) :
    ∃ n : ℕ, 0 < n ∧ K ≤ cyc n := by
  classical
  have : Algebra.IsAlgebraic ℚ Ω := AlgebraicClosure.isAlgebraic ℚ
  rcases hpow with ⟨r, hr⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · refine ⟨1, one_pos, ?_⟩
    rw [pow_zero] at hr
    rw [IntermediateField.finrank_eq_one_iff.mp hr]
    exact bot_le
  let m : ℕ := 2 ^ (r + 2)
  have hm_pos : 0 < m := pow_pos (by norm_num) (r + 2)
  have : NeZero m := ⟨hm_pos.ne'⟩
  let C : IntermediateField ℚ Ω := cyc m
  have : FiniteDimensional ℚ C := inferInstance
  have : IsGalois ℚ C := inferInstance
  let eZ : (C ≃ₐ[ℚ] C) ≃* (ZMod m)ˣ := IsCyclotomicExtension.Rat.galEquivZMod m C
  have hC_ab : ∀ g h : C ≃ₐ[ℚ] C, g * h = h * g := fun g h =>
    eZ.injective (by rw [map_mul, map_mul, mul_comm])
  have hC_dim : Module.finrank ℚ C = 2 ^ (r + 1) := by
    rw [← IsGalois.card_aut_eq_finrank ℚ C, Nat.card_congr eZ.toEquiv,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_two (by omega : 0 < r + 2)]
    simp [pow_succ]
  have hC_exp : ∀ σ : C ≃ₐ[ℚ] C, σ ^ (2 ^ r) = 1 := fun σ =>
    eZ.injective (by rw [map_pow, map_one]; exact zmod_two_pow_units_pow_eq_one r hr_pos (eZ σ))
  have hK_exp : ∀ σ : K ≃ₐ[ℚ] K, σ ^ (2 ^ r) = 1 := fun σ => by
    have : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite _
    have hcard : Fintype.card (K ≃ₐ[ℚ] K) = 2 ^ r := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ K, hr]
    rw [← hcard]; exact pow_card_eq_one
  let L : IntermediateField ℚ Ω := K ⊔ C
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K C
  have : IsGalois ℚ L := isGalois_sup K C
  obtain ⟨resK, resC, hemb_inj, _, _⟩ := exists_gal_sup_embed K C
  let embG := MonoidHom.prod resK resC
  have hLab : ∀ g h : L ≃ₐ[ℚ] L, g * h = h * g := fun g h =>
    hemb_inj (Prod.ext (by change resK (g * h) = resK (h * g); rw [map_mul, map_mul, hab])
      (by change resC (g * h) = resC (h * g); rw [map_mul, map_mul, hC_ab]))
  have hL_exp : ∀ σ : L ≃ₐ[ℚ] L, σ ^ (2 ^ r) = 1 := fun σ =>
    hemb_inj (Prod.ext
      (by change resK (σ ^ (2 ^ r)) = resK 1; rw [map_pow, map_one]; exact hK_exp (resK σ))
      (by change resC (σ ^ (2 ^ r)) = resC 1; rw [map_pow, map_one]; exact hC_exp (resC σ)))
  have hL_pow : ∃ u : ℕ, Module.finrank ℚ L = 2 ^ u := by
    have hdvd : Nat.card (L ≃ₐ[ℚ] L) ∣ Nat.card ((K ≃ₐ[ℚ] K) × (C ≃ₐ[ℚ] C)) := by
      rw [← Nat.card_range_of_injective hemb_inj]
      exact Subgroup.card_subgroup_dvd_card embG.range
    rw [IsGalois.card_aut_eq_finrank ℚ L, Nat.card_prod,
      IsGalois.card_aut_eq_finrank ℚ K, IsGalois.card_aut_eq_finrank ℚ C,
      hr, hC_dim, ← pow_add] at hdvd
    obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    exact ⟨u, hu⟩
  have hL_unram : ∀ p : ℕ, p.Prime → p ≠ 2 → IsUnramAt L p := fun p hp hp2 => by
    have hndvd : ¬ p ∣ m := fun hd =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
    exact isUnramAt_sup p hp (hunram p hp hp2) (isUnramAt_cyc_of_not_dvd m p hp hndvd)
  let emb : Ω →ₐ[ℚ] ℂ := IsAlgClosed.lift (R := ℚ) (S := Ω) (M := ℂ)
  obtain ⟨conjL, hconj2, hconj_spec⟩ := exists_conj_aut emb L
  let J : Subgroup (L ≃ₐ[ℚ] L) := Subgroup.zpowers conjL
  have hJ_le2 : Nat.card J ≤ 2 := by
    have hord : orderOf conjL ∣ 2 := orderOf_dvd_of_pow_eq_one (by simpa [sq] using hconj2)
    rw [Nat.card_zpowers]
    exact Nat.le_of_dvd (by norm_num) hord
  let _ : CommGroup (L ≃ₐ[ℚ] L) := { (inferInstance : Group (L ≃ₐ[ℚ] L)) with mul_comm := hLab }
  have : J.Normal := Subgroup.normal_of_isMulCommutative J
  let LpL : IntermediateField ℚ L := IntermediateField.fixedField J
  have : IsGalois ℚ LpL := IsGalois.of_fixedField_normal_subgroup J
  let Lp : IntermediateField ℚ Ω := LpL.map L.val
  let eLp : LpL ≃ₐ[ℚ] Lp := IntermediateField.equivMap LpL L.val
  have : FiniteDimensional ℚ Lp := Module.Finite.equiv eLp.toLinearEquiv
  have : IsGalois ℚ Lp := IsGalois.of_algEquiv eLp
  have hLp_le : Lp ≤ L := fun x ⟨y, _, hy⟩ => hy ▸ y.2
  have hLp_mul : Module.finrank ℚ Lp * Nat.card J = Module.finrank ℚ L := by
    rw [← LinearEquiv.finrank_eq eLp.toLinearEquiv]
    have h1 := Module.finrank_mul_finrank ℚ LpL L
    rwa [IntermediateField.finrank_fixedField_eq_card] at h1
  let eQLp : ((L ≃ₐ[ℚ] L) ⧸ J) ≃* (LpL ≃ₐ[ℚ] LpL) := IsGalois.normalAutEquivQuotient J
  let eAutLp : (LpL ≃ₐ[ℚ] LpL) ≃* (Lp ≃ₐ[ℚ] Lp) := AlgEquiv.autCongr eLp
  let qHom : (L ≃ₐ[ℚ] L) →* (Lp ≃ₐ[ℚ] Lp) :=
    (eAutLp.toMonoidHom.comp eQLp.toMonoidHom).comp (QuotientGroup.mk' J)
  have hqSurj : Function.Surjective qHom :=
    (eAutLp.surjective.comp eQLp.surjective).comp QuotientGroup.mk_surjective
  have hLp_ab : ∀ g h : Lp ≃ₐ[ℚ] Lp, g * h = h * g := fun g h => by
    obtain ⟨g', rfl⟩ := hqSurj g
    obtain ⟨h', rfl⟩ := hqSurj h
    rw [← map_mul, ← map_mul, hLab g' h']
  have hLp_exp : ∀ σ : Lp ≃ₐ[ℚ] Lp, σ ^ (2 ^ r) = 1 := fun σ => by
    obtain ⟨σ', rfl⟩ := hqSurj σ
    rw [← map_pow, hL_exp σ', map_one]
  have hLp_pow : ∃ u' : ℕ, Nat.card (Lp ≃ₐ[ℚ] Lp) = 2 ^ u' := by
    rcases hL_pow with ⟨u, hu⟩
    have hdvd : Module.finrank ℚ Lp ∣ 2 ^ u := ⟨Nat.card J, hu.symm.trans hLp_mul.symm⟩
    obtain ⟨u', _, hu'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    exact ⟨u', by rw [IsGalois.card_aut_eq_finrank ℚ Lp, hu']⟩
  have hLp_real : ∀ x ∈ Lp, star (emb x) = emb x := by
    rintro x ⟨y, hy, rfl⟩
    have hfix : conjL y = y := hy ⟨conjL, Subgroup.mem_zpowers conjL⟩
    have h1 := hconj_spec y
    rw [hfix] at h1
    exact h1.symm
  have hLp_unram : ∀ p : ℕ, p.Prime → p ≠ 2 → IsUnramAt Lp p := fun p hp hp2 =>
    isUnramAt_of_le hLp_le p (hL_unram p hp hp2)
  let _ : CommGroup (Lp ≃ₐ[ℚ] Lp) :=
    { (inferInstance : Group (Lp ≃ₐ[ℚ] Lp)) with mul_comm := hLp_ab }
  have hLp_cyc : IsCyclic (Lp ≃ₐ[ℚ] Lp) :=
    isCyclic_of_no_prime_sq_quotient 2 Nat.prime_two hLp_pow fun H hidx =>
      have : H.Normal := Subgroup.normal_of_isMulCommutative H
      real_no_zmod_two_sq emb Lp hLp_unram hLp_real H hidx
  have hLp_le_dim : Module.finrank ℚ Lp ≤ 2 ^ r := by
    rw [← IsGalois.card_aut_eq_finrank ℚ Lp]
    obtain ⟨g, hg⟩ := hLp_cyc
    have hord : orderOf g = Nat.card (Lp ≃ₐ[ℚ] Lp) := by
      rw [← Nat.card_zpowers, show Subgroup.zpowers g = ⊤ from eq_top_iff.mpr fun x _ => hg x]
      exact Nat.card_congr (Equiv.Set.univ _)
    rw [← hord]
    exact Nat.le_of_dvd (pow_pos (by norm_num) r) (orderOf_dvd_of_pow_eq_one (hLp_exp g))
  have hL_le_C : Module.finrank ℚ L ≤ Module.finrank ℚ C := by
    rw [hC_dim, ← hLp_mul, pow_succ]
    exact Nat.mul_le_mul hLp_le_dim hJ_le2
  have hL_ge_C : Module.finrank ℚ C ≤ Module.finrank ℚ L :=
    finrank_le_of_le (le_sup_right : C ≤ L)
  have hLC_eq : C = L :=
    IntermediateField.eq_of_le_of_finrank_eq le_sup_right (le_antisymm hL_ge_C hL_le_C)
  refine ⟨m, hm_pos, ?_⟩
  exact le_sup_left.trans hLC_eq.symm.le

end TwoPowerCase

section OddPrimePowerCase

/-- For an odd prime `q` and `r ≥ 1`, there exists an abelian Galois subfield `F ≤ cyc (q^(r+1))`
of degree `q^r` over `ℚ`, unramified outside `q`. -/
private lemma exists_odd_prime_pow_cyc_subfield (q r : ℕ) (hq : q.Prime) (hr : 0 < r) :
    ∃ (F : IntermediateField ℚ Ω) (_ : FiniteDimensional ℚ F) (_ : IsGalois ℚ F),
      F ≤ cyc (q ^ (r + 1)) ∧
      Module.finrank ℚ F = q ^ r ∧
      (∀ g h : F ≃ₐ[ℚ] F, g * h = h * g) ∧
      (∀ p : ℕ, p.Prime → p ≠ q → IsUnramAt F p) := by
  classical
  let m : ℕ := q ^ (r + 1)
  have hm_pos : 0 < m := pow_pos hq.pos (r + 1)
  have : NeZero m := ⟨hm_pos.ne'⟩
  let C : IntermediateField ℚ Ω := cyc m
  have : FiniteDimensional ℚ C := inferInstance
  have : IsGalois ℚ C := inferInstance
  let eZ : (C ≃ₐ[ℚ] C) ≃* (ZMod m)ˣ := IsCyclotomicExtension.Rat.galEquivZMod m C
  have hGcard : Nat.card (ZMod m)ˣ = q ^ r * (q - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hq (by omega : 0 < r + 1)]
    simp
  -- Split (ZMod m)ˣ into its (q-1)-torsion H and q^r-torsion S
  let a : ℕ := q - 1
  let b : ℕ := q ^ r
  have ha_pos : 0 < a := by have := hq.two_le; omega
  have hb_pos : 0 < b := pow_pos hq.pos r
  have hcop : Nat.Coprime a b := by
    refine Nat.Coprime.pow_right r ?_
    have h1 : Nat.Coprime (q - 1) q := by
      have : q = (q - 1) + 1 := by have := hq.two_le; omega
      conv_rhs => rw [this]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact h1
  let H : Subgroup (ZMod m)ˣ :=
    { carrier := {x | x ^ a = 1}
      mul_mem' := fun hx hy => by
        show ( _ * _ ) ^ a = 1
        rw [mul_pow, hx, hy, one_mul]
      one_mem' := one_pow a
      inv_mem' := fun hx => by
        show ( _⁻¹ ) ^ a = 1
        rw [inv_pow, hx, inv_one] }
  let S : Subgroup (ZMod m)ˣ :=
    { carrier := {x | x ^ b = 1}
      mul_mem' := fun hx hy => by
        show ( _ * _ ) ^ b = 1
        rw [mul_pow, hx, hy, one_mul]
      one_mem' := one_pow b
      inv_mem' := fun hx => by
        show ( _⁻¹ ) ^ b = 1
        rw [inv_pow, hx, inv_one] }
  have hHS_disj : ∀ x : (ZMod m)ˣ, x ∈ H → x ∈ S → x = 1 := by
    intro x hxH hxS
    have hord1 : orderOf x ∣ a := orderOf_dvd_of_pow_eq_one hxH
    have hord2 : orderOf x ∣ b := orderOf_dvd_of_pow_eq_one hxS
    have hord : orderOf x ∣ Nat.gcd a b := Nat.dvd_gcd hord1 hord2
    rw [hcop.gcd_eq_one, Nat.dvd_one] at hord
    exact orderOf_eq_one_iff.mp hord
  -- Multiplication H × S → (ZMod m)ˣ is bijective
  let mulMap : H × S → (ZMod m)ˣ := fun p => p.1.1 * p.2.1
  have hmul_inj : Function.Injective mulMap := by
    intro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ heq
    have h1 : x₁ * x₂⁻¹ = y₂ * y₁⁻¹ := by
      have : x₁ * y₁ = x₂ * y₂ := heq
      calc x₁ * x₂⁻¹ = (x₁ * y₁) * y₁⁻¹ * x₂⁻¹ := by group
        _ = (x₂ * y₂) * y₁⁻¹ * x₂⁻¹ := by rw [this]
        _ = (x₂ * x₂⁻¹) * (y₂ * y₁⁻¹) := by ac_rfl
        _ = y₂ * y₁⁻¹ := by simp
    have hmemH : x₁ * x₂⁻¹ ∈ H := H.mul_mem hx₁ (H.inv_mem hx₂)
    have hmemS : x₁ * x₂⁻¹ ∈ S := h1 ▸ S.mul_mem hy₂ (S.inv_mem hy₁)
    have htriv : x₁ * x₂⁻¹ = 1 := hHS_disj _ hmemH hmemS
    have hx_eq : x₁ = x₂ := mul_inv_eq_one.mp htriv
    have hy_eq : y₁ = y₂ := by
      have : y₂ * y₁⁻¹ = 1 := h1.symm.trans htriv
      exact (mul_inv_eq_one.mp this).symm
    exact Prod.ext (Subtype.ext hx_eq) (Subtype.ext hy_eq)
  have hmul_surj : Function.Surjective mulMap := by
    intro g
    have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    obtain ⟨u, v, huv⟩ := hcopZ
    have hgab : g ^ (b * a) = 1 := by
      rw [← hGcard, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    have h1 : (g ^ (v * (b : ℤ))) ^ a = 1 := by
      rw [← zpow_natCast, ← zpow_mul]
      have : v * (b : ℤ) * (a : ℤ) = ((b * a : ℕ) : ℤ) * v := by push_cast; ring
      rw [this, zpow_mul, zpow_natCast, hgab, one_zpow]
    have h2 : (g ^ (u * (a : ℤ))) ^ b = 1 := by
      rw [← zpow_natCast, ← zpow_mul]
      have : u * (a : ℤ) * (b : ℤ) = ((b * a : ℕ) : ℤ) * u := by push_cast; ring
      rw [this, zpow_mul, zpow_natCast, hgab, one_zpow]
    refine ⟨⟨⟨g ^ (v * (b : ℤ)), h1⟩, ⟨g ^ (u * (a : ℤ)), h2⟩⟩, ?_⟩
    show g ^ (v * (b : ℤ)) * g ^ (u * (a : ℤ)) = g
    rw [← zpow_add, add_comm, huv, zpow_one]
  have hcard_mul : Nat.card H * Nat.card S = b * a := by
    rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective mulMap ⟨hmul_inj, hmul_surj⟩), hGcard]
  have hH_not_dvd : ¬ q ∣ Nat.card H := by
    intro hd
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨⟨x, hx⟩, hord⟩ := exists_prime_orderOf_dvd_card' (G := H) q hd
    have hord_x : orderOf x = q := by
      rw [← Subgroup.orderOf_coe (⟨x, hx⟩ : H)] at hord
      exact hord
    have hq_dvd_a : q ∣ a := hord_x ▸ orderOf_dvd_of_pow_eq_one hx
    have hle : q ≤ a := Nat.le_of_dvd ha_pos hq_dvd_a
    omega
  have hb_dvd_S : b ∣ Nat.card S := by
    have hcopH : Nat.Coprime b (Nat.card H) :=
      Nat.Coprime.pow_left r ((hq.coprime_iff_not_dvd).mpr hH_not_dvd)
    exact hcopH.dvd_of_dvd_mul_left ⟨a, hcard_mul⟩
  have hS_dvd_b : Nat.card S ∣ b := by
    have hS_pow : ∀ p : ℕ, p.Prime → p ∣ Nat.card S → p = q := by
      intro p hp hd
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨⟨x, hx⟩, hord⟩ := exists_prime_orderOf_dvd_card' (G := S) p hd
      have hord_x : orderOf x = p := by
        rw [← Subgroup.orderOf_coe (⟨x, hx⟩ : S)] at hord
        exact hord
      have hp_dvd_b : p ∣ q ^ r := hord_x ▸ orderOf_dvd_of_pow_eq_one hx
      exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hp_dvd_b)
    have hS_cop_a : Nat.Coprime (Nat.card S) a := by
      refine Nat.coprime_of_dvd fun p hp hpS hpa => ?_
      have hpq : p = q := hS_pow p hp hpS
      subst hpq
      have hle : p ≤ a := Nat.le_of_dvd ha_pos hpa
      omega
    exact hS_cop_a.dvd_of_dvd_mul_right ⟨Nat.card H, by linarith only [hcard_mul]⟩
  have hS_eq : Nat.card S = b := Nat.dvd_antisymm hS_dvd_b hb_dvd_S
  have hH_eq : Nat.card H = a := by
    rw [hS_eq] at hcard_mul
    exact Nat.eq_of_mul_eq_mul_right hb_pos (by linarith only [hcard_mul])
  -- Pull H back to Gal(C/ℚ) and take its fixed field
  let HC : Subgroup (C ≃ₐ[ℚ] C) := H.comap eZ.toMonoidHom
  have hC_ab : ∀ g h : C ≃ₐ[ℚ] C, g * h = h * g := fun g h =>
    eZ.injective (by rw [map_mul, map_mul, mul_comm])
  let _ : CommGroup (C ≃ₐ[ℚ] C) := { (inferInstance : Group (C ≃ₐ[ℚ] C)) with mul_comm := hC_ab }
  have : HC.Normal := Subgroup.normal_of_isMulCommutative HC
  have hHC_card : Nat.card HC = a := by
    let eH : HC ≃ H :=
      { toFun := fun ⟨g, hg⟩ => ⟨eZ g, hg⟩
        invFun := fun ⟨x, hx⟩ => ⟨eZ.symm x, by change eZ (eZ.symm x) ∈ H; simpa using hx⟩
        left_inv := fun ⟨g, _⟩ => Subtype.ext (eZ.symm_apply_apply g)
        right_inv := fun ⟨x, _⟩ => Subtype.ext (eZ.apply_symm_apply x) }
    rw [Nat.card_congr eH, hH_eq]
  let FC : IntermediateField ℚ C := IntermediateField.fixedField HC
  have : IsGalois ℚ FC := IsGalois.of_fixedField_normal_subgroup HC
  let F : IntermediateField ℚ Ω := FC.map C.val
  let eF : FC ≃ₐ[ℚ] F := IntermediateField.equivMap FC C.val
  have : FiniteDimensional ℚ F := Module.Finite.equiv eF.toLinearEquiv
  have : IsGalois ℚ F := IsGalois.of_algEquiv eF
  have hFleC : F ≤ C := fun x ⟨y, _, hy⟩ => hy ▸ y.2
  have hF_dim : Module.finrank ℚ F = q ^ r := by
    rw [← LinearEquiv.finrank_eq eF.toLinearEquiv]
    have hmul := Module.finrank_mul_finrank ℚ FC C
    rw [IntermediateField.finrank_fixedField_eq_card, hHC_card,
      ← IsGalois.card_aut_eq_finrank ℚ C, Nat.card_congr eZ.toEquiv, hGcard] at hmul
    exact Nat.eq_of_mul_eq_mul_right ha_pos hmul
  have hF_ab : ∀ g h : F ≃ₐ[ℚ] F, g * h = h * g := by
    let eQ : ((C ≃ₐ[ℚ] C) ⧸ HC) ≃* (FC ≃ₐ[ℚ] FC) := IsGalois.normalAutEquivQuotient HC
    let eAut : (FC ≃ₐ[ℚ] FC) ≃* (F ≃ₐ[ℚ] F) := AlgEquiv.autCongr eF
    let qHom : (C ≃ₐ[ℚ] C) →* (F ≃ₐ[ℚ] F) :=
      (eAut.toMonoidHom.comp eQ.toMonoidHom).comp (QuotientGroup.mk' HC)
    have hsurj : Function.Surjective qHom :=
      (eAut.surjective.comp eQ.surjective).comp QuotientGroup.mk_surjective
    intro g h
    obtain ⟨g', rfl⟩ := hsurj g
    obtain ⟨h', rfl⟩ := hsurj h
    rw [← map_mul, ← map_mul, hC_ab g' h']
  have hF_unram : ∀ p : ℕ, p.Prime → p ≠ q → IsUnramAt F p := fun p hp hpq => by
    have hndvd : ¬ p ∣ m := fun hd =>
      hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))
    exact isUnramAt_of_le hFleC p (isUnramAt_cyc_of_not_dvd m p hp hndvd)
  exact ⟨F, inferInstance, inferInstance, hFleC, hF_dim, hF_ab, hF_unram⟩

/-- In a totally ramified Galois extension of number fields (`P.ramificationIdx = [E:F]`),
`P` is the unique prime over `p`, `P.inertiaDeg A = 1`, and `p.map = P ^ [E:F]`. -/
private lemma totally_ramified_props
    (A F E : Type) [CommRing A] [IsDedekindDomain A] [Field F] [Field E]
    [NumberField F] [NumberField E] [Algebra A F] [IsFractionRing A F]
    [Algebra F E] [IsGalois F E] [Algebra A E] [Algebra A (𝓞 E)] [IsScalarTower A (𝓞 E) E]
    [IsScalarTower A F E] [Module.Finite A (𝓞 E)] [Module.IsTorsionFree A (𝓞 E)]
    [IsIntegralClosure (𝓞 E) A E]
    (p : Ideal A) [hp_max : p.IsMaximal] (hp_ne : p ≠ ⊥)
    (P : Ideal (𝓞 E)) [hP_max : P.IsMaximal] [hPl : P.LiesOver p]
    (he : P.ramificationIdx A = Module.finrank F E) :
    P.inertiaDeg A = 1 ∧
      p.map (algebraMap A (𝓞 E)) = P ^ (Module.finrank F E) ∧
      (∀ Q : Ideal (𝓞 E), Q.IsPrime → Q.LiesOver p → Q = P) := by
  have : IsGaloisGroup (E ≃ₐ[F] E) A (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing (E ≃ₐ[F] E) A (𝓞 E) F E
  have : p.IsPrime := hp_max.isPrime
  have : P.IsPrime := hP_max.isPrime
  have hmap_ne : p.map (algebraMap A (𝓞 E)) ≠ ⊥ := by
    intro hbot
    exact hp_ne ((Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective A (𝓞 E))).mp hbot)
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 E) (E ≃ₐ[F] E)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P (E ≃ₐ[F] E), he,
    IsGalois.card_aut_eq_finrank F E] at hfund
  have hdim_pos : 0 < Module.finrank F E := Module.finrank_pos
  have hcard_pos : 0 < Set.ncard (p.primesOver (𝓞 E)) := by
    by_contra h0
    have h0' : Set.ncard (p.primesOver (𝓞 E)) = 0 := by omega
    rw [h0', zero_mul] at hfund
    omega
  have hf_pos : 0 < p.inertiaDegIn (𝓞 E) := by
    by_contra h0
    have h0' : p.inertiaDegIn (𝓞 E) = 0 := by omega
    rw [h0', mul_zero, mul_zero] at hfund
    omega
  have hcard1 : Set.ncard (p.primesOver (𝓞 E)) = 1 := by
    have hle : Set.ncard (p.primesOver (𝓞 E)) * Module.finrank F E ≤ Module.finrank F E := by
      nlinarith only [hfund, hf_pos]
    nlinarith only [hle, hdim_pos, hcard_pos]
  have hf_in1 : p.inertiaDegIn (𝓞 E) = 1 := by
    rw [hcard1, one_mul] at hfund
    nlinarith only [hfund, hdim_pos]
  have hf1 : P.inertiaDeg A = 1 := by
    rw [← Ideal.inertiaDegIn_eq_inertiaDeg p P (E ≃ₐ[F] E)]
    exact hf_in1
  have huniq : ∀ Q : Ideal (𝓞 E), Q.IsPrime → Q.LiesOver p → Q = P := by
    intro Q hQp hQl
    obtain ⟨Q₀, hQ₀⟩ := Set.ncard_eq_one.mp hcard1
    have hPmem : P ∈ p.primesOver (𝓞 E) := ⟨inferInstance, hPl⟩
    have hQmem : Q ∈ p.primesOver (𝓞 E) := ⟨hQp, hQl⟩
    rw [hQ₀, Set.mem_singleton_iff] at hPmem hQmem
    exact hQmem.trans hPmem.symm
  have hmap_eq : p.map (algebraMap A (𝓞 E)) = P ^ (Module.finrank F E) := by
    let fac := UniqueFactorizationMonoid.normalizedFactors (p.map (algebraMap A (𝓞 E)))
    have hprod_eq : fac.prod = p.map (algebraMap A (𝓞 E)) :=
      Ideal.prod_normalizedFactors_eq_self hmap_ne
    have hallP : ∀ Q ∈ fac, Q = P := by
      intro Q hQ
      have hQirr : Irreducible Q := UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hQ
      have hQprime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQirr
      have hQne : Q ≠ ⊥ := hQprime.ne_zero
      have hQisP : Q.IsPrime := (Ideal.prime_iff_isPrime hQne).mp hQprime
      have hQdvd : Q ∣ p.map (algebraMap A (𝓞 E)) :=
        hprod_eq ▸ Multiset.dvd_prod hQ
      have hmap_le : p.map (algebraMap A (𝓞 E)) ≤ Q := Ideal.dvd_iff_le.mp hQdvd
      have hp_le : p ≤ Q.comap (algebraMap A (𝓞 E)) := Ideal.map_le_iff_le_comap.mp hmap_le
      have hQcomap_ne : Q.comap (algebraMap A (𝓞 E)) ≠ ⊤ := by
        intro htop
        have h1 : (1 : 𝓞 E) ∈ Q := by
          have : (1 : A) ∈ Q.comap (algebraMap A (𝓞 E)) := htop ▸ trivial
          simpa using this
        exact hQisP.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one)
      have hQl : Q.LiesOver p :=
        ⟨hp_max.eq_of_le hQcomap_ne hp_le⟩
      exact huniq Q hQisP hQl
    have hfac_eq : fac = Multiset.replicate (fac.count P) P := by
      ext Q
      rw [Multiset.count_replicate]
      by_cases hQP : Q = P
      · subst hQP; simp
      · rw [if_neg (Ne.symm hQP)]
        exact Multiset.count_eq_zero.mpr fun hmem => hQP (hallP Q hmem)
    have hcount : fac.count P = Module.finrank F E := by
      rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p P hmap_ne, he]
    rw [← hprod_eq, hfac_eq, hcount, Multiset.prod_replicate]
  exact ⟨hf1, hmap_eq, huniq⟩

/-- Valuation scaling for mapped ideals in a totally ramified Galois extension. -/
private lemma count_map_of_totally_ramified
    (A F E : Type) [CommRing A] [IsDedekindDomain A] [Field F] [Field E]
    [NumberField F] [NumberField E] [Algebra A F] [IsFractionRing A F]
    [Algebra F E] [IsGalois F E] [Algebra A E] [Algebra A (𝓞 E)] [IsScalarTower A (𝓞 E) E]
    [IsScalarTower A F E] [Module.Finite A (𝓞 E)] [Module.IsTorsionFree A (𝓞 E)]
    [IsIntegralClosure (𝓞 E) A E]
    (p : Ideal A) [hp_max : p.IsMaximal] (hp_ne : p ≠ ⊥)
    (P : Ideal (𝓞 E)) [hP_max : P.IsMaximal] [hPl : P.LiesOver p]
    (he : P.ramificationIdx A = Module.finrank F E)
    (I : Ideal A) (hI_ne : I ≠ ⊥) :
    (UniqueFactorizationMonoid.normalizedFactors (I.map (algebraMap A (𝓞 E)))).count P =
      Module.finrank F E * (UniqueFactorizationMonoid.normalizedFactors I).count p := by
  have : p.IsPrime := hp_max.isPrime
  have : P.IsPrime := hP_max.isPrime
  have hPne : P ≠ ⊥ := by
    intro hbot
    apply hp_ne
    rw [hPl.over, hbot]
    ext x
    simp
  have hp_prime : Prime p := (Ideal.prime_iff_isPrime hp_ne).mpr inferInstance
  have hP_prime : Prime P := (Ideal.prime_iff_isPrime hPne).mpr inferInstance
  obtain ⟨_, hmap_eq, _⟩ := totally_ramified_props A F E p hp_ne P he
  let k := (UniqueFactorizationMonoid.normalizedFactors I).count p
  have hpk_dvd : p ^ k ∣ I := by
    have hpk_ne : p ^ k ≠ ⊥ := pow_ne_zero k hp_ne
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hpk_ne hI_ne]
    rw [UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hp_prime.irreducible, normalize_eq]
    rw [Multiset.le_iff_count]
    intro q
    rw [Multiset.count_nsmul, Multiset.count_singleton]
    split_ifs with hqp
    · subst hqp; simp [k]
    · simp
  obtain ⟨J, hIJ⟩ := hpk_dvd
  have hJ_ne : J ≠ ⊥ := fun h0 => hI_ne (by rw [hIJ, h0, Ideal.mul_bot])
  have hp_ndvd_J : ¬ p ∣ J := by
    intro ⟨J', hJ'⟩
    have hpk1 : p ^ (k + 1) ∣ I := ⟨J', by rw [hIJ, hJ', pow_succ]; ac_rfl⟩
    have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero (k + 1) hp_ne) hI_ne).mp hpk1
    have hc := Multiset.count_le_of_le p hle
    rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hp_prime.irreducible,
      normalize_eq, Multiset.count_singleton_self, mul_one] at hc
    omega
  have hJmap_ne : J.map (algebraMap A (𝓞 E)) ≠ ⊥ := fun h0 =>
    hJ_ne ((Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective A (𝓞 E))).mp h0)
  have hP_ndvd_Jmap : ¬ P ∣ J.map (algebraMap A (𝓞 E)) := by
    intro hd
    apply hp_ndvd_J
    rw [Ideal.dvd_iff_le] at hd ⊢
    have h1 : J ≤ P.comap (algebraMap A (𝓞 E)) := Ideal.map_le_iff_le_comap.mp hd
    change J ≤ Ideal.under A P at h1
    rwa [← hPl.over] at h1
  have hcountJ : (UniqueFactorizationMonoid.normalizedFactors
      (J.map (algebraMap A (𝓞 E)))).count P = 0 := by
    rw [Multiset.count_eq_zero]
    intro hmem
    apply hP_ndvd_Jmap
    have hprod := Ideal.prod_normalizedFactors_eq_self hJmap_ne
    exact hprod ▸ Multiset.dvd_prod hmem
  have hImap : I.map (algebraMap A (𝓞 E)) =
      P ^ (Module.finrank F E * k) * J.map (algebraMap A (𝓞 E)) := by
    rw [hIJ, Ideal.map_mul, Ideal.map_pow, hmap_eq, ← pow_mul]
  rw [hImap, UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ hPne) hJmap_ne,
    Multiset.count_add, hcountJ, add_zero,
    UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible,
    normalize_eq, Multiset.count_singleton_self, mul_one]

/-- A uniformizer `π ∈ P \ P^2` of a totally ramified Galois extension generates `E` over `F`. -/
private lemma adjoin_uniformizer_eq_top
    (A F E : Type) [CommRing A] [IsDedekindDomain A] [Field F] [Field E]
    [NumberField F] [NumberField E] [Algebra A F] [IsFractionRing A F]
    [Algebra F E] [IsGalois F E] [Algebra A E] [Algebra A (𝓞 E)] [IsScalarTower A (𝓞 E) E]
    [IsScalarTower A F E] [Module.Finite A (𝓞 E)] [Module.IsTorsionFree A (𝓞 E)]
    [IsIntegralClosure (𝓞 E) A E]
    (p : Ideal A) [hp_max : p.IsMaximal] (hp_ne : p ≠ ⊥)
    (P : Ideal (𝓞 E)) [hP_max : P.IsMaximal] [hPl : P.LiesOver p]
    (he : P.ramificationIdx A = Module.finrank F E)
    (π : 𝓞 E) (hπ_mem : π ∈ P) (hπ_not2 : π ∉ P ^ 2) :
    Algebra.adjoin F {(algebraMap (𝓞 E) E π)} = ⊤ := by
  classical
  have : p.IsPrime := hp_max.isPrime
  have : P.IsPrime := hP_max.isPrime
  have hPne : P ≠ ⊥ := by
    intro hbot
    apply hp_ne
    rw [hPl.over, hbot]
    ext x
    simp
  have hP_prime : Prime P := (Ideal.prime_iff_isPrime hPne).mpr inferInstance
  have hπ_ne : π ≠ 0 := fun h0 => hπ_not2 (h0 ▸ zero_mem _)
  have hcount_π : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π})).count P = 1 := by
    have h1 : P ∣ Ideal.span {π} :=
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ_mem))
    have h2 : ¬ P ^ 2 ∣ Ideal.span {π} := fun hd =>
      hπ_not2 (Ideal.span_le.mp (Ideal.dvd_iff_le.mp hd) (Set.mem_singleton π))
    have hspan_ne : Ideal.span {π} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
    have hle1 := Multiset.count_le_of_le P
      ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hPne hspan_ne).mp h1)
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible,
      normalize_eq, Multiset.count_singleton_self] at hle1
    have hlt2 : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π})).count P < 2 := by
      by_contra hge
      apply h2
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero 2 hPne) hspan_ne,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible, normalize_eq,
        Multiset.le_iff_count]
      intro q
      rw [Multiset.count_nsmul, Multiset.count_singleton]
      split_ifs with hqp
      · subst hqp; simp; omega
      · simp
    omega
  let n := Module.finrank F E
  have hlin : LinearIndependent F (fun i : Fin n => (algebraMap (𝓞 E) E π) ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hex_den : ∀ i : Fin n, ∃ (a : A) (b : nonZeroDivisors A),
        c i = algebraMap A F a / algebraMap A F b := fun i => by
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) (c i)
      refine ⟨a, b, ?_⟩
      have hb0 : algebraMap A F b ≠ 0 :=
        IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors F (le_refl _) b.2
      exact eq_div_of_mul_eq hb0 hab
    let bFun : Fin n → nonZeroDivisors A := fun i => Classical.choose (Classical.choose_spec (hex_den i))
    let D : A := ∏ i : Fin n, (bFun i : A)
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      nonZeroDivisors.ne_zero (bFun i).2
    have hDc : ∀ i : Fin n, ∃ a : A, algebraMap A F D * c i = algebraMap A F a := by
      intro i
      let ai := Classical.choose (hex_den i)
      have hab : c i = algebraMap A F ai / algebraMap A F (bFun i) :=
        Classical.choose_spec (Classical.choose_spec (hex_den i))
      have hbi_dvd : (bFun i : A) ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      obtain ⟨q, hq⟩ := hbi_dvd
      refine ⟨q * ai, ?_⟩
      have hbi0 : algebraMap A F (bFun i) ≠ 0 :=
        IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors F (le_refl _) (bFun i).2
      rw [hab, hq, map_mul, map_mul]
      field_simp [hbi0]
    let a : Fin n → A := fun i => Classical.choose (hDc i)
    have ha_spec : ∀ i : Fin n, algebraMap A F D * c i = algebraMap A F (a i) :=
      fun i => Classical.choose_spec (hDc i)
    have hsumO : ∑ i : Fin n, algebraMap A (𝓞 E) (a i) * π ^ (i : ℕ) = 0 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 E) E
      rw [map_sum, map_zero]
      have hmul0 : algebraMap A F D • (∑ i : Fin n, c i • (algebraMap (𝓞 E) E π) ^ (i : ℕ)) = 0 := by
        rw [hc, smul_zero]
      rw [Finset.smul_sum] at hmul0
      rw [← hmul0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, smul_smul, ha_spec i, Algebra.smul_def,
        ← IsScalarTower.algebraMap_apply A F E, IsScalarTower.algebraMap_apply A (𝓞 E) E]
    -- Suppose some a i ≠ 0; pick i₀ minimizing v_P(algebraMap (a i) * π^i)
    have ha_zero : ∀ i : Fin n, a i = 0 := by
      by_contra hne
      push Not at hne
      let s : Finset (Fin n) := Finset.univ.filter fun i => a i ≠ 0
      have hs_ne : s.Nonempty := by
        obtain ⟨i, hi⟩ := hne
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let val : Fin n → ℕ := fun i =>
        (UniqueFactorizationMonoid.normalizedFactors
          (Ideal.span {algebraMap A (𝓞 E) (a i) * π ^ (i : ℕ)})).count P
      obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := s.exists_min_image val hs_ne
      have ha0_ne : a i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
      have hval_eq : ∀ i ∈ s, val i =
          n * (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a i})).count p + (i : ℕ) := by
        intro i hi
        have hai_ne : a i ≠ 0 := (Finset.mem_filter.mp hi).2
        have haE_ne : algebraMap A (𝓞 E) (a i) ≠ 0 := fun h0 =>
          hai_ne (FaithfulSMul.algebraMap_injective A (𝓞 E) (by simpa using h0))
        have hspan_aE : Ideal.span {algebraMap A (𝓞 E) (a i)} =
            (Ideal.span {a i}).map (algebraMap A (𝓞 E)) := by
          rw [Ideal.map_span, Set.image_singleton]
        have hspan_eq : Ideal.span {algebraMap A (𝓞 E) (a i) * π ^ (i : ℕ)} =
            Ideal.span {algebraMap A (𝓞 E) (a i)} * (Ideal.span {π}) ^ (i : ℕ) := by
          rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
        have hne1 : Ideal.span {algebraMap A (𝓞 E) (a i)} ≠ ⊥ := by
          rwa [ne_eq, Ideal.span_singleton_eq_bot]
        have hne2 : (Ideal.span {π}) ^ (i : ℕ) ≠ ⊥ :=
          pow_ne_zero _ (by rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hπ_ne)
        dsimp only [val]
        rw [hspan_eq, UniqueFactorizationMonoid.normalizedFactors_mul hne1 hne2,
          Multiset.count_add, hspan_aE,
          count_map_of_totally_ramified A F E p hp_ne P he (Ideal.span {a i})
            (by rwa [ne_eq, Ideal.span_singleton_eq_bot]),
          UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul, hcount_π, mul_one]
      have hstrict : ∀ i ∈ s, i ≠ i₀ → val i₀ < val i := by
        intro i hi hne_i
        have hle := hi₀_min i hi
        refine lt_of_le_of_ne hle fun heq => hne_i ?_
        rw [hval_eq i₀ hi₀_mem, hval_eq i hi] at heq
        have hmod := congrArg (· % n) heq
        simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt i₀.2, Nat.mod_eq_of_lt i.2] at hmod
        exact Fin.ext hmod.symm
      -- Every term i ≠ i₀ lies in P ^ (val i₀ + 1), while term i₀ does not
      have hother_mem : ∀ i : Fin n, i ≠ i₀ →
          algebraMap A (𝓞 E) (a i) * π ^ (i : ℕ) ∈ P ^ (val i₀ + 1) := by
        intro i hne_i
        by_cases hai : a i = 0
        · rw [hai, map_zero, zero_mul]; exact zero_mem _
        · have hi_mem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩
          have hlt : val i₀ + 1 ≤ val i := hstrict i hi_mem hne_i
          have hne_t : Ideal.span {algebraMap A (𝓞 E) (a i) * π ^ (i : ℕ)} ≠ ⊥ := by
            rw [ne_eq, Ideal.span_singleton_eq_bot]
            exact mul_ne_zero (fun h0 => hai (FaithfulSMul.algebraMap_injective A (𝓞 E) (by simpa using h0)))
              (pow_ne_zero _ hπ_ne)
          have hdvd : P ^ (val i₀ + 1) ∣ Ideal.span {algebraMap A (𝓞 E) (a i) * π ^ (i : ℕ)} := by
            rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
              (pow_ne_zero _ hPne) hne_t,
              UniqueFactorizationMonoid.normalizedFactors_pow,
              UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible,
              normalize_eq, Multiset.le_iff_count]
            intro q
            rw [Multiset.count_nsmul, Multiset.count_singleton]
            split_ifs with hqp
            · subst hqp; simpa using hlt
            · simp
          exact Ideal.span_le.mp (Ideal.dvd_iff_le.mp hdvd) (Set.mem_singleton _)
      have hsum_erase : (∑ i ∈ Finset.univ.erase i₀,
          algebraMap A (𝓞 E) (a i) * π ^ (i : ℕ)) ∈ P ^ (val i₀ + 1) :=
        Ideal.sum_mem _ fun i hi => hother_mem i (Finset.ne_of_mem_erase hi)
      have hterm0 : algebraMap A (𝓞 E) (a i₀) * π ^ (i₀ : ℕ) =
          -(∑ i ∈ Finset.univ.erase i₀, algebraMap A (𝓞 E) (a i) * π ^ (i : ℕ)) := by
        have hadd := Finset.add_sum_erase Finset.univ
          (fun i : Fin n => algebraMap A (𝓞 E) (a i) * π ^ (i : ℕ)) (Finset.mem_univ i₀)
        rw [hsumO] at hadd
        exact eq_neg_of_add_eq_zero_left hadd
      have hmem0 : algebraMap A (𝓞 E) (a i₀) * π ^ (i₀ : ℕ) ∈ P ^ (val i₀ + 1) := by
        rw [hterm0]; exact neg_mem hsum_erase
      have hne0 : Ideal.span {algebraMap A (𝓞 E) (a i₀) * π ^ (i₀ : ℕ)} ≠ ⊥ := by
        rw [ne_eq, Ideal.span_singleton_eq_bot]
        exact mul_ne_zero (fun h0 => ha0_ne (FaithfulSMul.algebraMap_injective A (𝓞 E) (by simpa using h0)))
          (pow_ne_zero _ hπ_ne)
      have hdvd0 : P ^ (val i₀ + 1) ∣ Ideal.span {algebraMap A (𝓞 E) (a i₀) * π ^ (i₀ : ℕ)} :=
        Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem0))
      have hc0 := Multiset.count_le_of_le P
        ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero _ hPne) hne0).mp hdvd0)
      rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible,
        normalize_eq, Multiset.count_singleton_self, mul_one] at hc0
      change val i₀ + 1 ≤ val i₀ at hc0
      omega
    intro i
    have hD0 : algebraMap A F D ≠ 0 := fun h0 =>
      hD_ne (FaithfulSMul.algebraMap_injective A F (by simpa using h0))
    have h1 := ha_spec i
    rw [ha_zero i, map_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hD0
  -- Hence F(π) has F-dimension ≥ n = [E : F], so Algebra.adjoin F {π} = ⊤
  let S : Subalgebra F E := Algebra.adjoin F {algebraMap (𝓞 E) E π}
  have hmem_pow : ∀ i : Fin n, (algebraMap (𝓞 E) E π) ^ (i : ℕ) ∈ S := fun i =>
    pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) (i : ℕ)
  have hlinS : LinearIndependent F (fun i : Fin n => (⟨(algebraMap (𝓞 E) E π) ^ (i : ℕ), hmem_pow i⟩ : S)) := by
    rw [Fintype.linearIndependent_iff] at hlin ⊢
    intro c hc
    apply hlin c
    have := congrArg S.val hc
    simpa [map_sum] using this
  have hcard_le : n ≤ Module.finrank F S := by
    have := hlinS.fintype_card_le_finrank
    simpa using this
  have hle_top : Module.finrank F S ≤ n := Submodule.finrank_le (Subalgebra.toSubmodule S)
  have htop_sub : Subalgebra.toSubmodule S = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm hle_top hcard_le)
  exact Subalgebra.toSubmodule_injective htop_sub

/-- In a totally ramified Galois extension, `P` does not divide `conductor A π` for any
uniformizer `π ∈ P \ P^2`. -/
private lemma conductor_not_dvd_of_totally_ramified
    (A F E : Type) [CommRing A] [IsDedekindDomain A] [Field F] [Field E]
    [NumberField F] [NumberField E] [Algebra A F] [IsFractionRing A F]
    [Algebra F E] [IsGalois F E] [Algebra A E] [Algebra A (𝓞 E)] [IsScalarTower A (𝓞 E) E]
    [IsScalarTower A F E] [Module.Finite A (𝓞 E)] [Module.IsTorsionFree A (𝓞 E)]
    [IsIntegralClosure (𝓞 E) A E]
    (p : Ideal A) [hp_max : p.IsMaximal] (hp_ne : p ≠ ⊥)
    (P : Ideal (𝓞 E)) [hP_max : P.IsMaximal] [hPl : P.LiesOver p]
    (he : P.ramificationIdx A = Module.finrank F E)
    (π : 𝓞 E) (hπ_mem : π ∈ P) (hπ_not2 : π ∉ P ^ 2) :
    ¬ P ∣ conductor A π := by
  classical
  have : p.IsPrime := hp_max.isPrime
  have : P.IsPrime := hP_max.isPrime
  have hPne : P ≠ ⊥ := by
    intro hbot
    apply hp_ne
    rw [hPl.over, hbot]
    ext x
    simp
  obtain ⟨hf1, hmap_eq, _⟩ := totally_ramified_props A F E p hp_ne P he
  have hres_surj : ∀ x : 𝓞 E, ∃ a : A, x - algebraMap A (𝓞 E) a ∈ P := by
    let _ : Field (A ⧸ p) := Ideal.Quotient.field p
    let _ : Field (𝓞 E ⧸ P) := Ideal.Quotient.field P
    have hdim1 : Module.finrank (A ⧸ p) (𝓞 E ⧸ P) = 1 := by
      rw [← Ideal.inertiaDeg_eq_of_isMaximal p P]
      exact hf1
    have : FiniteDimensional (A ⧸ p) (𝓞 E ⧸ P) :=
      Module.finite_of_finrank_pos (by omega)
    have hsurj : Function.Surjective (algebraMap (A ⧸ p) (𝓞 E ⧸ P)) := by
      have htop : (Algebra.linearMap (A ⧸ p) (𝓞 E ⧸ P)).range = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hinj : Function.Injective (Algebra.linearMap (A ⧸ p) (𝓞 E ⧸ P)) :=
          RingHom.injective (algebraMap (A ⧸ p) (𝓞 E ⧸ P))
        rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self, hdim1]
      intro y
      have hy : y ∈ (Algebra.linearMap (A ⧸ p) (𝓞 E ⧸ P)).range := htop ▸ trivial
      exact hy
    intro x
    obtain ⟨q, hq⟩ := hsurj (Ideal.Quotient.mk P x)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨a, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact hq.symm
  let B : Submodule A (𝓞 E) := Subalgebra.toSubmodule (Algebra.adjoin A {π})
  have hdecomp : ∀ k : ℕ, ∀ x : 𝓞 E, ∃ a ∈ B, x - a ∈ P ^ k := by
    intro k
    induction k with
    | zero =>
      intro x
      exact ⟨0, zero_mem B, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨a₁, ha₁, hw₁⟩ := ih x
      have hpow_eq := pow_eq_span_pow_sup_pow_succ hPne hP_max.ne_top hπ_mem hπ_not2 k
      have hw_mem : x - a₁ ∈ Ideal.span {π ^ k} ⊔ P ^ (k + 1) := hpow_eq ▸ hw₁
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hw_mem
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu
      obtain ⟨c, hc⟩ := hres_surj r
      have hcB : algebraMap A (𝓞 E) c * π ^ k ∈ B :=
        (Algebra.adjoin A {π}).mul_mem ((Algebra.adjoin A {π}).algebraMap_mem c)
          (pow_mem (Algebra.subset_adjoin (Set.mem_singleton π)) k)
      refine ⟨a₁ + algebraMap A (𝓞 E) c * π ^ k, B.add_mem ha₁ hcB, ?_⟩
      have hdiff : x - (a₁ + algebraMap A (𝓞 E) c * π ^ k) =
          (r - algebraMap A (𝓞 E) c) * π ^ k + v := by
        linear_combination -huv
      rw [hdiff]
      have hπk : π ^ k ∈ P ^ k := Ideal.pow_mem_pow hπ_mem k
      have hmul : (r - algebraMap A (𝓞 E) c) * π ^ k ∈ P ^ (k + 1) := by
        rw [pow_succ']
        exact Ideal.mul_mem_mul hc hπk
      exact (P ^ (k + 1)).add_mem hmul hv
  let M := 𝓞 E ⧸ B
  have hM_fg : (⊤ : Submodule A M).FG := by
    have : Module.Finite A M := Module.Finite.quotient A B
    exact Module.Finite.fg_top
  have hM_le : (⊤ : Submodule A M) ≤ p • (⊤ : Submodule A M) := by
    intro y _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective B y
    obtain ⟨a, ha, hw⟩ := hdecomp (Module.finrank F E) x
    rw [← hmap_eq] at hw
    have heq : Submodule.Quotient.mk (p := B) x = Submodule.Quotient.mk (p := B) (x - a) := by
      rw [Submodule.Quotient.eq]
      simpa using ha
    rw [heq]
    have hmem_smul : x - a ∈ p • (⊤ : Submodule A (𝓞 E)) := by
      have hle_smul : ∀ z ∈ p.map (algebraMap A (𝓞 E)), z ∈ p • (⊤ : Submodule A (𝓞 E)) := by
        intro z hz
        refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ h1 h2 => add_mem h1 h2)
          (fun c u _ hu => ?_) hz
        · rintro _ ⟨b, hb, rfl⟩
          have : algebraMap A (𝓞 E) b = b • (1 : 𝓞 E) := by simp [Algebra.smul_def]
          rw [this]
          exact Submodule.smul_mem_smul hb trivial
        · refine Submodule.smul_induction_on hu (fun b hb w _ => ?_)
            (fun u₁ u₂ h1 h2 => by rw [smul_eq_mul, mul_add]; exact add_mem h1 h2)
          rw [smul_eq_mul, mul_smul_comm]
          exact Submodule.smul_mem_smul hb trivial
      exact hle_smul (x - a) hw
    refine Submodule.smul_induction_on hmem_smul (fun b hb w _ => ?_)
      (fun u₁ u₂ h1 h2 => by
        have hadd : Submodule.Quotient.mk (p := B) (u₁ + u₂) =
            Submodule.Quotient.mk (p := B) u₁ + Submodule.Quotient.mk (p := B) u₂ := rfl
        rw [hadd]; exact add_mem h1 h2)
    have hsm : Submodule.Quotient.mk (p := B) (b • w) = b • Submodule.Quotient.mk (p := B) w := rfl
    rw [hsm]
    exact Submodule.smul_mem_smul hb trivial
  obtain ⟨r, hr_sub, hr_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul p (⊤ : Submodule A M) hM_fg hM_le
  have hr_cond : algebraMap A (𝓞 E) r ∈ conductor A π := by
    rw [mem_conductor_iff]
    intro b
    have h0 : r • Submodule.Quotient.mk (p := B) b = 0 := hr_ann _ trivial
    have h1 : Submodule.Quotient.mk (p := B) (r • b) = 0 := h0
    rw [Submodule.Quotient.mk_eq_zero] at h1
    simpa [B, Algebra.smul_def] using h1
  have hr_notP : algebraMap A (𝓞 E) r ∉ P := by
    intro hrP
    have hrp : r ∈ p := by rw [hPl.over]; exact hrP
    have h1p : (1 : A) ∈ p := by
      have : (1 : A) = r - (r - 1) := by ring
      rw [this]
      exact p.sub_mem hrp hr_sub
    exact hp_max.ne_top (Ideal.eq_top_of_isUnit_mem p h1p isUnit_one)
  intro hd
  exact hr_notP (Ideal.dvd_iff_le.mp hd hr_cond)

/-- For a totally ramified Galois extension `E/F` with uniformizer `π ∈ P \ P^2`, the `P`-valuation
of `differentIdeal A (𝓞 E)` equals `∑_{σ ≠ 1} v_P(π - σ • π)`. -/
private lemma different_count_eq_sum_of_totally_ramified
    (A F E : Type) [CommRing A] [IsDedekindDomain A] [Field F] [Field E]
    [NumberField F] [NumberField E] [Algebra A F] [IsFractionRing A F]
    [Algebra F E] [IsGalois F E] [DecidableEq (E ≃ₐ[F] E)]
    [Algebra A E] [Algebra A (𝓞 E)] [IsScalarTower A (𝓞 E) E] [IsScalarTower A F E]
    [Module.Finite A (𝓞 E)] [Module.IsTorsionFree A (𝓞 E)] [IsIntegralClosure (𝓞 E) A E]
    (p : Ideal A) [hp_max : p.IsMaximal] (hp_ne : p ≠ ⊥)
    (P : Ideal (𝓞 E)) [hP_max : P.IsMaximal] [hPl : P.LiesOver p]
    (he : P.ramificationIdx A = Module.finrank F E)
    (π : 𝓞 E) (hπ_mem : π ∈ P) (hπ_not2 : π ∉ P ^ 2) :
    (UniqueFactorizationMonoid.normalizedFactors (differentIdeal A (𝓞 E))).count P =
      ∑ σ ∈ (Finset.univ : Finset (E ≃ₐ[F] E)).erase 1,
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π - σ • π})).count P := by
  have : p.IsPrime := hp_max.isPrime
  have : P.IsPrime := hP_max.isPrime
  have hPne : P ≠ ⊥ := by
    intro hbot
    apply hp_ne
    rw [hPl.over, hbot]
    ext x
    simp
  have h_adj : Algebra.adjoin F {algebraMap (𝓞 E) E π} = ⊤ :=
    adjoin_uniformizer_eq_top A F E p hp_ne P he π hπ_mem hπ_not2
  have hcond_ndvd : ¬ P ∣ conductor A π :=
    conductor_not_dvd_of_totally_ramified A F E p hp_ne P he π hπ_mem hπ_not2
  have hmul_eq : conductor A π * differentIdeal A (𝓞 E) =
      Ideal.span {Polynomial.aeval π (Polynomial.derivative (minpoly A π))} :=
    conductor_mul_differentIdeal A F E π h_adj
  have hderiv_eq : Polynomial.aeval π (Polynomial.derivative (minpoly A π)) =
      ∏ σ ∈ (Finset.univ : Finset (E ≃ₐ[F] E)).erase 1, (π - σ • π) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 E) E
    have hπ_int : IsIntegral A π := IsIntegralClosure.isIntegral A E π
    have hmin_eq : minpoly F (algebraMap (𝓞 E) E π) =
        (minpoly A π).map (algebraMap A F) :=
      minpoly.isIntegrallyClosed_eq_field_fractions F E hπ_int
    have hlhs : algebraMap (𝓞 E) E (Polynomial.aeval π (Polynomial.derivative (minpoly A π))) =
        Polynomial.aeval (algebraMap (𝓞 E) E π)
          (Polynomial.derivative (minpoly F (algebraMap (𝓞 E) E π))) := by
      rw [hmin_eq, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap,
        Polynomial.aeval_algebraMap_apply]
    rw [hlhs, map_prod]
    let πE : E := algebraMap (𝓞 E) E π
    let f : Polynomial F := minpoly F πE
    have hπE_int : IsIntegral F πE := Algebra.IsIntegral.isIntegral πE
    have hf_monic : f.Monic := minpoly.monic hπE_int
    have hf_deg : f.natDegree = Module.finrank F E := by
      have h1 := IntermediateField.adjoin.finrank hπE_int
      have htop : IntermediateField.adjoin F ({πE} : Set E) = ⊤ := by
        ext y
        simp only [IntermediateField.mem_top, iff_true]
        have hy : y ∈ Algebra.adjoin F ({πE} : Set E) := h_adj ▸ trivial
        exact IntermediateField.algebra_adjoin_le_adjoin F {πE} hy
      rw [htop, IntermediateField.finrank_top'] at h1
      exact h1.symm
    have hconj_inj : Function.Injective (fun σ : E ≃ₐ[F] E => σ πE) := by
      intro σ τ hst
      apply AlgEquiv.ext
      intro y
      have hy : y ∈ Algebra.adjoin F ({πE} : Set E) := h_adj ▸ trivial
      refine Algebra.adjoin_induction ?_ (fun r => by simp)
        (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb])
        (fun a b _ _ ha hb => by rw [map_mul, map_mul, ha, hb]) hy
      rintro _ rfl
      exact hst
    have hf_prod : f.map (algebraMap F E) =
        ∏ σ : E ≃ₐ[F] E, (Polynomial.X - Polynomial.C (σ πE)) := by
      let g : Polynomial E := ∏ σ : E ≃ₐ[F] E, (Polynomial.X - Polynomial.C (σ πE))
      have hg_monic : g.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C (σ πE)
      have hg_deg : g.natDegree = Module.finrank F E := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C (σ πE)]
        simp [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank F E]
      have hg_dvd : g ∣ f.map (algebraMap F E) := by
        refine Finset.prod_dvd_of_coprime (fun σ _ τ _ hne => ?_) fun σ _ => ?_
        · exact Polynomial.pairwise_coprime_X_sub_C hconj_inj hne
        · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map_algebraMap,
            ← AlgEquiv.coe_toAlgHom, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
      obtain ⟨q, hq⟩ := hg_dvd
      have hq_ne : q ≠ 0 := fun h0 =>
        (hf_monic.map (algebraMap F E)).ne_zero (by rw [hq, h0, mul_zero])
      have hq_deg : q.natDegree = 0 := by
        have h1 := congrArg Polynomial.natDegree hq
        rw [hf_monic.natDegree_map (algebraMap F E), hf_deg,
          Polynomial.natDegree_mul hg_monic.ne_zero hq_ne, hg_deg] at h1
        omega
      have hq_lc : q.leadingCoeff = 1 := by
        have h1 := congrArg Polynomial.leadingCoeff hq
        rw [(hf_monic.map (algebraMap F E)).leadingCoeff,
          Polynomial.leadingCoeff_mul, hg_monic.leadingCoeff, one_mul] at h1
        exact h1.symm
      have hq1 : q = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
        have : q.coeff 0 = 1 := by rw [← hq_deg]; exact hq_lc
        simp [this]
      rw [hq, hq1, mul_one]
    have hderiv_map : Polynomial.aeval πE (Polynomial.derivative f) =
        (Polynomial.derivative (f.map (algebraMap F E))).eval πE := by
      rw [Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    rw [hderiv_map, hf_prod, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single (1 : E ≃ₐ[F] E)]
    · simp only [Polynomial.derivative_X_sub_C, mul_one, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      refine Finset.prod_congr rfl fun σ _ => ?_
      rw [map_sub]
      rfl
    · intro σ _ hσ1
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have h0 : (∏ τ ∈ Finset.univ.erase σ, (Polynomial.X - Polynomial.C (τ πE)).eval πE) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hσ1.symm, Finset.mem_univ 1⟩) ?_
        simp
      rw [h0, zero_mul]
    · intro h1; exact absurd (Finset.mem_univ 1) h1
  have hterm_ne : ∀ σ ∈ (Finset.univ : Finset (E ≃ₐ[F] E)).erase 1, π - σ • π ≠ 0 := by
    intro σ hσ h0
    have hσ1 : σ ≠ 1 := Finset.ne_of_mem_erase hσ
    apply hσ1
    apply AlgEquiv.ext
    intro y
    have hy : y ∈ Algebra.adjoin F ({algebraMap (𝓞 E) E π} : Set E) := h_adj ▸ trivial
    refine Algebra.adjoin_induction ?_ (fun r => by simp)
      (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb])
      (fun a b _ _ ha hb => by rw [map_mul, map_mul, ha, hb]) hy
    rintro _ rfl
    have hEq : σ • π = π := (sub_eq_zero.mp h0).symm
    exact congrArg (algebraMap (𝓞 E) E) hEq
  have hprod_ne : ∏ σ ∈ (Finset.univ : Finset (E ≃ₐ[F] E)).erase 1, (π - σ • π) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hterm_ne
  have hdiff_ne : differentIdeal A (𝓞 E) ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.mul_bot, hderiv_eq] at hmul_eq
    exact hprod_ne (Ideal.span_singleton_eq_bot.mp hmul_eq.symm)
  have hcond_ne : conductor A π ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.bot_mul, hderiv_eq] at hmul_eq
    exact hprod_ne (Ideal.span_singleton_eq_bot.mp hmul_eq.symm)
  have hcount_cond : (UniqueFactorizationMonoid.normalizedFactors (conductor A π)).count P = 0 := by
    rw [Multiset.count_eq_zero]
    intro hmem
    apply hcond_ndvd
    have hprod := Ideal.prod_normalizedFactors_eq_self hcond_ne
    exact hprod ▸ Multiset.dvd_prod hmem
  have hcount_eq := congrArg (fun I : Ideal (𝓞 E) =>
    (UniqueFactorizationMonoid.normalizedFactors I).count P) hmul_eq
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hcond_ne hdiff_ne,
    Multiset.count_add, hcount_cond, zero_add, hderiv_eq] at hcount_eq
  rw [hcount_eq]
  clear hcount_eq hmul_eq hderiv_eq hcond_ne hcount_cond hdiff_ne hprod_ne hcond_ndvd h_adj
  have hcount_prod : ∀ (s : Finset (E ≃ₐ[F] E)), (∀ σ ∈ s, π - σ • π ≠ 0) →
      (UniqueFactorizationMonoid.normalizedFactors
        (Ideal.span {∏ σ ∈ s, (π - σ • π)})).count P =
      ∑ σ ∈ s, (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π - σ • π})).count P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.prod_empty, Finset.sum_empty, Ideal.span_singleton_one, ← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one, Multiset.count_zero]
    | insert σ s hσs ih =>
      intro hne
      have hσ_ne : Ideal.span {π - σ • π} ≠ ⊥ := by
        rw [ne_eq, Ideal.span_singleton_eq_bot]
        exact hne σ (Finset.mem_insert_self σ s)
      have hs_ne : Ideal.span {∏ τ ∈ s, (π - τ • π)} ≠ ⊥ := by
        rw [ne_eq, Ideal.span_singleton_eq_bot]
        exact Finset.prod_ne_zero_iff.mpr fun τ hτ => hne τ (Finset.mem_insert_of_mem hτ)
      rw [Finset.prod_insert hσs, Finset.sum_insert hσs,
        ← Ideal.span_singleton_mul_span_singleton,
        UniqueFactorizationMonoid.normalizedFactors_mul hσ_ne hs_ne, Multiset.count_add,
        ih fun τ hτ => hne τ (Finset.mem_insert_of_mem hτ)]
  exact hcount_prod _ hterm_ne

/-- Helper: in a totally ramified Galois extension `E/ℚ` at prime `q`, every element of `𝓞 E`
is congruent to an integer modulo `P`, and every `σ : E ≃ₐ[ℚ] E` preserves `P ^ k`. -/
private lemma totally_ramified_rat_res_and_action
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (q : ℕ) (hq : q.Prime)
    (P : Ideal (𝓞 E)) [hP_max : P.IsMaximal] [hPl : P.LiesOver (Ideal.span {(q : ℤ)})]
    (he : P.ramificationIdx ℤ = Module.finrank ℚ E) :
    (∀ x : 𝓞 E, ∃ a : ℤ, x - (a : 𝓞 E) ∈ P) ∧
      (∀ (σ : E ≃ₐ[ℚ] E) (k : ℕ), ∀ x ∈ P ^ k, σ • x ∈ P ^ k) := by
  have hq_max : (Ideal.span {(q : ℤ)}).IsMaximal := ideal_span_prime_isMaximal q hq
  have hq_ne : Ideal.span {(q : ℤ)} ≠ ⊥ := ideal_span_prime_ne_bot q hq
  have : (Ideal.span {(q : ℤ)}).IsPrime := hq_max.isPrime
  have : P.IsPrime := hP_max.isPrime
  obtain ⟨hf1, _, huniq⟩ := totally_ramified_props ℤ ℚ E (Ideal.span {(q : ℤ)}) hq_ne P he
  constructor
  · let _ : Field (ℤ ⧸ Ideal.span {(q : ℤ)}) := Ideal.Quotient.field (Ideal.span {(q : ℤ)})
    let _ : Field (𝓞 E ⧸ P) := Ideal.Quotient.field P
    have hdim1 : Module.finrank (ℤ ⧸ Ideal.span {(q : ℤ)}) (𝓞 E ⧸ P) = 1 := by
      rw [← Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {(q : ℤ)}) P]
      exact hf1
    have : FiniteDimensional (ℤ ⧸ Ideal.span {(q : ℤ)}) (𝓞 E ⧸ P) :=
      Module.finite_of_finrank_pos (by omega)
    have hsurj : Function.Surjective (algebraMap (ℤ ⧸ Ideal.span {(q : ℤ)}) (𝓞 E ⧸ P)) := by
      have htop : (Algebra.linearMap (ℤ ⧸ Ideal.span {(q : ℤ)}) (𝓞 E ⧸ P)).range = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hinj : Function.Injective (Algebra.linearMap (ℤ ⧸ Ideal.span {(q : ℤ)}) (𝓞 E ⧸ P)) :=
          RingHom.injective (algebraMap (ℤ ⧸ Ideal.span {(q : ℤ)}) (𝓞 E ⧸ P))
        rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self, hdim1]
      intro y
      have hy : y ∈ (Algebra.linearMap (ℤ ⧸ Ideal.span {(q : ℤ)}) (𝓞 E ⧸ P)).range := htop ▸ trivial
      exact hy
    intro x
    obtain ⟨c, hc⟩ := hsurj (Ideal.Quotient.mk P x)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨a, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact hc.symm
  · intro σ k x hx
    -- σ • P is prime and lies over Ideal.span {(q : ℤ)}, so σ • P = P
    let φ : 𝓞 E ≃+* 𝓞 E := MulSemiringAction.toRingEquiv (E ≃ₐ[ℚ] E) (𝓞 E) σ
    let Q : Ideal (𝓞 E) := P.map φ.toRingHom
    have hQp : Q.IsPrime := Ideal.map_isPrime_of_equiv φ
    have hQl : Q.LiesOver (Ideal.span {(q : ℤ)}) := by
      rw [Ideal.liesOver_iff]
      ext a
      simp only [Ideal.mem_comap]
      change a ∈ Ideal.span {(q : ℤ)} ↔ (a : 𝓞 E) ∈ P.map φ.toRingHom
      rw [hPl.over, Ideal.mem_comap]
      constructor
      · intro ha
        have h1 : φ (a : 𝓞 E) = (a : 𝓞 E) := map_intCast φ a
        rw [← h1]
        exact Ideal.mem_map_of_mem φ.toRingHom ha
      · intro ha
        rw [Ideal.mem_map_iff_of_surjective φ.toRingHom φ.surjective] at ha
        obtain ⟨y, hyP, hy_eq⟩ := ha
        have h1 : φ (a : 𝓞 E) = (a : 𝓞 E) := map_intCast φ a
        have hy_a : y = (a : 𝓞 E) := φ.injective (hy_eq.trans h1.symm)
        simpa [← hy_a] using hyP
    have hQP : Q = P := huniq Q hQp hQl
    have hmap_pow : (P ^ k).map φ.toRingHom = P ^ k := by
      rw [Ideal.map_pow]
      exact congrArg (· ^ k) hQP
    rw [← hmap_pow]
    exact Ideal.mem_map_of_mem φ.toRingHom hx

/-- Binomial expansion `(g ^ k) • x = ∑_{j=0}^k C(k, j) • D^[j] x` where `D x = g • x - x`. -/
private lemma iter_diff_binomial {E : Type} [Field E] [NumberField E]
    (g : E ≃ₐ[ℚ] E) (x : 𝓞 E) :
    ∀ k : ℕ, (g ^ k) • x =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℤ) • (((fun y : 𝓞 E => g • y - y)^[j]) x) := by
  let D : 𝓞 E →+ 𝓞 E :=
    { toFun := fun y => g • y - y
      map_zero' := by simp
      map_add' := fun a b => by rw [smul_add]; abel }
  have hstep : ∀ y : 𝓞 E, g • y = y + D y := fun y => by simp [D]
  have hD_sum : ∀ (s : Finset ℕ) (f : ℕ → 𝓞 E), D (∑ j ∈ s, f j) = ∑ j ∈ s, D (f j) :=
    fun s f => map_sum D f s
  have hD_zsmul : ∀ (c : ℤ) (y : 𝓞 E), D (c • y) = c • D y := fun c y => map_zsmul D c y
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, ih, hstep]
    change (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℤ) • (D^[j] x)) +
      D (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℤ) • (D^[j] x)) =
      ∑ j ∈ Finset.range (k + 2), (Nat.choose (k + 1) j : ℤ) • (D^[j] x)
    rw [hD_sum]
    have h2 : ∑ j ∈ Finset.range (k + 1), D ((Nat.choose k j : ℤ) • (D^[j] x)) =
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℤ) • (D^[j + 1] x) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hD_zsmul, Function.iterate_succ_apply']
    rw [h2, Finset.sum_range_succ' (fun j => (Nat.choose (k + 1) j : ℤ) • (D^[j] x)) (k + 1)]
    rw [Finset.sum_range_succ' (fun j => (Nat.choose k j : ℤ) • (D^[j] x)) k]
    rw [Finset.sum_range_succ (fun j => (Nat.choose k j : ℤ) • (D^[j + 1] x)) k]
    simp only [Nat.choose_zero_right, Nat.choose_self, Function.iterate_zero_apply]
    have hmid : ∑ j ∈ Finset.range k, (Nat.choose k (j + 1) : ℤ) • (D^[j + 1] x) +
        ∑ j ∈ Finset.range k, (Nat.choose k j : ℤ) • (D^[j + 1] x) =
        ∑ j ∈ Finset.range k, (Nat.choose (k + 1) (j + 1) : ℤ) • (D^[j + 1] x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_zsmul, add_comm, ← Nat.cast_add, ← Nat.choose_succ_succ]
    rw [Finset.sum_range_succ (fun j => (Nat.choose (k + 1) (j + 1) : ℤ) • (D^[j + 1] x)) k]
    simp only [Nat.choose_self]
    rw [← hmid]
    abel

/-- If `D(π) = g • π - π ∈ P ^ (s + 1)` with `s ≥ 1`, then `D(P ^ m) ⊆ P ^ (m + s)` for all `m ≥ 1`. -/
private lemma diff_mem_pow_shift
    {E : Type} [Field E] [NumberField E]
    (P : Ideal (𝓞 E)) [hP_max : P.IsMaximal] (hPne : P ≠ ⊥)
    (hres : ∀ x : 𝓞 E, ∃ a : ℤ, x - (a : 𝓞 E) ∈ P)
    (g : E ≃ₐ[ℚ] E) (hact : ∀ k : ℕ, ∀ x ∈ P ^ k, g • x ∈ P ^ k)
    (π : 𝓞 E) (hπ_mem : π ∈ P) (hπ_not2 : π ∉ P ^ 2)
    (s : ℕ) (hDπ : g • π - π ∈ P ^ (s + 1)) :
    ∀ m : ℕ, 1 ≤ m → ∀ a ∈ P ^ m, g • a - a ∈ P ^ (m + s) := by
  have : P.IsPrime := hP_max.isPrime
  intro m hm
  -- Downward induction on k from m + s down to m (parameterized by d = m + s - k)
  have hdown : ∀ d : ℕ, d ≤ s → ∀ a ∈ P ^ (m + s - d), g • a - a ∈ P ^ (m + s) := by
    intro d
    induction d with
    | zero =>
      intro _ a ha
      simp only [Nat.sub_zero] at ha
      exact (P ^ (m + s)).sub_mem (hact (m + s) a ha) ha
    | succ d ih =>
      intro hds a ha
      let k := m + s - (d + 1)
      have hk_eq : k + 1 = m + s - d := by omega
      have hmk : m ≤ k := by omega
      have hpow_eq := pow_eq_span_pow_sup_pow_succ hPne hP_max.ne_top hπ_mem hπ_not2 k
      have ha_sup : a ∈ Ideal.span {π ^ k} ⊔ P ^ (k + 1) := hpow_eq ▸ ha
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp ha_sup
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu
      obtain ⟨c, hc⟩ := hres r
      have hrem_mem : (r - (c : 𝓞 E)) * π ^ k + v ∈ P ^ (k + 1) := by
        refine (P ^ (k + 1)).add_mem ?_ hv
        rw [pow_succ']
        exact Ideal.mul_mem_mul hc (Ideal.pow_mem_pow hπ_mem k)
      have ha_split : a = (c : 𝓞 E) * π ^ k + ((r - (c : 𝓞 E)) * π ^ k + v) := by
        linear_combination -huv
      have hD_rem : g • ((r - (c : 𝓞 E)) * π ^ k + v) - ((r - (c : 𝓞 E)) * π ^ k + v) ∈ P ^ (m + s) :=
        ih (by omega) _ (hk_eq ▸ hrem_mem)
      have hD_pow : g • (π ^ k) - π ^ k ∈ P ^ (m + s) := by
        have h1' : g • (π ^ k) = ((g • π - π) + π) ^ k := by
          have hmp : g • (π ^ k) = (g • π) ^ k :=
            map_pow (MulSemiringAction.toRingEquiv (E ≃ₐ[ℚ] E) (𝓞 E) g) π k
          rw [hmp]; congr 1; ring
        have hsub : ((g • π - π) + π) ^ k - π ^ k =
            ∑ j ∈ (Finset.range (k + 1)).erase 0,
              (g • π - π) ^ j * π ^ (k - j) * (Nat.choose k j : 𝓞 E) := by
          rw [add_pow]
          have hadd := Finset.add_sum_erase (Finset.range (k + 1))
            (fun j => (g • π - π) ^ j * π ^ (k - j) * (Nat.choose k j : 𝓞 E))
            (Finset.mem_range.mpr (Nat.succ_pos k))
          simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one] at hadd
          exact sub_eq_of_eq_add' hadd.symm
        rw [h1', hsub]
        refine Ideal.sum_mem _ fun j hj => ?_
        have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
        have hterm1 : (g • π - π) ^ j ∈ P ^ (j * (s + 1)) := by
          rw [mul_comm, pow_mul]
          exact Ideal.pow_mem_pow hDπ j
        have hterm2 : π ^ (k - j) ∈ P ^ (k - j) := Ideal.pow_mem_pow hπ_mem (k - j)
        have hprod : (g • π - π) ^ j * π ^ (k - j) ∈ P ^ (j * (s + 1) + (k - j)) := by
          rw [pow_add]
          exact Ideal.mul_mem_mul hterm1 hterm2
        have hle_exp : m + s ≤ j * (s + 1) + (k - j) := by
          have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
          have hjs : s ≤ j * s := Nat.le_mul_of_pos_left s hj1
          have hexp : j * (s + 1) + (k - j) = k + j * s := by
            have : j * (s + 1) = j * s + j := by ring
            omega
          omega
        exact (P ^ (m + s)).mul_mem_right _ (Ideal.pow_le_pow_right hle_exp hprod)
      have hD_c : g • ((c : 𝓞 E) * π ^ k) - (c : 𝓞 E) * π ^ k ∈ P ^ (m + s) := by
        have hsm : g • ((c : 𝓞 E) * π ^ k) - (c : 𝓞 E) * π ^ k = (c : 𝓞 E) * (g • (π ^ k) - π ^ k) := by
          rw [smul_mul', show g • (c : 𝓞 E) = (c : 𝓞 E) from map_intCast
            (MulSemiringAction.toRingEquiv (E ≃ₐ[ℚ] E) (𝓞 E) g) c]
          ring
        rw [hsm]
        exact (P ^ (m + s)).mul_mem_left _ hD_pow
      rw [ha_split, smul_add]
      have hcomb : g • ((c : 𝓞 E) * π ^ k) + g • ((r - (c : 𝓞 E)) * π ^ k + v) -
          ((c : 𝓞 E) * π ^ k + ((r - (c : 𝓞 E)) * π ^ k + v)) =
          (g • ((c : 𝓞 E) * π ^ k) - (c : 𝓞 E) * π ^ k) +
          (g • ((r - (c : 𝓞 E)) * π ^ k + v) - ((r - (c : 𝓞 E)) * π ^ k + v)) := by ring
      rw [hcomb]
      exact (P ^ (m + s)).add_mem hD_c hD_rem
  simpa using hdown s (le_refl s)

/-- In a totally ramified Galois extension `E/ℚ` at prime `q`, any element `g ∈ Gal(E/ℚ)` with
`g ^ q = 1` satisfies `g • π - π ∈ P ^ 2`. -/
private lemma higher_ram_first_step
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (q : ℕ) (hq : q.Prime)
    (P : Ideal (𝓞 E)) [hP_max : P.IsMaximal] [hPl : P.LiesOver (Ideal.span {(q : ℤ)})]
    (he : P.ramificationIdx ℤ = Module.finrank ℚ E)
    (π : 𝓞 E) (hπ_mem : π ∈ P) (hπ_not2 : π ∉ P ^ 2)
    (g : E ≃ₐ[ℚ] E) (hgq : g ^ q = 1) :
    g • π - π ∈ P ^ 2 := by
  have : P.IsPrime := hP_max.isPrime
  have hPne : P ≠ ⊥ := by
    intro hbot
    have h1 : (q : ℤ) ∈ Ideal.span {(q : ℤ)} := Ideal.subset_span rfl
    rw [hPl.over, Ideal.mem_comap, hbot, Ideal.mem_bot] at h1
    exact hq.ne_zero (by simpa using h1)
  obtain ⟨hres, hact⟩ := totally_ramified_rat_res_and_action E q hq P he
  have hgp_mem : g • π ∈ P := by simpa using hact g 1 π (by simpa using hπ_mem)
  have hpow1 := pow_eq_span_pow_sup_pow_succ hPne hP_max.ne_top hπ_mem hπ_not2 1
  rw [pow_one, pow_one] at hpow1
  have hgp_sup : g • π ∈ Ideal.span {π} ⊔ P ^ 2 := hpow1 ▸ hgp_mem
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hgp_sup
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu
  obtain ⟨c, hc⟩ := hres r
  have hstep : g • π - (c : 𝓞 E) * π ∈ P ^ 2 := by
    have hdiff : g • π - (c : 𝓞 E) * π = (r - (c : 𝓞 E)) * π + v := by linear_combination -huv
    rw [hdiff]
    exact (P ^ 2).add_mem (by rw [pow_two]; exact Ideal.mul_mem_mul hc hπ_mem) hv
  have hpow_step : ∀ k : ℕ, (g ^ k) • π - ((c ^ k : ℤ) : 𝓞 E) * π ∈ P ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' g k, mul_smul]
      have h1 : g • ((g ^ k) • π) - ((c ^ (k + 1) : ℤ) : 𝓞 E) * π =
          g • ((g ^ k) • π - ((c ^ k : ℤ) : 𝓞 E) * π) +
          ((c ^ k : ℤ) : 𝓞 E) * (g • π - (c : 𝓞 E) * π) := by
        rw [smul_sub, smul_mul',
          show g • ((c ^ k : ℤ) : 𝓞 E) = ((c ^ k : ℤ) : 𝓞 E) from map_intCast
            (MulSemiringAction.toRingEquiv (E ≃ₐ[ℚ] E) (𝓞 E) g) (c ^ k)]
        push_cast [pow_succ']
        ring
      rw [h1]
      exact (P ^ 2).add_mem (hact g 2 _ ih) ((P ^ 2).mul_mem_left _ hstep)
  have hq_mem : ((1 - c ^ q : ℤ) : 𝓞 E) * π ∈ P ^ 2 := by
    have h1 := hpow_step q
    rw [hgq, one_smul] at h1
    have h2 : ((1 - c ^ q : ℤ) : 𝓞 E) * π = π - ((c ^ q : ℤ) : 𝓞 E) * π := by push_cast; ring
    rwa [h2]
  have h1cq_mem : ((1 - c ^ q : ℤ) : 𝓞 E) ∈ P := by
    by_contra hnotP
    exact hπ_not2 (mem_pow_of_mul_mem_pow_of_notMem hPne hnotP hq_mem)
  have h1cq_dvd : (q : ℤ) ∣ 1 - c ^ q := by
    have hmem : (1 - c ^ q : ℤ) ∈ Ideal.span {(q : ℤ)} := by
      rw [hPl.over]
      exact h1cq_mem
    exact Ideal.mem_span_singleton.mp hmem
  have : Fact q.Prime := ⟨hq⟩
  have hcq_eq1 : (c : ZMod q) ^ q = 1 := by
    have h0 : ((1 - c ^ q : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h1cq_dvd
    push_cast at h0
    exact (sub_eq_zero.mp h0).symm
  have hc_eq1 : (c : ZMod q) = 1 := by
    rw [← ZMod.pow_card (c : ZMod q)]
    exact hcq_eq1
  have hq_dvd_c1 : (q : ℤ) ∣ c - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr hc_eq1
  have hc1_memP : ((c - 1 : ℤ) : 𝓞 E) ∈ P := by
    have hmem : (c - 1 : ℤ) ∈ Ideal.span {(q : ℤ)} := Ideal.mem_span_singleton.mpr hq_dvd_c1
    rw [hPl.over] at hmem
    exact hmem
  have hfinal : g • π - π = (g • π - (c : 𝓞 E) * π) + ((c - 1 : ℤ) : 𝓞 E) * π := by
    push_cast; ring
  rw [hfinal]
  exact (P ^ 2).add_mem hstep (by rw [pow_two]; exact Ideal.mul_mem_mul hc1_memP hπ_mem)

/-- For a Galois extension `M/ℚ` of odd prime degree `q` totally ramified at `q`, the `Q`-valuation
of `differentIdeal ℤ (𝓞 M)` is exactly `2 * (q - 1)`. -/
private lemma jump_eq_one_of_odd_prime_degree
    (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hdim : Module.finrank ℚ M = q)
    (Q : Ideal (𝓞 M)) [hQ_max : Q.IsMaximal] [hQl : Q.LiesOver (Ideal.span {(q : ℤ)})]
    (he : Q.ramificationIdx ℤ = q) :
    (UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 M))).count Q = 2 * (q - 1) := by
  classical
  have hq_max : (Ideal.span {(q : ℤ)}).IsMaximal := ideal_span_prime_isMaximal q hq
  have hq_ne : Ideal.span {(q : ℤ)} ≠ ⊥ := ideal_span_prime_ne_bot q hq
  have : (Ideal.span {(q : ℤ)}).IsPrime := hq_max.isPrime
  have : Q.IsPrime := hQ_max.isPrime
  have hQne : Q ≠ ⊥ := by
    intro hbot
    have h1 : (q : ℤ) ∈ Ideal.span {(q : ℤ)} := Ideal.subset_span rfl
    rw [hQl.over, Ideal.mem_comap, hbot, Ideal.mem_bot] at h1
    exact hq.ne_zero (by simpa using h1)
  have hQ_prime : Prime Q := (Ideal.prime_iff_isPrime hQne).mpr inferInstance
  have he' : Q.ramificationIdx ℤ = Module.finrank ℚ M := he.trans hdim.symm
  obtain ⟨_, hmap_eq, _⟩ := totally_ramified_props ℤ ℚ M (Ideal.span {(q : ℤ)}) hq_ne Q he'
  rw [hdim] at hmap_eq
  obtain ⟨hres, hact⟩ := totally_ramified_rat_res_and_action M q hq Q he'
  obtain ⟨π, hπ_mem, hπ_not2⟩ := exists_uniformizer Q hQne hQ_max.ne_top
  have h_adj : Algebra.adjoin ℚ {algebraMap (𝓞 M) M π} = ⊤ :=
    adjoin_uniformizer_eq_top ℤ ℚ M (Ideal.span {(q : ℤ)}) hq_ne Q he' π hπ_mem hπ_not2
  have hdiff_sum := different_count_eq_sum_of_totally_ramified ℤ ℚ M
    (Ideal.span {(q : ℤ)}) hq_ne Q he' π hπ_mem hπ_not2
  -- Show each g ≠ 1 has v_Q(π - g • π) = 2
  have heach : ∀ g ∈ (Finset.univ : Finset (M ≃ₐ[ℚ] M)).erase 1,
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π - g • π})).count Q = 2 := by
    intro g hg
    have hg1 : g ≠ 1 := Finset.ne_of_mem_erase hg
    have hgq : g ^ q = 1 := by
      have : Fintype (M ≃ₐ[ℚ] M) := Fintype.ofFinite _
      have hc : Fintype.card (M ≃ₐ[ℚ] M) = q := by
        rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ M, hdim]
      rw [← hc]; exact pow_card_eq_one
    have hD_ne : g • π - π ≠ 0 := by
      intro h0
      apply hg1
      apply AlgEquiv.ext
      intro y
      have hy : y ∈ Algebra.adjoin ℚ ({algebraMap (𝓞 M) M π} : Set M) := h_adj ▸ trivial
      refine Algebra.adjoin_induction ?_ (fun r => by simp)
        (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb])
        (fun a b _ _ ha hb => by rw [map_mul, map_mul, ha, hb]) hy
      rintro _ rfl
      exact congrArg (algebraMap (𝓞 M) M) (sub_eq_zero.mp h0)
    have hspan_neg : Ideal.span {π - g • π} = Ideal.span {g • π - π} := by
      rw [show π - g • π = -(g • π - π) by ring, Ideal.span_singleton_neg]
    rw [hspan_neg]
    have hspan_ne : Ideal.span {g • π - π} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
    let v := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {g • π - π})).count Q
    have hmem2 : g • π - π ∈ Q ^ 2 := higher_ram_first_step M q hq Q he' π hπ_mem hπ_not2 g hgq
    have hv_ge2 : 2 ≤ v := by
      have hdvd : Q ^ 2 ∣ Ideal.span {g • π - π} :=
        Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem2))
      have hle := Multiset.count_le_of_le Q
        ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero 2 hQne) hspan_ne).mp hdvd)
      rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hQ_prime.irreducible,
        normalize_eq, Multiset.count_singleton_self, mul_one] at hle
      exact hle
    have hmem_v : g • π - π ∈ Q ^ v := by
      have hdvd : Q ^ v ∣ Ideal.span {g • π - π} := by
        rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero v hQne) hspan_ne,
          UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hQ_prime.irreducible,
          normalize_eq, Multiset.le_iff_count]
        intro I
        rw [Multiset.count_nsmul, Multiset.count_singleton]
        split_ifs with hIQ
        · subst hIQ; simp [v]
        · simp
      exact Ideal.span_le.mp (Ideal.dvd_iff_le.mp hdvd) (Set.mem_singleton _)
    -- Suppose v ≥ 3 (i.e. s = v - 1 ≥ 2) and derive a contradiction from binomial expansion
    by_contra hv_ne2
    let s := v - 1
    have hs2 : 2 ≤ s := by omega
    have hv_eq : s + 1 = v := by omega
    have hDπ_mem : g • π - π ∈ Q ^ (s + 1) := hv_eq.symm ▸ hmem_v
    have hshift := diff_mem_pow_shift Q hQne hres g (hact g) π hπ_mem hπ_not2 s hDπ_mem
    let Dfun : 𝓞 M → 𝓞 M := fun y => g • y - y
    have hiter_mem : ∀ j : ℕ, 1 ≤ j → (Dfun^[j] π) ∈ Q ^ (1 + j * s) := by
      intro j
      induction j with
      | zero => intro h0; omega
      | succ j ih =>
        intro _
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simpa [Dfun, add_comm] using hDπ_mem
        · rw [Function.iterate_succ_apply']
          have hprev := ih hj
          have hnext := hshift (1 + j * s) (by omega) _ hprev
          have hexp : 1 + j * s + s = 1 + (j + 1) * s := by ring
          rwa [hexp] at hnext
    -- Binomial identity at k = q: ∑_{j=1}^q C(q,j) • Dfun^[j] π = 0
    have hbin := iter_diff_binomial g π q
    rw [hgq, one_smul] at hbin
    rw [Finset.sum_range_succ' (fun j => (Nat.choose q j : ℤ) • (Dfun^[j] π)) q] at hbin
    simp only [Nat.choose_zero_right, Function.iterate_zero_apply] at hbin
    have hsum0 : ∑ j ∈ Finset.range q, (Nat.choose q (j + 1) : ℤ) • (Dfun^[j + 1] π) = 0 := by
      linear_combination -hbin
    -- Split off j = 0 (which is q • Dfun π)
    have hq_ge3 : 3 ≤ q := by have := hq.two_le; omega
    have hsum_split := Finset.sum_range_succ'
      (fun j => (Nat.choose q (j + 1) : ℤ) • (Dfun^[j + 1] π)) (q - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at hsum_split
    rw [hsum_split, Nat.choose_one_right] at hsum0
    -- Show every remaining term (j' = j + 2 for 0 ≤ j < q - 1) lies in Q ^ (q + 2 + s)
    have hq_mem_Qq : (q : 𝓞 M) ∈ Q ^ q := by
      rw [← hmap_eq]
      have h1 : (q : ℤ) ∈ Ideal.span {(q : ℤ)} := Ideal.subset_span rfl
      simpa using Ideal.mem_map_of_mem (algebraMap ℤ (𝓞 M)) h1
    have hrest_mem : (∑ j ∈ Finset.range (q - 1),
        (Nat.choose q (j + 2) : ℤ) • (Dfun^[j + 2] π)) ∈ Q ^ (q + 2 + s) := by
      refine Ideal.sum_mem _ fun j hj => ?_
      have hj_lt : j < q - 1 := Finset.mem_range.mp hj
      by_cases hj_last : j + 2 = q
      · rw [hj_last, Nat.choose_self, Nat.cast_one, one_zsmul]
        have hm := hiter_mem q (by omega)
        have hexp : q + 2 + s ≤ 1 + q * s := by nlinarith only [hq_ge3, hs2]
        exact Ideal.pow_le_pow_right hexp hm
      · have hj2_lt : j + 2 < q := by omega
        have hdvd_c : q ∣ Nat.choose q (j + 2) := hq.dvd_choose_self (by omega) hj2_lt
        obtain ⟨c, hc⟩ := hdvd_c
        have hc_mem : ((Nat.choose q (j + 2) : ℤ) : 𝓞 M) ∈ Q ^ q := by
          rw [hc, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
          exact (Q ^ q).mul_mem_right _ hq_mem_Qq
        have hD_mem : Dfun^[j + 2] π ∈ Q ^ (1 + 2 * s) := by
          have hm := hiter_mem (j + 2) (by omega)
          have hexp : 1 + 2 * s ≤ 1 + (j + 2) * s := by nlinarith only [hs2]
          exact Ideal.pow_le_pow_right hexp hm
        have hprod : ((Nat.choose q (j + 2) : ℤ) : 𝓞 M) * (Dfun^[j + 2] π) ∈ Q ^ (q + (1 + 2 * s)) := by
          rw [pow_add]
          exact Ideal.mul_mem_mul hc_mem hD_mem
        rw [zsmul_eq_mul]
        exact Ideal.pow_le_pow_right (by omega : q + 2 + s ≤ q + (1 + 2 * s)) hprod
    -- Hence (q : 𝓞 M) * (g • π - π) ∈ Q ^ (q + 2 + s)
    have hqD_mem : (q : 𝓞 M) * (g • π - π) ∈ Q ^ (q + 2 + s) := by
      have heq : (q : 𝓞 M) * (g • π - π) = -(∑ j ∈ Finset.range (q - 1),
          (Nat.choose q (j + 2) : ℤ) • (Dfun^[j + 2] π)) := by
        have h1 : (q : ℤ) • (Dfun^[1] π) = (q : 𝓞 M) * (g • π - π) := by
          simp [Dfun, zsmul_eq_mul]
        linear_combination hsum0 - h1
      rw [heq]
      exact neg_mem hrest_mem
    -- Compute v_Q(q * (g • π - π)) = q + v = q + 1 + s < q + 2 + s, contradiction!
    have hq_span_eq : Ideal.span {(q : 𝓞 M)} = Q ^ q := by
      have h1 : (Ideal.span {(q : ℤ)}).map (algebraMap ℤ (𝓞 M)) = Ideal.span {(q : 𝓞 M)} := by
        rw [Ideal.map_span, Set.image_singleton]
        simp
      rw [← h1, hmap_eq]
    have hprod_span : Ideal.span {(q : 𝓞 M) * (g • π - π)} = Q ^ q * Ideal.span {g • π - π} := by
      rw [← hq_span_eq, Ideal.span_singleton_mul_span_singleton]
    have hprod_ne : Ideal.span {(q : 𝓞 M) * (g • π - π)} ≠ ⊥ := by
      rw [hprod_span]
      exact mul_ne_zero (pow_ne_zero q hQne) hspan_ne
    have hdvd_bad : Q ^ (q + 2 + s) ∣ Ideal.span {(q : 𝓞 M) * (g • π - π)} :=
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hqD_mem))
    have hc_bad := Multiset.count_le_of_le Q
      ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero _ hQne) hprod_ne).mp hdvd_bad)
    rw [hprod_span, UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero q hQne) hspan_ne,
      Multiset.count_add, UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul, Multiset.count_nsmul,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hQ_prime.irreducible,
      normalize_eq, Multiset.count_singleton_self, mul_one, mul_one] at hc_bad
    change q + 2 + s ≤ q + v at hc_bad
    omega
  rw [hdiff_sum, Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
  have hcard : ((Finset.univ : Finset (M ≃ₐ[ℚ] M)).erase 1).card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ,
      ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ M, hdim]
  rw [hcard, mul_comm]

/-- For a totally ramified Galois extension `E/ℚ` at prime `q`, the `i`-th higher ramification
subgroup `G_i = {σ | σ • π - π ∈ P ^ (i + 1)}` satisfies `|G_i| ≤ q * |G_{i+1}|` for `i ≥ 1`. -/
private lemma higher_ram_index_le
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (q : ℕ) (hq : q.Prime)
    (P : Ideal (𝓞 E)) [hP_max : P.IsMaximal] [hPl : P.LiesOver (Ideal.span {(q : ℤ)})]
    (he : P.ramificationIdx ℤ = Module.finrank ℚ E)
    (π : 𝓞 E) (hπ_mem : π ∈ P) (hπ_not2 : π ∉ P ^ 2)
    (i : ℕ) (hi : 1 ≤ i)
    (Gi Gi1 : Subgroup (E ≃ₐ[ℚ] E))
    (hGi : ∀ σ, σ ∈ Gi ↔ σ • π - π ∈ P ^ (i + 1))
    (hGi1 : ∀ σ, σ ∈ Gi1 ↔ σ • π - π ∈ P ^ (i + 2)) :
    Nat.card Gi ≤ q * Nat.card Gi1 := by
  classical
  have : P.IsPrime := hP_max.isPrime
  have hPne : P ≠ ⊥ := by
    intro hbot
    have h1 : (q : ℤ) ∈ Ideal.span {(q : ℤ)} := Ideal.subset_span rfl
    rw [hPl.over, Ideal.mem_comap, hbot, Ideal.mem_bot] at h1
    exact hq.ne_zero (by simpa using h1)
  obtain ⟨hres, hact⟩ := totally_ramified_rat_res_and_action E q hq P he
  -- For every σ ∈ Gi, there exists a : ℤ with σ • π - π - a * π^(i+1) ∈ P^(i+2)
  have hex_coeff : ∀ σ : Gi, ∃ a : ℤ, σ.1 • π - π - (a : 𝓞 E) * π ^ (i + 1) ∈ P ^ (i + 2) := by
    intro ⟨σ, hσ⟩
    have hmem := (hGi σ).mp hσ
    have hpow := pow_eq_span_pow_sup_pow_succ hPne hP_max.ne_top hπ_mem hπ_not2 (i + 1)
    have hsup : σ • π - π ∈ Ideal.span {π ^ (i + 1)} ⊔ P ^ (i + 2) := hpow ▸ hmem
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hsup
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨a, ha⟩ := hres r
    refine ⟨a, ?_⟩
    have hdiff : σ • π - π - (a : 𝓞 E) * π ^ (i + 1) = (r - (a : 𝓞 E)) * π ^ (i + 1) + v := by
      linear_combination -huv
    rw [hdiff]
    refine (P ^ (i + 2)).add_mem ?_ hv
    rw [show i + 2 = (i + 1) + 1 from rfl, pow_succ']
    exact Ideal.mul_mem_mul ha (Ideal.pow_mem_pow hπ_mem (i + 1))
  -- Uniqueness of (a : ZMod q)
  have huniq : ∀ (a b : ℤ) (x : 𝓞 E),
      x - (a : 𝓞 E) * π ^ (i + 1) ∈ P ^ (i + 2) →
      x - (b : 𝓞 E) * π ^ (i + 1) ∈ P ^ (i + 2) →
      (a : ZMod q) = (b : ZMod q) := by
    intro a b x ha hb
    have hsub : ((b - a : ℤ) : 𝓞 E) * π ^ (i + 1) ∈ P ^ (i + 2) := by
      have h1 : ((b - a : ℤ) : 𝓞 E) * π ^ (i + 1) =
          (x - (a : 𝓞 E) * π ^ (i + 1)) - (x - (b : 𝓞 E) * π ^ (i + 1)) := by push_cast; ring
      rw [h1]
      exact (P ^ (i + 2)).sub_mem ha hb
    have hbaP : ((b - a : ℤ) : 𝓞 E) ∈ P := by
      have hπn : π ^ (i + 1) ∉ P ^ (i + 2) := by
        intro hmem
        have hP_prime : Prime P := (Ideal.prime_iff_isPrime hPne).mpr inferInstance
        have hπ_ne : π ≠ 0 := fun h0 => hπ_not2 (h0 ▸ zero_mem _)
        have hspan_ne : Ideal.span {π} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
        have hcount1 : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π})).count P < 2 := by
          by_contra hge
          apply hπ_not2
          have hdvd : P ^ 2 ∣ Ideal.span {π} := by
            rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
              (pow_ne_zero 2 hPne) hspan_ne,
              UniqueFactorizationMonoid.normalizedFactors_pow,
              UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible,
              normalize_eq, Multiset.le_iff_count]
            intro I
            rw [Multiset.count_nsmul, Multiset.count_singleton]
            split_ifs with hIP
            · subst hIP; simp; omega
            · simp
          exact Ideal.span_le.mp (Ideal.dvd_iff_le.mp hdvd) (Set.mem_singleton π)
        have hpow_ne : Ideal.span {π ^ (i + 1)} ≠ ⊥ := by
          rw [ne_eq, Ideal.span_singleton_eq_bot]; exact pow_ne_zero _ hπ_ne
        have hdvd : P ^ (i + 2) ∣ Ideal.span {π ^ (i + 1)} :=
          Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
        have hc := Multiset.count_le_of_le P
          ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
            (pow_ne_zero _ hPne) hpow_ne).mp hdvd)
        rw [← Ideal.span_singleton_pow, UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul, Multiset.count_nsmul,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible,
          normalize_eq, Multiset.count_singleton_self, mul_one] at hc
        nlinarith only [hc, hcount1]
      by_contra hnotP
      exact hπn (mem_pow_of_mul_mem_pow_of_notMem hPne hnotP hsub)
    have hdvd : (q : ℤ) ∣ b - a := by
      have hmem : (b - a : ℤ) ∈ Ideal.span {(q : ℤ)} := by rw [hPl.over]; exact hbaP
      exact Ideal.mem_span_singleton.mp hmem
    have h0 : ((b - a : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    push_cast at h0
    exact (sub_eq_zero.mp h0).symm
  let cFun : Gi → ℤ := fun σ => Classical.choose (hex_coeff σ)
  have hcSpec : ∀ σ : Gi, σ.1 • π - π - (cFun σ : 𝓞 E) * π ^ (i + 1) ∈ P ^ (i + 2) :=
    fun σ => Classical.choose_spec (hex_coeff σ)
  -- ψ : Gi →* Multiplicative (ZMod q)
  have hmul_coeff : ∀ σ τ : Gi,
      ((σ * τ).1 • π - π) - ((cFun σ + cFun τ : ℤ) : 𝓞 E) * π ^ (i + 1) ∈ P ^ (i + 2) := by
    intro σ τ
    have hσ_mem2 : σ.1 • π - π ∈ P ^ 2 := Ideal.pow_le_pow_right (by omega : 2 ≤ i + 1) ((hGi σ.1).mp σ.2)
    have hpow_diff : σ.1 • (π ^ (i + 1)) - π ^ (i + 1) ∈ P ^ (i + 2) := by
      have h1 : σ.1 • (π ^ (i + 1)) = ((σ.1 • π - π) + π) ^ (i + 1) := by
        have hmp : σ.1 • (π ^ (i + 1)) = (σ.1 • π) ^ (i + 1) :=
          map_pow (MulSemiringAction.toRingEquiv (E ≃ₐ[ℚ] E) (𝓞 E) σ.1) π (i + 1)
        rw [hmp]; congr 1; ring
      have hsub : ((σ.1 • π - π) + π) ^ (i + 1) - π ^ (i + 1) =
          ∑ j ∈ (Finset.range (i + 2)).erase 0,
            (σ.1 • π - π) ^ j * π ^ (i + 1 - j) * (Nat.choose (i + 1) j : 𝓞 E) := by
        rw [add_pow]
        have hadd := Finset.add_sum_erase (Finset.range (i + 2))
          (fun j => (σ.1 • π - π) ^ j * π ^ (i + 1 - j) * (Nat.choose (i + 1) j : 𝓞 E))
          (Finset.mem_range.mpr (Nat.succ_pos (i + 1)))
        simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one] at hadd
        exact sub_eq_of_eq_add' hadd.symm
      rw [h1, hsub]
      refine Ideal.sum_mem _ fun j hj => ?_
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      have hjk : j ≤ i + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
      have ht1 : (σ.1 • π - π) ^ j ∈ P ^ (j * 2) := by
        rw [mul_comm, pow_mul]; exact Ideal.pow_mem_pow hσ_mem2 j
      have ht2 : π ^ (i + 1 - j) ∈ P ^ (i + 1 - j) := Ideal.pow_mem_pow hπ_mem _
      have hp : (σ.1 • π - π) ^ j * π ^ (i + 1 - j) ∈ P ^ (j * 2 + (i + 1 - j)) := by
        rw [pow_add]; exact Ideal.mul_mem_mul ht1 ht2
      exact (P ^ (i + 2)).mul_mem_right _ (Ideal.pow_le_pow_right (by omega : i + 2 ≤ j * 2 + (i + 1 - j)) hp)
    have hτ_act : σ.1 • (τ.1 • π - π - (cFun τ : 𝓞 E) * π ^ (i + 1)) ∈ P ^ (i + 2) :=
      hact σ.1 (i + 2) _ (hcSpec τ)
    have hident : ((σ * τ).1 • π - π) - ((cFun σ + cFun τ : ℤ) : 𝓞 E) * π ^ (i + 1) =
        σ.1 • (τ.1 • π - π - (cFun τ : 𝓞 E) * π ^ (i + 1)) +
        (cFun τ : 𝓞 E) * (σ.1 • (π ^ (i + 1)) - π ^ (i + 1)) +
        (σ.1 • π - π - (cFun σ : 𝓞 E) * π ^ (i + 1)) := by
      have hsm_mul : (σ * τ).1 • π = σ.1 • (τ.1 • π) := mul_smul σ.1 τ.1 π
      rw [hsm_mul, smul_sub, smul_sub, smul_mul',
        show σ.1 • (cFun τ : 𝓞 E) = (cFun τ : 𝓞 E) from map_intCast
          (MulSemiringAction.toRingEquiv (E ≃ₐ[ℚ] E) (𝓞 E) σ.1) (cFun τ)]
      push_cast; ring
    rw [hident]
    exact (P ^ (i + 2)).add_mem ((P ^ (i + 2)).add_mem hτ_act ((P ^ (i + 2)).mul_mem_left _ hpow_diff))
      (hcSpec σ)
  let ψ : Gi →* Multiplicative (ZMod q) :=
    { toFun := fun σ => Multiplicative.ofAdd (cFun σ : ZMod q)
      map_one' := by
        change Multiplicative.ofAdd (cFun 1 : ZMod q) = Multiplicative.ofAdd (0 : ZMod q)
        congr 1
        simpa using huniq (cFun 1) 0 ((1 : Gi).1 • π - π) (hcSpec 1) (by simp)
      map_mul' := fun σ τ => by
        change Multiplicative.ofAdd (cFun (σ * τ) : ZMod q) =
          Multiplicative.ofAdd ((cFun σ : ZMod q) + (cFun τ : ZMod q))
        congr 1
        have h := huniq (cFun (σ * τ)) (cFun σ + cFun τ) ((σ * τ).1 • π - π) (hcSpec (σ * τ)) (hmul_coeff σ τ)
        simpa using h }
  -- ker ψ embeds into Gi1
  have hker_le : ∀ σ : ψ.ker, σ.1.1 ∈ Gi1 := by
    intro ⟨⟨σ, hσ⟩, hker⟩
    rw [hGi1]
    have h0 : (cFun ⟨σ, hσ⟩ : ZMod q) = 0 := hker
    have hdvd : (q : ℤ) ∣ cFun ⟨σ, hσ⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have hcP : (cFun ⟨σ, hσ⟩ : 𝓞 E) ∈ P := by
      have hmem : cFun ⟨σ, hσ⟩ ∈ Ideal.span {(q : ℤ)} := Ideal.mem_span_singleton.mpr hdvd
      rw [hPl.over] at hmem; exact hmem
    have hcπ : (cFun ⟨σ, hσ⟩ : 𝓞 E) * π ^ (i + 1) ∈ P ^ (i + 2) := by
      rw [show i + 2 = (i + 1) + 1 from rfl, pow_succ']
      exact Ideal.mul_mem_mul hcP (Ideal.pow_mem_pow hπ_mem (i + 1))
    have h1 := hcSpec ⟨σ, hσ⟩
    have h2 : σ • π - π = (σ • π - π - (cFun ⟨σ, hσ⟩ : 𝓞 E) * π ^ (i + 1)) +
        (cFun ⟨σ, hσ⟩ : 𝓞 E) * π ^ (i + 1) := by ring
    rw [h2]
    exact (P ^ (i + 2)).add_mem h1 hcπ
  have hker_le_card : Nat.card ψ.ker ≤ Nat.card Gi1 := by
    let f : ψ.ker → Gi1 := fun x => ⟨x.1.1, hker_le x⟩
    have hfinj : Function.Injective f := fun a b hab =>
      Subtype.ext (Subtype.ext (congrArg (fun x : Gi1 => x.1) hab))
    exact Nat.card_le_card_of_injective f hfinj
  have hrange_le : Nat.card ψ.range ≤ q := by
    have : NeZero q := ⟨hq.ne_zero⟩
    have h1 : Nat.card ψ.range ≤ Nat.card (Multiplicative (ZMod q)) :=
      Nat.card_le_card_of_injective ψ.range.subtype Subtype.val_injective
    have h2 : Nat.card (Multiplicative (ZMod q)) = q := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    omega
  have hlag := Subgroup.card_mul_index ψ.ker
  have hidx_eq : ψ.ker.index = Nat.card ψ.range := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
  rw [hidx_eq] at hlag
  nlinarith only [hlag, hker_le_card, hrange_le]

/-- Step 1-3 for `no_zmod_sq_ramified_only_at_odd_prime`: extract the unique prime `P` over `q`,
a uniformizer `π`, the ramification jump `t ≥ 1`, subgroup `H = G_{t+1}` of order `q`, and
an element `g ∉ H` generating `N` of order `q` disjoint from `H`. -/
private lemma exists_ram_jump_zmod_sq
    (E : IntermediateField ℚ Ω) [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hab : ∀ g h : E ≃ₐ[ℚ] E, g * h = h * g)
    (hdim : Module.finrank ℚ E = q ^ 2)
    (hexp : ∀ σ : E ≃ₐ[ℚ] E, σ ^ q = 1)
    (hunram : ∀ p : ℕ, p.Prime → p ≠ q → IsUnramAt E p) :
    ∃ (P : Ideal (𝓞 E)) (_ : P.IsMaximal) (_ : P.LiesOver (Ideal.span {(q : ℤ)}))
      (π : 𝓞 E) (t : ℕ) (H : Subgroup (E ≃ₐ[ℚ] E)) (g : E ≃ₐ[ℚ] E),
      P.ramificationIdx ℤ = Module.finrank ℚ E ∧
      π ∈ P ∧ π ∉ P ^ 2 ∧ 1 ≤ t ∧
      (∀ σ : E ≃ₐ[ℚ] E, σ • π - π ∈ P ^ (t + 1)) ∧
      (∀ σ : E ≃ₐ[ℚ] E, σ ∈ H ↔ σ • π - π ∈ P ^ (t + 2)) ∧
      Nat.card H = q ∧ g ∉ H ∧
      Nat.card (Subgroup.zpowers g) = q ∧
      (∀ σ ∈ Subgroup.zpowers g, σ ∈ H → σ = 1) := by
  classical
  have hq_ge3 : 3 ≤ q := by have := hq.two_le; omega
  have hq_max : (Ideal.span {(q : ℤ)}).IsMaximal := ideal_span_prime_isMaximal q hq
  have hq_ne : Ideal.span {(q : ℤ)} ≠ ⊥ := ideal_span_prime_ne_bot q hq
  have : (Ideal.span {(q : ℤ)}).IsPrime := hq_max.isPrime
  obtain ⟨P, hP_max, hPl⟩ := exists_prime_over_nat E q hq
  have : P.IsPrime := hP_max.isPrime
  obtain ⟨hF_fin, _, hF_unram_q, hF_mul, _⟩ := isUnramAt_inertia_fixedField E hab q hq P
  let Fq : IntermediateField ℚ Ω := (IntermediateField.fixedField (Ideal.inertia (E ≃ₐ[ℚ] E) P)).map E.val
  have hFq_le : Fq ≤ E := fun x ⟨y, _, hy⟩ => hy ▸ y.2
  have hFq_dim1 : Module.finrank ℚ Fq = 1 := by
    by_contra hne1
    obtain ⟨p, hp, hpram⟩ := exists_not_isUnramAt_of_ne_one Fq hne1
    by_cases hpq : p = q
    · subst hpq; exact hpram hF_unram_q
    · exact hpram (isUnramAt_of_le hFq_le p (hunram p hp hpq))
  have hI_card : Nat.card (Ideal.inertia (E ≃ₐ[ℚ] E) P) = q ^ 2 := by
    change Module.finrank ℚ Fq * Nat.card (Ideal.inertia (E ≃ₐ[ℚ] E) P) = Module.finrank ℚ E at hF_mul
    rw [hFq_dim1, one_mul, hdim] at hF_mul
    exact hF_mul
  have he : P.ramificationIdx ℤ = Module.finrank ℚ E := by
    have : IsGaloisGroup (E ≃ₐ[ℚ] E) ℤ (𝓞 E) := isGaloisGroup_ringOfIntegers E
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(q : ℤ)}) P (E ≃ₐ[ℚ] E),
      ← card_inertia_eq_ramificationIdxIn_nat E q hq P, hI_card, hdim]
  have hPne : P ≠ ⊥ := by
    intro hbot
    have h1 : (q : ℤ) ∈ Ideal.span {(q : ℤ)} := Ideal.subset_span rfl
    rw [hPl.over, Ideal.mem_comap, hbot, Ideal.mem_bot] at h1
    exact hq.ne_zero (by simpa using h1)
  have hP_prime : Prime P := (Ideal.prime_iff_isPrime hPne).mpr inferInstance
  obtain ⟨_, hact⟩ := totally_ramified_rat_res_and_action E q hq P he
  obtain ⟨π, hπ_mem, hπ_not2⟩ := exists_uniformizer P hPne hP_max.ne_top
  have h_adj : Algebra.adjoin ℚ {algebraMap (𝓞 E) E π} = ⊤ :=
    adjoin_uniformizer_eq_top ℤ ℚ E (Ideal.span {(q : ℤ)}) hq_ne P he π hπ_mem hπ_not2
  let G : ℕ → Subgroup (E ≃ₐ[ℚ] E) := fun i =>
    { carrier := {σ | σ • π - π ∈ P ^ (i + 1)}
      one_mem' := by simp
      mul_mem' := fun {σ τ} hσ hτ => by
        show (σ * τ) • π - π ∈ P ^ (i + 1)
        have h1 : (σ * τ) • π - π = σ • (τ • π - π) + (σ • π - π) := by
          rw [mul_smul, smul_sub]; ring
        rw [h1]
        exact (P ^ (i + 1)).add_mem (hact σ (i + 1) _ hτ) hσ
      inv_mem' := fun {σ} hσ => by
        show σ⁻¹ • π - π ∈ P ^ (i + 1)
        have h1 : σ⁻¹ • π - π = -(σ⁻¹ • (σ • π - π)) := by
          rw [smul_sub, inv_smul_smul]; ring
        rw [h1]
        exact neg_mem (hact σ⁻¹ (i + 1) _ hσ) }
  have hG1_top : G 1 = ⊤ := eq_top_iff.mpr fun σ _ =>
    higher_ram_first_step E q hq P he π hπ_mem hπ_not2 σ (hexp σ)
  have hG0_top : G 0 = ⊤ := eq_top_iff.mpr fun σ _ =>
    Ideal.pow_le_pow_right (by norm_num : 1 ≤ 2) (higher_ram_first_step E q hq P he π hπ_mem hπ_not2 σ (hexp σ))
  have hex_ne_top : ∃ k : ℕ, G k ≠ ⊤ := by
    have hcard_gt1 : 1 < Nat.card (E ≃ₐ[ℚ] E) := by
      rw [IsGalois.card_aut_eq_finrank ℚ E, hdim]; nlinarith only [hq_ge3]
    have hex_ne1 : ∃ σ : E ≃ₐ[ℚ] E, σ ≠ 1 := by
      by_contra h
      push Not at h
      have : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite _
      have : Subsingleton (E ≃ₐ[ℚ] E) := ⟨fun a b => (h a).trans (h b).symm⟩
      have : Nat.card (E ≃ₐ[ℚ] E) ≤ 1 := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr this
      omega
    obtain ⟨σ, hσ1⟩ := hex_ne1
    have hσ_ne0 : σ • π - π ≠ 0 := by
      intro h0
      apply hσ1
      apply AlgEquiv.ext
      intro y
      have hy : y ∈ Algebra.adjoin ℚ ({algebraMap (𝓞 E) E π} : Set E) := h_adj ▸ trivial
      refine Algebra.adjoin_induction ?_ (fun r => by simp)
        (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb])
        (fun a b _ _ ha hb => by rw [map_mul, map_mul, ha, hb]) hy
      rintro _ rfl
      exact congrArg (algebraMap (𝓞 E) E) (sub_eq_zero.mp h0)
    have hsp_ne : Ideal.span {σ • π - π} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
    let m := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {σ • π - π})).count P
    refine ⟨m, fun htop => ?_⟩
    have hmem : σ • π - π ∈ P ^ (m + 1) := by
      show σ ∈ G m; rw [htop]; trivial
    have hdvd : P ^ (m + 1) ∣ Ideal.span {σ • π - π} :=
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
    have hc := Multiset.count_le_of_le P
      ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero _ hPne) hsp_ne).mp hdvd)
    rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible,
      normalize_eq, Multiset.count_singleton_self, mul_one] at hc
    omega
  let m := Nat.find hex_ne_top
  have hm_ne : G m ≠ ⊤ := Nat.find_spec hex_ne_top
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have : m = 0 ∨ m = 1 := by omega
    rcases this with h0 | h1
    · exact hm_ne (h0 ▸ hG0_top)
    · exact hm_ne (h1 ▸ hG1_top)
  let t := m - 1
  have ht1 : 1 ≤ t := by omega
  have ht_eq : t + 1 = m := by omega
  have hGt_top : G t = ⊤ := by
    by_contra hne
    exact Nat.find_min hex_ne_top (by omega : t < m) hne
  let H : Subgroup (E ≃ₐ[ℚ] E) := G (t + 1)
  have hH_ne_top : H ≠ ⊤ := by
    show G (t + 1) ≠ ⊤; rw [ht_eq]; exact hm_ne
  have hGt_card : Nat.card (G t) = q ^ 2 := by
    rw [hGt_top, Subgroup.card_top, IsGalois.card_aut_eq_finrank ℚ E, hdim]
  have hH_le_q2 : Nat.card H < q ^ 2 := by
    have h1 : Nat.card H ∣ q ^ 2 := by
      rw [← hdim, ← IsGalois.card_aut_eq_finrank ℚ E]
      exact Subgroup.card_subgroup_dvd_card H
    have hle : Nat.card H ≤ q ^ 2 := Nat.le_of_dvd (pow_pos hq.pos 2) h1
    refine lt_of_le_of_ne hle fun heq => hH_ne_top ?_
    have : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite _
    have : Fintype H := Fintype.ofFinite _
    rw [eq_top_iff]
    intro σ _
    have hbij := (Fintype.bijective_iff_injective_and_card H.subtype).mpr ⟨Subtype.val_injective, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, heq,
        IsGalois.card_aut_eq_finrank ℚ E, hdim]⟩
    obtain ⟨⟨x, hx⟩, hxs⟩ := hbij.2 σ
    exact hxs ▸ hx
  have hH_step : Nat.card (G t) ≤ q * Nat.card H :=
    higher_ram_index_le E q hq P he π hπ_mem hπ_not2 t ht1 (G t) H (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  have hH_card : Nat.card H = q := by
    have hdvd : Nat.card H ∣ q ^ 2 := by
      rw [← hdim, ← IsGalois.card_aut_eq_finrank ℚ E]
      exact Subgroup.card_subgroup_dvd_card H
    obtain ⟨a, ha_le, ha⟩ := (Nat.dvd_prime_pow hq).mp hdvd
    rw [ha] at hH_le_q2 hH_step
    rw [hGt_card] at hH_step
    have ha_ne0 : a ≠ 0 := by
      intro h0; rw [h0, pow_zero, mul_one] at hH_step; nlinarith only [hq_ge3, hH_step]
    have ha_ne2 : a ≠ 2 := by intro h2; rw [h2] at hH_le_q2; omega
    have ha1 : a = 1 := by omega
    rw [ha, ha1, pow_one]
  have hex_g : ∃ g : E ≃ₐ[ℚ] E, g ∉ H := by
    by_contra hall
    push Not at hall
    exact hH_ne_top (eq_top_iff.mpr fun σ _ => hall σ)
  obtain ⟨g, hgH⟩ := hex_g
  have hg1 : g ≠ 1 := fun h => hgH (h ▸ one_mem H)
  let N : Subgroup (E ≃ₐ[ℚ] E) := Subgroup.zpowers g
  have hN_card : Nat.card N = q := by
    rw [Nat.card_zpowers]
    have hdvd : orderOf g ∣ q := orderOf_dvd_of_pow_eq_one (hexp g)
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq'
    · exact absurd (orderOf_eq_one_iff.mp h1) hg1
    · exact hq'
  have hNH_disj : ∀ σ ∈ N, σ ∈ H → σ = 1 := by
    intro σ hσN hσH
    by_contra hσ1
    have hord_σ : orderOf σ = q := by
      have hdvd : orderOf σ ∣ q := orderOf_dvd_of_pow_eq_one (hexp σ)
      rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq'
      · exact absurd (orderOf_eq_one_iff.mp h1) hσ1
      · exact hq'
    have hleN : Subgroup.zpowers σ ≤ N := Subgroup.zpowers_le.mpr hσN
    have hcard_eq : Nat.card (Subgroup.zpowers σ) = Nat.card N := by
      rw [Nat.card_zpowers, hord_σ, hN_card]
    have hleH : Subgroup.zpowers σ ≤ H := Subgroup.zpowers_le.mpr hσH
    have : Fintype N := Fintype.ofFinite _
    have : Fintype (Subgroup.zpowers σ) := Fintype.ofFinite _
    let inc : Subgroup.zpowers σ → N := fun x => ⟨x.1, hleN x.2⟩
    have hbij := (Fintype.bijective_iff_injective_and_card inc).mpr
      ⟨fun a b hab => Subtype.ext (congrArg (fun x : N => x.1) hab), by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_eq]⟩
    obtain ⟨x, hx⟩ := hbij.2 ⟨g, Subgroup.mem_zpowers g⟩
    have hgx : x.1 = g := congrArg (fun z : N => z.1) hx
    exact hgH (hgx ▸ hleH x.2)
  exact ⟨P, hP_max, hPl, π, t, H, g, he, hπ_mem, hπ_not2, ht1,
    fun σ => by show σ ∈ G t; rw [hGt_top]; trivial,
    fun _ => Iff.rfl, hH_card, hgH, hN_card, hNH_disj⟩

/-- Lower bound on `v_P(𝔇_{E/ℚ})` from `G_t = ⊤` and `H = G_{t+1}` of cardinality `q`. -/
private lemma diff_count_lower_bound_of_jump
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (q : ℕ) (hq : q.Prime) (hdim : Module.finrank ℚ E = q ^ 2)
    (P : Ideal (𝓞 E)) [hP_max : P.IsMaximal] [hPl : P.LiesOver (Ideal.span {(q : ℤ)})]
    (he : P.ramificationIdx ℤ = Module.finrank ℚ E)
    (π : 𝓞 E) (hπ_mem : π ∈ P) (hπ_not2 : π ∉ P ^ 2)
    (t : ℕ) (H : Subgroup (E ≃ₐ[ℚ] E))
    (hGt_mem : ∀ σ : E ≃ₐ[ℚ] E, σ • π - π ∈ P ^ (t + 1))
    (hH_iff : ∀ σ : E ≃ₐ[ℚ] E, σ ∈ H ↔ σ • π - π ∈ P ^ (t + 2))
    (hH_card : Nat.card H = q) :
    (q ^ 2 - 1) * (t + 1) + (q - 1) ≤
      (UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 E))).count P := by
  classical
  have hq_max : (Ideal.span {(q : ℤ)}).IsMaximal := ideal_span_prime_isMaximal q hq
  have hq_ne : Ideal.span {(q : ℤ)} ≠ ⊥ := ideal_span_prime_ne_bot q hq
  have : (Ideal.span {(q : ℤ)}).IsPrime := hq_max.isPrime
  have : P.IsPrime := hP_max.isPrime
  have hPne : P ≠ ⊥ := by
    intro hbot
    have h1 : (q : ℤ) ∈ Ideal.span {(q : ℤ)} := Ideal.subset_span rfl
    rw [hPl.over, Ideal.mem_comap, hbot, Ideal.mem_bot] at h1
    exact hq.ne_zero (by simpa using h1)
  have hP_prime : Prime P := (Ideal.prime_iff_isPrime hPne).mpr inferInstance
  have h_adj : Algebra.adjoin ℚ {algebraMap (𝓞 E) E π} = ⊤ :=
    adjoin_uniformizer_eq_top ℤ ℚ E (Ideal.span {(q : ℤ)}) hq_ne P he π hπ_mem hπ_not2
  rw [different_count_eq_sum_of_totally_ramified ℤ ℚ E (Ideal.span {(q : ℤ)}) hq_ne P he π hπ_mem hπ_not2]
  let f : (E ≃ₐ[ℚ] E) → ℕ := fun σ =>
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π - σ • π})).count P
  have hf_ge : ∀ σ ∈ (Finset.univ : Finset (E ≃ₐ[ℚ] E)).erase 1,
      (t + 1) + (if σ ∈ H then 1 else 0) ≤ f σ := by
    intro σ hσ
    have hσ1 : σ ≠ 1 := Finset.ne_of_mem_erase hσ
    have hσ_ne0 : σ • π - π ≠ 0 := by
      intro h0
      apply hσ1
      apply AlgEquiv.ext
      intro y
      have hy : y ∈ Algebra.adjoin ℚ ({algebraMap (𝓞 E) E π} : Set E) := h_adj ▸ trivial
      refine Algebra.adjoin_induction ?_ (fun r => by simp)
        (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb])
        (fun a b _ _ ha hb => by rw [map_mul, map_mul, ha, hb]) hy
      rintro _ rfl
      exact congrArg (algebraMap (𝓞 E) E) (sub_eq_zero.mp h0)
    have hsp_neg : Ideal.span {π - σ • π} = Ideal.span {σ • π - π} := by
      rw [show π - σ • π = -(σ • π - π) by ring, Ideal.span_singleton_neg]
    have hsp_ne : Ideal.span {σ • π - π} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
    dsimp only [f]
    rw [hsp_neg]
    split_ifs with hσH
    · have hmem : σ • π - π ∈ P ^ (t + 2) := (hH_iff σ).mp hσH
      have hdvd : P ^ (t + 2) ∣ Ideal.span {σ • π - π} :=
        Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
      have hc := Multiset.count_le_of_le P
        ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero _ hPne) hsp_ne).mp hdvd)
      rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible,
        normalize_eq, Multiset.count_singleton_self, mul_one] at hc
      omega
    · have hmem : σ • π - π ∈ P ^ (t + 1) := hGt_mem σ
      have hdvd : P ^ (t + 1) ∣ Ideal.span {σ • π - π} :=
        Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
      have hc := Multiset.count_le_of_le P
        ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero _ hPne) hsp_ne).mp hdvd)
      rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible,
        normalize_eq, Multiset.count_singleton_self, mul_one] at hc
      omega
  have hsum_ge := Finset.sum_le_sum hf_ge
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole] at hsum_ge
  have hcard_all : ((Finset.univ : Finset (E ≃ₐ[ℚ] E)).erase 1).card = q ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ,
      ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ E, hdim]
  have hcard_H : (((Finset.univ : Finset (E ≃ₐ[ℚ] E)).erase 1).filter (· ∈ H)).card = q - 1 := by
    have hfilt : ((Finset.univ : Finset (E ≃ₐ[ℚ] E)).erase 1).filter (· ∈ H) =
        (Finset.univ.filter (· ∈ H)).erase 1 := by
      ext σ; simp [and_comm]
    rw [hfilt, Finset.card_erase_of_mem (by simp [one_mem H])]
    have hcardH' : (Finset.univ.filter (fun σ : E ≃ₐ[ℚ] E => σ ∈ H)).card = Nat.card H := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcardH', hH_card]
  rw [hcard_all, hcard_H] at hsum_ge
  simpa only [Nat.cast_id] using hsum_ge

private lemma rel_diff_count_of_jump
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (q : ℕ) (P : Ideal (𝓞 E)) [P.IsMaximal] (hPne : P ≠ ⊥)
    (hP_prime : Prime P) (π : 𝓞 E) (hπ_mem : π ∈ P) (hπ_not2 : π ∉ P ^ 2)
    (t : ℕ) (H N : Subgroup (E ≃ₐ[ℚ] E))
    (hGt_mem : ∀ σ : E ≃ₐ[ℚ] E, σ • π - π ∈ P ^ (t + 1))
    (hH_iff : ∀ σ : E ≃ₐ[ℚ] E, σ ∈ H ↔ σ • π - π ∈ P ^ (t + 2))
    (hNH_disj : ∀ σ : E ≃ₐ[ℚ] E, σ ∈ N → σ ∈ H → σ = 1)
    (p' : Ideal (𝓞 (IntermediateField.fixedField N))) (hp'_ne : p' ≠ ⊥)
    [p'.IsMaximal] [P.LiesOver p']
    (hP_ram : P.ramificationIdx (𝓞 (IntermediateField.fixedField N)) = q)
    (hE_over_Kg : Module.finrank (IntermediateField.fixedField N) E = q) :
    (UniqueFactorizationMonoid.normalizedFactors
      (differentIdeal (𝓞 (IntermediateField.fixedField N)) (𝓞 E))).count P =
      (q - 1) * (t + 1) := by
  let Kg := IntermediateField.fixedField N
  have : NumberField Kg := {}
  have : IsGalois Kg E := IsGalois.tower_top_of_isGalois ℚ Kg E
  rw [different_count_eq_sum_of_totally_ramified (𝓞 Kg) Kg E p' hp'_ne P
    (hP_ram.trans hE_over_Kg.symm) π hπ_mem hπ_not2]
  have heach_rel : ∀ τ ∈ (Finset.univ : Finset (E ≃ₐ[Kg] E)).erase 1,
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π - τ • π})).count P = t + 1 := by
    intro τ hτ
    have hτ1 : τ ≠ 1 := Finset.ne_of_mem_erase hτ
    let σ : E ≃ₐ[ℚ] E := τ.restrictScalars ℚ
    have hσ1 : σ ≠ 1 := fun h => hτ1 (AlgEquiv.ext fun x => AlgEquiv.congr_fun h x)
    have hσN : σ ∈ N := by
      have hfix : σ ∈ Kg.fixingSubgroup := fun ⟨x, hx⟩ => by
        change τ (algebraMap Kg E ⟨x, hx⟩) = algebraMap Kg E ⟨x, hx⟩
        exact τ.commutes ⟨x, hx⟩
      rwa [IntermediateField.fixingSubgroup_fixedField] at hfix
    have hσ_notH : σ ∉ H := fun hσH => hσ1 (hNH_disj σ hσN hσH)
    have hσ_Gt : σ • π - π ∈ P ^ (t + 1) := hGt_mem σ
    have hact_eq : τ • π = σ • π := Subtype.ext rfl
    rw [hact_eq, show π - σ • π = -(σ • π - π) by ring, Ideal.span_singleton_neg]
    have hsp_ne : Ideal.span {σ • π - π} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]
      intro h0
      exact hσ_notH ((hH_iff σ).mpr (by rw [h0]; exact zero_mem _))
    have hge : t + 1 ≤ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {σ • π - π})).count P := by
      have hdvd : P ^ (t + 1) ∣ Ideal.span {σ • π - π} :=
        Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hσ_Gt))
      have hc := Multiset.count_le_of_le P
        ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero _ hPne) hsp_ne).mp hdvd)
      rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible,
        normalize_eq, Multiset.count_singleton_self, mul_one] at hc
      exact hc
    have hlt : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {σ • π - π})).count P < t + 2 := by
      by_contra hge2
      apply hσ_notH
      rw [hH_iff]
      have hdvd : P ^ (t + 2) ∣ Ideal.span {σ • π - π} := by
        rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero _ hPne) hsp_ne,
          UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible,
          normalize_eq, Multiset.le_iff_count]
        intro I
        rw [Multiset.count_nsmul, Multiset.count_singleton]
        split_ifs with hIP
        · subst hIP; simp; omega
        · simp
      exact Ideal.span_le.mp (Ideal.dvd_iff_le.mp hdvd) (Set.mem_singleton _)
    omega
  rw [Finset.sum_congr rfl heach_rel, Finset.sum_const, smul_eq_mul]
  have hcard : ((Finset.univ : Finset (E ≃ₐ[Kg] E)).erase 1).card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ,
      ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank Kg E, hE_over_Kg]
  rw [hcard]

/-- No `ℤ/q × ℤ/q`-extension of `ℚ` for an odd prime `q` can be unramified outside `q`. -/
private lemma no_zmod_sq_ramified_only_at_odd_prime
    (E : IntermediateField ℚ Ω) [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hab : ∀ g h : E ≃ₐ[ℚ] E, g * h = h * g)
    (hdim : Module.finrank ℚ E = q ^ 2)
    (hexp : ∀ σ : E ≃ₐ[ℚ] E, σ ^ q = 1)
    (hunram : ∀ p : ℕ, p.Prime → p ≠ q → IsUnramAt E p) :
    False := by
  classical
  have hq_ge3 : 3 ≤ q := by have := hq.two_le; omega
  have hq_max : (Ideal.span {(q : ℤ)}).IsMaximal := ideal_span_prime_isMaximal q hq
  have : (Ideal.span {(q : ℤ)}).IsPrime := hq_max.isPrime
  obtain ⟨P, hP_max, hPl, π, t, H, g, he, hπ_mem, hπ_not2, ht1,
      hGt_mem, hH_iff, hH_card, _, hN_card, hNH_disj⟩ :=
    exists_ram_jump_zmod_sq E q hq hq2 hab hdim hexp hunram
  have : P.IsPrime := hP_max.isPrime
  have hPne : P ≠ ⊥ := by
    intro hbot
    have h1 : (q : ℤ) ∈ Ideal.span {(q : ℤ)} := Ideal.subset_span rfl
    rw [hPl.over, Ideal.mem_comap, hbot, Ideal.mem_bot] at h1
    exact hq.ne_zero (by simpa using h1)
  have hP_prime : Prime P := (Ideal.prime_iff_isPrime hPne).mpr inferInstance
  let N : Subgroup (E ≃ₐ[ℚ] E) := Subgroup.zpowers g
  let _ : CommGroup (E ≃ₐ[ℚ] E) := { (inferInstance : Group (E ≃ₐ[ℚ] E)) with mul_comm := hab }
  have : N.Normal := Subgroup.normal_of_isMulCommutative N
  let Kg : IntermediateField ℚ E := IntermediateField.fixedField N
  have : FiniteDimensional ℚ Kg := Module.Finite.left ℚ Kg E
  have : NumberField Kg := {}
  have : IsGalois ℚ Kg := IsGalois.of_fixedField_normal_subgroup N
  have : IsGalois Kg E := inferInstance
  have hE_over_Kg : Module.finrank Kg E = q := by
    rw [IntermediateField.finrank_fixedField_eq_card, hN_card]
  have hKg_over_Q : Module.finrank ℚ Kg = q := by
    have hmul := Module.finrank_mul_finrank ℚ Kg E
    rw [hE_over_Kg, hdim, sq] at hmul
    exact Nat.eq_of_mul_eq_mul_right hq.pos hmul
  let p' : Ideal (𝓞 Kg) := P.under (𝓞 Kg)
  have hp'_l : P.LiesOver p' := ⟨rfl⟩
  have hp'_p : p'.IsPrime := Ideal.comap_isPrime (algebraMap (𝓞 Kg) (𝓞 E)) P
  have hp'_over : p'.LiesOver (Ideal.span {(q : ℤ)}) := by
    rw [Ideal.liesOver_iff]
    have hcomp : (algebraMap (𝓞 Kg) (𝓞 E)).comp (algebraMap ℤ (𝓞 Kg)) = algebraMap ℤ (𝓞 E) :=
      RingHom.ext_int _ _
    change Ideal.span {(q : ℤ)} = Ideal.comap (algebraMap ℤ (𝓞 Kg)) (P.comap (algebraMap (𝓞 Kg) (𝓞 E)))
    rw [Ideal.comap_comap, hcomp]
    exact hPl.over
  have hp'_max : p'.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal p' (Ideal.span {(q : ℤ)})
  have hp'_ne : p' ≠ ⊥ := by
    intro hbot
    have h1 : (q : ℤ) ∈ Ideal.span {(q : ℤ)} := Ideal.subset_span rfl
    rw [hp'_over.over, Ideal.mem_comap, hbot, Ideal.mem_bot] at h1
    exact hq.ne_zero (by simpa using h1)
  have hram_mul : p'.ramificationIdx ℤ * P.ramificationIdx (𝓞 Kg) = q ^ 2 := by
    have h1 : P.ramificationIdx ℤ = p'.ramificationIdx ℤ * P.ramificationIdx (𝓞 Kg) :=
      Ideal.ramificationIdx_tower p' P
    rw [← h1, he, hdim]
  have hp'_ram_le : p'.ramificationIdx ℤ ≤ q := by
    have : IsGaloisGroup (Kg ≃ₐ[ℚ] Kg) ℤ (𝓞 Kg) :=
      IsGaloisGroup.of_isFractionRing (Kg ≃ₐ[ℚ] Kg) ℤ (𝓞 Kg) ℚ Kg
    have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      (Ideal.span {(q : ℤ)}) (𝓞 Kg) (Kg ≃ₐ[ℚ] Kg)
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(q : ℤ)}) p' (Kg ≃ₐ[ℚ] Kg),
      IsGalois.card_aut_eq_finrank ℚ Kg, hKg_over_Q] at hfund
    have hpos1 : 1 ≤ Set.ncard ((Ideal.span {(q : ℤ)}).primesOver (𝓞 Kg)) := by
      by_contra h0; have : Set.ncard ((Ideal.span {(q : ℤ)}).primesOver (𝓞 Kg)) = 0 := by omega
      rw [this, zero_mul] at hfund; exact hq.ne_zero hfund.symm
    have hpos2 : 1 ≤ (Ideal.span {(q : ℤ)}).inertiaDegIn (𝓞 Kg) := by
      by_contra h0; have : (Ideal.span {(q : ℤ)}).inertiaDegIn (𝓞 Kg) = 0 := by omega
      rw [this, mul_zero, mul_zero] at hfund; exact hq.ne_zero hfund.symm
    have hle := Nat.mul_le_mul hpos1 (Nat.mul_le_mul_left (p'.ramificationIdx ℤ) hpos2)
    rw [hfund, one_mul, mul_one] at hle
    exact hle
  have hP_ram_le : P.ramificationIdx (𝓞 Kg) ≤ q := by
    have : IsGaloisGroup (E ≃ₐ[Kg] E) (𝓞 Kg) (𝓞 E) :=
      IsGaloisGroup.of_isFractionRing (E ≃ₐ[Kg] E) (𝓞 Kg) (𝓞 E) Kg E
    have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p' (𝓞 E) (E ≃ₐ[Kg] E)
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx p' P (E ≃ₐ[Kg] E),
      IsGalois.card_aut_eq_finrank Kg E, hE_over_Kg] at hfund
    have hpos1 : 1 ≤ Set.ncard (p'.primesOver (𝓞 E)) := by
      by_contra h0; have : Set.ncard (p'.primesOver (𝓞 E)) = 0 := by omega
      rw [this, zero_mul] at hfund; exact hq.ne_zero hfund.symm
    have hpos2 : 1 ≤ p'.inertiaDegIn (𝓞 E) := by
      by_contra h0; have : p'.inertiaDegIn (𝓞 E) = 0 := by omega
      rw [this, mul_zero, mul_zero] at hfund; exact hq.ne_zero hfund.symm
    have hle := Nat.mul_le_mul hpos1 (Nat.mul_le_mul_left (P.ramificationIdx (𝓞 Kg)) hpos2)
    rw [hfund, one_mul, mul_one] at hle
    exact hle
  have hp'_ram : p'.ramificationIdx ℤ = q := by nlinarith only [hram_mul, hp'_ram_le, hP_ram_le, hq_ge3]
  have hP_ram : P.ramificationIdx (𝓞 Kg) = q := by nlinarith only [hram_mul, hp'_ram, hq_ge3]
  have hdiff_tower : differentIdeal ℤ (𝓞 E) =
      differentIdeal (𝓞 Kg) (𝓞 E) * (differentIdeal ℤ (𝓞 Kg)).map (algebraMap (𝓞 Kg) (𝓞 E)) := by
    have : IsScalarTower ℤ (𝓞 Kg) (𝓞 E) :=
      IsScalarTower.of_algebraMap_eq fun n => by simp
    exact differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 Kg) (𝓞 E)
  have hdiff_Kg_ne : differentIdeal ℤ (𝓞 Kg) ≠ ⊥ := differentIdeal_ne_bot
  have hdiff_EKg_ne : differentIdeal (𝓞 Kg) (𝓞 E) ≠ ⊥ := differentIdeal_ne_bot
  have hdiff_map_ne : (differentIdeal ℤ (𝓞 Kg)).map (algebraMap (𝓞 Kg) (𝓞 E)) ≠ ⊥ := fun h0 =>
    hdiff_Kg_ne ((Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 Kg) (𝓞 E))).mp h0)
  have hv_tower : (UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 E))).count P =
      (UniqueFactorizationMonoid.normalizedFactors (differentIdeal (𝓞 Kg) (𝓞 E))).count P +
      q * (UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 Kg))).count p' := by
    rw [hdiff_tower, UniqueFactorizationMonoid.normalizedFactors_mul hdiff_EKg_ne hdiff_map_ne,
      Multiset.count_add,
      count_map_of_totally_ramified (𝓞 Kg) Kg E p' hp'_ne P (hP_ram.trans hE_over_Kg.symm)
        (differentIdeal ℤ (𝓞 Kg)) hdiff_Kg_ne, hE_over_Kg]
  have hv_Kg : (UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 Kg))).count p' =
      2 * (q - 1) :=
    jump_eq_one_of_odd_prime_degree Kg q hq hq2 hKg_over_Q p' hp'_ram
  have hv_EKg : (UniqueFactorizationMonoid.normalizedFactors (differentIdeal (𝓞 Kg) (𝓞 E))).count P =
      (q - 1) * (t + 1) :=
    rel_diff_count_of_jump E q P hPne hP_prime π hπ_mem hπ_not2 t H N
      hGt_mem hH_iff hNH_disj p' hp'_ne hP_ram hE_over_Kg
  have hv_EQ_ge : (q ^ 2 - 1) * (t + 1) + (q - 1) ≤
      (UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 E))).count P :=
    diff_count_lower_bound_of_jump E q hq hdim P he π hπ_mem hπ_not2 t H hGt_mem hH_iff hH_card
  rw [hv_tower, hv_EKg, hv_Kg] at hv_EQ_ge
  have hq2_sub : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    cases q with
    | zero => omega
    | succ n =>
      have h1 : (n + 1) ^ 2 = n * (n + 2) + 1 := by ring
      rw [h1, Nat.add_sub_cancel, Nat.add_sub_cancel]
  rw [hq2_sub] at hv_EQ_ge
  have hfac : (q - 1) * ((q + 1) * (t + 1) + 1) ≤ (q - 1) * ((t + 1) + 2 * q) := by
    have hL : (q - 1) * (q + 1) * (t + 1) + (q - 1) = (q - 1) * ((q + 1) * (t + 1) + 1) := by ring
    have hR : (q - 1) * (t + 1) + q * (2 * (q - 1)) = (q - 1) * ((t + 1) + 2 * q) := by ring
    omega
  have hcancel := Nat.le_of_mul_le_mul_left hfac (by omega : 0 < q - 1)
  nlinarith only [hcancel, hq_ge3, ht1]

/-- Kronecker-Weber for abelian `q`-power extensions ramified only at an odd prime `q`. -/
private lemma kw_odd_prime_power (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hab : ∀ g h : K ≃ₐ[ℚ] K, g * h = h * g)
    (hpow : ∃ r : ℕ, Module.finrank ℚ K = q ^ r)
    (hunram : ∀ p : ℕ, p.Prime → p ≠ q → IsUnramAt K p) :
    ∃ n : ℕ, 0 < n ∧ K ≤ cyc n := by
  classical
  rcases hpow with ⟨r, hr⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · refine ⟨1, one_pos, ?_⟩
    rw [pow_zero] at hr
    rw [IntermediateField.finrank_eq_one_iff.mp hr]
    exact bot_le
  obtain ⟨Fr, _, _, hFr_cyc, hFr_dim, hFr_ab, hFr_unram⟩ :=
    exists_odd_prime_pow_cyc_subfield q r hq hr_pos
  let L : IntermediateField ℚ Ω := K ⊔ Fr
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K Fr
  have : IsGalois ℚ L := isGalois_sup K Fr
  obtain ⟨resK, resF, hemb_inj, _, _⟩ := exists_gal_sup_embed K Fr
  let embG := MonoidHom.prod resK resF
  have hLab : ∀ g h : L ≃ₐ[ℚ] L, g * h = h * g := fun g h =>
    hemb_inj (Prod.ext (by change resK (g * h) = resK (h * g); rw [map_mul, map_mul, hab])
      (by change resF (g * h) = resF (h * g); rw [map_mul, map_mul, hFr_ab]))
  have hK_exp : ∀ σ : K ≃ₐ[ℚ] K, σ ^ (q ^ r) = 1 := fun σ => by
    have : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite _
    have hc : Fintype.card (K ≃ₐ[ℚ] K) = q ^ r := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ K, hr]
    rw [← hc]; exact pow_card_eq_one
  have hF_exp : ∀ σ : Fr ≃ₐ[ℚ] Fr, σ ^ (q ^ r) = 1 := fun σ => by
    have : Fintype (Fr ≃ₐ[ℚ] Fr) := Fintype.ofFinite _
    have hc : Fintype.card (Fr ≃ₐ[ℚ] Fr) = q ^ r := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ Fr, hFr_dim]
    rw [← hc]; exact pow_card_eq_one
  have hL_exp : ∀ σ : L ≃ₐ[ℚ] L, σ ^ (q ^ r) = 1 := fun σ =>
    hemb_inj (Prod.ext
      (by change resK (σ ^ (q ^ r)) = resK 1; rw [map_pow, map_one]; exact hK_exp (resK σ))
      (by change resF (σ ^ (q ^ r)) = resF 1; rw [map_pow, map_one]; exact hF_exp (resF σ)))
  have hL_pow : ∃ u : ℕ, Nat.card (L ≃ₐ[ℚ] L) = q ^ u := by
    have hdvd : Nat.card (L ≃ₐ[ℚ] L) ∣ Nat.card ((K ≃ₐ[ℚ] K) × (Fr ≃ₐ[ℚ] Fr)) := by
      rw [← Nat.card_range_of_injective hemb_inj]
      exact Subgroup.card_subgroup_dvd_card embG.range
    rw [Nat.card_prod, IsGalois.card_aut_eq_finrank ℚ K, IsGalois.card_aut_eq_finrank ℚ Fr,
      hr, hFr_dim, ← pow_add] at hdvd
    obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow hq).mp hdvd
    exact ⟨u, hu⟩
  have hL_unram : ∀ p : ℕ, p.Prime → p ≠ q → IsUnramAt L p := fun p hp hpq =>
    isUnramAt_sup p hp (hunram p hp hpq) (hFr_unram p hp hpq)
  let _ : CommGroup (L ≃ₐ[ℚ] L) := { (inferInstance : Group (L ≃ₐ[ℚ] L)) with mul_comm := hLab }
  have hL_no_sq : ∀ H : Subgroup (L ≃ₐ[ℚ] L), H.index = q ^ 2 →
      ∃ g : (L ≃ₐ[ℚ] L) ⧸ H, g ^ q ≠ 1 := by
    intro H hidx
    by_contra hall
    push Not at hall
    have : H.Normal := Subgroup.normal_of_isMulCommutative H
    let EL : IntermediateField ℚ L := IntermediateField.fixedField H
    have : IsGalois ℚ EL := IsGalois.of_fixedField_normal_subgroup H
    let E : IntermediateField ℚ Ω := EL.map L.val
    let eE : EL ≃ₐ[ℚ] E := IntermediateField.equivMap EL L.val
    have : FiniteDimensional ℚ E := Module.Finite.equiv eE.toLinearEquiv
    have : IsGalois ℚ E := IsGalois.of_algEquiv eE
    have hEleL : E ≤ L := fun x ⟨y, _, hy⟩ => hy ▸ y.2
    let eQ : ((L ≃ₐ[ℚ] L) ⧸ H) ≃* (EL ≃ₐ[ℚ] EL) := IsGalois.normalAutEquivQuotient H
    let eAut : (EL ≃ₐ[ℚ] EL) ≃* (E ≃ₐ[ℚ] E) := AlgEquiv.autCongr eE
    let eFull : ((L ≃ₐ[ℚ] L) ⧸ H) ≃* (E ≃ₐ[ℚ] E) := eQ.trans eAut
    have hE_dim : Module.finrank ℚ E = q ^ 2 := by
      rw [← IsGalois.card_aut_eq_finrank ℚ E, ← Nat.card_congr eFull.toEquiv,
        ← Subgroup.index_eq_card, hidx]
    have hE_ab : ∀ g h : E ≃ₐ[ℚ] E, g * h = h * g := fun g h => by
      obtain ⟨g', rfl⟩ := eFull.surjective g
      obtain ⟨h', rfl⟩ := eFull.surjective h
      rw [← map_mul, ← map_mul, mul_comm]
    have hE_exp : ∀ σ : E ≃ₐ[ℚ] E, σ ^ q = 1 := fun σ => by
      obtain ⟨σ', rfl⟩ := eFull.surjective σ
      rw [← map_pow, hall σ', map_one]
    exact no_zmod_sq_ramified_only_at_odd_prime E q hq hq2 hE_ab hE_dim hE_exp
      (fun p hp hpq => isUnramAt_of_le hEleL p (hL_unram p hp hpq))
  have hL_cyc : IsCyclic (L ≃ₐ[ℚ] L) :=
    isCyclic_of_no_prime_sq_quotient q hq hL_pow hL_no_sq
  have hL_le_Fr : Module.finrank ℚ L ≤ Module.finrank ℚ Fr := by
    rw [hFr_dim, ← IsGalois.card_aut_eq_finrank ℚ L]
    obtain ⟨g, hg⟩ := hL_cyc
    have hord : orderOf g = Nat.card (L ≃ₐ[ℚ] L) := by
      rw [← Nat.card_zpowers, show Subgroup.zpowers g = ⊤ from eq_top_iff.mpr fun x _ => hg x]
      exact Nat.card_congr (Equiv.Set.univ _)
    rw [← hord]
    exact Nat.le_of_dvd (pow_pos hq.pos r) (orderOf_dvd_of_pow_eq_one (hL_exp g))
  have hL_ge_Fr : Module.finrank ℚ Fr ≤ Module.finrank ℚ L :=
    finrank_le_of_le (le_sup_right : Fr ≤ L)
  have hL_eq_Fr : Fr = L :=
    IntermediateField.eq_of_le_of_finrank_eq le_sup_right (le_antisymm hL_ge_Fr hL_le_Fr)
  refine ⟨q ^ (r + 1), pow_pos hq.pos (r + 1), ?_⟩
  exact (le_sup_left.trans hL_eq_Fr.symm.le).trans hFr_cyc

end OddPrimePowerCase

section MainTheorem

/-- Kronecker-Weber inside `Ω = AlgebraicClosure ℚ`: every finite abelian Galois subfield of `Ω`
lies inside `cyc n` for some `n > 0`. -/
private lemma kronecker_weber_omega (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (hab : ∀ g h : K ≃ₐ[ℚ] K, g * h = h * g) :
    ∃ n : ℕ, 0 < n ∧ K ≤ cyc n := by
  refine le_cyc_of_cyclic_prime_pow (fun K' _ _ q r hq _ hcyc hdim => ?_) K hab
  have hab' : ∀ g h : K' ≃ₐ[ℚ] K', g * h = h * g := by
    obtain ⟨gen, hgen⟩ := hcyc
    intro g h
    obtain ⟨a, rfl⟩ := hgen g
    obtain ⟨b, rfl⟩ := hgen h
    rw [← zpow_add, ← zpow_add, add_comm]
  have hq_only : ∀ (M : IntermediateField ℚ Ω) [FiniteDimensional ℚ M] [IsGalois ℚ M]
      (q : ℕ), q.Prime → (∀ g h : M ≃ₐ[ℚ] M, g * h = h * g) →
      (∃ s : ℕ, Module.finrank ℚ M = q ^ s) →
      (∀ p : ℕ, p.Prime → p ≠ q → IsUnramAt M p) →
      ∃ n : ℕ, 0 < n ∧ M ≤ cyc n := by
    intro M _ _ q' hq' habM hpowM hunramM
    by_cases hq'2 : q' = 2
    · subst hq'2
      exact kw_two_power M habM hpowM hunramM
    · exact kw_odd_prime_power M q' hq' hq'2 habM hpowM hunramM
  exact reduce_to_ramified_only_at_q hq_only q hq
    (Set.ncard {p : ℕ | p.Prime ∧ p ≠ q ∧ ¬ IsUnramAt K' p}) K' hab' ⟨r, hdim⟩ (le_refl _)

end MainTheorem

/-- Abstract Kronecker-Weber theorem for any finite abelian Galois number field over `ℚ`. -/
private lemma kronecker_weber_numberField
    (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (hab : ∀ g h : M ≃ₐ[ℚ] M, g * h = h * g) :
    ∃ (n : ℕ) (_ : NeZero n) (L : Type) (_ : Field L) (_ : NumberField L)
      (_ : IsCyclotomicExtension {n} ℚ L), Nonempty (M →ₐ[ℚ] L) := by
  let emb : M →ₐ[ℚ] Ω := IsAlgClosed.lift (R := ℚ) (S := M) (M := Ω)
  let K : IntermediateField ℚ Ω := emb.fieldRange
  let eM : M ≃ₐ[ℚ] K := AlgEquiv.ofInjectiveField emb
  have : FiniteDimensional ℚ K := Module.Finite.equiv eM.toLinearEquiv
  have : IsGalois ℚ K := IsGalois.of_algEquiv eM
  have hKab : ∀ g h : K ≃ₐ[ℚ] K, g * h = h * g := by
    let eAut : (M ≃ₐ[ℚ] M) ≃* (K ≃ₐ[ℚ] K) := AlgEquiv.autCongr eM
    intro g h
    obtain ⟨g', rfl⟩ := eAut.surjective g
    obtain ⟨h', rfl⟩ := eAut.surjective h
    rw [← map_mul, ← map_mul, hab g' h']
  obtain ⟨n, hn, hKcyc⟩ := kronecker_weber_omega K hKab
  have : NeZero n := ⟨hn.ne'⟩
  exact ⟨n, inferInstance, ↥(cyc n), inferInstance, inferInstance, inferInstance,
    ⟨(IntermediateField.inclusion hKcyc).comp eM.toAlgHom⟩⟩


section LocalArtinAndRamification

private lemma span_prime_ne_bot_int (p : Nat.Primes) : Ideal.span {(p.val : ℤ)} ≠ ⊥ := by
  intro h
  have hmem : (p.val : ℤ) ∈ (⊥ : Ideal ℤ) := h ▸ Ideal.subset_span (Set.mem_singleton _)
  rw [Ideal.mem_bot] at hmem
  exact p.prop.ne_zero (Int.natCast_eq_zero.mp hmem)

private lemma ramified_inertia_nontrivial_rat (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (χ : (M ≃ₐ[ℚ] M) →* ℂ)
    (d : ℕ) [NeZero d] (Ld : Type) [Field Ld] [NumberField Ld] [IsCyclotomicExtension {d} ℚ Ld]
    [Algebra M Ld] [IsScalarTower ℚ M Ld]
    (ψ₀ : DirichletCharacter ℂ d) (hψ₀_prim : ψ₀.IsPrimitive)
    (hχ_resMd : ∀ σ : Ld ≃ₐ[ℚ] Ld,
      χ (AlgEquiv.restrictNormalHom M σ) = ψ₀ (IsCyclotomicExtension.Rat.galEquivZMod d Ld σ))
    (p : Nat.Primes) (hpd : p.val ∣ d)
    (Q : Ideal (𝓞 Ld)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p.val : ℤ)})] :
    ∃ τ : M ≃ₐ[ℚ] M, (∀ x : 𝓞 M, τ • x - x ∈ Q.comap (algebraMap (𝓞 M) (𝓞 Ld))) ∧ τ ≠ 1 := by
  have : IsGalois ℚ Ld := IsCyclotomicExtension.isGalois {d} ℚ Ld
  have : Fact p.val.Prime := ⟨p.prop⟩
  let pZ : Ideal ℤ := Ideal.span {(p.val : ℤ)}
  have : pZ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp p.prop).irreducible
  let e : ℕ := d.factorization p.val
  have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd p.prop (NeZero.ne d) hpd
  let j : ℕ := e - 1
  have hj : j + 1 = e := Nat.sub_add_cancel he_pos
  let m : ℕ := d / p.val ^ e
  have hpe_dvd : p.val ^ e ∣ d := Nat.ordProj_dvd d p.val
  have hd_eq : d = p.val ^ (j + 1) * m := by rw [hj]; exact (Nat.mul_div_cancel' hpe_dvd).symm
  have hm_ndvd : ¬ p.val ∣ m := by
    intro hdiv
    have hpe1 : p.val ^ (e + 1) ∣ d := by
      rw [pow_succ]
      have : p.val ^ e * m = d := Nat.mul_div_cancel' hpe_dvd
      rw [← this]
      exact mul_dvd_mul_left (p.val ^ e) hdiv
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization p.prop (NeZero.ne d)).mp hpe1
    omega
  have hm_dvd : m ∣ d := ⟨p.val ^ (j + 1), by rw [mul_comm, ← hd_eq]⟩
  have : NeZero m := ⟨fun h0 => hm_ndvd (h0 ▸ dvd_zero _)⟩
  have hm_lt : m < d := by
    have hgt : 1 < p.val ^ (j + 1) := one_lt_pow₀ p.prop.one_lt (Nat.succ_ne_zero j)
    calc m = 1 * m := (one_mul m).symm
      _ < p.val ^ (j + 1) * m := Nat.mul_lt_mul_of_pos_right hgt (NeZero.pos m)
      _ = d := hd_eq.symm
  have hnot_fac : ¬ ψ₀.FactorsThrough m := by
    intro hfac
    have hle : ψ₀.conductor ≤ m := Nat.sInf_le hfac
    rw [hψ₀_prim] at hle
    omega
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hm_dvd] at hnot_fac
  have hex_u : ∃ u : (ZMod d)ˣ, ZMod.unitsMap hm_dvd u = 1 ∧ ψ₀ u ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hnot_fac fun u hu => by
      rw [MonoidHom.mem_ker, Units.ext_iff, Units.val_one]
      simpa [MulChar.coe_toUnitHom] using hall u hu
  obtain ⟨u, hu_ker, hu_ne⟩ := hex_u
  let τ₀ : Ld ≃ₐ[ℚ] Ld := (IsCyclotomicExtension.Rat.galEquivZMod d Ld).symm u
  let ζd : Ld := IsCyclotomicExtension.zeta d ℚ Ld
  have hζd : IsPrimitiveRoot ζd d := IsCyclotomicExtension.zeta_spec d ℚ Ld
  have hζm : IsPrimitiveRoot (ζd ^ (p.val ^ (j + 1))) m := hζd.pow (NeZero.pos d) hd_eq
  let Fm : IntermediateField ℚ Ld := IntermediateField.adjoin ℚ {ζd ^ (p.val ^ (j + 1))}
  have : IsCyclotomicExtension {m} ℚ Fm :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin m ℚ Ld Fm hζm).mpr rfl
  have : IsGalois ℚ Fm := IsCyclotomicExtension.isGalois {m} ℚ Fm
  have hτ₀_fix : τ₀ ∈ Fm.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    have hres1 : τ₀.restrictNormal Fm = 1 := by
      apply (IsCyclotomicExtension.Rat.galEquivZMod m Fm).injective
      rw [map_one, IsCyclotomicExtension.Rat.galEquivZMod_restrictNormal_apply d Ld Fm hm_dvd τ₀]
      have hsymm : IsCyclotomicExtension.Rat.galEquivZMod d Ld τ₀ = u :=
        MulEquiv.apply_symm_apply _ u
      rw [hsymm]
      exact hu_ker
    intro x hx
    have h1 := congrArg (fun φ : Fm ≃ₐ[ℚ] Fm => algebraMap Fm Ld (φ ⟨x, hx⟩)) hres1
    change algebraMap Fm Ld (τ₀.restrictNormal Fm ⟨x, hx⟩) = algebraMap Fm Ld ⟨x, hx⟩ at h1
    rwa [AlgEquiv.restrictNormal_commutes τ₀ Fm ⟨x, hx⟩] at h1
  let τ₀F : Ld ≃ₐ[Fm] Ld :=
    { τ₀.toRingEquiv with
      commutes' := fun x => (IntermediateField.mem_fixingSubgroup_iff Fm τ₀).mp hτ₀_fix x x.2 }
  let Pm : Ideal (𝓞 Fm) := Q.comap (algebraMap (𝓞 Fm) (𝓞 Ld))
  have : Pm.IsPrime := Ideal.IsPrime.comap _
  have : Pm.LiesOver pZ := ⟨by
    change pZ = (Q.comap (algebraMap (𝓞 Fm) (𝓞 Ld))).comap (algebraMap ℤ (𝓞 Fm))
    rw [Ideal.comap_comap]
    have hcomp : (algebraMap (𝓞 Fm) (𝓞 Ld)).comp (algebraMap ℤ (𝓞 Fm)) = algebraMap ℤ (𝓞 Ld) :=
      RingHom.ext fun z => by simp
    rw [hcomp]
    exact Ideal.over_def Q pZ⟩
  have : Q.LiesOver Pm := ⟨rfl⟩
  have : Pm.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Pm pZ
  have : IsGalois Fm Ld := IsGalois.tower_top_of_isGalois ℚ Fm Ld
  have : IsGaloisGroup (Ld ≃ₐ[Fm] Ld) (𝓞 Fm) (𝓞 Ld) :=
    IsGaloisGroup.of_isFractionRing (Ld ≃ₐ[Fm] Ld) (𝓞 Fm) (𝓞 Ld) Fm Ld
  have : IsGaloisGroup (Ld ≃ₐ[ℚ] Ld) ℤ (𝓞 Ld) :=
    IsGaloisGroup.of_isFractionRing (Ld ≃ₐ[ℚ] Ld) ℤ (𝓞 Ld) ℚ Ld
  have : IsGaloisGroup (Fm ≃ₐ[ℚ] Fm) ℤ (𝓞 Fm) :=
    IsGaloisGroup.of_isFractionRing (Fm ≃ₐ[ℚ] Fm) ℤ (𝓞 Fm) ℚ Fm
  have hcard_mul : (Pm.primesOver (𝓞 Ld)).ncard *
      (Pm.ramificationIdxIn (𝓞 Ld) * Pm.inertiaDegIn (𝓞 Ld)) =
      Nat.card (Ld ≃ₐ[Fm] Ld) :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn Pm (𝓞 Ld) (Ld ≃ₐ[Fm] Ld)
  have hgal_card : Nat.card (Ld ≃ₐ[Fm] Ld) = p.val ^ j * (p.val - 1) := by
    rw [IsGalois.card_aut_eq_finrank]
    have hmul : Module.finrank ℚ Fm * Module.finrank Fm Ld = Module.finrank ℚ Ld :=
      Module.finrank_mul_finrank ℚ Fm Ld
    rw [IsCyclotomicExtension.Rat.finrank m Fm, IsCyclotomicExtension.Rat.finrank d Ld,
      hd_eq, Nat.totient_mul (Nat.Coprime.pow_left (j + 1)
        (p.prop.coprime_iff_not_dvd.mpr hm_ndvd)),
      Nat.totient_prime_pow p.prop (Nat.succ_pos j), Nat.succ_sub_one] at hmul
    have hpos : 0 < Nat.totient m := Nat.totient_pos.mpr (NeZero.pos m)
    exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)
  have hram : Pm.ramificationIdxIn (𝓞 Ld) = p.val ^ j * (p.val - 1) := by
    have hmul := Ideal.ramificationIdxIn_mul_ramificationIdxIn (p := pZ) Pm
      (Fm ≃ₐ[ℚ] Fm) (𝓞 Ld) (Ld ≃ₐ[ℚ] Ld) (Ld ≃ₐ[Fm] Ld)
    rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p.val Fm hm_ndvd, one_mul,
      IsCyclotomicExtension.Rat.ramificationIdxIn_eq d Ld hd_eq hm_ndvd] at hmul
    exact hmul
  have hram_pos : 0 < p.val ^ j * (p.val - 1) :=
    mul_pos (pow_pos p.prop.pos j) (Nat.sub_pos_of_lt p.prop.one_lt)
  have hnc_in : (Pm.primesOver (𝓞 Ld)).ncard * Pm.inertiaDegIn (𝓞 Ld) = 1 := by
    rw [hgal_card, hram] at hcard_mul
    have : (Pm.primesOver (𝓞 Ld)).ncard * Pm.inertiaDegIn (𝓞 Ld) * (p.val ^ j * (p.val - 1)) =
        1 * (p.val ^ j * (p.val - 1)) := by linarith
    exact Nat.eq_of_mul_eq_mul_right hram_pos this
  have hnc1 : (Pm.primesOver (𝓞 Ld)).ncard = 1 := Nat.eq_one_of_mul_eq_one_right hnc_in
  have hin1 : Pm.inertiaDegIn (𝓞 Ld) = 1 := Nat.eq_one_of_mul_eq_one_left hnc_in
  have hQ_stab : τ₀F • Q = Q := by
    obtain ⟨P₀, hP₀⟩ := Set.ncard_eq_one.mp hnc1
    have hQmem : Q ∈ Pm.primesOver (𝓞 Ld) := ⟨inferInstance, inferInstance⟩
    have hτQmem : τ₀F • Q ∈ Pm.primesOver (𝓞 Ld) := by
      refine ⟨Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv (Ld ≃ₐ[Fm] Ld) (𝓞 Ld) τ₀F), ⟨?_⟩⟩
      ext x
      change x ∈ Pm ↔ algebraMap (𝓞 Fm) (𝓞 Ld) x ∈ τ₀F • Q
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      have hfix : τ₀F⁻¹ • algebraMap (𝓞 Fm) (𝓞 Ld) x = algebraMap (𝓞 Fm) (𝓞 Ld) x := by
        apply Subtype.ext
        change τ₀F⁻¹ (algebraMap Fm Ld (x : Fm)) = algebraMap Fm Ld (x : Fm)
        exact τ₀F⁻¹.commutes (x : Fm)
      rw [hfix]
      rfl
    rw [hP₀, Set.mem_singleton_iff] at hQmem hτQmem
    exact hτQmem.trans hQmem.symm
  have hQ_in : ∀ x : 𝓞 Ld, τ₀ • x - x ∈ Q := by
    have hdeg1 : Q.inertiaDeg (𝓞 Fm) = 1 := by
      rw [← Ideal.inertiaDegIn_eq_inertiaDeg Pm Q (Ld ≃ₐ[Fm] Ld), hin1]
    let _ : Field (𝓞 Fm ⧸ Pm) := Ideal.Quotient.field Pm
    let _ : Field (𝓞 Ld ⧸ Q) := Ideal.Quotient.field Q
    have hfin1 : Module.finrank (𝓞 Fm ⧸ Pm) (𝓞 Ld ⧸ Q) = 1 := by
      rw [← Ideal.inertiaDeg_eq_of_isMaximal (p := Pm) (q := Q), hdeg1]
    have hsurj : Function.Surjective (algebraMap (𝓞 Fm ⧸ Pm) (𝓞 Ld ⧸ Q)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := Algebra.linearMap (𝓞 Fm ⧸ Pm) (𝓞 Ld ⧸ Q))
        (by rw [Module.finrank_self, hfin1])).mp (algebraMap (𝓞 Fm ⧸ Pm) (𝓞 Ld ⧸ Q)).injective
    intro x
    obtain ⟨ybar, hybar⟩ := hsurj (Ideal.Quotient.mk Q x)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ybar
    have hxy : x - algebraMap (𝓞 Fm) (𝓞 Ld) y ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact hybar.symm
    have hτy : τ₀ • algebraMap (𝓞 Fm) (𝓞 Ld) y = algebraMap (𝓞 Fm) (𝓞 Ld) y := by
      apply Subtype.ext
      change τ₀ ((y : Fm) : Ld) = ((y : Fm) : Ld)
      exact (IntermediateField.mem_fixingSubgroup_iff Fm τ₀).mp hτ₀_fix ((y : Fm) : Ld) (y : Fm).2
    have hτmem : τ₀ • (x - algebraMap (𝓞 Fm) (𝓞 Ld) y) ∈ Q := by
      have : τ₀F • (x - algebraMap (𝓞 Fm) (𝓞 Ld) y) ∈ τ₀F • Q :=
        Ideal.smul_mem_pointwise_smul _ _ _ hxy
      rw [hQ_stab] at this
      exact this
    rw [smul_sub, hτy] at hτmem
    have hdiff : τ₀ • x - x =
        (τ₀ • x - algebraMap (𝓞 Fm) (𝓞 Ld) y) - (x - algebraMap (𝓞 Fm) (𝓞 Ld) y) := by ring
    rw [hdiff]
    exact Q.sub_mem hτmem hxy
  let τ : M ≃ₐ[ℚ] M := AlgEquiv.restrictNormalHom M τ₀
  refine ⟨τ, ?_, ?_⟩
  · intro x
    change algebraMap (𝓞 M) (𝓞 Ld) (τ • x - x) ∈ Q
    have hcomm : algebraMap (𝓞 M) (𝓞 Ld) (τ • x) = τ₀ • algebraMap (𝓞 M) (𝓞 Ld) x := by
      apply Subtype.ext
      change algebraMap M Ld (τ₀.restrictNormal M (x : M)) = τ₀ (algebraMap M Ld (x : M))
      exact AlgEquiv.restrictNormal_commutes τ₀ M (x : M)
    rw [map_sub, hcomm]
    exact hQ_in (algebraMap (𝓞 M) (𝓞 Ld) x)
  · intro h1
    have hχ1 : χ τ = 1 := by rw [h1, map_one]
    have hχu : χ τ = ψ₀ u := by
      have h := hχ_resMd τ₀
      have hsymm : IsCyclotomicExtension.Rat.galEquivZMod d Ld τ₀ = u :=
        MulEquiv.apply_symm_apply _ u
      rw [hsymm] at h
      exact h
    exact hu_ne (hχu.symm.trans hχ1)

private lemma unramified_inertia_triv_and_frob_rat (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (χ : (M ≃ₐ[ℚ] M) →* ℂ)
    (d : ℕ) [NeZero d] (Ld : Type) [Field Ld] [NumberField Ld] [IsCyclotomicExtension {d} ℚ Ld]
    [Algebra M Ld] [IsScalarTower ℚ M Ld]
    (ψ₀ : DirichletCharacter ℂ d)
    (hχ_resMd : ∀ σ : Ld ≃ₐ[ℚ] Ld,
      χ (AlgEquiv.restrictNormalHom M σ) = ψ₀ (IsCyclotomicExtension.Rat.galEquivZMod d Ld σ))
    (p : Nat.Primes) (hpd : ¬ p.val ∣ d)
    (Q : Ideal (𝓞 Ld)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p.val : ℤ)})] :
    (∀ τ : M ≃ₐ[ℚ] M, (∀ x : 𝓞 M, τ • x - x ∈ Q.comap (algebraMap (𝓞 M) (𝓞 Ld))) → τ = 1) ∧
    ∃ σ : M ≃ₐ[ℚ] M,
      (∀ x : 𝓞 M, σ • x - x ^ p.val ∈ Q.comap (algebraMap (𝓞 M) (𝓞 Ld))) ∧ χ σ = ψ₀ p.val := by
  have : IsGalois ℚ Ld := IsCyclotomicExtension.isGalois {d} ℚ Ld
  have : IsGalois M Ld := IsGalois.tower_top_of_isGalois ℚ M Ld
  have : Fact p.val.Prime := ⟨p.prop⟩
  let pZ : Ideal ℤ := Ideal.span {(p.val : ℤ)}
  have : pZ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp p.prop).irreducible
  let q : Ideal (𝓞 M) := Q.comap (algebraMap (𝓞 M) (𝓞 Ld))
  have : q.IsPrime := Ideal.IsPrime.comap _
  have : q.LiesOver pZ := ⟨by
    change pZ = (Q.comap (algebraMap (𝓞 M) (𝓞 Ld))).comap (algebraMap ℤ (𝓞 M))
    rw [Ideal.comap_comap]
    have hcomp : (algebraMap (𝓞 M) (𝓞 Ld)).comp (algebraMap ℤ (𝓞 M)) = algebraMap ℤ (𝓞 Ld) :=
      RingHom.ext fun z => by simp
    rw [hcomp]
    exact Ideal.over_def Q pZ⟩
  have : Q.LiesOver q := ⟨rfl⟩
  have : q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q pZ
  have : IsGaloisGroup (Ld ≃ₐ[ℚ] Ld) ℤ (𝓞 Ld) :=
    IsGaloisGroup.of_isFractionRing (Ld ≃ₐ[ℚ] Ld) ℤ (𝓞 Ld) ℚ Ld
  have : IsGaloisGroup (Ld ≃ₐ[M] Ld) (𝓞 M) (𝓞 Ld) :=
    IsGaloisGroup.of_isFractionRing (Ld ≃ₐ[M] Ld) (𝓞 M) (𝓞 Ld) M Ld
  let resMd : (Ld ≃ₐ[ℚ] Ld) →* (M ≃ₐ[ℚ] M) := AlgEquiv.restrictNormalHom M
  have hcop : p.val.Coprime d := p.prop.coprime_iff_not_dvd.mpr hpd
  have hζd := IsCyclotomicExtension.zeta_spec d ℚ Ld
  have hζd_mod : IsPrimitiveRoot (Ideal.Quotient.mk Q hζd.toInteger) d := by
    refine ⟨?_, ?_⟩
    · rw [← map_pow, hζd.toInteger_isPrimitiveRoot.pow_eq_one, map_one]
    · intro l hl
      by_contra hndvd
      have hne1 : hζd.toInteger ^ l ≠ 1 :=
        mt (hζd.toInteger_isPrimitiveRoot.pow_eq_one_iff_dvd l).mp hndvd
      have hpowd : (hζd.toInteger ^ l) ^ d = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζd.toInteger_isPrimitiveRoot.pow_eq_one, one_pow]
      have hdvd_d : hζd.toInteger ^ l - 1 ∣ (d : 𝓞 Ld) :=
        sub_one_dvd_natCast_of_pow_eq_one hpowd hne1
      have hmemQ : hζd.toInteger ^ l - 1 ∈ Q := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, hl, sub_self]
      have hd_memQ : (d : 𝓞 Ld) ∈ Q := by
        obtain ⟨c, hc⟩ := hdvd_d
        rw [hc]
        exact Q.mul_mem_right c hmemQ
      have hd_mempZ : (d : ℤ) ∈ pZ := by
        rw [Ideal.over_def Q pZ]
        change algebraMap ℤ (𝓞 Ld) (d : ℤ) ∈ Q
        simpa using hd_memQ
      rw [Ideal.mem_span_singleton] at hd_mempZ
      exact hpd (Int.ofNat_dvd.mp hd_mempZ)
  have hinertia_Ld_triv : ∀ η : Ld ≃ₐ[ℚ] Ld, (∀ x : 𝓞 Ld, η • x - x ∈ Q) → η = 1 := by
    intro η hη
    apply (IsCyclotomicExtension.Rat.galEquivZMod d Ld).injective
    rw [map_one]
    have h1 : Ideal.Quotient.mk Q (η • hζd.toInteger) = Ideal.Quotient.mk Q hζd.toInteger := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hη hζd.toInteger
    rw [IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq d Ld η
      hζd.toInteger_isPrimitiveRoot.pow_eq_one, map_pow] at h1
    have hpow : (Ideal.Quotient.mk Q hζd.toInteger) ^
        (IsCyclotomicExtension.Rat.galEquivZMod d Ld η).val.val =
        (Ideal.Quotient.mk Q hζd.toInteger) ^ (1 : ℕ) := by simpa using h1
    have hmod := (hζd_mod.isOfFinOrder (NeZero.ne d)).pow_inj_mod.mp hpow
    rw [← hζd_mod.eq_orderOf, ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_val,
      ZMod.cast_id, Nat.cast_one] at hmod
    exact Units.ext hmod
  constructor
  · intro τ hτ
    let σL : Ld ≃ₐ[ℚ] Ld := AlgEquiv.liftNormal τ Ld
    have hσL_res : resMd σL = τ := by
      ext x
      apply (algebraMap M Ld).injective
      change algebraMap M Ld (σL.restrictNormal M x) = algebraMap M Ld (τ x)
      rw [AlgEquiv.restrictNormal_commutes σL M x]
      exact AlgEquiv.liftNormal_commutes τ Ld x
    let Q' : Ideal (𝓞 Ld) := σL • Q
    have hQ'_prime : Q'.IsPrime :=
      Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv (Ld ≃ₐ[ℚ] Ld) (𝓞 Ld) σL)
    have hQ'_over : Q'.LiesOver q := by
      constructor
      ext x
      change x ∈ q ↔ algebraMap (𝓞 M) (𝓞 Ld) x ∈ σL • Q
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      have hinv : σL⁻¹ • algebraMap (𝓞 M) (𝓞 Ld) x =
          algebraMap (𝓞 M) (𝓞 Ld) (τ⁻¹ • x) := by
        apply Subtype.ext
        change σL⁻¹ (algebraMap M Ld (x : M)) = algebraMap M Ld (τ⁻¹ (x : M))
        have hres_inv : resMd σL⁻¹ = τ⁻¹ := by rw [map_inv, hσL_res]
        rw [← hres_inv]
        exact (AlgEquiv.restrictNormal_commutes σL⁻¹ M (x : M)).symm
      rw [hinv]
      have hτinv_q : ∀ y : 𝓞 M, τ⁻¹ • y - y ∈ q := by
        intro y
        have h1 := hτ (τ⁻¹ • y)
        have h2 : τ • (τ⁻¹ • y) = y := smul_inv_smul τ y
        rw [h2] at h1
        have : τ⁻¹ • y - y = -(y - τ⁻¹ • y) := by ring
        rw [this]
        exact q.neg_mem h1
      have hdiff := hτinv_q x
      constructor
      · intro hx
        change τ⁻¹ • x ∈ q
        have : τ⁻¹ • x = (τ⁻¹ • x - x) + x := by ring
        rw [this]
        exact q.add_mem hdiff hx
      · intro hx
        change τ⁻¹ • x ∈ q at hx
        have : x = τ⁻¹ • x - (τ⁻¹ • x - x) := by ring
        rw [this]
        exact q.sub_mem hx hdiff
    have : Q'.IsPrime := hQ'_prime
    have : Q'.LiesOver q := hQ'_over
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (G := Ld ≃ₐ[M] Ld) (p := q) Q' Q
    let gQ : Ld ≃ₐ[ℚ] Ld := g.restrictScalars ℚ
    let σ₁ : Ld ≃ₐ[ℚ] Ld := gQ * σL
    have hσ₁_stab : σ₁ • Q = Q := by change (gQ * σL) • Q = Q; rw [mul_smul]; exact hg
    have hσ₁_res : resMd σ₁ = τ := by
      rw [map_mul, hσL_res]
      have hg1 : resMd gQ = 1 := by
        ext x
        apply (algebraMap M Ld).injective
        change algebraMap M Ld (gQ.restrictNormal M x) = algebraMap M Ld x
        rw [AlgEquiv.restrictNormal_commutes gQ M x]
        exact g.commutes x
      rw [hg1, one_mul]
    let φ : (𝓞 Ld ⧸ Q) ≃ₐ[𝓞 M ⧸ q] (𝓞 Ld ⧸ Q) :=
      { (Ideal.Quotient.stabilizerHom Q pZ (Ld ≃ₐ[ℚ] Ld) ⟨σ₁, hσ₁_stab⟩).toRingEquiv with
        commutes' := fun ybar => by
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ybar
          change Ideal.Quotient.mk Q (σ₁ • algebraMap (𝓞 M) (𝓞 Ld) y) =
            Ideal.Quotient.mk Q (algebraMap (𝓞 M) (𝓞 Ld) y)
          have hcomm : σ₁ • algebraMap (𝓞 M) (𝓞 Ld) y = algebraMap (𝓞 M) (𝓞 Ld) (τ • y) := by
            apply Subtype.ext
            change σ₁ (algebraMap M Ld (y : M)) = algebraMap M Ld (τ (y : M))
            rw [← hσ₁_res]
            exact (AlgEquiv.restrictNormal_commutes σ₁ M (y : M)).symm
          rw [hcomm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← map_sub]
          exact hτ y }
    obtain ⟨⟨δ, hδstab⟩, hδeq⟩ :=
      Ideal.Quotient.stabilizerHom_surjective (Ld ≃ₐ[M] Ld) q Q φ
    let δQ : Ld ≃ₐ[ℚ] Ld := δ.restrictScalars ℚ
    have hη_eq : δQ⁻¹ * σ₁ = 1 := by
      apply hinertia_Ld_triv
      intro x
      have h1 := congrArg (fun f : (𝓞 Ld ⧸ Q) ≃ₐ[𝓞 M ⧸ q] (𝓞 Ld ⧸ Q) =>
        f (Ideal.Quotient.mk Q x)) hδeq
      rw [Ideal.Quotient.stabilizerHom_apply] at h1
      have h2 : δ • x - σ₁ • x ∈ Q := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
        exact h1
      have h2' : σ₁ • x - δ • x ∈ Q := by
        have : σ₁ • x - δ • x = -(δ • x - σ₁ • x) := by ring
        rw [this]
        exact Q.neg_mem h2
      have h3 : δ⁻¹ • (σ₁ • x - δ • x) ∈ δ⁻¹ • Q :=
        Ideal.smul_mem_pointwise_smul _ _ _ h2'
      have hδinv_stab : δ⁻¹ • Q = Q := by
        have := congrArg (fun I => δ⁻¹ • I) hδstab
        simpa [inv_smul_smul] using this.symm
      rw [hδinv_stab, smul_sub, inv_smul_smul] at h3
      exact h3
    have hσ₁_eq : σ₁ = δQ := (eq_of_inv_mul_eq_one hη_eq).symm
    rw [← hσ₁_res, hσ₁_eq]
    ext x
    apply (algebraMap M Ld).injective
    change algebraMap M Ld (δQ.restrictNormal M x) = algebraMap M Ld x
    rw [AlgEquiv.restrictNormal_commutes δQ M x]
    exact δ.commutes x
  · have : Finite (ℤ ⧸ pZ) := Ring.HasFiniteQuotients.finiteQuotient (span_prime_ne_bot_int p)
    have : Finite (𝓞 Ld ⧸ Q) :=
      Ring.HasFiniteQuotients.finiteQuotient (Ideal.ne_bot_of_liesOver_of_ne_bot (span_prime_ne_bot_int p) Q)
    let _ : Fintype (ℤ ⧸ pZ) := Fintype.ofFinite _
    let _ : Fintype (𝓞 Ld ⧸ Q) := Fintype.ofFinite _
    let _ : Field (ℤ ⧸ pZ) := Ideal.Quotient.field pZ
    let _ : Field (𝓞 Ld ⧸ Q) := Ideal.Quotient.field Q
    have hcard_pZ : Fintype.card (ℤ ⧸ pZ) = p.val := by
      rw [← Nat.card_eq_fintype_card, Int.card_ideal_quot]
    let frobLd : (𝓞 Ld ⧸ Q) ≃ₐ[ℤ ⧸ pZ] (𝓞 Ld ⧸ Q) :=
      FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ pZ) (𝓞 Ld ⧸ Q)
    obtain ⟨⟨σ₀, _⟩, hσ₀frob⟩ :=
      Ideal.Quotient.stabilizerHom_surjective (Ld ≃ₐ[ℚ] Ld) pZ Q frobLd
    have hσ₀_cong : ∀ x : 𝓞 Ld, σ₀ • x - x ^ p.val ∈ Q := by
      intro x
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
      have h1 := congrArg (fun f : (𝓞 Ld ⧸ Q) ≃ₐ[ℤ ⧸ pZ] (𝓞 Ld ⧸ Q) =>
        f (Ideal.Quotient.mk Q x)) hσ₀frob
      rw [Ideal.Quotient.stabilizerHom_apply] at h1
      change Ideal.Quotient.mk Q (σ₀ • x) = frobLd (Ideal.Quotient.mk Q x) at h1
      rw [h1, ← hcard_pZ]
      rfl
    have hσ₀_unit : IsCyclotomicExtension.Rat.galEquivZMod d Ld σ₀ = ZMod.unitOfCoprime p.val hcop := by
      have h1 : Ideal.Quotient.mk Q (σ₀ • hζd.toInteger) =
          (Ideal.Quotient.mk Q hζd.toInteger) ^ p.val := by
        rw [← sub_eq_zero, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact hσ₀_cong hζd.toInteger
      rw [IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq d Ld σ₀
        hζd.toInteger_isPrimitiveRoot.pow_eq_one, map_pow] at h1
      have hmod := (hζd_mod.isOfFinOrder (NeZero.ne d)).pow_inj_mod.mp h1
      rw [← hζd_mod.eq_orderOf, ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_val,
        ZMod.cast_id] at hmod
      exact Units.ext (by simpa [ZMod.coe_unitOfCoprime] using hmod)
    let σ : M ≃ₐ[ℚ] M := resMd σ₀
    refine ⟨σ, ?_, ?_⟩
    · intro x
      change algebraMap (𝓞 M) (𝓞 Ld) (σ • x - x ^ p.val) ∈ Q
      have hcomm : algebraMap (𝓞 M) (𝓞 Ld) (σ • x) = σ₀ • algebraMap (𝓞 M) (𝓞 Ld) x := by
        apply Subtype.ext
        change algebraMap M Ld (σ₀.restrictNormal M (x : M)) = σ₀ (algebraMap M Ld (x : M))
        exact AlgEquiv.restrictNormal_commutes σ₀ M (x : M)
      rw [map_sub, map_pow, hcomm]
      exact hσ₀_cong (algebraMap (𝓞 M) (𝓞 Ld) x)
    · rw [hχ_resMd σ₀, hσ₀_unit, ZMod.coe_unitOfCoprime]

/-- If `L/ℚ` is abelian Galois, `P` is a maximal ideal above `pZ`, and `H ≤ Gal(L/ℚ)` contains
the inertia group `P.inertia Gal(L/ℚ)`, then `pZ` is unramified in `M = fixedField H`. -/
private lemma inertia_le_implies_ramificationIdxIn_one
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hab : ∀ σ τ : L ≃ₐ[ℚ] L, σ * τ = τ * σ)
    (H : Subgroup (L ≃ₐ[ℚ] L))
    (p : Nat.Primes) (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p.val : ℤ)})]
    (hle : P.inertia (L ≃ₐ[ℚ] L) ≤ H) :
    (Ideal.span {(p.val : ℤ)}).ramificationIdxIn (𝓞 (IntermediateField.fixedField H)) = 1 := by
  let _ : CommGroup (L ≃ₐ[ℚ] L) := { (inferInstance : Group (L ≃ₐ[ℚ] L)) with mul_comm := hab }
  let pZ : Ideal ℤ := Ideal.span {(p.val : ℤ)}
  have : pZ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp p.prop).irreducible
  have : Finite (ℤ ⧸ pZ) := Ring.HasFiniteQuotients.finiteQuotient (span_prime_ne_bot_int p)
  let _ : Field (ℤ ⧸ pZ) := Ideal.Quotient.field pZ
  let Ip : Subgroup (L ≃ₐ[ℚ] L) := P.inertia (L ≃ₐ[ℚ] L)
  have : Ip.Normal := Subgroup.normal_of_isMulCommutative Ip
  have : H.Normal := Subgroup.normal_of_isMulCommutative H
  let E : IntermediateField ℚ L := IntermediateField.fixedField Ip
  let M : IntermediateField ℚ L := IntermediateField.fixedField H
  have : FiniteDimensional ℚ E := Module.Finite.left ℚ E L
  have : NumberField E := {}
  have : IsGalois ℚ E := IsGalois.of_fixedField_normal_subgroup Ip
  have : IsGalois E L := IsGalois.tower_top_of_isGalois ℚ E L
  have : FiniteDimensional ℚ M := Module.Finite.left ℚ M L
  have : NumberField M := {}
  have : IsGalois ℚ M := IsGalois.of_fixedField_normal_subgroup H
  have hME : M ≤ E := IntermediateField.fixedField_antitone hle
  let _ : Algebra M E := (IntermediateField.inclusion hME).toRingHom.toAlgebra
  have : IsScalarTower ℚ M E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower M E L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsGalois M E := IsGalois.tower_top_of_isGalois ℚ M E
  let PE : Ideal (𝓞 E) := P.comap (algebraMap (𝓞 E) (𝓞 L))
  have : PE.IsPrime := Ideal.IsPrime.comap _
  have : PE.LiesOver pZ := ⟨by
    change pZ = (P.comap (algebraMap (𝓞 E) (𝓞 L))).comap (algebraMap ℤ (𝓞 E))
    rw [Ideal.comap_comap]
    have hcomp : (algebraMap (𝓞 E) (𝓞 L)).comp (algebraMap ℤ (𝓞 E)) = algebraMap ℤ (𝓞 L) :=
      RingHom.ext fun z => by simp
    rw [hcomp]
    exact Ideal.over_def P pZ⟩
  have : P.LiesOver PE := ⟨rfl⟩
  have : PE.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal PE pZ
  have : Finite (𝓞 E ⧸ PE) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.ne_bot_of_liesOver_of_ne_bot (span_prime_ne_bot_int p) PE)
  let _ : Field (𝓞 E ⧸ PE) := Ideal.Quotient.field PE
  let qM : Ideal (𝓞 M) := PE.comap (algebraMap (𝓞 M) (𝓞 E))
  have : qM.IsPrime := Ideal.IsPrime.comap _
  have : qM.LiesOver pZ := ⟨by
    change pZ = (PE.comap (algebraMap (𝓞 M) (𝓞 E))).comap (algebraMap ℤ (𝓞 M))
    rw [Ideal.comap_comap]
    have hcomp : (algebraMap (𝓞 M) (𝓞 E)).comp (algebraMap ℤ (𝓞 M)) = algebraMap ℤ (𝓞 E) :=
      RingHom.ext fun z => by simp
    rw [hcomp]
    exact Ideal.over_def PE pZ⟩
  have : PE.LiesOver qM := ⟨rfl⟩
  have : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
  have : IsGaloisGroup (E ≃ₐ[ℚ] E) ℤ (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing (E ≃ₐ[ℚ] E) ℤ (𝓞 E) ℚ E
  have : IsGaloisGroup (L ≃ₐ[E] L) (𝓞 E) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[E] L) (𝓞 E) (𝓞 L) E L
  have : IsGaloisGroup (M ≃ₐ[ℚ] M) ℤ (𝓞 M) :=
    IsGaloisGroup.of_isFractionRing (M ≃ₐ[ℚ] M) ℤ (𝓞 M) ℚ M
  have : IsGaloisGroup (E ≃ₐ[M] E) (𝓞 M) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing (E ≃ₐ[M] E) (𝓞 M) (𝓞 E) M E
  have hPE_ram : PE.ramificationIdxIn (𝓞 L) = pZ.ramificationIdxIn (𝓞 L) := by
    rw [← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[E] L) PE P,
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[ℚ] L) pZ P]
    have htop : P.inertia (L ≃ₐ[E] L) = ⊤ := by
      rw [eq_top_iff]
      intro g _
      have hgIp : g.restrictScalars ℚ ∈ Ip := by
        have hfix := IntermediateField.fixingSubgroup_fixedField Ip
        have hmem : g.restrictScalars ℚ ∈ E.fixingSubgroup := by
          rw [IntermediateField.mem_fixingSubgroup_iff]
          intro x hx
          exact g.commutes ⟨x, hx⟩
        rwa [hfix] at hmem
      intro x
      exact hgIp x
    rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv]
    have hfix := IntermediateField.fixingSubgroup_fixedField Ip
    let eI : (L ≃ₐ[E] L) ≃* Ip :=
      { toFun := fun g => ⟨g.restrictScalars ℚ, by
          rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
          intro x hx; exact g.commutes ⟨x, hx⟩⟩
        invFun := fun g =>
          { g.1.toRingEquiv with
            commutes' := fun x => x.2 g }
        left_inv := fun g => by ext x; rfl
        right_inv := fun g => by ext x; rfl
        map_mul' := fun _ _ => by ext x; rfl }
    exact Nat.card_congr eI.toEquiv
  have hE1 : pZ.ramificationIdxIn (𝓞 E) = 1 := by
    have hmul := Ideal.ramificationIdxIn_mul_ramificationIdxIn (p := pZ) PE
      (E ≃ₐ[ℚ] E) (𝓞 L) (L ≃ₐ[ℚ] L) (L ≃ₐ[E] L)
    rw [hPE_ram] at hmul
    have hpos : 0 < pZ.ramificationIdxIn (𝓞 L) :=
      Nat.pos_of_ne_zero (Ideal.ramificationIdxIn_ne_zero (L ≃ₐ[ℚ] L))
    exact Nat.eq_of_mul_eq_mul_right hpos (by simpa using hmul)
  have hmulM := Ideal.ramificationIdxIn_mul_ramificationIdxIn (p := pZ) qM
    (M ≃ₐ[ℚ] M) (𝓞 E) (E ≃ₐ[ℚ] E) (E ≃ₐ[M] E)
  rw [hE1] at hmulM
  exact Nat.eq_one_of_mul_eq_one_right hmulM

/-- For every nontrivial character `χ : Gal(L/ℚ) →* ℂ` of a finite abelian Galois number field `L`,
there exists a primitive nontrivial Dirichlet character `ψ₀` mod `d` such that at EVERY rational
prime `p` and prime `P` above `p` in `𝓞 L`:
1. `p ∣ d ↔ ¬ (P.inertia Gal(L/ℚ) ≤ χ.ker)`,
2. if `P.inertia Gal(L/ℚ) ≤ χ.ker`, then every Frobenius `σ` at `P` satisfies `χ σ = ψ₀ p`,
3. if `¬ (P.inertia Gal(L/ℚ) ≤ χ.ker)`, then `ψ₀ p = 0`. -/
private lemma chi_to_primitive_dirichlet_rat
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hab : ∀ σ τ : L ≃ₐ[ℚ] L, σ * τ = τ * σ)
    (χ : (L ≃ₐ[ℚ] L) →* ℂ) (hχ_ne : χ ≠ 1) :
    ∃ (d : ℕ) (_ : NeZero d) (ψ₀ : DirichletCharacter ℂ d),
      ψ₀ ≠ 1 ∧
      ∀ (p : Nat.Primes) (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p.val : ℤ)})],
        (p.val ∣ d ↔ ¬ (P.inertia (L ≃ₐ[ℚ] L) ≤ χ.ker)) ∧
        (P.inertia (L ≃ₐ[ℚ] L) ≤ χ.ker →
          ∀ σ : L ≃ₐ[ℚ] L, (∀ x : 𝓞 L, σ • x - x ^ p.val ∈ P) → χ σ = ψ₀ p.val) ∧
        (¬ (P.inertia (L ≃ₐ[ℚ] L) ≤ χ.ker) → ψ₀ p.val = 0) := by
  let _ : CommGroup (L ≃ₐ[ℚ] L) := { (inferInstance : Group (L ≃ₐ[ℚ] L)) with mul_comm := hab }
  have : χ.ker.Normal := Subgroup.normal_of_isMulCommutative χ.ker
  let M : IntermediateField ℚ L := IntermediateField.fixedField χ.ker
  have : FiniteDimensional ℚ M := Module.Finite.left ℚ M L
  have : NumberField M := {}
  have : IsGalois ℚ M := IsGalois.of_fixedField_normal_subgroup χ.ker
  let eQ : ((L ≃ₐ[ℚ] L) ⧸ χ.ker) ≃* (M ≃ₐ[ℚ] M) := IsGalois.normalAutEquivQuotient χ.ker
  let resM : (L ≃ₐ[ℚ] L) →* (M ≃ₐ[ℚ] M) := eQ.toMonoidHom.comp (QuotientGroup.mk' χ.ker)
  have hresM_comm : ∀ (σ : L ≃ₐ[ℚ] L) (x : M), algebraMap M L (resM σ x) = σ (algebraMap M L x) :=
    fun σ x => AlgEquiv.restrictNormal_commutes σ M x
  let χM : (M ≃ₐ[ℚ] M) →* ℂ :=
    (QuotientGroup.lift χ.ker χ (fun _ hx => hx)).comp eQ.symm.toMonoidHom
  have hχM_comp : ∀ σ : L ≃ₐ[ℚ] L, χM (resM σ) = χ σ := fun σ => by
    change QuotientGroup.lift χ.ker χ (fun _ hx => hx) (eQ.symm (eQ (QuotientGroup.mk σ))) = χ σ
    rw [MulEquiv.symm_apply_apply]; rfl
  have hχM_inj : Function.Injective χM := by
    have hlift_inj : Function.Injective (QuotientGroup.lift χ.ker χ (fun _ hx => hx)) := by
      intro a b hab'
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective b
      rw [QuotientGroup.eq]
      change χ (g⁻¹ * h) = 1
      rw [map_mul, map_inv]
      have hgh : χ g = χ h := hab'
      have hχh0 : χ h ≠ 0 := by
        intro h0
        have h1 : χ h * χ h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        rw [h0, zero_mul] at h1
        exact zero_ne_one h1
      rw [hgh, inv_mul_cancel₀ hχh0]
    exact hlift_inj.comp eQ.symm.injective
  have hM_ab : ∀ g h : M ≃ₐ[ℚ] M, g * h = h * g := by
    have hsurj : Function.Surjective resM := eQ.surjective.comp QuotientGroup.mk_surjective
    intro g h
    obtain ⟨g', rfl⟩ := hsurj g
    obtain ⟨h', rfl⟩ := hsurj h
    rw [← map_mul, ← map_mul, hab g' h']
  obtain ⟨n, _, C, _, _, _, ⟨ι⟩⟩ := kronecker_weber_numberField M hM_ab
  have : IsGalois ℚ C := IsCyclotomicExtension.isGalois {n} ℚ C
  have : IsAbelianGalois ℚ C := IsCyclotomicExtension.isAbelianGalois {n} ℚ C
  let Fsub : IntermediateField ℚ C := ι.fieldRange
  let eF : M ≃ₐ[ℚ] Fsub := AlgEquiv.ofInjectiveField ι
  have : IsGalois ℚ Fsub := IsGalois.of_algEquiv eF
  let resF : (C ≃ₐ[ℚ] C) →* (Fsub ≃ₐ[ℚ] Fsub) := AlgEquiv.restrictNormalHom Fsub
  let χF : (Fsub ≃ₐ[ℚ] Fsub) →* ℂ := χM.comp eF.autCongr.symm.toMonoidHom
  have hχF_inj : Function.Injective χF := hχM_inj.comp eF.autCongr.symm.injective
  let χC : (C ≃ₐ[ℚ] C) →* ℂ := χF.comp resF
  let ψ : DirichletCharacter ℂ n :=
    MulChar.ofUnitHom (MonoidHom.toHomUnits
      (χC.comp (IsCyclotomicExtension.Rat.galEquivZMod n C).symm.toMonoidHom))
  have hψ_eval : ∀ σ : C ≃ₐ[ℚ] C, ψ (IsCyclotomicExtension.Rat.galEquivZMod n C σ) = χC σ := by
    intro σ
    change MulChar.ofUnitHom (MonoidHom.toHomUnits
        (χC.comp (IsCyclotomicExtension.Rat.galEquivZMod n C).symm.toMonoidHom))
        ((IsCyclotomicExtension.Rat.galEquivZMod n C σ : (ZMod n)ˣ) : ZMod n) = χC σ
    rw [MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe]
    change χC ((IsCyclotomicExtension.Rat.galEquivZMod n C).symm
        (IsCyclotomicExtension.Rat.galEquivZMod n C σ)) = χC σ
    rw [MulEquiv.symm_apply_apply]
  have hψ_ne_one : ψ ≠ 1 := by
    intro h1
    apply hχ_ne
    ext σ
    let gF : Fsub ≃ₐ[ℚ] Fsub := eF.autCongr (resM σ)
    let σC : C ≃ₐ[ℚ] C := AlgEquiv.liftNormal gF C
    have hσC : resF σC = gF := by
      ext x
      change algebraMap Fsub C (σC.restrictNormal Fsub x) = algebraMap Fsub C (gF x)
      rw [AlgEquiv.restrictNormal_commutes σC Fsub x]
      exact AlgEquiv.liftNormal_commutes gF C x
    have hval : ψ (IsCyclotomicExtension.Rat.galEquivZMod n C σC) = 1 := by
      rw [h1]
      exact MulChar.one_apply (Units.isUnit (IsCyclotomicExtension.Rat.galEquivZMod n C σC))
    rw [hψ_eval] at hval
    have hχσ : χC σC = χ σ := by
      change χF (resF σC) = χ σ
      rw [hσC]
      change χM (eF.autCongr.symm (eF.autCongr (resM σ))) = χ σ
      rw [MulEquiv.symm_apply_apply, hχM_comp]
    exact hχσ.symm.trans hval
  let d : ℕ := ψ.conductor
  have : NeZero d := ⟨DirichletCharacter.conductor_ne_zero ψ⟩
  have hd_dvd : d ∣ n := DirichletCharacter.conductor_dvd_level ψ
  let ψ₀ : DirichletCharacter ℂ d := ψ.primitiveCharacter
  have hψ₀_prim : ψ₀.IsPrimitive := DirichletCharacter.primitiveCharacter_isPrimitive ψ
  have hψ₀_ne_one : ψ₀ ≠ 1 := by
    intro h1
    have hch := DirichletCharacter.changeLevel_primitiveCharacter ψ
    change (DirichletCharacter.changeLevel hd_dvd) ψ₀ = ψ at hch
    rw [h1, map_one] at hch
    exact hψ_ne_one hch.symm
  let ζn : C := IsCyclotomicExtension.zeta n ℚ C
  have hζn : IsPrimitiveRoot ζn n := IsCyclotomicExtension.zeta_spec n ℚ C
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd_dvd).symm
  have hζd : IsPrimitiveRoot (ζn ^ (n / d)) d :=
    hζn.pow (NeZero.pos n) (mul_comm d (n / d) ▸ hnd)
  let Ld : IntermediateField ℚ C := IntermediateField.adjoin ℚ {ζn ^ (n / d)}
  have : IsCyclotomicExtension {d} ℚ Ld :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin d ℚ C Ld hζd).mpr rfl
  have : IsGalois ℚ Ld := IsCyclotomicExtension.isGalois {d} ℚ Ld
  have : IsAbelianGalois ℚ Ld := IsCyclotomicExtension.isAbelianGalois {d} ℚ Ld
  have hF_le_Ld : Fsub ≤ Ld := by
    rw [← (IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := C)).le_iff_le]
    change Ld.fixingSubgroup ≤ Fsub.fixingSubgroup
    intro σ hσ
    have hresLd : σ.restrictNormal Ld = 1 := by
      ext x
      change algebraMap Ld C (σ.restrictNormal Ld x) = algebraMap Ld C x
      rw [AlgEquiv.restrictNormal_commutes σ Ld x]
      exact (IntermediateField.mem_fixingSubgroup_iff Ld σ).mp hσ x x.2
    have hu1 : ZMod.unitsMap hd_dvd (IsCyclotomicExtension.Rat.galEquivZMod n C σ) = 1 := by
      rw [← IsCyclotomicExtension.Rat.galEquivZMod_restrictNormal_apply n C Ld hd_dvd σ, hresLd, map_one]
    have hψ1 : ψ (IsCyclotomicExtension.Rat.galEquivZMod n C σ) = 1 := by
      have hch := congrArg (fun f : DirichletCharacter ℂ n =>
        f (IsCyclotomicExtension.Rat.galEquivZMod n C σ)) (DirichletCharacter.changeLevel_primitiveCharacter ψ)
      rw [← hch, DirichletCharacter.changeLevel_eq_cast_of_dvd]
      change ψ₀ ((ZMod.unitsMap hd_dvd (IsCyclotomicExtension.Rat.galEquivZMod n C σ) : (ZMod d)ˣ) : ZMod d) = 1
      rw [hu1, Units.val_one, map_one]
    rw [hψ_eval] at hψ1
    have hresF1 : resF σ = 1 := hχF_inj (hψ1.trans (map_one χF).symm)
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h1 := congrArg (fun φ : Fsub ≃ₐ[ℚ] Fsub => algebraMap Fsub C (φ ⟨x, hx⟩)) hresF1
    change algebraMap Fsub C (σ.restrictNormal Fsub ⟨x, hx⟩) = algebraMap Fsub C ⟨x, hx⟩ at h1
    rwa [AlgEquiv.restrictNormal_commutes σ Fsub ⟨x, hx⟩] at h1
  let ιFLd : Fsub →ₐ[ℚ] Ld := IntermediateField.inclusion hF_le_Ld
  let _ : Algebra M Ld := (ιFLd.comp eF.toAlgHom).toRingHom.toAlgebra
  have : IsScalarTower ℚ M Ld := IsScalarTower.of_algebraMap_eq' (by
    ext q
    change ((algebraMap ℚ Ld q : Ld) : C) = ((ιFLd (eF (algebraMap ℚ M q)) : Ld) : C)
    rw [AlgEquiv.commutes, AlgHom.commutes])
  let resMd : (Ld ≃ₐ[ℚ] Ld) →* (M ≃ₐ[ℚ] M) := AlgEquiv.restrictNormalHom M
  have hχ_resMd : ∀ σ : Ld ≃ₐ[ℚ] Ld,
      χM (resMd σ) = ψ₀ (IsCyclotomicExtension.Rat.galEquivZMod d Ld σ) := by
    intro σ
    let σC : C ≃ₐ[ℚ] C := AlgEquiv.liftNormal σ C
    have hσC : σC.restrictNormal Ld = σ := by
      ext x
      change algebraMap Ld C (σC.restrictNormal Ld x) = algebraMap Ld C (σ x)
      rw [AlgEquiv.restrictNormal_commutes σC Ld x]
      exact AlgEquiv.liftNormal_commutes σ C x
    have hψeq : ψ (IsCyclotomicExtension.Rat.galEquivZMod n C σC) =
        ψ₀ (IsCyclotomicExtension.Rat.galEquivZMod d Ld σ) := by
      have hch := congrArg (fun f : DirichletCharacter ℂ n =>
        f (IsCyclotomicExtension.Rat.galEquivZMod n C σC)) (DirichletCharacter.changeLevel_primitiveCharacter ψ)
      rw [← hch, DirichletCharacter.changeLevel_eq_cast_of_dvd]
      change ψ₀ ((ZMod.unitsMap hd_dvd (IsCyclotomicExtension.Rat.galEquivZMod n C σC) : (ZMod d)ˣ) : ZMod d) = _
      rw [← IsCyclotomicExtension.Rat.galEquivZMod_restrictNormal_apply n C Ld hd_dvd σC, hσC]
    rw [← hψeq, hψ_eval]
    change χM (resMd σ) = χM (eF.autCongr.symm (resF σC))
    congr 1
    apply AlgEquiv.ext
    intro x
    apply eF.injective
    apply Subtype.ext
    have hrhs : eF ((eF.autCongr.symm (resF σC)) x) = resF σC (eF x) := by
      change eF (eF.symm (resF σC (eF x))) = resF σC (eF x)
      exact eF.apply_symm_apply _
    rw [hrhs]
    change algebraMap Fsub C (eF (resMd σ x)) = algebraMap Fsub C (σC.restrictNormal Fsub (eF x))
    rw [AlgEquiv.restrictNormal_commutes σC Fsub (eF x)]
    have h1 : algebraMap Fsub C (eF (resMd σ x)) = algebraMap Ld C (algebraMap M Ld (σ.restrictNormal M x)) := rfl
    rw [h1, AlgEquiv.restrictNormal_commutes σ M x]
    exact (AlgEquiv.liftNormal_commutes σ C (algebraMap M Ld x)).symm
  refine ⟨d, inferInstance, ψ₀, hψ₀_ne_one, ?_⟩
  intro p P hPmax hPover
  let pZ : Ideal ℤ := Ideal.span {(p.val : ℤ)}
  have : pZ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp p.prop).irreducible
  obtain ⟨Q, hQmax, hQover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Ld) pZ
  have : Q.IsMaximal := hQmax
  have : Q.LiesOver pZ := hQover
  let qM : Ideal (𝓞 M) := Q.comap (algebraMap (𝓞 M) (𝓞 Ld))
  have : qM.IsPrime := Ideal.IsPrime.comap _
  have : qM.LiesOver pZ := ⟨by
    change pZ = (Q.comap (algebraMap (𝓞 M) (𝓞 Ld))).comap (algebraMap ℤ (𝓞 M))
    rw [Ideal.comap_comap]
    have hcomp : (algebraMap (𝓞 M) (𝓞 Ld)).comp (algebraMap ℤ (𝓞 M)) = algebraMap ℤ (𝓞 Ld) :=
      RingHom.ext fun z => by simp
    rw [hcomp]
    exact Ideal.over_def Q pZ⟩
  have : qM.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal qM pZ
  let qM' : Ideal (𝓞 M) := P.comap (algebraMap (𝓞 M) (𝓞 L))
  have : qM'.IsPrime := Ideal.IsPrime.comap _
  have : qM'.LiesOver pZ := ⟨by
    change pZ = (P.comap (algebraMap (𝓞 M) (𝓞 L))).comap (algebraMap ℤ (𝓞 M))
    rw [Ideal.comap_comap]
    have hcomp : (algebraMap (𝓞 M) (𝓞 L)).comp (algebraMap ℤ (𝓞 M)) = algebraMap ℤ (𝓞 L) :=
      RingHom.ext fun z => by simp
    rw [hcomp]
    exact Ideal.over_def P pZ⟩
  have : IsGaloisGroup (M ≃ₐ[ℚ] M) ℤ (𝓞 M) :=
    IsGaloisGroup.of_isFractionRing (M ≃ₐ[ℚ] M) ℤ (𝓞 M) ℚ M
  -- Both qM and qM' lie over pZ in abelian Galois M/ℚ, so their inertia groups and Frobenius sets match!
  obtain ⟨η, hη⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (G := M ≃ₐ[ℚ] M) (p := pZ) qM qM'
  have hmem_iff : ∀ (τ : M ≃ₐ[ℚ] M) (k : ℕ),
      (∀ y : 𝓞 M, τ • y - y ^ k ∈ qM') ↔ (∀ y : 𝓞 M, τ • y - y ^ k ∈ qM) := by
    intro τ k
    constructor
    · intro h y
      have h1 := h (η • y)
      rw [← hη, Ideal.mem_pointwise_smul_iff_inv_smul_mem] at h1
      have hpow : η⁻¹ • ((η • y) ^ k) = y ^ k := by
        have h := map_pow (MulSemiringAction.toRingEquiv (M ≃ₐ[ℚ] M) (𝓞 M) η⁻¹) (η • y) k
        change η⁻¹ • ((η • y) ^ k) = (η⁻¹ • (η • y)) ^ k at h
        rw [h, inv_smul_smul]
      have hcomm : η⁻¹ • (τ • (η • y)) = τ • y := by
        rw [← mul_smul, ← mul_smul, hM_ab η⁻¹ τ, mul_smul, mul_smul, inv_smul_smul]
      rw [smul_sub, hcomm, hpow] at h1
      exact h1
    · intro h y
      have h1 := h (η⁻¹ • y)
      have h2 : η • (τ • (η⁻¹ • y) - (η⁻¹ • y) ^ k) ∈ η • qM :=
        Ideal.smul_mem_pointwise_smul _ _ _ h1
      rw [hη] at h2
      have hpow : η • ((η⁻¹ • y) ^ k) = y ^ k := by
        have h := map_pow (MulSemiringAction.toRingEquiv (M ≃ₐ[ℚ] M) (𝓞 M) η) (η⁻¹ • y) k
        change η • ((η⁻¹ • y) ^ k) = (η • (η⁻¹ • y)) ^ k at h
        rw [h, smul_inv_smul]
      have hcomm : η • (τ • (η⁻¹ • y)) = τ • y := by
        rw [← mul_smul, ← mul_smul, hM_ab η τ, mul_smul, mul_smul, smul_inv_smul]
      rw [smul_sub, hcomm, hpow] at h2
      exact h2
  have hiff : p.val ∣ d ↔ ¬ (P.inertia (L ≃ₐ[ℚ] L) ≤ χ.ker) := by
    constructor
    · intro hpd hle
      obtain ⟨τ, hτ_in, hτ_ne⟩ :=
        ramified_inertia_nontrivial_rat M χM d Ld ψ₀ hψ₀_prim hχ_resMd p hpd Q
      have hram1 : pZ.ramificationIdxIn (𝓞 M) = 1 :=
        inertia_le_implies_ramificationIdxIn_one L hab χ.ker p P hle
      have hcard1 : Nat.card (qM.inertia (M ≃ₐ[ℚ] M)) = 1 := by
        have : Finite (ℤ ⧸ pZ) := Ring.HasFiniteQuotients.finiteQuotient (span_prime_ne_bot_int p)
        let _ : Field (ℤ ⧸ pZ) := Ideal.Quotient.field pZ
        rw [Ideal.card_inertia_eq_ramificationIdxIn (G := M ≃ₐ[ℚ] M) pZ qM, hram1]
      have hsub : Subsingleton (qM.inertia (M ≃ₐ[ℚ] M)) :=
        Finite.card_le_one_iff_subsingleton.mp (by rw [hcard1])
      have hτ_mem : τ ∈ qM.inertia (M ≃ₐ[ℚ] M) := hτ_in
      have heq1 : (⟨τ, hτ_mem⟩ : qM.inertia (M ≃ₐ[ℚ] M)) = 1 := Subsingleton.elim _ _
      exact hτ_ne (congrArg Subtype.val heq1)
    · intro hnotle
      by_contra hndvd
      obtain ⟨hin_triv, _⟩ :=
        unramified_inertia_triv_and_frob_rat M χM d Ld ψ₀ hχ_resMd p hndvd Q
      apply hnotle
      intro τ hτ
      have hτq' : ∀ y : 𝓞 M, resM τ • y - y ∈ qM' := by
        intro y
        change algebraMap (𝓞 M) (𝓞 L) (resM τ • y - y) ∈ P
        have hcomm : algebraMap (𝓞 M) (𝓞 L) (resM τ • y) = τ • algebraMap (𝓞 M) (𝓞 L) y := by
          apply Subtype.ext
          exact hresM_comm τ (y : M)
        rw [map_sub, hcomm]
        exact hτ (algebraMap (𝓞 M) (𝓞 L) y)
      have hτq : ∀ y : 𝓞 M, resM τ • y - y ∈ qM := by
        have := (hmem_iff (resM τ) 1).mp (by simpa using hτq')
        simpa using this
      have hres1 : resM τ = 1 := hin_triv (resM τ) hτq
      change χ τ = 1
      rw [← hχM_comp, hres1, map_one]
  refine ⟨hiff, ?_, ?_⟩
  · intro hle σ hσ
    have hndvd : ¬ p.val ∣ d := mt hiff.mp (not_not.mpr hle)
    obtain ⟨hin_triv, σ₀, hσ₀_frob, hχM_σ₀⟩ :=
      unramified_inertia_triv_and_frob_rat M χM d Ld ψ₀ hχ_resMd p hndvd Q
    have hres_frob' : ∀ y : 𝓞 M, resM σ • y - y ^ p.val ∈ qM' := by
      intro y
      change algebraMap (𝓞 M) (𝓞 L) (resM σ • y - y ^ p.val) ∈ P
      have hcomm : algebraMap (𝓞 M) (𝓞 L) (resM σ • y) = σ • algebraMap (𝓞 M) (𝓞 L) y := by
        apply Subtype.ext
        exact hresM_comm σ (y : M)
      rw [map_sub, map_pow, hcomm]
      exact hσ (algebraMap (𝓞 M) (𝓞 L) y)
    have hres_frob : ∀ y : 𝓞 M, resM σ • y - y ^ p.val ∈ qM :=
      (hmem_iff (resM σ) p.val).mp hres_frob'
    have hdiff_in : ∀ y : 𝓞 M, (σ₀⁻¹ * resM σ) • y - y ∈ qM := by
      intro y
      have hsub : resM σ • y - σ₀ • y ∈ qM := by
        have : resM σ • y - σ₀ • y = (resM σ • y - y ^ p.val) - (σ₀ • y - y ^ p.val) := by ring
        rw [this]
        exact qM.sub_mem (hres_frob y) (hσ₀_frob y)
      have hσ₀_stab : ∀ z : 𝓞 M, z ∈ qM → σ₀⁻¹ • z ∈ qM := by
        intro z hz
        have h1 := hσ₀_frob (σ₀⁻¹ • z)
        rw [smul_inv_smul] at h1
        have hpow : (σ₀⁻¹ • z) ^ p.val ∈ qM := by
          have : (σ₀⁻¹ • z) ^ p.val = z - (z - (σ₀⁻¹ • z) ^ p.val) := by ring
          rw [this]
          exact qM.sub_mem hz h1
        exact Ideal.IsPrime.mem_of_pow_mem inferInstance p.val hpow
      have h3 := hσ₀_stab (resM σ • y - σ₀ • y) hsub
      rw [smul_sub, inv_smul_smul, ← mul_smul] at h3
      exact h3
    have heq : resM σ = σ₀ := by
      have h1 := hin_triv (σ₀⁻¹ * resM σ) hdiff_in
      exact (eq_of_inv_mul_eq_one h1).symm
    rw [← hχM_comp, heq, hχM_σ₀]
  · intro hnotle
    have hpd : p.val ∣ d := hiff.mpr hnotle
    apply MulChar.map_nonunit
    intro hu
    have hcop : Nat.Coprime p.val d := (ZMod.isUnit_iff_coprime p.val d).mp hu
    have hd1 : p.val ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p.val) hpd
    exact p.prop.not_dvd_one hd1

end LocalArtinAndRamification

section CharacterGroupPoly

/-- Explicit finite abelian character group with additive index `ι`, `χ 0 = 1`,
`χ (a + b) g = χ a g * χ b g`, orthogonality, and faithfulness. -/
private lemma finite_abelian_char_group (G : Type) [CommGroup G] [Fintype G] :
    ∃ (ι : Type) (_ : Fintype ι) (_ : AddCommGroup ι) (χ : ι → (G →* ℂ)),
      χ 0 = 1 ∧
      (∀ a b g, χ (a + b) g = χ a g * χ b g) ∧
      (∀ a, χ a = 1 → a = 0) ∧
      (∀ σ₀ σ : G, ∑ a : ι, (χ a σ₀)⁻¹ * χ a σ =
        if σ = σ₀ then (Fintype.card G : ℂ) else 0) := by
  obtain ⟨r, _, m, hm, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have : ∀ i : r, NeZero (m i) := fun i => ⟨(Nat.zero_lt_of_lt (hm i)).ne'⟩
  let ι := ∀ i : r, ZMod (m i)
  let ζ : r → ℂ := fun i => Complex.exp (2 * Real.pi * Complex.I / (m i : ℂ))
  have hζ_pow : ∀ i : r, ζ i ^ m i = 1 := fun i => by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hm0 : (m i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt (hm i)).ne'
    have harg : (m i : ℂ) * (2 * Real.pi * Complex.I / (m i : ℂ)) = 2 * Real.pi * Complex.I :=
      mul_div_cancel₀ _ hm0
    rw [harg, Complex.exp_two_pi_mul_I]
  let coordChar : ∀ (i : r), ZMod (m i) → (ZMod (m i) → ℂ) :=
    fun i c x => ζ i ^ (c * x).val
  have hcoord_add : ∀ (i : r) (c x y : ZMod (m i)),
      coordChar i c (x + y) = coordChar i c x * coordChar i c y := by
    intro i c x y
    dsimp only [coordChar]
    rw [mul_add, ZMod.val_add, ← pow_add]
    have hmod := Nat.div_add_mod ((c * x).val + (c * y).val) (m i)
    have h1 : ζ i ^ ((c * x).val + (c * y).val) =
        ζ i ^ (m i * (((c * x).val + (c * y).val) / m i) +
          ((c * x).val + (c * y).val) % m i) := congrArg (ζ i ^ ·) hmod.symm
    rw [h1, pow_add, pow_mul, hζ_pow i, one_pow, one_mul]
  have hcoord_cadd : ∀ (i : r) (a b x : ZMod (m i)),
      coordChar i (a + b) x = coordChar i a x * coordChar i b x := by
    intro i a b x
    dsimp only [coordChar]
    rw [add_mul, ZMod.val_add, ← pow_add]
    have hmod := Nat.div_add_mod ((a * x).val + (b * x).val) (m i)
    have h1 : ζ i ^ ((a * x).val + (b * x).val) =
        ζ i ^ (m i * (((a * x).val + (b * x).val) / m i) +
          ((a * x).val + (b * x).val) % m i) := congrArg (ζ i ^ ·) hmod.symm
    rw [h1, pow_add, pow_mul, hζ_pow i, one_pow, one_mul]
  let φ : G → (∀ i : r, ZMod (m i)) := fun g i => Multiplicative.toAdd (e g i)
  have hφ_one : φ 1 = 0 := by ext i; simp [φ]
  have hφ_mul : ∀ g h : G, φ (g * h) = φ g + φ h := fun g h => by ext i; simp [φ]
  let χ : ι → (G →* ℂ) := fun a =>
    { toFun := fun g => ∏ i : r, coordChar i (a i) (φ g i)
      map_one' := by simp [hφ_one, coordChar]
      map_mul' := fun g h => by
        simp only [hφ_mul, Pi.add_apply]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => hcoord_add i (a i) (φ g i) (φ h i) }
  refine ⟨ι, inferInstance, inferInstance, χ, ?_, ?_, ?_, ?_⟩
  · ext g
    change (∏ i : r, ζ i ^ ((0 : ι) i * φ g i).val) = 1
    refine Finset.prod_eq_one fun i _ => ?_
    change ζ i ^ ((0 : ZMod (m i)) * φ g i).val = 1
    simp
  · intro a b g
    change (∏ i : r, coordChar i (a i + b i) (φ g i)) =
      (∏ i : r, coordChar i (a i) (φ g i)) * (∏ i : r, coordChar i (b i) (φ g i))
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hcoord_cadd i (a i) (b i) (φ g i)
  · intro a ha
    ext i
    let v : ∀ j : r, ZMod (m j) := Pi.single i (1 : ZMod (m i))
    let g : G := e.symm (fun j => Multiplicative.ofAdd (v j))
    have hφg : φ g = v := by ext j; simp [φ, g]
    have h1 : χ a g = 1 := by rw [ha]; rfl
    change ∏ j : r, coordChar j (a j) (φ g j) = 1 at h1
    rw [hφg, Finset.prod_eq_single i] at h1
    · dsimp only [v] at h1
      rw [Pi.single_eq_same] at h1
      change ζ i ^ (a i * 1).val = 1 at h1
      rw [mul_one] at h1
      dsimp only [ζ] at h1
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hre : ((a i).val : ℝ) / (m i : ℝ) = (k : ℝ) := by
        have h2 : ((a i).val : ℂ) * (2 * Real.pi * Complex.I / (m i : ℂ)) =
            (2 * Real.pi * Complex.I) * (((a i).val : ℂ) / (m i : ℂ)) := by ring
        rw [h2, mul_comm (k : ℂ)] at hk
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          simp [this, Complex.I_ne_zero]
        have h3 := mul_left_cancel₀ hpi hk
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
          ← Complex.ofReal_intCast] at h3
        exact Complex.ofReal_injective h3
      have hlt : (a i).val < m i := ZMod.val_lt (a i)
      have hkm : ((a i).val : ℤ) = k * (m i : ℤ) := by
        have hmR : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt (hm i)).ne'
        have h4 : ((a i).val : ℝ) = (k : ℝ) * (m i : ℝ) := (div_eq_iff hmR).mp hre
        exact_mod_cast h4
      have hk0 : k = 0 := by
        by_contra hk_ne
        have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
        have h3 : (m i : ℤ) ≤ |((a i).val : ℤ)| := by
          rw [hkm, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
          nlinarith
        have h4 : (m i : ℤ) ≤ ((a i).val : ℤ) := by
          rwa [abs_of_nonneg (Int.natCast_nonneg _)] at h3
        omega
      rw [hk0, zero_mul] at hkm
      have hval0 : (a i).val = 0 := by omega
      exact (ZMod.val_eq_zero (a i)).mp hval0
    · intro j _ hji
      dsimp only [v]
      rw [Pi.single_eq_of_ne hji]
      simp [coordChar]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro σ₀ σ
    have hinv : ∀ a : ι, (χ a σ₀)⁻¹ * χ a σ = χ a (σ₀⁻¹ * σ) := fun a => by
      rw [map_mul, map_inv]
    simp_rw [hinv]
    by_cases hσ : σ = σ₀
    · subst hσ
      rw [if_pos rfl, inv_mul_cancel]
      simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hcard : Fintype.card ι = Fintype.card G := by
        have h1 : Fintype.card G = Fintype.card (∀ i : r, Multiplicative (ZMod (m i))) :=
          Fintype.card_congr e.toEquiv
        rw [h1]
        exact (Fintype.card_congr (Equiv.piCongrRight fun _ => Multiplicative.toAdd)).symm
      rw [hcard]
    · rw [if_neg hσ]
      have hne1 : σ₀⁻¹ * σ ≠ 1 := fun h => hσ (eq_of_inv_mul_eq_one h).symm
      have hφne : φ (σ₀⁻¹ * σ) ≠ 0 := by
        intro h0
        apply hne1
        apply e.injective
        funext i
        apply Multiplicative.toAdd.injective
        have h0i : φ (σ₀⁻¹ * σ) i = 0 := congrFun h0 i
        change φ (σ₀⁻¹ * σ) i = Multiplicative.toAdd (e 1 i)
        rw [map_one, Pi.one_apply, toAdd_one, h0i]
      have hex_i : ∃ i : r, φ (σ₀⁻¹ * σ) i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hφne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex_i
      have hprod : ∑ a : ι, χ a (σ₀⁻¹ * σ) =
          ∏ i : r, ∑ c : ZMod (m i), coordChar i c (φ (σ₀⁻¹ * σ) i) :=
        (Fintype.prod_sum (fun i c => coordChar i c (φ (σ₀⁻¹ * σ) i))).symm
      rw [hprod]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      let x := φ (σ₀⁻¹ * σ) i₀
      let w : ℂ := ζ i₀ ^ x.val
      have hx_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hi₀ ((ZMod.val_eq_zero x).mp h))
      have hx_lt : x.val < m i₀ := ZMod.val_lt x
      have hw_ne1 : w ≠ 1 := by
        intro hw1
        dsimp only [w, ζ] at hw1
        rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hw1
        obtain ⟨k, hk⟩ := hw1
        have hre : (x.val : ℝ) / (m i₀ : ℝ) = (k : ℝ) := by
          have h2 : (x.val : ℂ) * (2 * Real.pi * Complex.I / (m i₀ : ℂ)) =
              (2 * Real.pi * Complex.I) * ((x.val : ℂ) / (m i₀ : ℂ)) := by ring
          rw [h2, mul_comm (k : ℂ)] at hk
          have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
            have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            simp [this, Complex.I_ne_zero]
          have h3 := mul_left_cancel₀ hpi hk
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
            ← Complex.ofReal_intCast] at h3
          exact Complex.ofReal_injective h3
        have hkm : (x.val : ℤ) = k * (m i₀ : ℤ) := by
          have hmR : (m i₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt (hm i₀)).ne'
          have h4 : (x.val : ℝ) = (k : ℝ) * (m i₀ : ℝ) := (div_eq_iff hmR).mp hre
          exact_mod_cast h4
        have h1 : 0 < (k : ℤ) := by
          by_contra hk0
          have : k * (m i₀ : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)
          omega
        have h2 : (m i₀ : ℤ) ≤ k * (m i₀ : ℤ) := le_mul_of_one_le_left (Int.natCast_nonneg _) h1
        omega
      have hw_pow : w ^ m i₀ = 1 := by
        dsimp only [w]
        rw [← pow_mul, mul_comm, pow_mul, hζ_pow i₀, one_pow]
      have hsum_eq : ∑ c : ZMod (m i₀), coordChar i₀ c (φ (σ₀⁻¹ * σ) i₀) =
          ∑ k ∈ Finset.range (m i₀), w ^ k := by
        have hterm : ∀ c : ZMod (m i₀), coordChar i₀ c (φ (σ₀⁻¹ * σ) i₀) = w ^ c.val := fun c => by
          change ζ i₀ ^ (c * x).val = (ζ i₀ ^ x.val) ^ c.val
          rw [ZMod.val_mul, ← pow_mul]
          have hdiv := Nat.div_add_mod (c.val * x.val) (m i₀)
          have h1 : ζ i₀ ^ (c.val * x.val) =
              ζ i₀ ^ (m i₀ * ((c.val * x.val) / m i₀) + (c.val * x.val) % m i₀) :=
            congrArg (ζ i₀ ^ ·) hdiv.symm
          rw [mul_comm x.val c.val, h1, pow_add, pow_mul, hζ_pow i₀, one_pow, one_mul]
        simp_rw [hterm]
        refine Finset.sum_bij (fun c _ => c.val) (fun c _ => Finset.mem_range.mpr (ZMod.val_lt c))
          (fun a _ b _ hab => ZMod.val_injective (m i₀) hab)
          (fun k hk => ⟨(k : ZMod (m i₀)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
          (fun _ _ => rfl)
      rw [hsum_eq]
      have hgeom := geom_sum_mul w (m i₀)
      rw [hw_pow, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw_ne1)

private lemma roots_of_unity_inj (f : ℕ) (hf : 0 < f) :
    Function.Injective (fun j : Fin f => Complex.exp (2 * Real.pi * Complex.I / (f : ℂ)) ^ j.val) := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (f : ℂ))
  have hω_pow : ω ^ f = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have hf0 : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
    rw [mul_div_cancel₀ _ hf0, Complex.exp_two_pi_mul_I]
  intro j₁ j₂ heq
  have hpow : ω ^ j₁.val = ω ^ j₂.val := heq
  have hsub : ω ^ (j₁.val + (f - j₂.val)) = 1 := by
    rw [pow_add, hpow, ← pow_add, Nat.add_sub_of_le j₂.isLt.le, hω_pow]
  dsimp only [ω] at hsub
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hsub
  obtain ⟨k, hk⟩ := hsub
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp [this, Complex.I_ne_zero]
  have hre : ((j₁.val + (f - j₂.val) : ℕ) : ℝ) / (f : ℝ) = (k : ℝ) := by
    have h2 : ((j₁.val + (f - j₂.val) : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (f : ℂ)) =
        (2 * Real.pi * Complex.I) * (((j₁.val + (f - j₂.val) : ℕ) : ℂ) / (f : ℂ)) := by ring
    rw [h2, mul_comm (k : ℂ)] at hk
    have h3 := mul_left_cancel₀ hpi hk
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      ← Complex.ofReal_intCast] at h3
    exact Complex.ofReal_injective h3
  have hkf : ((j₁.val + (f - j₂.val) : ℕ) : ℤ) = k * (f : ℤ) := by
    have hfR : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
    have h4 : ((j₁.val + (f - j₂.val) : ℕ) : ℝ) = (k : ℝ) * (f : ℝ) := (div_eq_iff hfR).mp hre
    exact_mod_cast h4
  have hsum_pos : 0 < j₁.val + (f - j₂.val) := by have := j₂.isLt; omega
  have hsum_lt : j₁.val + (f - j₂.val) < 2 * f := by have := j₁.isLt; have := j₂.isLt; omega
  have hk_pos : 0 < k := by
    by_contra hk0
    have hle0 : k * (f : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)
    omega
  have hk_lt2 : k < 2 := by
    by_contra hk2
    have hge2 : 2 * (f : ℤ) ≤ k * (f : ℤ) := mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    omega
  have hk1 : k = 1 := by omega
  rw [hk1, one_mul] at hkf
  have hnat : j₁.val + (f - j₂.val) = f := by omega
  have := j₂.isLt
  exact Fin.ext (by omega)

/-- In `PowerSeries ℂ`, `∏ j : Fin f, (1 - C (ω ^ j) * X) = 1 - X ^ f` where `ω = exp(2πi/f)`. -/
private lemma powerSeries_prod_roots_of_unity (f : ℕ) (hf : 0 < f) :
    ∏ j : Fin f, (1 - PowerSeries.C (Complex.exp (2 * Real.pi * Complex.I / (f : ℂ)) ^ j.val) *
      PowerSeries.X) = 1 - PowerSeries.X ^ f := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (f : ℂ))
  have hω_pow : ω ^ f = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have hf0 : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
    rw [mul_div_cancel₀ _ hf0, Complex.exp_two_pi_mul_I]
  have hω_inj : Function.Injective (fun j : Fin f => ω ^ j.val) := roots_of_unity_inj f hf
  have hpoly1 : (∏ j : Fin f, (Polynomial.X - Polynomial.C (ω ^ j.val))) = Polynomial.X ^ f - 1 := by
    let P : Polynomial ℂ := ∏ j : Fin f, (Polynomial.X - Polynomial.C (ω ^ j.val))
    let Q : Polynomial ℂ := Polynomial.X ^ f - 1
    have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
    have hQ_monic : Q.Monic := Polynomial.monic_X_pow_sub_C 1 hf.ne'
    have hP_deg : P.natDegree = f := by
      dsimp only [P]
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    have hQ_deg : Q.natDegree = f := Polynomial.natDegree_X_pow_sub_C
    have hdvd : P ∣ Q := by
      dsimp only [P]
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro j₁ _ j₂ _ hne
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => hne (hω_inj h)))
      · intro j _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        dsimp only [Q]
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
          ← pow_mul, mul_comm, pow_mul, hω_pow, one_pow, sub_self]
    obtain ⟨R, hR⟩ := hdvd
    have hQ0 : Q ≠ 0 := hQ_monic.ne_zero
    have hR0 : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hQ0)
    have hRdeg : R.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hR
      rw [Polynomial.natDegree_mul hP_monic.ne_zero hR0, hP_deg, hQ_deg] at hdeg
      omega
    have hR1 : R = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hRdeg]
      have hlc := congrArg Polynomial.leadingCoeff hR
      rw [Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, hQ_monic.leadingCoeff, one_mul,
        Polynomial.eq_C_of_natDegree_eq_zero hRdeg, Polynomial.leadingCoeff_C] at hlc
      rw [← hlc, map_one]
    rw [hR1, mul_one] at hR
    exact hR.symm
  have hpoly2 : (∏ j : Fin f, (1 - Polynomial.C (ω ^ j.val) * Polynomial.X)) =
      1 - Polynomial.X ^ f := by
    apply Polynomial.funext
    intro z
    by_cases hz : z = 0
    · subst hz
      simp [Polynomial.eval_prod, hf.ne']
    · have h1 := congrArg (Polynomial.eval z⁻¹) hpoly1
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_one] at h1
      have hmul : z ^ f * (∏ j : Fin f, (z⁻¹ - ω ^ j.val)) = z ^ f * (z⁻¹ ^ f - 1) :=
        congrArg (z ^ f * ·) h1
      have hlhs : z ^ f * (∏ j : Fin f, (z⁻¹ - ω ^ j.val)) =
          ∏ j : Fin f, (1 - ω ^ j.val * z) := by
        have hzf : z ^ f = ∏ _j : Fin f, z := by simp
        rw [hzf, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [mul_sub, mul_inv_cancel₀ hz, mul_comm z (ω ^ j.val)]
      have hrhs : z ^ f * (z⁻¹ ^ f - 1) = 1 - z ^ f := by
        rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hz, one_pow]
      rw [hlhs, hrhs] at hmul
      simpa [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one] using hmul
  have hps := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) hpoly2
  simpa [map_prod, map_sub, map_one, map_mul, map_pow] using hps

/-- Subgroup character polynomial identity in `PowerSeries ℂ`: for a subgroup `H ≤ G` and `g : G`
with `f = orderOf (QuotientGroup.mk g : G ⧸ H)` and `q * (Nat.card H * f) = Fintype.card G`,
the product of `(1 - C (χ a g) * X)` over characters trivial on `H` equals `(1 - X ^ f) ^ q`. -/
private lemma char_subgroup_poly_identity
    (G : Type) [CommGroup G] [Fintype G]
    (ι : Type) [Fintype ι] [AddCommGroup ι] (χ : ι → (G →* ℂ))
    (_hχ0 : χ 0 = 1)
    (hχadd : ∀ a b g, χ (a + b) g = χ a g * χ b g)
    (horth : ∀ σ₀ σ : G, ∑ a : ι, (χ a σ₀)⁻¹ * χ a σ =
      if σ = σ₀ then (Fintype.card G : ℂ) else 0)
    (H : Subgroup G) (g : G) (q : ℕ)
    (hfq : q * (Nat.card H * orderOf (QuotientGroup.mk g : G ⧸ H)) = Fintype.card G) :
    ∏ a ∈ Finset.univ.filter (fun a : ι => H ≤ (χ a).ker),
      (1 - PowerSeries.C (χ a g) * PowerSeries.X) =
      (1 - PowerSeries.X ^ orderOf (QuotientGroup.mk g : G ⧸ H)) ^ q := by
  let f : ℕ := orderOf (QuotientGroup.mk g : G ⧸ H)
  have hf_pos : 0 < f := orderOf_pos (QuotientGroup.mk g : G ⧸ H)
  -- Counting lemma: |{a : ι | K ≤ ker (χ a)}| * |K| = |G| for any subgroup K ≤ G
  have hcount_sub : ∀ K : Subgroup G,
      (Finset.univ.filter (fun a : ι => K ≤ (χ a).ker)).card * Nat.card K = Fintype.card G := by
    intro K
    let _ : Fintype K := Fintype.ofFinite K
    have hsum1 : ∑ a : ι, ∑ k : K, χ a k.1 =
        ((Finset.univ.filter (fun a : ι => K ≤ (χ a).ker)).card : ℂ) * (Fintype.card K : ℂ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_filter_add_sum_filter_not _ (fun a : ι => K ≤ (χ a).ker)]
      have hpos_sum : ∑ a ∈ Finset.univ.filter (fun a : ι => K ≤ (χ a).ker), ∑ k : K, χ a k.1 =
          ∑ _a ∈ Finset.univ.filter (fun a : ι => K ≤ (χ a).ker), (Fintype.card K : ℂ) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hle : K ≤ (χ a).ker := (Finset.mem_filter.mp ha).2
        have h1 : ∀ k : K, χ a k.1 = 1 := fun k => hle k.2
        simp [h1]
      have hneg_sum : ∑ a ∈ Finset.univ.filter (fun a : ι => ¬ K ≤ (χ a).ker), ∑ k : K, χ a k.1 = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have hnot : ¬ K ≤ (χ a).ker := (Finset.mem_filter.mp ha).2
        have hex : ∃ k₀ : K, χ a k₀.1 ≠ 1 := by
          by_contra hall
          push Not at hall
          exact hnot fun k hk => hall ⟨k, hk⟩
        obtain ⟨k₀, hk₀⟩ := hex
        have hshift : χ a k₀.1 * (∑ k : K, χ a k.1) = ∑ k : K, χ a k.1 := by
          rw [Finset.mul_sum]
          have hmul : ∀ k : K, χ a k₀.1 * χ a k.1 = χ a (k₀ * k).1 := fun k => (map_mul (χ a) k₀.1 k.1).symm
          simp_rw [hmul]
          exact Equiv.sum_comp (Equiv.mulLeft k₀) (fun k : K => χ a k.1)
        have hzero : (χ a k₀.1 - 1) * (∑ k : K, χ a k.1) = 0 := by linear_combination hshift
        exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hk₀)
      rw [hpos_sum, hneg_sum, add_zero]
    have hsum2 : ∑ a : ι, ∑ k : K, χ a k.1 = (Fintype.card G : ℂ) := by
      rw [Finset.sum_comm]
      have hinner : ∀ k : K, ∑ a : ι, χ a k.1 = if k = 1 then (Fintype.card G : ℂ) else 0 := by
        intro k
        have h := horth 1 k.1
        simp only [map_one, inv_one, one_mul] at h
        rw [h]
        by_cases hk : k = 1
        · subst hk; simp
        · have hk1 : k.1 ≠ 1 := fun h1 => hk (Subtype.ext h1)
          simp [hk, hk1]
      simp_rw [hinner]
      simp
    have heqC : (((Finset.univ.filter (fun a : ι => K ≤ (χ a).ker)).card * Nat.card K : ℕ) : ℂ) =
        (Fintype.card G : ℂ) := by
      rw [Nat.cast_mul, Nat.card_eq_fintype_card, ← hsum1, hsum2]
    exact_mod_cast heqC
  let SH : Finset ι := Finset.univ.filter (fun a : ι => H ≤ (χ a).ker)
  let K : Subgroup G := H ⊔ Subgroup.zpowers g
  let SK : Finset ι := Finset.univ.filter (fun a : ι => K ≤ (χ a).ker)
  have hSK_sub : SK ⊆ SH := fun a ha => by
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_univ _, le_sup_left.trans ha.2⟩
  have hSK_iff : ∀ a : ι, a ∈ SK ↔ a ∈ SH ∧ χ a g = 1 := fun a => by
    simp only [SK, SH, Finset.mem_filter, Finset.mem_univ, true_and, K, sup_le_iff]
    constructor
    · intro ⟨hH, hz⟩
      exact ⟨hH, hz (Subgroup.mem_zpowers g)⟩
    · intro ⟨hH, hg⟩
      refine ⟨hH, ?_⟩
      rw [Subgroup.zpowers_le]
      exact hg
  -- Compute |K| = |H| * f
  have hcardK : Nat.card K = Nat.card H * f := by
    let Q := K.map (QuotientGroup.mk' H)
    have hQeq : Q = Subgroup.zpowers (QuotientGroup.mk g : G ⧸ H) := by
      dsimp only [Q, K]
      rw [Subgroup.map_sup, MonoidHom.map_zpowers]
      have hHbot : H.map (QuotientGroup.mk' H) = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨h, hh, rfl⟩
        exact (QuotientGroup.eq_one_iff h).mpr hh
      rw [hHbot, bot_sup_eq]
      rfl
    let mK : K →* (G ⧸ H) := (QuotientGroup.mk' H).comp K.subtype
    have hker : mK.ker = H.subgroupOf K := by
      ext ⟨x, hx⟩
      simp [mK, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    have hcardQ : Nat.card Q = f := by
      rw [hQeq, Nat.card_zpowers]
    have hcard_ker : Nat.card mK.ker = Nat.card H := by
      rw [hker]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv
    have hrange : mK.range = Q := by
      ext y; simp [mK, Q]
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup mK.ker
    have heq1 : Nat.card (K ⧸ mK.ker) = Nat.card Q := by
      rw [← hrange]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange mK).toEquiv
    rw [heq1, hcardQ, hcard_ker, mul_comm] at hlag
    exact hlag
  have hSH_card : SH.card = q * f := by
    have h1 := hcount_sub H
    have hHpos : 0 < Nat.card H := Nat.card_pos
    have h2 : SH.card * Nat.card H = (q * f) * Nat.card H := by
      rw [h1, ← hfq]; ring
    exact Nat.eq_of_mul_eq_mul_right hHpos h2
  have hSK_card : SK.card = q := by
    have h1 := hcount_sub K
    rw [hcardK] at h1
    have hKpos : 0 < Nat.card H * f := mul_pos Nat.card_pos hf_pos
    have h2 : SK.card * (Nat.card H * f) = q * (Nat.card H * f) := by
      rw [h1, ← hfq]
    exact Nat.eq_of_mul_eq_mul_right hKpos h2
  -- Every a ∈ SH sends g to an f-th root of unity; each fiber over Im(ev) has size |SK| = q
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (f : ℂ))
  have hω_pow : ω ^ f = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have hf0 : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf_pos.ne'
    rw [mul_div_cancel₀ _ hf0, Complex.exp_two_pi_mul_I]
  let roots : Finset ℂ := Finset.univ.image (fun j : Fin f => ω ^ j.val)
  have hω_inj : Function.Injective (fun j : Fin f => ω ^ j.val) := roots_of_unity_inj f hf_pos
  have hroots_card : roots.card = f := by
    dsimp only [roots]
    rw [Finset.card_image_of_injective _ hω_inj, Finset.card_fin]
  have hmem_roots : ∀ z : ℂ, z ^ f = 1 → z ∈ roots := by
    intro z hz
    by_contra hznot
    have hpoly_ne : (Polynomial.X ^ f - 1 : Polynomial ℂ) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C (1 : ℂ) hf_pos.ne').ne_zero
    have hsub : (insert z roots).val ⊆ (Polynomial.X ^ f - 1 : Polynomial ℂ).roots := by
      intro w hw
      rw [Polynomial.mem_roots hpoly_ne,
        Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, sub_eq_zero]
      rcases Finset.mem_insert.mp (Finset.mem_val.mp hw) with rfl | hwr
      · exact hz
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwr
        rw [← pow_mul, mul_comm, pow_mul, hω_pow, one_pow]
    have hnodup : (insert z roots).val.Nodup := (insert z roots).nodup
    have hle := Multiset.card_le_card ((Multiset.le_iff_subset hnodup).mpr hsub)
    have hcard_ins : (insert z roots).card = f + 1 := by
      rw [Finset.card_insert_of_notMem hznot, hroots_card]
    have hroots_le : (Polynomial.X ^ f - 1 : Polynomial ℂ).roots.card ≤ f := by
      have h1 := Polynomial.card_roots' (Polynomial.X ^ f - 1 : Polynomial ℂ)
      rw [← map_one Polynomial.C, Polynomial.natDegree_X_pow_sub_C] at h1
      exact h1
    have h1 : (insert z roots).val.card = f + 1 := hcard_ins
    omega
  have hgf_memH : g ^ f ∈ H := by
    have hpow1 : (QuotientGroup.mk g : G ⧸ H) ^ f = 1 := pow_orderOf_eq_one _
    rw [← QuotientGroup.mk_pow] at hpow1
    exact (QuotientGroup.eq_one_iff _).mp hpow1
  have him_sub : SH.image (fun a => χ a g) ⊆ roots := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    apply hmem_roots
    rw [← map_pow]
    exact (Finset.mem_filter.mp ha).2 hgf_memH
  -- Every fiber over z ∈ SH.image (fun a => χ a g) has cardinality SK.card = q
  have hfiber_card : ∀ a₀ ∈ SH, (SH.filter (fun a => χ a g = χ a₀ g)).card = q := by
    intro a₀ ha₀
    rw [← hSK_card]
    refine Finset.card_bij (fun a _ => a - a₀) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha
      rw [hSK_iff]
      have hsubH : a - a₀ ∈ SH := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun h hh => ?_⟩
        change χ (a - a₀) h = 1
        have h1 := hχadd (a - a₀) a₀ h
        rw [sub_add_cancel] at h1
        have ha1 : χ a h = 1 := (Finset.mem_filter.mp ha.1).2 hh
        have ha₀1 : χ a₀ h = 1 := (Finset.mem_filter.mp ha₀).2 hh
        rw [ha1, ha₀1, mul_one] at h1
        exact h1.symm
      refine ⟨hsubH, ?_⟩
      have h1 := hχadd (a - a₀) a₀ g
      rw [sub_add_cancel, ha.2] at h1
      have hne0 : χ a₀ g ≠ 0 := by
        intro h0
        have hpow : (χ a₀ g) ^ f = 1 := by
          rw [← map_pow]; exact (Finset.mem_filter.mp ha₀).2 hgf_memH
        rw [h0, zero_pow hf_pos.ne'] at hpow
        exact zero_ne_one hpow
      exact mul_right_cancel₀ hne0 (by rw [one_mul]; exact h1.symm)
    · intro a₁ _ a₂ _ h; exact sub_left_inj.mp h
    · intro b hb
      refine ⟨b + a₀, ?_, add_sub_cancel_right b a₀⟩
      rw [hSK_iff] at hb
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun h hh => ?_⟩
        change χ (b + a₀) h = 1
        rw [hχadd, (Finset.mem_filter.mp hb.1).2 hh, (Finset.mem_filter.mp ha₀).2 hh, mul_one]
      · rw [hχadd, hb.2, one_mul]
  -- Deduce SH.image (fun a => χ a g) = roots!
  have him_eq : SH.image (fun a => χ a g) = roots := by
    apply Finset.eq_of_subset_of_card_le him_sub
    have hsum_fib := Finset.card_eq_sum_card_fiberwise (s := SH) (t := SH.image (fun a => χ a g))
      (f := fun a => χ a g) (fun a ha => Finset.mem_image_of_mem _ ha)
    have hconst : ∑ z ∈ SH.image (fun a => χ a g), (SH.filter (fun a => χ a g = z)).card =
        (SH.image (fun a => χ a g)).card * q := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp hz
      exact hfiber_card a₀ ha₀
    rw [hconst, hSH_card] at hsum_fib
    have hq_pos : 0 < q := by
      by_contra hq0
      have h0 : q = 0 := by omega
      rw [h0, zero_mul] at hfq
      exact Fintype.card_pos.ne' hfq.symm
    have hcard_im : (SH.image (fun a => χ a g)).card = f :=
      Nat.eq_of_mul_eq_mul_right hq_pos (by linarith)
    rw [hcard_im, hroots_card]
  -- Group the product over fibers of a ↦ χ a g
  have hprod_fib : ∏ a ∈ SH, (1 - PowerSeries.C (χ a g) * PowerSeries.X) =
      ∏ z ∈ roots, (1 - PowerSeries.C z * PowerSeries.X) ^ q := by
    rw [← him_eq]
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun a => χ a g) (fun a ha => Finset.mem_image_of_mem _ ha)]
    refine Finset.prod_congr rfl fun z hz => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp hz
    have hcongr : ∏ a ∈ SH.filter (fun a => χ a g = χ a₀ g), (1 - PowerSeries.C (χ a g) * PowerSeries.X) =
        ∏ _a ∈ SH.filter (fun a => χ a g = χ a₀ g), (1 - PowerSeries.C (χ a₀ g) * PowerSeries.X) :=
      Finset.prod_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
    rw [hcongr, Finset.prod_const, hfiber_card a₀ ha₀]
  rw [hprod_fib, Finset.prod_pow]
  have hroots_prod : ∏ z ∈ roots, (1 - PowerSeries.C z * PowerSeries.X) = 1 - PowerSeries.X ^ f := by
    dsimp only [roots]
    rw [Finset.prod_image (fun i _ j _ h => hω_inj h)]
    exact powerSeries_prod_roots_of_unity f hf_pos
  rw [hroots_prod]

end CharacterGroupPoly

section IdealNormAndBellSeries

/-- The ideal-norm counting arithmetic function `a_L(n) = #{I ◁ 𝓞 L | absNorm I = n}` for `n > 0`. -/
private noncomputable def idealNormArith (L : Type) [Field L] [NumberField L] : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else (Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = n} : ℂ)
  map_zero' := rfl

private lemma idealNormArith_isMultiplicative (L : Type) [Field L] [NumberField L] :
    (idealNormArith L).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · change (if (1 : ℕ) = 0 then 0 else (Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = 1} : ℂ)) = 1
    rw [if_neg one_ne_zero]
    have hcard : Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = 1} = 1 := by
      let _ : Unique {I : Ideal (𝓞 L) // Ideal.absNorm I = 1} :=
        { default := ⟨⊤, Ideal.absNorm_top⟩
          uniq := fun ⟨I, hI⟩ => Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI) }
      exact Nat.card_unique
    rw [hcard, Nat.cast_one]
  · intro m n hm hn hcop
    change (if m * n = 0 then 0 else (Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = m * n} : ℂ)) =
      (if m = 0 then 0 else (Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = m} : ℂ)) *
      (if n = 0 then 0 else (Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = n} : ℂ))
    rw [if_neg (mul_ne_zero hm hn), if_neg hm, if_neg hn, ← Nat.cast_mul]
    congr 1
    rw [← Nat.card_prod]
    have hcop_span : Ideal.span {(m : 𝓞 L)} ⊔ Ideal.span {(n : 𝓞 L)} = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have hbez : IsCoprime (m : ℤ) (n : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop)
      obtain ⟨a, b, hab⟩ := hbez
      have h1 := congrArg (algebraMap ℤ (𝓞 L)) hab
      simp only [map_add, map_mul, map_one, map_natCast] at h1
      rw [← h1]
      exact Submodule.add_mem_sup
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))
    let toF : {I₁ : Ideal (𝓞 L) // Ideal.absNorm I₁ = m} × {I₂ : Ideal (𝓞 L) // Ideal.absNorm I₂ = n} →
        {I : Ideal (𝓞 L) // Ideal.absNorm I = m * n} :=
      fun ⟨⟨I₁, h₁⟩, ⟨I₂, h₂⟩⟩ => ⟨I₁ * I₂, by rw [map_mul, h₁, h₂]⟩
    have hleft_inv : ∀ (I₁ I₂ : Ideal (𝓞 L)), Ideal.absNorm I₁ = m → Ideal.absNorm I₂ = n →
        (I₁ * I₂) ⊔ Ideal.span {(m : 𝓞 L)} = I₁ ∧ (I₁ * I₂) ⊔ Ideal.span {(n : 𝓞 L)} = I₂ := by
      intro I₁ I₂ h₁ h₂
      have hm1 : Ideal.span {(m : 𝓞 L)} ≤ I₁ := by
        rw [Ideal.span_singleton_le_iff_mem, ← h₁]; exact Ideal.absNorm_mem I₁
      have hn2 : Ideal.span {(n : 𝓞 L)} ≤ I₂ := by
        rw [Ideal.span_singleton_le_iff_mem, ← h₂]; exact Ideal.absNorm_mem I₂
      have hsup2 : I₂ ⊔ Ideal.span {(m : 𝓞 L)} = ⊤ := by
        rw [sup_comm]
        exact eq_top_iff.mpr (hcop_span.symm ▸ sup_le_sup_left hn2 _)
      have hsup1 : I₁ ⊔ Ideal.span {(n : 𝓞 L)} = ⊤ :=
        eq_top_iff.mpr (hcop_span.symm ▸ sup_le_sup_right hm1 _)
      constructor
      · apply le_antisymm
        · exact sup_le Ideal.mul_le_left hm1
        · calc I₁ = I₁ * ⊤ := (Ideal.mul_top I₁).symm
            _ = I₁ * (I₂ ⊔ Ideal.span {(m : 𝓞 L)}) := by rw [hsup2]
            _ = I₁ * I₂ ⊔ I₁ * Ideal.span {(m : 𝓞 L)} := Ideal.mul_sup _ _ _
            _ ≤ I₁ * I₂ ⊔ Ideal.span {(m : 𝓞 L)} := sup_le_sup_left Ideal.mul_le_right _
      · apply le_antisymm
        · exact sup_le Ideal.mul_le_right hn2
        · calc I₂ = ⊤ * I₂ := (Ideal.top_mul I₂).symm
            _ = (I₁ ⊔ Ideal.span {(n : 𝓞 L)}) * I₂ := by rw [hsup1]
            _ = I₁ * I₂ ⊔ Ideal.span {(n : 𝓞 L)} * I₂ := Ideal.sup_mul _ _ _
            _ ≤ I₁ * I₂ ⊔ Ideal.span {(n : 𝓞 L)} := sup_le_sup_left Ideal.mul_le_left _
    have hdecomp : ∀ (I : Ideal (𝓞 L)), Ideal.absNorm I = m * n →
        let I₁ := I ⊔ Ideal.span {(m : 𝓞 L)}
        let I₂ := I ⊔ Ideal.span {(n : 𝓞 L)}
        I₁ * I₂ = I ∧ Ideal.absNorm I₁ = m ∧ Ideal.absNorm I₂ = n := by
      intro I hI
      dsimp only
      let I₁ := I ⊔ Ideal.span {(m : 𝓞 L)}
      let I₂ := I ⊔ Ideal.span {(n : 𝓞 L)}
      have hmnI : Ideal.span {(m : 𝓞 L)} * Ideal.span {(n : 𝓞 L)} ≤ I := by
        rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem, ← Nat.cast_mul, ← hI]
        exact Ideal.absNorm_mem I
      have hprod : I₁ * I₂ = I := by
        apply le_antisymm
        · dsimp only [I₁, I₂]
          rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
          exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right hmnI)
        · calc I = I * ⊤ := (Ideal.mul_top I).symm
            _ = I * (I ⊔ (Ideal.span {(m : 𝓞 L)} ⊔ Ideal.span {(n : 𝓞 L)})) := by rw [hcop_span, sup_top_eq]
            _ = I * I ⊔ (I * Ideal.span {(m : 𝓞 L)} ⊔ I * Ideal.span {(n : 𝓞 L)}) := by
                rw [Ideal.mul_sup, Ideal.mul_sup]
            _ ≤ (I ⊔ Ideal.span {(m : 𝓞 L)}) * (I ⊔ Ideal.span {(n : 𝓞 L)}) := by
                rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
                refine sup_le ?_ (sup_le ?_ ?_)
                · exact le_sup_left.trans le_sup_left
                · rw [mul_comm I]; exact le_sup_left.trans le_sup_right
                · exact le_sup_right.trans le_sup_left
      have h12 : Ideal.absNorm I₁ * Ideal.absNorm I₂ = m * n := by rw [← map_mul, hprod, hI]
      have hdvd_m : Ideal.absNorm I₁ ∣ m ^ Module.finrank ℤ (𝓞 L) := by
        rw [← Ideal.absNorm_span_natCast]
        exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
      have hdvd_n : Ideal.absNorm I₂ ∣ n ^ Module.finrank ℤ (𝓞 L) := by
        rw [← Ideal.absNorm_span_natCast]
        exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
      have hcop1n : (Ideal.absNorm I₁).Coprime n :=
        Nat.Coprime.coprime_dvd_left hdvd_m (hcop.pow_left _)
      have hcop2m : (Ideal.absNorm I₂).Coprime m :=
        Nat.Coprime.coprime_dvd_left hdvd_n (hcop.symm.pow_left _)
      have h1m : Ideal.absNorm I₁ ∣ m := hcop1n.dvd_of_dvd_mul_right ⟨Ideal.absNorm I₂, h12.symm⟩
      have h2n : Ideal.absNorm I₂ ∣ n :=
        hcop2m.dvd_of_dvd_mul_left ⟨Ideal.absNorm I₁, by rw [← h12, mul_comm]⟩
      have h1le : Ideal.absNorm I₁ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h1m
      have h2le : Ideal.absNorm I₂ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h2n
      have h1eq : Ideal.absNorm I₁ = m := by nlinarith [Nat.pos_of_ne_zero hn]
      have h2eq : Ideal.absNorm I₂ = n := by nlinarith [Nat.pos_of_ne_zero hm]
      exact ⟨hprod, h1eq, h2eq⟩
    refine (Nat.card_congr
      { toFun := toF
        invFun := fun ⟨I, hI⟩ =>
          ⟨⟨I ⊔ Ideal.span {(m : 𝓞 L)}, (hdecomp I hI).2.1⟩,
           ⟨I ⊔ Ideal.span {(n : 𝓞 L)}, (hdecomp I hI).2.2⟩⟩
        left_inv := fun ⟨⟨I₁, h₁⟩, ⟨I₂, h₂⟩⟩ => by
          ext : 1
          · exact Subtype.ext (hleft_inv I₁ I₂ h₁ h₂).1
          · exact Subtype.ext (hleft_inv I₁ I₂ h₁ h₂).2
        right_inv := fun ⟨I, hI⟩ => Subtype.ext (hdecomp I hI).1 }).symm

/-- Two multiplicative arithmetic functions agreeing on all prime powers are equal. -/
private lemma arith_eq_of_isMultiplicative_prime_pow
    (f g : ArithmeticFunction ℂ) (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (hpow : ∀ p : ℕ, p.Prime → ∀ k : ℕ, f (p ^ k) = g (p ^ k)) :
    f = g := by
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rcases eq_or_ne n 1 with rfl | hn1
      · rw [hf.map_one, hg.map_one]
      · let p := n.minFac
        have hp : p.Prime := Nat.minFac_prime hn1
        have hpd : p ∣ n := Nat.minFac_dvd n
        let k := n.factorization p
        have hk : 0 < k := Nat.Prime.factorization_pos_of_dvd hp hn0 hpd
        let m := n / p ^ k
        have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
        have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
        have hcop : (p ^ k).Coprime m := by
          refine Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr fun hdiv => ?_)
          have hpk1 : p ^ (k + 1) ∣ n := by
            rw [pow_succ, ← hmul]; exact mul_dvd_mul_left (p ^ k) hdiv
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp hn0).mp hpk1
          omega
        rcases eq_or_ne m 1 with hm1 | hm1
        · rw [hm1, mul_one] at hmul
          rw [← hmul]
          exact hpow p hp k
        · have hm_lt : m < n := by
            have h1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk.ne'
            have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => hn0 (by rw [← hmul, h0, mul_zero])
            calc m = 1 * m := (one_mul m).symm
              _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right h1 hm_pos
              _ = n := hmul
          rw [← hmul, hf.map_mul_of_coprime hcop, hg.map_mul_of_coprime hcop,
            hpow p hp k, ih m hm_lt]

/-- The Bell series at prime `p` as a ring homomorphism `ArithmeticFunction ℂ →+* PowerSeries ℂ`. -/
private noncomputable def bellSeries (p : ℕ) (hp : p.Prime) :
    ArithmeticFunction ℂ →+* PowerSeries ℂ where
  toFun h := PowerSeries.mk fun k => h (p ^ k)
  map_one' := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [if_neg hk]
      simp [hp.ne_one, hk]
  map_mul' f g := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, ArithmeticFunction.mul_apply]
    simp_rw [PowerSeries.coeff_mk]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f (p ^ i) * g (p ^ j)) k]
    refine Finset.sum_bij (fun ab _ => ab.1.factorization p) ?_ ?_ ?_ ?_
    · intro ab hab
      rw [Nat.mem_divisorsAntidiagonal] at hab
      obtain ⟨i, hi, heq⟩ := (Nat.dvd_prime_pow hp).mp ⟨ab.2, hab.1.symm⟩
      have hfac : ab.1.factorization p = i := by rw [heq, hp.factorization_pow]; simp
      rw [hfac, Finset.mem_range]
      omega
    · intro ab₁ hab₁ ab₂ hab₂ hfac
      rw [Nat.mem_divisorsAntidiagonal] at hab₁ hab₂
      obtain ⟨i₁, hi₁, heq₁⟩ := (Nat.dvd_prime_pow hp).mp ⟨ab₁.2, hab₁.1.symm⟩
      obtain ⟨i₂, hi₂, heq₂⟩ := (Nat.dvd_prime_pow hp).mp ⟨ab₂.2, hab₂.1.symm⟩
      have hf₁ : ab₁.1.factorization p = i₁ := by rw [heq₁, hp.factorization_pow]; simp
      have hf₂ : ab₂.1.factorization p = i₂ := by rw [heq₂, hp.factorization_pow]; simp
      have hi : i₁ = i₂ := hf₁.symm.trans (hfac.trans hf₂)
      have hfst : ab₁.1 = ab₂.1 := by rw [heq₁, heq₂, hi]
      have hpos : 0 < ab₁.1 := by rw [heq₁]; exact pow_pos hp.pos i₁
      have hsnd : ab₁.2 = ab₂.2 := Nat.eq_of_mul_eq_mul_left hpos (hab₁.1.trans (hfst ▸ hab₂.1.symm))
      exact Prod.ext hfst hsnd
    · intro i hi
      rw [Finset.mem_range] at hi
      refine ⟨(p ^ i, p ^ (k - i)), ?_, ?_⟩
      · rw [Nat.mem_divisorsAntidiagonal]
        exact ⟨by rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi)], pow_ne_zero k hp.ne_zero⟩
      · rw [hp.factorization_pow]; simp
    · intro ab hab
      rw [Nat.mem_divisorsAntidiagonal] at hab
      obtain ⟨i, hi, heq⟩ := (Nat.dvd_prime_pow hp).mp ⟨ab.2, hab.1.symm⟩
      have hf : ab.1.factorization p = i := by rw [heq, hp.factorization_pow]; simp
      have h2 : ab.2 = p ^ (k - i) := by
        have hmul : p ^ i * ab.2 = p ^ i * p ^ (k - i) := by
          rw [← pow_add, Nat.add_sub_of_le hi, ← hab.1, heq]
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) hmul
      rw [hf, heq, h2]
  map_zero' := by ext k; simp
  map_add' f g := by ext k; simp

private lemma geom_powerSeries_mul (c : ℂ) :
    (1 - PowerSeries.C c * PowerSeries.X) * PowerSeries.mk (fun k => c ^ k) = 1 := by
  ext k
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk]
  cases k with
  | zero => simp
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n), mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk, ← pow_succ', sub_self]

private lemma stride_powerSeries_mul (f : ℕ) (hf : 0 < f) :
    (1 - PowerSeries.X ^ f) * PowerSeries.mk (fun k => if f ∣ k then (1 : ℂ) else 0) = 1 := by
  ext k
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow_mul']
  by_cases hkf : f ≤ k
  · rw [if_pos hkf, PowerSeries.coeff_mk]
    have hk0 : k ≠ 0 := by omega
    rw [if_neg hk0]
    have hiff : f ∣ k ↔ f ∣ k - f := by
      constructor
      · intro ⟨m, hm⟩
        refine ⟨m - 1, ?_⟩
        have hm1 : 1 ≤ m := by
          by_contra hm0
          have : m = 0 := by omega
          rw [this, mul_zero] at hm; omega
        rw [Nat.mul_sub_left_distrib, mul_one, ← hm]
      · intro ⟨m, hm⟩
        exact ⟨m + 1, by rw [mul_add, mul_one, ← hm, Nat.sub_add_cancel hkf]⟩
    by_cases hd : f ∣ k
    · rw [if_pos hd, if_pos (hiff.mp hd), sub_self]
    · rw [if_neg hd, if_neg (mt hiff.mpr hd), sub_self]
  · rw [if_neg hkf, sub_zero]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [if_neg hk0, if_neg]
      intro hd
      exact hkf (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd)

private lemma stride_powerSeries_pow_coeff (f : ℕ) (hf : 0 < f) (g k : ℕ) :
    PowerSeries.coeff k ((PowerSeries.mk (fun m => if f ∣ m then (1 : ℂ) else 0)) ^ g) =
      (Nat.card {w : Fin g → ℕ // f * ∑ i : Fin g, w i = k} : ℂ) := by
  induction g generalizing k with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    by_cases hk : k = 0
    · subst hk
      rw [if_pos rfl]
      let _ : Unique {w : Fin 0 → ℕ // f * ∑ i : Fin 0, w i = 0} :=
        { default := ⟨Fin.elim0, by simp⟩
          uniq := fun ⟨w, _⟩ => Subtype.ext (funext fun i => i.elim0) }
      rw [Nat.card_unique, Nat.cast_one]
    · rw [if_neg hk]
      have : IsEmpty {w : Fin 0 → ℕ // f * ∑ i : Fin 0, w i = k} :=
        ⟨fun ⟨_, hw⟩ => hk (by simpa using hw.symm)⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
  | succ g ih =>
    rw [pow_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i ((PowerSeries.mk fun m => if f ∣ m then (1 : ℂ) else 0) ^ g) *
          PowerSeries.coeff j (PowerSeries.mk fun m => if f ∣ m then (1 : ℂ) else 0)) k]
    simp_rw [ih, PowerSeries.coeff_mk]
    have hsplit : ∀ i ∈ Finset.range (k + 1),
        (Nat.card {w : Fin g → ℕ // f * ∑ j : Fin g, w j = i} : ℂ) *
          (if f ∣ k - i then (1 : ℂ) else 0) =
        (Nat.card {w : Fin (g + 1) → ℕ // f * ∑ j : Fin (g + 1), w j = k ∧
          f * ∑ j : Fin g, w j.castSucc = i} : ℂ) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hdiv : f ∣ k - i
      · rw [if_pos hdiv, mul_one]
        congr 1
        obtain ⟨q, hq⟩ := hdiv
        refine Nat.card_congr
          { toFun := fun ⟨w, hw⟩ =>
              ⟨Fin.snoc w q, by
                refine ⟨?_, ?_⟩
                · rw [Fin.sum_univ_castSucc]
                  simp only [Fin.snoc_castSucc, Fin.snoc_last]
                  rw [mul_add, hw, ← hq, Nat.add_sub_of_le hik]
                · simp only [Fin.snoc_castSucc]; exact hw⟩
            invFun := fun ⟨w, hw⟩ => ⟨fun j => w j.castSucc, hw.2⟩
            left_inv := fun ⟨w, hw⟩ => Subtype.ext (funext fun j => by simp)
            right_inv := fun ⟨w, hw⟩ => by
              apply Subtype.ext
              funext j
              refine Fin.lastCases ?_ ?_ j
              · simp only [Fin.snoc_last]
                have hsum : f * ∑ r : Fin g, w r.castSucc + f * w (Fin.last g) = k := by
                  rw [← mul_add, ← Fin.sum_univ_castSucc]; exact hw.1
                rw [hw.2] at hsum
                have hfq : f * w (Fin.last g) = f * q := by rw [← hq]; omega
                exact (Nat.eq_of_mul_eq_mul_left hf hfq).symm
              · intro r; simp }
      · rw [if_neg hdiv, mul_zero]
        have : IsEmpty {w : Fin (g + 1) → ℕ // f * ∑ j : Fin (g + 1), w j = k ∧
            f * ∑ j : Fin g, w j.castSucc = i} :=
          ⟨fun ⟨w, hw1, hw2⟩ => by
            apply hdiv
            refine ⟨w (Fin.last g), ?_⟩
            rw [Fin.sum_univ_castSucc, mul_add, hw2] at hw1
            omega⟩
        rw [Nat.card_of_isEmpty, Nat.cast_zero]
    rw [Finset.sum_congr rfl hsplit, ← Nat.cast_sum]
    congr 1
    -- Sum of fibers over i ∈ range (k + 1) equals total card
    have hfin_tot : Finite {w : Fin (g + 1) → ℕ // f * ∑ j : Fin (g + 1), w j = k} := by
      let bound : Set (Fin (g + 1) → ℕ) := Set.pi Set.univ fun _ => Set.Iic k
      have hfin_b : bound.Finite := Set.Finite.pi fun _ => Set.finite_Iic k
      have hsub : {w : Fin (g + 1) → ℕ | f * ∑ j : Fin (g + 1), w j = k} ⊆ bound := by
        intro w hw j _
        have hle1 : w j ≤ ∑ r : Fin (g + 1), w r :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have hle2 : ∑ r : Fin (g + 1), w r ≤ f * ∑ r : Fin (g + 1), w r :=
          Nat.le_mul_of_pos_left _ hf
        exact (hle1.trans hle2).trans hw.le
      exact (hfin_b.subset hsub).to_subtype
    let _ : Fintype {w : Fin (g + 1) → ℕ // f * ∑ j : Fin (g + 1), w j = k} := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    rw [Finset.card_eq_sum_card_fiberwise (t := Finset.range (k + 1))
      (f := fun w : {w : Fin (g + 1) → ℕ // f * ∑ j : Fin (g + 1), w j = k} =>
        f * ∑ j : Fin g, w.1 j.castSucc)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun ⟨w, hw1, hw2⟩ =>
            ⟨⟨w, hw1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩⟩
          invFun := fun ⟨⟨w, hw1⟩, hw2⟩ => ⟨w, hw1, (Finset.mem_filter.mp hw2).2⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    · intro ⟨w, hw⟩ _
      dsimp only
      rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
      rw [Fin.sum_univ_castSucc, mul_add] at hw
      omega

/-- Bell series of `idealNormArith L` at rational prime `p` equals `G_f ^ g`, where
`f = pZ.inertiaDegIn (𝓞 L)` and `g = (pZ.primesOver (𝓞 L)).ncard`. -/
private lemma idealNormArith_bellSeries_prime
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : Nat.Primes) :
    let pZ : Ideal ℤ := Ideal.span {(p.val : ℤ)}
    bellSeries p.val p.prop (idealNormArith L) =
      (PowerSeries.mk fun k => if pZ.inertiaDegIn (𝓞 L) ∣ k then (1 : ℂ) else 0) ^
        (pZ.primesOver (𝓞 L)).ncard := by
  dsimp only
  let pZ : Ideal ℤ := Ideal.span {(p.val : ℤ)}
  have : Fact p.val.Prime := ⟨p.prop⟩
  have : pZ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp p.prop).irreducible
  have : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
  let f : ℕ := pZ.inertiaDegIn (𝓞 L)
  have hf_pos : 0 < f := Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero (L ≃ₐ[ℚ] L))
  have hfin_over : (pZ.primesOver (𝓞 L)).Finite := Algebra.QuasiFinite.finite_primesOver pZ
  let Sp : Finset (Ideal (𝓞 L)) := hfin_over.toFinset
  have hSp_card : Sp.card = (pZ.primesOver (𝓞 L)).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin_over]
  have hQ_norm : ∀ Q ∈ Sp, Ideal.absNorm Q = p.val ^ f := by
    intro Q hQ
    have hQm : Q ∈ pZ.primesOver (𝓞 L) := (Set.Finite.mem_toFinset hfin_over).mp hQ
    have : Q.IsPrime := hQm.1
    have : Q.LiesOver pZ := hQm.2
    have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q pZ
    rw [Ideal.absNorm_eq_pow_inertiaDeg' Q p.prop,
      Ideal.inertiaDeg'_eq_inertiaDeg (p := pZ) (q := Q),
      ← Ideal.inertiaDegIn_eq_inertiaDeg pZ Q (L ≃ₐ[ℚ] L)]
  ext k
  rw [bellSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
    stride_powerSeries_pow_coeff f hf_pos _ k, ← hSp_card]
  change (if p.val ^ k = 0 then 0 else (Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = p.val ^ k} : ℂ)) = _
  rw [if_neg (pow_ne_zero k p.prop.ne_zero)]
  congr 1
  -- Bijection {I // absNorm I = p^k} ≃ {w : Sp → ℕ // f * ∑ Q, w Q = k} ≃ {w : Fin Sp.card → ℕ // ...}
  have hunit_top : ∀ I J : Ideal (𝓞 L), Associated I J → I = J := by
    intro I J ⟨u, hu⟩
    have hu1 : (u : Ideal (𝓞 L)) = 1 := by
      have hmul : (u : Ideal (𝓞 L)) * ((u⁻¹ : (Ideal (𝓞 L))ˣ) : Ideal (𝓞 L)) = 1 := u.mul_inv
      have hle : (⊤ : Ideal (𝓞 L)) ≤ (u : Ideal (𝓞 L)) := by
        rw [← Ideal.one_eq_top, ← hmul]
        exact Ideal.mul_le_left
      exact (top_unique hle).trans Ideal.one_eq_top.symm
    rw [← hu, hu1, mul_one]
  have hnorm_id : ∀ I : Ideal (𝓞 L), normalize I = I :=
    fun I => hunit_top _ _ (normalize_associated I)
  have hirred_prime : ∀ Q ∈ Sp, Irreducible Q := by
    intro Q hQ
    have hQm : Q ∈ pZ.primesOver (𝓞 L) := (Set.Finite.mem_toFinset hfin_over).mp hQ
    have hQp : Q.IsPrime := hQm.1
    have : Q.LiesOver pZ := hQm.2
    have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (span_prime_ne_bot_int p) Q
    exact (Ideal.prime_of_isPrime hQ0 hQp).irreducible
  let toI : {w : Sp → ℕ // f * ∑ Q : Sp, w Q = k} → {I : Ideal (𝓞 L) // Ideal.absNorm I = p.val ^ k} :=
    fun ⟨w, hw⟩ => ⟨∏ Q : Sp, Q.1 ^ w Q, by
      rw [map_prod]
      have h1 : ∏ Q : Sp, Ideal.absNorm (Q.1 ^ w Q) = ∏ Q : Sp, p.val ^ (f * w Q) := by
        refine Finset.prod_congr rfl fun Q _ => ?_
        rw [map_pow, hQ_norm Q.1 Q.2, ← pow_mul]
      rw [h1, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hw]⟩
  have hfactors_prod : ∀ w : Sp → ℕ,
      UniqueFactorizationMonoid.normalizedFactors (∏ Q : Sp, Q.1 ^ w Q) =
        ∑ Q : Sp, w Q • ({Q.1} : Multiset (Ideal (𝓞 L))) := by
    intro w
    have hne : ∀ Q : Sp, Q.1 ^ w Q ≠ 0 := fun Q => by
      have hQm : Q.1 ∈ pZ.primesOver (𝓞 L) := (Set.Finite.mem_toFinset hfin_over).mp Q.2
      have : Q.1.LiesOver pZ := hQm.2
      have hQ0 : Q.1 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (span_prime_ne_bot_int p) Q.1
      exact pow_ne_zero (w Q) hQ0
    have hstep : ∀ T : Finset Sp,
        UniqueFactorizationMonoid.normalizedFactors (∏ Q ∈ T, Q.1 ^ w Q) =
          ∑ Q ∈ T, w Q • ({Q.1} : Multiset (Ideal (𝓞 L))) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty, UniqueFactorizationMonoid.normalizedFactors_one]
      | insert Q U hQU ih =>
        rw [Finset.prod_insert hQU, Finset.sum_insert hQU,
          UniqueFactorizationMonoid.normalizedFactors_mul (hne Q)
            (Finset.prod_ne_zero_iff.mpr fun R _ => hne R), ih,
          UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible (hirred_prime Q.1 Q.2),
          hnorm_id]
    exact hstep Finset.univ
  have hmem_Sp_of_fac : ∀ (I : Ideal (𝓞 L)), Ideal.absNorm I = p.val ^ k →
      ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors I, Q ∈ Sp := by
    intro I hI Q hQ
    have hI0 : I ≠ ⊥ := fun h0 => pow_ne_zero k p.prop.ne_zero (by rw [← hI, h0, Ideal.absNorm_bot])
    have hQirr : Irreducible Q := UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hQ
    have hQprime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQirr
    have hQ0 : Q ≠ ⊥ := hQprime.ne_zero
    have hQisP : Q.IsPrime := Ideal.isPrime_of_prime hQprime
    have hQdvd : Q ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ
    have hIQ : I ≤ Q := Ideal.le_of_dvd hQdvd
    have hnorm_dvd : Ideal.absNorm Q ∣ p.val ^ k := hI ▸ Ideal.absNorm_dvd_absNorm_of_le hIQ
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow p.prop).mp hnorm_dvd
    have hm_pos : 0 < m := by
      by_contra hm0
      have : m = 0 := by omega
      rw [this, pow_zero] at hm
      exact hQisP.ne_top (Ideal.absNorm_eq_one_iff.mp hm)
    have hpm : (p.val : 𝓞 L) ^ m ∈ Q := by
      have h1 := Ideal.absNorm_mem Q
      rw [hm, Nat.cast_pow] at h1
      exact h1
    have hpQ : (p.val : 𝓞 L) ∈ Q := Ideal.IsPrime.mem_of_pow_mem hQisP m hpm
    have hpZ_le : pZ ≤ Q.comap (algebraMap ℤ (𝓞 L)) := by
      rw [Ideal.span_singleton_le_iff_mem]
      change algebraMap ℤ (𝓞 L) (p.val : ℤ) ∈ Q
      simpa using hpQ
    have hQ_over : Q.LiesOver pZ := ⟨by
      have hne_top : Q.comap (algebraMap ℤ (𝓞 L)) ≠ ⊤ := (Ideal.IsPrime.comap _).ne_top
      exact (Ideal.IsMaximal.eq_of_le inferInstance hne_top hpZ_le)⟩
    exact (Set.Finite.mem_toFinset hfin_over).mpr ⟨hQisP, hQ_over⟩
  have hprod_of_norm : ∀ (I : Ideal (𝓞 L)), Ideal.absNorm I = p.val ^ k →
      ∏ Q : Sp, Q.1 ^ ((UniqueFactorizationMonoid.normalizedFactors I).count Q.1) = I := by
    intro I hI
    let M := UniqueFactorizationMonoid.normalizedFactors I
    have hI0 : I ≠ ⊥ := fun h0 => pow_ne_zero k p.prop.ne_zero (by rw [← hI, h0, Ideal.absNorm_bot])
    have hMprod : M.prod = I := hunit_top _ _ (UniqueFactorizationMonoid.prod_normalizedFactors hI0)
    have hsub : M.toFinset ⊆ Sp := fun Q hQ =>
      hmem_Sp_of_fac I hI Q (Multiset.mem_toFinset.mp hQ)
    calc (∏ Q : Sp, Q.1 ^ M.count Q.1)
        = ∏ Q ∈ Sp, Q ^ M.count Q := Finset.prod_coe_sort Sp (fun Q => Q ^ M.count Q)
      _ = ∏ Q ∈ M.toFinset, Q ^ M.count Q := by
          refine (Finset.prod_subset hsub ?_).symm
          intro Q _ hQnot
          have hc0 : M.count Q = 0 := Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hQnot)
          rw [hc0, pow_zero]
      _ = M.prod := (Finset.prod_multiset_count M).symm
      _ = I := hMprod
  let invI : {I : Ideal (𝓞 L) // Ideal.absNorm I = p.val ^ k} → {w : Sp → ℕ // f * ∑ Q : Sp, w Q = k} :=
    fun ⟨I, hI⟩ =>
      let M := UniqueFactorizationMonoid.normalizedFactors I
      ⟨fun Q => M.count Q.1, by
        have hnorm : Ideal.absNorm (∏ Q : Sp, Q.1 ^ M.count Q.1) = p.val ^ k := by
          rw [hprod_of_norm I hI, hI]
        rw [map_prod] at hnorm
        have h1 : ∏ Q : Sp, Ideal.absNorm (Q.1 ^ M.count Q.1) = p.val ^ (f * ∑ Q : Sp, M.count Q.1) := by
          rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_congr rfl fun Q _ => ?_
          rw [map_pow, hQ_norm Q.1 Q.2, ← pow_mul]
        rw [h1] at hnorm
        exact Nat.pow_right_injective p.prop.two_le hnorm⟩
  have heq1 : Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = p.val ^ k} =
      Nat.card {w : Sp → ℕ // f * ∑ Q : Sp, w Q = k} := by
    symm
    refine Nat.card_congr
      { toFun := toI
        invFun := invI
        left_inv := fun ⟨w, hw⟩ => by
          apply Subtype.ext
          funext Q₀
          dsimp only [toI, invI]
          rw [hfactors_prod w, Multiset.count_sum']
          rw [Finset.sum_eq_single Q₀]
          · simp
          · intro Q _ hne
            have hne' : Q₀.1 ≠ Q.1 := fun h => hne (Subtype.ext h.symm)
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        right_inv := fun ⟨I, hI⟩ => Subtype.ext (hprod_of_norm I hI) }
  rw [heq1]
  let eFin : Sp ≃ Fin Sp.card := Sp.equivFin
  refine Nat.card_congr
    { toFun := fun ⟨w, hw⟩ => ⟨w ∘ eFin.symm, by
        simp only [Function.comp_apply]
        rw [Equiv.sum_comp eFin.symm w]; exact hw⟩
      invFun := fun ⟨w, hw⟩ => ⟨w ∘ eFin, by
        simp only [Function.comp_apply]
        rw [Equiv.sum_comp eFin w]; exact hw⟩
      left_inv := fun ⟨w, _⟩ => Subtype.ext (funext fun Q => by simp)
      right_inv := fun ⟨w, _⟩ => Subtype.ext (funext fun i => by simp) }

end IdealNormAndBellSeries

section DedekindZetaFactorization

/-- Existence of a Frobenius automorphism `σ ∈ Gal(L/ℚ)` at a prime `P` above `p` whose image in
`Gal(L/ℚ) ⧸ P.inertia Gal(L/ℚ)` has exact order `pZ.inertiaDegIn (𝓞 L)`. -/
private lemma exists_frob_with_order
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hab : ∀ σ τ : L ≃ₐ[ℚ] L, σ * τ = τ * σ)
    (p : Nat.Primes) (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p.val : ℤ)})] :
    ∃ σ : L ≃ₐ[ℚ] L,
      (∀ x : 𝓞 L, σ • x - x ^ p.val ∈ P) ∧
      let _ : CommGroup (L ≃ₐ[ℚ] L) := { (inferInstance : Group (L ≃ₐ[ℚ] L)) with mul_comm := hab }
      have : (P.inertia (L ≃ₐ[ℚ] L)).Normal := Subgroup.normal_of_isMulCommutative _
      orderOf (QuotientGroup.mk σ : (L ≃ₐ[ℚ] L) ⧸ P.inertia (L ≃ₐ[ℚ] L)) =
        (Ideal.span {(p.val : ℤ)}).inertiaDegIn (𝓞 L) := by
  let _ : CommGroup (L ≃ₐ[ℚ] L) := { (inferInstance : Group (L ≃ₐ[ℚ] L)) with mul_comm := hab }
  have : (P.inertia (L ≃ₐ[ℚ] L)).Normal := Subgroup.normal_of_isMulCommutative _
  let pZ : Ideal ℤ := Ideal.span {(p.val : ℤ)}
  have : Fact p.val.Prime := ⟨p.prop⟩
  have : pZ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp p.prop).irreducible
  have : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
  have : Finite (ℤ ⧸ pZ) := Ring.HasFiniteQuotients.finiteQuotient (span_prime_ne_bot_int p)
  have : Finite (𝓞 L ⧸ P) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.ne_bot_of_liesOver_of_ne_bot (span_prime_ne_bot_int p) P)
  let _ : Fintype (ℤ ⧸ pZ) := Fintype.ofFinite _
  let _ : Fintype (𝓞 L ⧸ P) := Fintype.ofFinite _
  let _ : Field (ℤ ⧸ pZ) := Ideal.Quotient.field pZ
  let _ : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  have hcard_pZ : Fintype.card (ℤ ⧸ pZ) = p.val := by
    rw [← Nat.card_eq_fintype_card, Int.card_ideal_quot]
  let f : ℕ := pZ.inertiaDegIn (𝓞 L)
  have hf_eq : Module.finrank (ℤ ⧸ pZ) (𝓞 L ⧸ P) = f := by
    rw [← Ideal.inertiaDeg_eq_of_isMaximal (p := pZ) (q := P),
      ← Ideal.inertiaDegIn_eq_inertiaDeg pZ P (L ≃ₐ[ℚ] L)]
  have hcard_P : Fintype.card (𝓞 L ⧸ P) = p.val ^ f := by
    rw [Module.card_eq_pow_finrank (K := ℤ ⧸ pZ) (V := 𝓞 L ⧸ P), hcard_pZ, hf_eq]
  have hf_pos : 0 < f := Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero (L ≃ₐ[ℚ] L))
  let fr : (𝓞 L ⧸ P) ≃ₐ[ℤ ⧸ pZ] (𝓞 L ⧸ P) :=
    FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ pZ) (𝓞 L ⧸ P)
  obtain ⟨⟨σ, hσstab⟩, hσfrob⟩ := Ideal.Quotient.stabilizerHom_surjective (L ≃ₐ[ℚ] L) pZ P fr
  have hσ_cong : ∀ x : 𝓞 L, σ • x - x ^ p.val ∈ P := by
    intro x
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
    have h1 := congrArg (fun φ : (𝓞 L ⧸ P) ≃ₐ[ℤ ⧸ pZ] (𝓞 L ⧸ P) => φ (Ideal.Quotient.mk P x)) hσfrob
    rw [Ideal.Quotient.stabilizerHom_apply] at h1
    change Ideal.Quotient.mk P (σ • x) = fr (Ideal.Quotient.mk P x) at h1
    rw [h1, ← hcard_pZ]
    rfl
  refine ⟨σ, hσ_cong, ?_⟩
  have hfr_pow : ∀ (m : ℕ) (y : 𝓞 L ⧸ P), (fr ^ m) y = y ^ (p.val ^ m) := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [pow_succ', AlgEquiv.mul_apply, ih]
      change (y ^ p.val ^ m) ^ Fintype.card (ℤ ⧸ pZ) = y ^ p.val ^ (m + 1)
      rw [hcard_pZ, ← pow_mul, ← pow_succ]
  have hpow_mem_iff : ∀ m : ℕ, σ ^ m ∈ P.inertia (L ≃ₐ[ℚ] L) ↔ fr ^ m = 1 := by
    intro m
    have hm_stab : σ ^ m ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) P :=
      Subgroup.pow_mem _ hσstab m
    have hhom : Ideal.Quotient.stabilizerHom P pZ (L ≃ₐ[ℚ] L) ⟨σ ^ m, hm_stab⟩ = fr ^ m := by
      have h1 : (⟨σ ^ m, hm_stab⟩ : MulAction.stabilizer (L ≃ₐ[ℚ] L) P) = ⟨σ, hσstab⟩ ^ m := by
        apply Subtype.ext; rfl
      rw [h1, map_pow, hσfrob]
    constructor
    · intro hin
      rw [← hhom]
      apply AlgEquiv.ext
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.stabilizerHom_apply]
      change Ideal.Quotient.mk P ((σ ^ m) • x) = Ideal.Quotient.mk P x
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hin x
    · intro hfr1 x
      change (σ ^ m) • x - x ∈ P
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      have h1 := congrArg (fun φ : (𝓞 L ⧸ P) ≃ₐ[ℤ ⧸ pZ] (𝓞 L ⧸ P) => φ (Ideal.Quotient.mk P x))
        (hhom.trans hfr1)
      rw [Ideal.Quotient.stabilizerHom_apply] at h1
      exact h1
  have hfr_f : fr ^ f = 1 := by
    apply AlgEquiv.ext
    intro y
    rw [hfr_pow, AlgEquiv.one_apply, ← hcard_P]
    exact FiniteField.pow_card y
  have hq_f : (QuotientGroup.mk σ : (L ≃ₐ[ℚ] L) ⧸ P.inertia (L ≃ₐ[ℚ] L)) ^ f = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact (hpow_mem_iff f).mpr hfr_f
  have hdvd : orderOf (QuotientGroup.mk σ : (L ≃ₐ[ℚ] L) ⧸ P.inertia (L ≃ₐ[ℚ] L)) ∣ f :=
    orderOf_dvd_of_pow_eq_one hq_f
  have hle : orderOf (QuotientGroup.mk σ : (L ≃ₐ[ℚ] L) ⧸ P.inertia (L ≃ₐ[ℚ] L)) ≤ f :=
    Nat.le_of_dvd hf_pos hdvd
  by_contra hne
  have hlt : orderOf (QuotientGroup.mk σ : (L ≃ₐ[ℚ] L) ⧸ P.inertia (L ≃ₐ[ℚ] L)) < f :=
    lt_of_le_of_ne hle hne
  let k := orderOf (QuotientGroup.mk σ : (L ≃ₐ[ℚ] L) ⧸ P.inertia (L ≃ₐ[ℚ] L))
  have hk_pos : 0 < k := orderOf_pos _
  have hfr_k : fr ^ k = 1 := by
    apply (hpow_mem_iff k).mp
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact pow_orderOf_eq_one _
  have hall_roots : ∀ y : 𝓞 L ⧸ P, y ^ (p.val ^ k) - y = 0 := fun y => by
    have h1 := congrArg (fun φ : (𝓞 L ⧸ P) ≃ₐ[ℤ ⧸ pZ] (𝓞 L ⧸ P) => φ y) hfr_k
    rw [hfr_pow, AlgEquiv.one_apply] at h1
    exact sub_eq_zero.mpr h1
  let poly : Polynomial (𝓞 L ⧸ P) := Polynomial.X ^ (p.val ^ k) - Polynomial.X
  have hdeg : poly.natDegree = p.val ^ k := by
    have hgt : 1 < p.val ^ k := one_lt_pow₀ p.prop.one_lt hk_pos.ne'
    dsimp only [poly]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow _
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hgt
  have hpoly0 : poly ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [hdeg, Polynomial.natDegree_zero] at this
    exact (pow_pos p.prop.pos k).ne' this
  have hsub : (Finset.univ : Finset (𝓞 L ⧸ P)).val ⊆ poly.roots := by
    intro y _
    rw [Polynomial.mem_roots hpoly0, Polynomial.IsRoot.def]
    simpa [poly] using hall_roots y
  have hcard_le : Fintype.card (𝓞 L ⧸ P) ≤ p.val ^ k := by
    have h1 := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ : Finset (𝓞 L ⧸ P)).nodup).mpr hsub)
    have h2 := Polynomial.card_roots' poly
    rw [hdeg] at h2
    exact le_trans h1 h2
  rw [hcard_P] at hcard_le
  have hpow_lt : p.val ^ k < p.val ^ f := Nat.pow_lt_pow_right p.prop.one_lt hlt
  omega

/-- Finite product of `LSeries` of arithmetic functions equals the `LSeries` of their Dirichlet
convolution product when each factor is `LSeriesSummable`. -/
private lemma LSeries_finset_prod
    {α : Type*} (S : Finset α) (f : α → ArithmeticFunction ℂ) (s : ℂ)
    (hsum : ∀ a ∈ S, LSeriesSummable (fun n => f a n) s) :
    LSeries (fun n => (∏ a ∈ S, f a) n) s = ∏ a ∈ S, LSeries (fun n => f a n) s := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    change LSeries (fun n => (1 : ArithmeticFunction ℂ) n) s = 1
    have h1 : LSeriesHasSum (fun n => (1 : ArithmeticFunction ℂ) n) s 1 := by
      have hterm : LSeries.term (fun n => (1 : ArithmeticFunction ℂ) n) s =
          fun n => if n = 1 then (1 : ℂ) else 0 := by
        ext n
        rcases eq_or_ne n 0 with rfl | hn0
        · simp [LSeries.term]
        · rcases eq_or_ne n 1 with rfl | hn1
          · simp [LSeries.term]
          · simp [LSeries.term, hn0, hn1]
      rw [LSeriesHasSum, hterm]
      exact hasSum_ite_eq 1 (1 : ℂ)
    exact h1.LSeries_eq
  | insert a T haT ih =>
    have hsumT : ∀ b ∈ T, LSeriesSummable (fun n => f b n) s :=
      fun b hb => hsum b (Finset.mem_insert_of_mem hb)
    have hsum_prod : ∀ U : Finset α, (∀ b ∈ U, LSeriesSummable (fun n => f b n) s) →
        LSeriesSummable (fun n => (∏ b ∈ U, f b) n) s := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.prod_empty]
        have hterm : LSeries.term (fun n => (1 : ArithmeticFunction ℂ) n) s =
            fun n => if n = 1 then (1 : ℂ) else 0 := by
          ext n
          rcases eq_or_ne n 0 with rfl | hn0
          · simp [LSeries.term]
          · rcases eq_or_ne n 1 with rfl | hn1
            · simp [LSeries.term]
            · simp [LSeries.term, hn0, hn1]
        rw [LSeriesSummable, hterm]
        exact (hasSum_ite_eq 1 (1 : ℂ)).summable
      | insert b U hbU ihU =>
        intro hU
        rw [Finset.prod_insert hbU]
        exact ArithmeticFunction.LSeriesSummable_mul
          (hU b (Finset.mem_insert_self b U))
          (ihU (fun c hc => hU c (Finset.mem_insert_of_mem hc)))
    rw [Finset.prod_insert haT, Finset.prod_insert haT,
      ArithmeticFunction.LSeries_mul' (hsum a (Finset.mem_insert_self a T)) (hsum_prod T hsumT),
      ih hsumT]

private lemma LFunction_eq_riemannZeta_of_level_one {N : ℕ} [NeZero N] (hN : N = 1)
    (ψ : DirichletCharacter ℂ N) (s : ℂ) :
    DirichletCharacter.LFunction ψ s = riemannZeta s := by
  subst hN
  rw [DirichletCharacter.LFunction_modOne_eq]

/-- Dedekind's Abelian Zeta Factorization Theorem: for any finite abelian Galois number field `L/ℚ`,
there exists a finite family of nontrivial Dirichlet characters `ψ a` (`a ∈ T`) such that for all
`s : ℂ` with `1 < s.re`,
`NumberField.dedekindZeta L s = riemannZeta s * ∏ a ∈ T, DirichletCharacter.LFunction (ψ a) s`. -/
private lemma dedekindZeta_abelian_factorization
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hab : ∀ σ τ : L ≃ₐ[ℚ] L, σ * τ = τ * σ) :
    ∃ (ι : Type) (_ : Fintype ι) (a0 : ι) (d : ι → ℕ) (_ : ∀ a, NeZero (d a))
      (ψ : ∀ a, DirichletCharacter ℂ (d a)),
      (∀ a, a ≠ a0 → ψ a ≠ 1) ∧
      ∀ s : ℂ, 1 < s.re →
        NumberField.dedekindZeta L s =
          riemannZeta s * ∏ a ∈ Finset.univ.erase a0, DirichletCharacter.LFunction (ψ a) s := by
  let _ : CommGroup (L ≃ₐ[ℚ] L) := { (inferInstance : Group (L ≃ₐ[ℚ] L)) with mul_comm := hab }
  obtain ⟨ι, _, _, χ, hχ0, hχadd, hχinj0, horth⟩ := finite_abelian_char_group (L ≃ₐ[ℚ] L)
  -- Assign primitive Dirichlet character (d a, ψ a) to every a : ι (with d 0 = 1, ψ 0 = 1)
  have hex : ∀ a : ι, ∃ (d : ℕ) (_ : NeZero d) (ψ₀ : DirichletCharacter ℂ d),
      (a = 0 → d = 1) ∧ (a ≠ 0 → ψ₀ ≠ 1) ∧
      ∀ (p : Nat.Primes) (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p.val : ℤ)})],
        (P.inertia (L ≃ₐ[ℚ] L) ≤ (χ a).ker →
          ∀ σ : L ≃ₐ[ℚ] L, (∀ x : 𝓞 L, σ • x - x ^ p.val ∈ P) → χ a σ = ψ₀ p.val) ∧
        (¬ (P.inertia (L ≃ₐ[ℚ] L) ≤ (χ a).ker) → ψ₀ p.val = 0) := by
    intro a
    by_cases ha0 : a = 0
    · subst ha0
      refine ⟨1, inferInstance, 1, fun _ => rfl, fun h => absurd rfl h, ?_⟩
      intro p P _ _
      refine ⟨fun _ σ _ => ?_, fun hnot => ?_⟩
      · rw [hχ0]; simp [MulChar.one_apply, Subsingleton.elim (p.val : ZMod 1) 1]
      · exfalso; apply hnot; intro τ _; rw [hχ0]; rfl
    · have hχne : χ a ≠ 1 := fun h => ha0 (hχinj0 a h)
      obtain ⟨d, hd, ψ₀, hψ₀_ne, hlocal⟩ := chi_to_primitive_dirichlet_rat L hab (χ a) hχne
      refine ⟨d, hd, ψ₀, fun h => absurd h ha0, fun _ => hψ₀_ne, ?_⟩
      intro p P _ _
      exact ⟨(hlocal p P).2.1, (hlocal p P).2.2⟩
  let d : ι → ℕ := fun a => Classical.choose (hex a)
  have hd : ∀ a : ι, NeZero (d a) := fun a => Classical.choose (Classical.choose_spec (hex a))
  let ψ : ∀ a : ι, DirichletCharacter ℂ (d a) := fun a =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hex a)))
  have hspec : ∀ a : ι, (a = 0 → d a = 1) ∧ (a ≠ 0 → ψ a ≠ 1) ∧
      ∀ (p : Nat.Primes) (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p.val : ℤ)})],
        (P.inertia (L ≃ₐ[ℚ] L) ≤ (χ a).ker →
          ∀ σ : L ≃ₐ[ℚ] L, (∀ x : 𝓞 L, σ • x - x ^ p.val ∈ P) → χ a σ = ψ a p.val) ∧
        (¬ (P.inertia (L ≃ₐ[ℚ] L) ≤ (χ a).ker) → ψ a p.val = 0) :=
    fun a => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex a)))
  -- Arithmetic functions f_a(n) = (if n = 0 then 0 else ψ a n)
  let fa : ι → ArithmeticFunction ℂ := fun a =>
    { toFun := fun n => if n = 0 then 0 else ψ a n
      map_zero' := rfl }
  have hfa_mult : ∀ a : ι, (fa a).IsMultiplicative := by
    intro a
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨by simp [fa], ?_⟩
    intro m n hm hn _
    simp [fa, mul_ne_zero hm hn, hm, hn, map_mul]
  have hprod_mult : (∏ a : ι, fa a).IsMultiplicative := by
    have hstep : ∀ S : Finset ι, (∏ a ∈ S, fa a).IsMultiplicative := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [ArithmeticFunction.isMultiplicative_one]
      | insert a T haT ih =>
        rw [Finset.prod_insert haT]
        exact (hfa_mult a).mul ih
    exact hstep Finset.univ
  -- Prove idealNormArith L = ∏ a : ι, fa a by comparing Bell series at every prime p!
  have harith_eq : idealNormArith L = ∏ a : ι, fa a := by
    apply arith_eq_of_isMultiplicative_prime_pow _ _ (idealNormArith_isMultiplicative L) hprod_mult
    intro p hp
    let pn : Nat.Primes := ⟨p, hp⟩
    let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
    have : Fact p.Prime := ⟨hp⟩
    have : pZ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp hp).irreducible
    have : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) :=
      IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
    obtain ⟨P, hPmax, hPover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) pZ
    have : P.IsMaximal := hPmax
    have : P.LiesOver pZ := hPover
    obtain ⟨σP, hσP_frob, hσP_ord⟩ := exists_frob_with_order L hab pn P
    let Ip : Subgroup (L ≃ₐ[ℚ] L) := P.inertia (L ≃ₐ[ℚ] L)
    let f : ℕ := pZ.inertiaDegIn (𝓞 L)
    let g : ℕ := (pZ.primesOver (𝓞 L)).ncard
    have hf_pos : 0 < f := Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero (L ≃ₐ[ℚ] L))
    have hcard_ip : Nat.card Ip = pZ.ramificationIdxIn (𝓞 L) := by
      have : Finite (ℤ ⧸ pZ) := Ring.HasFiniteQuotients.finiteQuotient (span_prime_ne_bot_int pn)
      let _ : Field (ℤ ⧸ pZ) := Ideal.Quotient.field pZ
      exact Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[ℚ] L) pZ P
    have hfq : g * (Nat.card Ip * orderOf (QuotientGroup.mk σP : (L ≃ₐ[ℚ] L) ⧸ Ip)) =
        Fintype.card (L ≃ₐ[ℚ] L) := by
      rw [hσP_ord, hcard_ip, ← Nat.card_eq_fintype_card]
      exact Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn pZ (𝓞 L) (L ≃ₐ[ℚ] L)
    -- Step A: (1 - X^f)^g = ∏ a : ι, (1 - C (ψ a p) * X)
    have hpoly_eq : (∏ a : ι, (1 - PowerSeries.C (ψ a p) * PowerSeries.X)) =
        (1 - PowerSeries.X ^ f) ^ g := by
      have hsplit : (∏ a : ι, (1 - PowerSeries.C (ψ a p) * PowerSeries.X)) =
          ∏ a ∈ Finset.univ.filter (fun a : ι => Ip ≤ (χ a).ker),
            (1 - PowerSeries.C (χ a σP) * PowerSeries.X) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : ι => Ip ≤ (χ a).ker)]
        have hnot : ∏ a ∈ Finset.univ.filter (fun a : ι => ¬ Ip ≤ (χ a).ker),
            (1 - PowerSeries.C (ψ a p) * PowerSeries.X) = 1 := by
          refine Finset.prod_eq_one fun a ha => ?_
          have h0 : ψ a p = 0 := (hspec a).2.2 pn P |>.2 (Finset.mem_filter.mp ha).2
          rw [h0, map_zero, zero_mul, sub_zero]
        rw [hnot, mul_one]
        refine Finset.prod_congr rfl fun a ha => ?_
        have heq : χ a σP = ψ a p := (hspec a).2.2 pn P |>.1 (Finset.mem_filter.mp ha).2 σP hσP_frob
        rw [heq]
      rw [hsplit]
      have hchar := char_subgroup_poly_identity (L ≃ₐ[ℚ] L) ι χ hχ0 hχadd horth Ip σP g hfq
      rwa [hσP_ord] at hchar
    -- Step B: (∏ a, (1 - C (ψ a p) * X)) * bellSeries p (∏ a, fa a) = 1
    have hbell_fa : ∀ a : ι, bellSeries p hp (fa a) = PowerSeries.mk (fun k => (ψ a p) ^ k) := by
      intro a
      ext k
      rw [bellSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk]
      change (if p ^ k = 0 then 0 else ψ a ((p ^ k : ℕ) : ZMod (d a))) = (ψ a p) ^ k
      rw [if_neg (pow_ne_zero k hp.ne_zero), Nat.cast_pow, map_pow]
    have hinv_rhs : ((1 - PowerSeries.X ^ f) ^ g) * bellSeries p hp (∏ a : ι, fa a) = 1 := by
      rw [← hpoly_eq, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun a _ => ?_
      rw [hbell_fa a]
      exact geom_powerSeries_mul (ψ a p)
    -- Step C: (1 - X^f)^g * bellSeries p (idealNormArith L) = 1
    have hinv_lhs : ((1 - PowerSeries.X ^ f) ^ g) * bellSeries p hp (idealNormArith L) = 1 := by
      rw [idealNormArith_bellSeries_prime L pn, ← mul_pow, stride_powerSeries_mul f hf_pos, one_pow]
    -- Step D: Cancel (1 - X^f)^g to equate Bell series and extract coeff k
    have hbell_eq : bellSeries p hp (idealNormArith L) = bellSeries p hp (∏ a : ι, fa a) := by
      calc bellSeries p hp (idealNormArith L)
          = 1 * bellSeries p hp (idealNormArith L) := (one_mul _).symm
        _ = (((1 - PowerSeries.X ^ f) ^ g) * bellSeries p hp (∏ a : ι, fa a)) *
              bellSeries p hp (idealNormArith L) := by rw [hinv_rhs]
        _ = (((1 - PowerSeries.X ^ f) ^ g) * bellSeries p hp (idealNormArith L)) *
              bellSeries p hp (∏ a : ι, fa a) := by ring
        _ = 1 * bellSeries p hp (∏ a : ι, fa a) := by rw [hinv_lhs]
        _ = bellSeries p hp (∏ a : ι, fa a) := one_mul _
    intro k
    have hcoeff := congrArg (PowerSeries.coeff k) hbell_eq
    change (PowerSeries.coeff k) (PowerSeries.mk fun m => (idealNormArith L) (p ^ m)) =
      (PowerSeries.coeff k) (PowerSeries.mk fun m => (∏ a : ι, fa a) (p ^ m)) at hcoeff
    rwa [PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hcoeff
  refine ⟨ι, inferInstance, 0, d, hd, ψ, fun a ha => (hspec a).2.1 ha, ?_⟩
  intro s hs
  -- Each fa a is LSeriesSummable for 1 < s.re and has LSeries = (ψ a).LFunction s
  have hfa_LSeries : ∀ a : ι, LSeries (fun n => fa a n) s = DirichletCharacter.LFunction (ψ a) s := by
    intro a
    rw [DirichletCharacter.LFunction_eq_LSeries (ψ a) hs]
    exact LSeries_congr (fun {n} hn => by simp [fa, hn]) s
  have hfa_summable : ∀ a : ι, LSeriesSummable (fun n => fa a n) s := by
    intro a
    have hnorm : ∀ n : ℕ, ‖fa a n‖ ≤ 1 := by
      intro n
      change ‖if n = 0 then 0 else ψ a n‖ ≤ 1
      split_ifs
      · simp
      · by_cases hu : IsUnit (n : ZMod (d a))
        · obtain ⟨u, hu'⟩ := hu
          have hpow : (ψ a (u : ZMod (d a))) ^ Fintype.card (ZMod (d a))ˣ = 1 := by
            rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
          have hn1 : ‖ψ a (u : ZMod (d a))‖ ^ Fintype.card (ZMod (d a))ˣ = 1 := by
            rw [← norm_pow, hpow, norm_one]
          have hpos : 0 < Fintype.card (ZMod (d a))ˣ := Fintype.card_pos
          have hle1 : ‖ψ a (u : ZMod (d a))‖ ≤ 1 := by
            by_contra hgt
            push Not at hgt
            have h1 := pow_lt_pow_left₀ hgt zero_le_one hpos.ne'
            rw [one_pow] at h1
            linarith
          rw [← hu']
          exact hle1
        · rw [MulChar.map_nonunit _ hu, norm_zero]; norm_num
    exact LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => hnorm n) hs
  have hzeta_eq : NumberField.dedekindZeta L s = LSeries (fun n => (idealNormArith L) n) s := by
    unfold NumberField.dedekindZeta
    exact LSeries_congr (fun {n} hn => by simp [idealNormArith, hn]) s
  rw [hzeta_eq, harith_eq, LSeries_finset_prod Finset.univ fa s (fun a _ => hfa_summable a)]
  simp_rw [hfa_LSeries]
  rw [← Finset.mul_prod_erase Finset.univ (fun a => DirichletCharacter.LFunction (ψ a) s) (Finset.mem_univ 0)]
  congr 1
  exact LFunction_eq_riemannZeta_of_level_one ((hspec 0).1 rfl) (ψ 0) s

end DedekindZetaFactorization

/-- Classical Riemann Hypothesis for the Riemann zeta function. -/
def H1 : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2

/-- Generalized Riemann Hypothesis for all nontrivial Dirichlet L-functions. -/
def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Extended Riemann Hypothesis for non-abelian Galois number fields of degree greater than 2. -/
def H3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], 2 < Module.finrank ℚ L →
    (∃ σ τ : L ≃ₐ[ℚ] L, σ * τ ≠ τ * σ) →
    (∃ Z_L : ℂ → ℂ, ERH.IsDedekindZeta L Z_L) ∧ ERH.ExtendedRiemannHypothesis L

theorem main : H1 → H2 → H3 → OMA.R_ERH_extended_riemann_hypothesis_R5_H2_R1.H2 := by
  intro hRH hGRH hNonAb L _ _ _ hdeg
  by_cases hab : ∀ σ τ : L ≃ₐ[ℚ] L, σ * τ = τ * σ
  · obtain ⟨ι, _, a0, d, hd, ψ, hψne, hfac⟩ := dedekindZeta_abelian_factorization L hab
    let Z_L : ℂ → ℂ := fun s =>
      riemannZeta s * ∏ a ∈ Finset.univ.erase a0, DirichletCharacter.LFunction (ψ a) s
    have hprod_diff : Differentiable ℂ
        (fun s : ℂ => ∏ a ∈ Finset.univ.erase a0, DirichletCharacter.LFunction (ψ a) s) := by
      have hstep : ∀ S : Finset ι, (∀ a ∈ S, a ≠ a0) →
          Differentiable ℂ (fun s : ℂ => ∏ a ∈ S, DirichletCharacter.LFunction (ψ a) s) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp [differentiable_const]
        | insert a T haT ih =>
          intro hT s
          have h1 : DifferentiableAt ℂ (DirichletCharacter.LFunction (ψ a)) s :=
            DirichletCharacter.differentiable_LFunction (hψne a (hT a (Finset.mem_insert_self a T))) s
          have h2 := ih (fun b hb => hT b (Finset.mem_insert_of_mem hb)) s
          have hfun : (fun z : ℂ => ∏ b ∈ insert a T, DirichletCharacter.LFunction (ψ b) z) =
              (fun z : ℂ => DirichletCharacter.LFunction (ψ a) z) *
                (fun z : ℂ => ∏ b ∈ T, DirichletCharacter.LFunction (ψ b) z) := by
            ext z; exact Finset.prod_insert haT
          rw [hfun]
          exact h1.mul h2
      exact hstep (Finset.univ.erase a0) (fun a ha => (Finset.mem_erase.mp ha).1)
    have hZL : ERH.IsDedekindZeta L Z_L := by
      refine ⟨?_, fun s hs => (hfac s hs).symm⟩
      intro s hs
      have h1 : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs
      exact (h1.mul (hprod_diff s)).differentiableWithinAt
    refine ⟨⟨Z_L, hZL⟩, ?_⟩
    intro Z hZ s hs0 hs1 hZs
    have hs_ne1 : s ≠ 1 := by
      intro h1
      rw [h1, Complex.one_re] at hs1
      linarith
    have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank
        (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (1 : ℂ)).isPreconnected
    have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
    have han₁ : AnalyticOnNhd ℂ Z ({1}ᶜ : Set ℂ) := hZ.1.analyticOnNhd isOpen_compl_singleton
    have han₂ : AnalyticOnNhd ℂ Z_L ({1}ᶜ : Set ℂ) := hZL.1.analyticOnNhd isOpen_compl_singleton
    have hev : Z =ᶠ[nhds (2 : ℂ)] Z_L := by
      refine Filter.eventually_of_mem ?_ (fun t (ht : 1 < t.re) => ?_)
      · exact (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
          (by norm_num : (1 : ℝ) < (2 : ℂ).re)
      · rw [hZ.2 t ht, hZL.2 t ht]
    have hZeq : Z s = Z_L s := han₁.eqOn_of_preconnected_of_eventuallyEq han₂ hpc h2 hev hs_ne1
    rw [hZeq] at hZs
    rcases mul_eq_zero.mp hZs with hrz | hprod0
    · exact hRH s hs0 hs1 hrz
    · rw [Finset.prod_eq_zero_iff] at hprod0
      obtain ⟨a, ha_mem, ha0_zero⟩ := hprod0
      have ha_ne : a ≠ a0 := (Finset.mem_erase.mp ha_mem).1
      exact hGRH (d a) (ψ a) (hψne a ha_ne) s hs0 hs1 ha0_zero
  · rw [not_forall] at hab
    obtain ⟨σ, hσ⟩ := hab
    rw [not_forall] at hσ
    exact hNonAb L hdeg ⟨σ, hσ⟩

end OMA.R_ERH_extended_riemann_hypothesis_R5_H2_R1_H2_R1

