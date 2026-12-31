-- Author: Xavier Butler (with AI research assistance).
import OMAReductions.R_wp_brumer_stark_conjecture_R1_H2_R1
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.ExistsRamified
import Mathlib.NumberTheory.RamificationInertia.HilbertTheory
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Flat.TorsionFree

namespace OMA.R_wp_brumer_stark_conjecture_R1_H2_R1_H1_R1

open NumberField IsDedekindDomain IntermediateField Classical OMA.S_wp_brumer_stark_conjecture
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
      (q - 1) * (t + 1) := by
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
  have hv_EQ_ge : (q ^ 2 - 1) * (t + 1) + (q - 1) ≤
      (UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 E))).count P :=
    diff_count_lower_bound_of_jump E q hq hdim P he π hπ_mem hπ_not2 t H hGt_mem hH_iff hH_card
  rw [hv_tower, hv_EKg, hv_Kg] at hv_EQ_ge
  have hq2_sub : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    have : (q - 1) * (q + 1) + 1 = q ^ 2 := by
      zify [show 1 ≤ q by omega]; ring
    omega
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

section RatArtinReciprocity

private lemma isScalarTower_rat (k K : Type) [Field k] [Field K]
    [NumberField k] [NumberField K] [Algebra k K] : IsScalarTower ℚ k K :=
  IsScalarTower.of_algebraMap_eq fun q => by
    have h1 : algebraMap ℚ k q = (q : k) := rfl
    have h2 : algebraMap ℚ K q = (q : K) := rfl
    rw [h1, h2, map_ratCast]

private lemma algebraMap_rat_surjective_of_finrank_eq_one (k : Type) [Field k] [NumberField k]
    (hdim : Module.finrank ℚ k = 1) : Function.Surjective (algebraMap ℚ k) := by
  have hinj : Function.Injective (Algebra.linearMap ℚ k) := (algebraMap ℚ k).injective
  have hfin : Module.finrank ℚ ℚ = Module.finrank ℚ k := by rw [Module.finrank_self, hdim]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj

private noncomputable def ratRingEquiv (k : Type) [Field k] [NumberField k]
    (hdim : Module.finrank ℚ k = 1) : ℚ ≃+* k :=
  RingEquiv.ofBijective (algebraMap ℚ k)
    ⟨(algebraMap ℚ k).injective, algebraMap_rat_surjective_of_finrank_eq_one k hdim⟩

private lemma int_algebraMap_ringOfIntegers_surjective (k : Type) [Field k] [NumberField k]
    (hdim : Module.finrank ℚ k = 1) : Function.Surjective (algebraMap ℤ (𝓞 k)) := by
  intro x
  obtain ⟨q, hq⟩ := algebraMap_rat_surjective_of_finrank_eq_one k hdim (x : k)
  have hint : IsIntegral ℤ q := by
    have hx : IsIntegral ℤ (x : k) := x.2
    rw [← hq] at hx
    exact (isIntegral_algebraMap_iff (algebraMap ℚ k).injective).mp hx
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨n, Subtype.ext ?_⟩
  change algebraMap ℤ k n = (x : k)
  rw [← hq, ← hn]
  simp

private noncomputable def intEquivRingOfIntegers (k : Type) [Field k] [NumberField k]
    (hdim : Module.finrank ℚ k = 1) : ℤ ≃+* 𝓞 k :=
  RingEquiv.ofBijective (algebraMap ℤ (𝓞 k))
    ⟨RingHom.injective_int _, int_algebraMap_ringOfIntegers_surjective k hdim⟩

private lemma span_prime_ne_bot_int (p : Nat.Primes) :
    Ideal.span {(p.val : ℤ)} ≠ ⊥ := by
  rw [ne_eq, Ideal.span_singleton_eq_bot]
  exact Int.natCast_ne_zero.mpr p.prop.ne_zero

private noncomputable def galRatEquivGalK (k K : Type) [Field k] [Field K]
    [NumberField k] [NumberField K] [Algebra k K]
    (hdim : Module.finrank ℚ k = 1) : (K ≃ₐ[ℚ] K) ≃* (K ≃ₐ[k] K) :=
  let _ : IsScalarTower ℚ k K := isScalarTower_rat k K
  { toFun := fun σ =>
      { σ.toRingEquiv with
        commutes' := fun x => by
          obtain ⟨q, rfl⟩ := algebraMap_rat_surjective_of_finrank_eq_one k hdim x
          change σ (algebraMap k K (algebraMap ℚ k q)) = algebraMap k K (algebraMap ℚ k q)
          rw [← IsScalarTower.algebraMap_apply ℚ k K]
          exact σ.commutes q }
    invFun := fun σ =>
      { σ.toRingEquiv with
        commutes' := fun q => by
          change σ (algebraMap ℚ K q) = algebraMap ℚ K q
          rw [IsScalarTower.algebraMap_apply ℚ k K]
          exact σ.commutes (algebraMap ℚ k q) }
    left_inv := fun _ => by ext x; rfl
    right_inv := fun _ => by ext x; rfl
    map_mul' := fun _ _ => by ext x; rfl }

private lemma isGalois_rat_of_finrank_eq_one (k K : Type) [Field k] [Field K]
    [NumberField k] [NumberField K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (hdim : Module.finrank ℚ k = 1) : IsGalois ℚ K := by
  have : IsScalarTower ℚ k K := isScalarTower_rat k K
  have hnorm : Normal ℚ K := by
    have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
    refine ⟨fun x => ?_⟩
    have hsplitK : ((minpoly k x).map (algebraMap k K)).Splits :=
      Normal.splits (F := k) (K := K) inferInstance x
    let ek : ℚ ≃+* k := ratRingEquiv k hdim
    have hirr : Irreducible ((minpoly ℚ x).map (algebraMap ℚ k)) := by
      have hmin_irr : Irreducible (minpoly ℚ x) := minpoly.irreducible (Algebra.IsIntegral.isIntegral x)
      refine ⟨fun hu => hmin_irr.not_isUnit ?_, fun a b hab => ?_⟩
      · have h1 := hu.map (Polynomial.mapRingHom ek.symm.toRingHom)
        have hcomp : Polynomial.map ek.symm.toRingHom ((minpoly ℚ x).map (algebraMap ℚ k)) = minpoly ℚ x := by
          rw [Polynomial.map_map]
          have : ek.symm.toRingHom.comp (algebraMap ℚ k) = RingHom.id ℚ := RingHom.ext fun q => ek.symm_apply_apply q
          rw [this, Polynomial.map_id]
        rwa [← hcomp]
      · have hback : minpoly ℚ x = a.map ek.symm.toRingHom * b.map ek.symm.toRingHom := by
          have h1 := congrArg (Polynomial.map ek.symm.toRingHom) hab
          rw [Polynomial.map_map, Polynomial.map_mul] at h1
          have : ek.symm.toRingHom.comp (algebraMap ℚ k) = RingHom.id ℚ := RingHom.ext fun q => ek.symm_apply_apply q
          rwa [this, Polynomial.map_id] at h1
        rcases hmin_irr.isUnit_or_isUnit hback with ha | hb
        · left
          have h1 := ha.map (Polynomial.mapRingHom (algebraMap ℚ k))
          have : (a.map ek.symm.toRingHom).map (algebraMap ℚ k) = a := by
            rw [Polynomial.map_map]
            have : (algebraMap ℚ k).comp ek.symm.toRingHom = RingHom.id k := RingHom.ext fun y => ek.apply_symm_apply y
            rw [this, Polynomial.map_id]
          rwa [← this]
        · right
          have h1 := hb.map (Polynomial.mapRingHom (algebraMap ℚ k))
          have : (b.map ek.symm.toRingHom).map (algebraMap ℚ k) = b := by
            rw [Polynomial.map_map]
            have : (algebraMap ℚ k).comp ek.symm.toRingHom = RingHom.id k := RingHom.ext fun y => ek.apply_symm_apply y
            rw [this, Polynomial.map_id]
          rwa [← this]
    have haeval : Polynomial.aeval x ((minpoly ℚ x).map (algebraMap ℚ k)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap]
      exact minpoly.aeval ℚ x
    have hmon : ((minpoly ℚ x).map (algebraMap ℚ k)).Monic :=
      (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _
    have hmin : minpoly k x = (minpoly ℚ x).map (algebraMap ℚ k) :=
      (minpoly.eq_of_irreducible_of_monic hirr haeval hmon).symm
    have heq : Polynomial.map (algebraMap ℚ K) (minpoly ℚ x) =
        Polynomial.map (algebraMap k K) (minpoly k x) := by
      rw [hmin, Polynomial.map_map]
      congr 1
      ext q
      exact IsScalarTower.algebraMap_apply ℚ k K q
    rw [heq]
    exact hsplitK
  exact { to_isSeparable := inferInstance, to_normal := hnorm }

/-- Bijection `ℕ ≃ Ideal (𝓞 k)` sending `m` to `(m)` when `[k : ℚ] = 1`. -/
private noncomputable def natToIdeal (k : Type) [Field k] [NumberField k]
    (hdim : Module.finrank ℚ k = 1) (m : ℕ) : Ideal (𝓞 k) :=
  Ideal.map (intEquivRingOfIntegers k hdim).toRingHom (Ideal.span {(m : ℤ)})

private lemma absNorm_natToIdeal (k : Type) [Field k] [NumberField k]
    (hdim : Module.finrank ℚ k = 1) (m : ℕ) :
    Ideal.absNorm (natToIdeal k hdim m) = m := by
  rw [Ideal.absNorm_apply]
  let eQ : (ℤ ⧸ Ideal.span {(m : ℤ)}) ≃+* (𝓞 k ⧸ natToIdeal k hdim m) :=
    Ideal.quotientEquiv (Ideal.span {(m : ℤ)}) (natToIdeal k hdim m)
      (intEquivRingOfIntegers k hdim) rfl
  change Nat.card (𝓞 k ⧸ natToIdeal k hdim m) = m
  rw [← Nat.card_congr eQ.toEquiv]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Ideal.span_singleton_zero]
    have : Infinite (ℤ ⧸ (⊥ : Ideal ℤ)) :=
      Infinite.of_injective (Ideal.Quotient.mk ⊥) fun a b h =>
        sub_eq_zero.mp (Ideal.Quotient.eq.mp h)
    exact Nat.card_eq_zero_of_infinite
  · exact Int.card_ideal_quot m

private lemma natToIdeal_absNorm (k : Type) [Field k] [NumberField k]
    (hdim : Module.finrank ℚ k = 1) (I : Ideal (𝓞 k)) :
    natToIdeal k hdim (Ideal.absNorm I) = I := by
  let eO := intEquivRingOfIntegers k hdim
  let J : Ideal ℤ := I.comap eO.toRingHom
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal J
  have hspan : Ideal.span {(a.natAbs : ℤ)} = J := by
    rw [ha]
    exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs a).symm
  have hIeq : natToIdeal k hdim a.natAbs = I := by
    change Ideal.map eO.toRingHom (Ideal.span {(a.natAbs : ℤ)}) = I
    rw [hspan]
    exact Ideal.map_comap_of_surjective eO.toRingHom eO.surjective I
  rw [← hIeq, absNorm_natToIdeal k hdim a.natAbs]

private noncomputable def natEquivIdeal (k : Type) [Field k] [NumberField k]
    (hdim : Module.finrank ℚ k = 1) : ℕ ≃ Ideal (𝓞 k) :=
  { toFun := natToIdeal k hdim
    invFun := Ideal.absNorm
    left_inv := absNorm_natToIdeal k hdim
    right_inv := natToIdeal_absNorm k hdim }

private lemma natToIdeal_ne_bot_iff (k : Type) [Field k] [NumberField k]
    (hdim : Module.finrank ℚ k = 1) (m : ℕ) :
    natToIdeal k hdim m ≠ ⊥ ↔ m ≠ 0 := by
  constructor
  · intro h h0
    subst h0
    apply h
    simp [natToIdeal]
  · intro hm hbot
    have h := absNorm_natToIdeal k hdim m
    rw [hbot, Ideal.absNorm_bot] at h
    exact hm h.symm

private lemma natToIdeal_le_iff_dvd (k : Type) [Field k] [NumberField k]
    (hdim : Module.finrank ℚ k = 1) (m n : ℕ) :
    natToIdeal k hdim m ≤ natToIdeal k hdim n ↔ n ∣ m := by
  let eO := intEquivRingOfIntegers k hdim
  constructor
  · intro hle
    have hmem : eO (m : ℤ) ∈ natToIdeal k hdim n :=
      hle (Ideal.mem_map_of_mem eO.toRingHom (Ideal.subset_span rfl))
    have hcomap : (m : ℤ) ∈ (natToIdeal k hdim n).comap eO.toRingHom := hmem
    change (m : ℤ) ∈ Ideal.comap eO.toRingHom (Ideal.map eO.toRingHom (Ideal.span {(n : ℤ)})) at hcomap
    rw [Ideal.comap_map_of_bijective eO.toRingHom eO.bijective, Ideal.mem_span_singleton] at hcomap
    exact Int.ofNat_dvd.mp hcomap
  · intro hdvd
    have hspan : Ideal.span {(m : ℤ)} ≤ Ideal.span {(n : ℤ)} := by
      rw [Ideal.span_singleton_le_span_singleton]
      exact Int.ofNat_dvd.mpr hdvd
    exact Ideal.map_mono hspan

private lemma absNorm_prime_of_isPrime (k : Type) [Field k] [NumberField k]
    (hdim : Module.finrank ℚ k = 1) (p : Ideal (𝓞 k)) (hp : p.IsPrime) (hp0 : p ≠ ⊥) :
    (Ideal.absNorm p).Prime := by
  let eO := intEquivRingOfIntegers k hdim
  have hpeq : natToIdeal k hdim (Ideal.absNorm p) = p := natToIdeal_absNorm k hdim p
  have hcomap : p.comap eO.toRingHom = Ideal.span {((Ideal.absNorm p : ℕ) : ℤ)} := by
    conv_lhs => rw [← hpeq]
    exact Ideal.comap_map_of_bijective eO.toRingHom eO.bijective
  have hIp : (Ideal.span {((Ideal.absNorm p : ℕ) : ℤ)}).IsPrime := by
    rw [← hcomap]; exact Ideal.comap_isPrime eO.toRingHom p
  have hne0 : ((Ideal.absNorm p : ℕ) : ℤ) ≠ 0 := by
    intro h0
    have h0' : Ideal.absNorm p = 0 := Int.ofNat_eq_zero.mp h0
    rw [h0'] at hpeq
    exact hp0 (by rw [← hpeq]; simp [natToIdeal])
  exact Int.prime_iff_natAbs_prime.mp ((Ideal.span_singleton_prime hne0).mp hIp)

/-- For an abelian Galois extension `K/k` and any nonzero prime `p` of `𝓞 k`, a global Frobenius
element `IsFrobAt k K σ p` exists, hence `frob k K p` satisfies `IsFrobAt`. -/
private lemma exists_isFrobAt_of_abelian (k K : Type) [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] [IsGalois k K]
    (hab : ∀ σ τ : K ≃ₐ[k] K, σ * τ = τ * σ)
    (p : Ideal (𝓞 k)) (hp : p.IsPrime) (hp0 : p ≠ ⊥) :
    ∃ σ : K ≃ₐ[k] K, IsFrobAt k K σ p := by
  have : p.IsMaximal := Ideal.IsPrime.isMaximal hp hp0
  obtain ⟨⟨P₀, hP₀p, hP₀l⟩⟩ := (inferInstance : Nonempty (p.primesOver (𝓞 K)))
  have : P₀.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P₀ p
  have : IsGaloisGroup (K ≃ₐ[k] K) (𝓞 k) (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing (K ≃ₐ[k] K) (𝓞 k) (𝓞 K) k K
  have : Finite (𝓞 k ⧸ p) := Ring.HasFiniteQuotients.finiteQuotient hp0
  have hP₀ne : P₀ ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P₀
  have : Finite (𝓞 K ⧸ P₀) := Ring.HasFiniteQuotients.finiteQuotient hP₀ne
  let _ : Fintype (𝓞 k ⧸ p) := Fintype.ofFinite _
  let _ : Fintype (𝓞 K ⧸ P₀) := Fintype.ofFinite _
  let _ : Field (𝓞 k ⧸ p) := Ideal.Quotient.field p
  let _ : Field (𝓞 K ⧸ P₀) := Ideal.Quotient.field P₀
  have hcard : Fintype.card (𝓞 k ⧸ p) = Ideal.absNorm p := by
    rw [Ideal.absNorm_apply]; exact (Nat.card_eq_fintype_card).symm
  let fr : (𝓞 K ⧸ P₀) ≃ₐ[𝓞 k ⧸ p] (𝓞 K ⧸ P₀) :=
    FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 k ⧸ p) (𝓞 K ⧸ P₀)
  obtain ⟨⟨σ, _⟩, hσfrob⟩ := Ideal.Quotient.stabilizerHom_surjective (K ≃ₐ[k] K) p P₀ fr
  have hσP₀ : ∀ x : 𝓞 K, res k K σ x - x ^ Ideal.absNorm p ∈ P₀ := by
    intro x
    have hqeq : Ideal.Quotient.mk P₀ (σ • x) = (Ideal.Quotient.mk P₀ x) ^ Ideal.absNorm p := by
      have h1 := congrArg (fun f : (𝓞 K ⧸ P₀) ≃ₐ[𝓞 k ⧸ p] (𝓞 K ⧸ P₀) =>
        f (Ideal.Quotient.mk P₀ x)) hσfrob
      rw [Ideal.Quotient.stabilizerHom_apply] at h1
      change Ideal.Quotient.mk P₀ (σ • x) = fr (Ideal.Quotient.mk P₀ x) at h1
      rw [h1, ← hcard]
      rfl
    have hres_eq : res k K σ x = σ • x :=
      Subtype.ext (algebraMap_galRestrict_apply (𝓞 k) σ x)
    rw [hres_eq, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
    exact hqeq
  refine ⟨σ, fun P hPp hPl x => ?_⟩
  have : P.IsPrime := hPp
  have : P.LiesOver p := ⟨hPl.symm⟩
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (G := K ≃ₐ[k] K) (p := p) P₀ P
  let y : 𝓞 K := τ⁻¹ • x
  have hy : res k K σ y - y ^ Ideal.absNorm p ∈ P₀ := hσP₀ y
  have hsmul_mem : τ • (res k K σ y - y ^ Ideal.absNorm p) ∈ P := by
    rw [← hτ]
    exact Ideal.smul_mem_pointwise_smul _ _ _ hy
  have hcalc : τ • (res k K σ y - y ^ Ideal.absNorm p) = res k K σ x - x ^ Ideal.absNorm p := by
    have hres_σ : ∀ z : 𝓞 K, res k K σ z = σ • z := fun z =>
      Subtype.ext (algebraMap_galRestrict_apply (𝓞 k) σ z)
    rw [hres_σ, hres_σ, smul_sub, ← mul_smul, hab τ σ, mul_smul]
    have hτy : τ • y = x := smul_inv_smul τ x
    have hpow : τ • (y ^ Ideal.absNorm p) = (τ • y) ^ Ideal.absNorm p :=
      map_pow (MulSemiringAction.toRingEquiv (K ≃ₐ[k] K) (𝓞 K) τ) y (Ideal.absNorm p)
    rw [hpow, hτy]
  rwa [hcalc] at hsmul_mem

private lemma ramified_inertia_nontrivial (k M : Type) [Field k] [Field M]
    [NumberField k] [NumberField M] [Algebra k M] [FiniteDimensional k M] [IsGalois k M]
    [IsGalois ℚ M]
    (χ : (M ≃ₐ[k] M) →* ℂ) (hdim : Module.finrank ℚ k = 1)
    (d : ℕ) [NeZero d] (Ld : Type) [Field Ld] [NumberField Ld] [IsCyclotomicExtension {d} ℚ Ld]
    [Algebra M Ld] [IsScalarTower ℚ M Ld]
    (ψ₀ : DirichletCharacter ℂ d) (hψ₀_prim : ψ₀.IsPrimitive)
    (hχ_resMd : ∀ σ : Ld ≃ₐ[ℚ] Ld,
      χ (galRatEquivGalK k M hdim (AlgEquiv.restrictNormalHom M σ)) =
        ψ₀ (IsCyclotomicExtension.Rat.galEquivZMod d Ld σ))
    (p : Nat.Primes) (hpd : p.val ∣ d)
    (Q : Ideal (𝓞 Ld)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p.val : ℤ)})] :
    ∃ τ : M ≃ₐ[k] M, (∀ x : 𝓞 M, τ • x - x ∈ Q.comap (algebraMap (𝓞 M) (𝓞 Ld))) ∧ τ ≠ 1 := by
  have : IsGalois ℚ M := isGalois_rat_of_finrank_eq_one k M hdim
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
  let τ : M ≃ₐ[k] M := galRatEquivGalK k M hdim (AlgEquiv.restrictNormalHom M τ₀)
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

private lemma unramified_inertia_triv_and_frob (k M : Type) [Field k] [Field M]
    [NumberField k] [NumberField M] [Algebra k M] [FiniteDimensional k M] [IsGalois k M]
    [IsGalois ℚ M]
    (χ : (M ≃ₐ[k] M) →* ℂ) (hdim : Module.finrank ℚ k = 1)
    (d : ℕ) [NeZero d] (Ld : Type) [Field Ld] [NumberField Ld] [IsCyclotomicExtension {d} ℚ Ld]
    [Algebra M Ld] [IsScalarTower ℚ M Ld]
    (ψ₀ : DirichletCharacter ℂ d)
    (hχ_resMd : ∀ σ : Ld ≃ₐ[ℚ] Ld,
      χ (galRatEquivGalK k M hdim (AlgEquiv.restrictNormalHom M σ)) =
        ψ₀ (IsCyclotomicExtension.Rat.galEquivZMod d Ld σ))
    (p : Nat.Primes) (hpd : ¬ p.val ∣ d)
    (Q : Ideal (𝓞 Ld)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p.val : ℤ)})] :
    (∀ τ : M ≃ₐ[k] M, (∀ x : 𝓞 M, τ • x - x ∈ Q.comap (algebraMap (𝓞 M) (𝓞 Ld))) → τ = 1) ∧
    ∃ σ : M ≃ₐ[k] M,
      (∀ x : 𝓞 M, σ • x - x ^ p.val ∈ Q.comap (algebraMap (𝓞 M) (𝓞 Ld))) ∧ χ σ = ψ₀ p.val := by
  have : IsGalois ℚ M := isGalois_rat_of_finrank_eq_one k M hdim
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
  let eGal : (M ≃ₐ[ℚ] M) ≃* (M ≃ₐ[k] M) := galRatEquivGalK k M hdim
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
    let τQ : M ≃ₐ[ℚ] M := eGal.symm τ
    let σL : Ld ≃ₐ[ℚ] Ld := AlgEquiv.liftNormal τQ Ld
    have hσL_res : resMd σL = τQ := by
      ext x
      apply (algebraMap M Ld).injective
      change algebraMap M Ld (σL.restrictNormal M x) = algebraMap M Ld (τQ x)
      rw [AlgEquiv.restrictNormal_commutes σL M x]
      exact AlgEquiv.liftNormal_commutes τQ Ld x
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
        change σL⁻¹ (algebraMap M Ld (x : M)) = algebraMap M Ld ((eGal.symm τ)⁻¹ (x : M))
        have hres_inv : resMd σL⁻¹ = (eGal.symm τ)⁻¹ := by rw [map_inv, hσL_res]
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
    have hσ₁_res : resMd σ₁ = τQ := by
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
            change σ₁ (algebraMap M Ld (y : M)) = algebraMap M Ld (τQ (y : M))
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
    have hτQ1 : τQ = 1 := by
      rw [← hσ₁_res, hσ₁_eq]
      ext x
      apply (algebraMap M Ld).injective
      change algebraMap M Ld (δQ.restrictNormal M x) = algebraMap M Ld x
      rw [AlgEquiv.restrictNormal_commutes δQ M x]
      exact δ.commutes x
    exact eGal.symm.injective (hτQ1.trans (map_one eGal.symm).symm)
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
    let σ : M ≃ₐ[k] M := eGal (resMd σ₀)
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

/-- If `M ≤ K` with `K` totally real (`∀ φ : K →+* ℂ, ∀ x : K, (φ x).im = 0`) and `ι : M →ₐ[ℚ] L`
embeds `M` into `ℚ(ζ_n)`, then the `-1` automorphism of `Gal(L/ℚ)` fixes `ι.fieldRange`. -/
private lemma lift_field_ringHom_to_complex {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsAlgebraic F E] (φ : F →+* ℂ) :
    ∃ ψ : E →+* ℂ, ∀ y : F, ψ (algebraMap F E y) = φ y := by
  let _ : Algebra F ℂ := φ.toAlgebra
  let g : E →ₐ[F] ℂ := IsAlgClosed.lift
  exact ⟨g.toRingHom, fun y => g.commutes y⟩

private lemma cyclotomic_neg_one_fixes_totallyReal
    (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    (htr : ∀ (φ : K →+* ℂ) (x : K), (φ x).im = 0)
    (M : IntermediateField k K) [NumberField M]
    (n : ℕ) [NeZero n] (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {n} ℚ L]
    (ι : M →ₐ[ℚ] L) :
    ∀ x : ι.fieldRange,
      ((IsCyclotomicExtension.Rat.galEquivZMod n L).symm (-1 : (ZMod n)ˣ)) (x : L) = (x : L) := by
  let σ₀ : L ≃ₐ[ℚ] L := (IsCyclotomicExtension.Rat.galEquivZMod n L).symm (-1 : (ZMod n)ˣ)
  have hu_eq : (IsCyclotomicExtension.Rat.galEquivZMod n L σ₀ : ZMod n) = (-1 : ZMod n) := by
    rw [MulEquiv.apply_symm_apply]; rfl
  let φL : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let ζ : L := IsCyclotomicExtension.zeta n ℚ L
  have hζ : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n ℚ L
  have hσ₀_ζ : σ₀ ζ * ζ = 1 := by
    rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq n L σ₀ hζ.pow_eq_one,
      hu_eq, ← pow_succ]
    have hdiv : n ∣ (-1 : ZMod n).val + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    rcases hdiv with ⟨q, hq⟩
    rw [hq, pow_mul, hζ.pow_eq_one, one_pow]
  have hconj_ζ : starRingEnd ℂ (φL ζ) = φL (σ₀ ζ) := by
    have hmul1 : φL (σ₀ ζ) * φL ζ = 1 := by rw [← map_mul, hσ₀_ζ, map_one]
    have hnorm1 : ‖φL ζ‖ = 1 := by
      have hpow : ‖φL ζ‖ ^ n = 1 := by
        rw [← norm_pow, ← map_pow, hζ.pow_eq_one, map_one, norm_one]
      have hn_pos : 0 < n := NeZero.pos n
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := pow_lt_pow_left₀ hlt (norm_nonneg _) hn_pos.ne'
        rw [one_pow] at this
        linarith
      · have := pow_lt_pow_left₀ hgt zero_le_one hn_pos.ne'
        rw [one_pow] at this
        linarith
    have hmul2 : starRingEnd ℂ (φL ζ) * φL ζ = 1 := by
      rw [Complex.conj_mul', hnorm1, Complex.ofReal_one, one_pow]
    have hζ0 : φL ζ ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul1; exact zero_ne_one hmul1
    exact mul_right_cancel₀ hζ0 (hmul2.trans hmul1.symm)
  have hconj_all : ∀ z : L, starRingEnd ℂ (φL z) = φL (σ₀ z) := by
    let f₁ : L →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom.comp φL
    let f₂ : L →ₐ[ℚ] ℂ := φL.comp σ₀.toAlgHom
    have heq : f₁ = f₂ := by
      have htop : Algebra.adjoin ℚ ({ζ} : Set L) = ⊤ :=
        IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
      apply AlgHom.ext
      intro z
      have hz : z ∈ Algebra.adjoin ℚ ({ζ} : Set L) := htop.symm ▸ Algebra.mem_top
      exact Algebra.adjoin_induction (fun y hy => by
          rw [Set.mem_singleton_iff] at hy; subst hy; exact hconj_ζ)
        (fun r => by simp [f₁, f₂])
        (fun x y _ _ hx hy => by simp only [map_add, hx, hy])
        (fun x y _ _ hx hy => by simp only [map_mul, hx, hy]) hz
    exact fun z => congrArg (fun f : L →ₐ[ℚ] ℂ => f z) heq
  intro x
  let φM : M →+* ℂ := φL.toRingHom.comp ι.toRingHom
  obtain ⟨φK, hφK_comm⟩ := lift_field_ringHom_to_complex (E := K) φM
  obtain ⟨y, hy⟩ := x.2
  have hφK_y : φK (algebraMap M K y) = φL (x : L) := by
    rw [hφK_comm y]
    exact congrArg φL hy
  have him0 : (φL (x : L)).im = 0 := hφK_y ▸ htr φK (algebraMap M K y)
  have hfix : starRingEnd ℂ (φL (x : L)) = φL (x : L) := Complex.conj_eq_iff_im.mpr him0
  exact φL.injective ((hconj_all (x : L)).symm.trans hfix)

/-- Artin reciprocity for any nontrivial character `χ` of a totally real abelian extension `K/k`
with `[k : ℚ] = 1`: produces an even primitive nontrivial Dirichlet character `ψ₀` matching
`χ ∘ artin` on all ideals prime to `S`. -/
private lemma chi_artin_eq_even_primitive
    (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K]
    (hdim : Module.finrank ℚ k = 1)
    (hab : ∀ σ τ : K ≃ₐ[k] K, σ * τ = τ * σ)
    (htr : ∀ (φ : K →+* ℂ) (x : K), (φ x).im = 0)
    (S : Finset (Ideal (𝓞 k)))
    (hS_ram : ∀ p : Ideal (𝓞 k), p.IsPrime → p ≠ ⊥ → IsRamified k K p → p ∈ S)
    (χ : (K ≃ₐ[k] K) →* ℂ) (hχ_ne : χ ≠ 1) :
    ∃ (d : ℕ) (_ : NeZero d) (ψ₀ : DirichletCharacter ℂ d),
      ψ₀ ≠ 1 ∧ ψ₀.Even ∧
      ∀ I : Ideal (𝓞 k), I ≠ ⊥ → (∀ p ∈ S, ¬ I ≤ p) →
        χ (artin k K I) = ψ₀ (Ideal.absNorm I) := by
  have : IsScalarTower ℚ k K := isScalarTower_rat k K
  have : IsGalois ℚ K := isGalois_rat_of_finrank_eq_one k K hdim
  -- Pass to M = fixedField χ.ker so χ descends to an injective character on Gal(M/k)
  let _ : CommGroup (K ≃ₐ[k] K) := { (inferInstance : Group (K ≃ₐ[k] K)) with mul_comm := hab }
  have : χ.ker.Normal := Subgroup.normal_of_isMulCommutative χ.ker
  let M : IntermediateField k K := IntermediateField.fixedField χ.ker
  have : FiniteDimensional ℚ M := Module.Finite.left ℚ M K
  have : NumberField M := {}
  have : IsGalois k M := IsGalois.of_fixedField_normal_subgroup χ.ker
  have : IsGalois ℚ M := isGalois_rat_of_finrank_eq_one k M hdim
  let eQ : ((K ≃ₐ[k] K) ⧸ χ.ker) ≃* (M ≃ₐ[k] M) := IsGalois.normalAutEquivQuotient χ.ker
  let resM : (K ≃ₐ[k] K) →* (M ≃ₐ[k] M) := eQ.toMonoidHom.comp (QuotientGroup.mk' χ.ker)
  have hresM_comm : ∀ (σ : K ≃ₐ[k] K) (x : M), algebraMap M K (resM σ x) = σ (algebraMap M K x) := by
    intro σ x
    exact AlgEquiv.restrictNormal_commutes σ M x
  let χM : (M ≃ₐ[k] M) →* ℂ :=
    (QuotientGroup.lift χ.ker χ (fun _ hx => hx)).comp eQ.symm.toMonoidHom
  have hχM_comp : ∀ σ : K ≃ₐ[k] K, χM (resM σ) = χ σ := by
    intro σ
    change QuotientGroup.lift χ.ker χ (fun _ hx => hx) (eQ.symm (eQ (QuotientGroup.mk σ))) = χ σ
    rw [MulEquiv.symm_apply_apply]
    rfl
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
    let eGalM := galRatEquivGalK k M hdim
    have hsurj : Function.Surjective resM := eQ.surjective.comp QuotientGroup.mk_surjective
    intro g h
    apply eGalM.injective
    rw [map_mul, map_mul]
    obtain ⟨g', hg'⟩ := hsurj (eGalM g)
    obtain ⟨h', hh'⟩ := hsurj (eGalM h)
    rw [← hg', ← hh', ← map_mul, ← map_mul, hab g' h']
  -- Embed M into a cyclotomic field L via Kronecker-Weber
  obtain ⟨n, _, L, _, _, _, ⟨ι⟩⟩ := kronecker_weber_numberField M hM_ab
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  have : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {n} ℚ L
  let Fsub : IntermediateField ℚ L := ι.fieldRange
  let eF : M ≃ₐ[ℚ] Fsub := AlgEquiv.ofInjectiveField ι
  have : IsGalois ℚ Fsub := IsGalois.of_algEquiv eF
  let resF : (L ≃ₐ[ℚ] L) →* (Fsub ≃ₐ[ℚ] Fsub) := AlgEquiv.restrictNormalHom Fsub
  let eGalM : (M ≃ₐ[ℚ] M) ≃* (M ≃ₐ[k] M) := galRatEquivGalK k M hdim
  let χF : (Fsub ≃ₐ[ℚ] Fsub) →* ℂ := χM.comp (eGalM.toMonoidHom.comp eF.autCongr.symm.toMonoidHom)
  have hχF_inj : Function.Injective χF :=
    hχM_inj.comp (eGalM.injective.comp eF.autCongr.symm.injective)
  let χL : (L ≃ₐ[ℚ] L) →* ℂ := χF.comp resF
  let ψ : DirichletCharacter ℂ n :=
    MulChar.ofUnitHom (MonoidHom.toHomUnits
      (χL.comp (IsCyclotomicExtension.Rat.galEquivZMod n L).symm.toMonoidHom))
  have hψ_eval : ∀ σ : L ≃ₐ[ℚ] L, ψ (IsCyclotomicExtension.Rat.galEquivZMod n L σ) = χL σ := by
    intro σ
    change MulChar.ofUnitHom (MonoidHom.toHomUnits
        (χL.comp (IsCyclotomicExtension.Rat.galEquivZMod n L).symm.toMonoidHom))
        ((IsCyclotomicExtension.Rat.galEquivZMod n L σ : (ZMod n)ˣ) : ZMod n) = χL σ
    rw [MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe]
    change χL ((IsCyclotomicExtension.Rat.galEquivZMod n L).symm
        (IsCyclotomicExtension.Rat.galEquivZMod n L σ)) = χL σ
    rw [MulEquiv.symm_apply_apply]
  have hψ_ne_one : ψ ≠ 1 := by
    intro h1
    apply hχ_ne
    ext σ
    let gF : Fsub ≃ₐ[ℚ] Fsub := eF.autCongr (eGalM.symm (resM σ))
    let σL : L ≃ₐ[ℚ] L := AlgEquiv.liftNormal gF L
    have hσL : resF σL = gF := by
      ext x
      change algebraMap Fsub L (σL.restrictNormal Fsub x) = algebraMap Fsub L (gF x)
      rw [AlgEquiv.restrictNormal_commutes σL Fsub x]
      exact AlgEquiv.liftNormal_commutes gF L x
    have hval : ψ (IsCyclotomicExtension.Rat.galEquivZMod n L σL) = 1 := by
      rw [h1]
      exact MulChar.one_apply (Units.isUnit (IsCyclotomicExtension.Rat.galEquivZMod n L σL))
    rw [hψ_eval] at hval
    have hχσ : χL σL = χ σ := by
      change χF (resF σL) = χ σ
      rw [hσL]
      change χM (eGalM (eF.autCongr.symm (eF.autCongr (eGalM.symm (resM σ))))) = χ σ
      rw [MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply, hχM_comp]
    exact hχσ.symm.trans hval
  -- ψ is EVEN because K (hence M ≤ K) is totally real, so complex conjugation on L fixes Fsub
  have hψ_even : ψ.Even := by
    change ψ (-1) = 1
    let σ₀ : L ≃ₐ[ℚ] L := (IsCyclotomicExtension.Rat.galEquivZMod n L).symm (-1 : (ZMod n)ˣ)
    have hu_eq : (IsCyclotomicExtension.Rat.galEquivZMod n L σ₀ : ZMod n) = (-1 : ZMod n) := by
      rw [MulEquiv.apply_symm_apply]; rfl
    rw [← hu_eq, hψ_eval]
    have hresF_one : resF σ₀ = 1 := by
      apply AlgEquiv.ext
      intro x
      apply Subtype.ext
      change (algebraMap Fsub L) (σ₀.restrictNormal Fsub x) = (algebraMap Fsub L) x
      rw [AlgEquiv.restrictNormal_commutes σ₀ Fsub x]
      exact cyclotomic_neg_one_fixes_totallyReal k K htr M n L ι x
    change χF (resF σ₀) = 1
    rw [hresF_one, map_one]
  -- Pass to conductor d = ψ.conductor and primitive character ψ₀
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
  have hψ₀_even : ψ₀.Even := by
    change ψ₀ (-1) = 1
    have h1 := congrArg (fun f : DirichletCharacter ℂ n => f (-1))
      (DirichletCharacter.changeLevel_primitiveCharacter ψ)
    rw [hψ_even] at h1
    have h2 : (DirichletCharacter.changeLevel hd_dvd ψ₀) (-1 : ZMod n) = ψ₀ (-1 : ZMod d) := by
      have hch := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ₀ hd_dvd (-1 : (ZMod n)ˣ)
      simp only [Units.val_neg, Units.val_one] at hch
      have hcast : (-1 : ZMod n).cast = (-1 : ZMod d) := by
        change ZMod.castHom hd_dvd (ZMod d) (-1 : ZMod n) = (-1 : ZMod d)
        rw [map_neg, map_one]
      rw [hcast] at hch
      exact hch
    exact h2.symm.trans h1
  -- Embed M into Ld = ℚ(ζ_d)
  let ζn : L := IsCyclotomicExtension.zeta n ℚ L
  have hζn : IsPrimitiveRoot ζn n := IsCyclotomicExtension.zeta_spec n ℚ L
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd_dvd).symm
  have hζd : IsPrimitiveRoot (ζn ^ (n / d)) d :=
    hζn.pow (NeZero.pos n) (mul_comm d (n / d) ▸ hnd)
  let Ld : IntermediateField ℚ L := IntermediateField.adjoin ℚ {ζn ^ (n / d)}
  have : IsCyclotomicExtension {d} ℚ Ld :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin d ℚ L Ld hζd).mpr rfl
  have : IsGalois ℚ Ld := IsCyclotomicExtension.isGalois {d} ℚ Ld
  have : IsAbelianGalois ℚ Ld := IsCyclotomicExtension.isAbelianGalois {d} ℚ Ld
  have hF_le_Ld : Fsub ≤ Ld := by
    rw [← (IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := L)).le_iff_le]
    change Ld.fixingSubgroup ≤ Fsub.fixingSubgroup
    intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    have hresLd : σ.restrictNormal Ld = 1 := by
      ext x
      change algebraMap Ld L (σ.restrictNormal Ld x) = algebraMap Ld L x
      rw [AlgEquiv.restrictNormal_commutes σ Ld x]
      exact (IntermediateField.mem_fixingSubgroup_iff Ld σ).mp hσ x x.2
    have hu1 : ZMod.unitsMap hd_dvd (IsCyclotomicExtension.Rat.galEquivZMod n L σ) = 1 := by
      rw [← IsCyclotomicExtension.Rat.galEquivZMod_restrictNormal_apply n L Ld hd_dvd σ, hresLd, map_one]
    have hψ1 : ψ (IsCyclotomicExtension.Rat.galEquivZMod n L σ) = 1 := by
      rw [← DirichletCharacter.changeLevel_primitiveCharacter ψ,
        DirichletCharacter.changeLevel_eq_cast_of_dvd]
      change ψ₀ ((ZMod.unitsMap hd_dvd (IsCyclotomicExtension.Rat.galEquivZMod n L σ) : (ZMod d)ˣ) : ZMod d) = 1
      rw [hu1, Units.val_one, map_one]
    rw [hψ_eval] at hψ1
    have hresF1 : resF σ = 1 := hχF_inj (hψ1.trans (map_one χF).symm)
    intro x hx
    have h1 := congrArg (fun φ : Fsub ≃ₐ[ℚ] Fsub => algebraMap Fsub L (φ ⟨x, hx⟩)) hresF1
    change algebraMap Fsub L (σ.restrictNormal Fsub ⟨x, hx⟩) = algebraMap Fsub L ⟨x, hx⟩ at h1
    rwa [AlgEquiv.restrictNormal_commutes σ Fsub ⟨x, hx⟩] at h1
  let ιFLd : Fsub →ₐ[ℚ] Ld := IntermediateField.inclusion hF_le_Ld
  let _ : Algebra M Ld := (ιFLd.comp eF.toAlgHom).toRingHom.toAlgebra
  have : IsScalarTower ℚ M Ld :=
    IsScalarTower.of_algebraMap_eq fun q => ((ιFLd.comp eF.toAlgHom).commutes q).symm
  let resMd : (Ld ≃ₐ[ℚ] Ld) →* (M ≃ₐ[ℚ] M) := AlgEquiv.restrictNormalHom M
  have hχ_resMd : ∀ σ : Ld ≃ₐ[ℚ] Ld,
      χM (eGalM (resMd σ)) = ψ₀ (IsCyclotomicExtension.Rat.galEquivZMod d Ld σ) := by
    intro σ
    let σL : L ≃ₐ[ℚ] L := AlgEquiv.liftNormal σ L
    have hσL : σL.restrictNormal Ld = σ := by
      ext x
      change algebraMap Ld L (σL.restrictNormal Ld x) = algebraMap Ld L (σ x)
      rw [AlgEquiv.restrictNormal_commutes σL Ld x]
      exact AlgEquiv.liftNormal_commutes σ L x
    have hψeq : ψ (IsCyclotomicExtension.Rat.galEquivZMod n L σL) =
        ψ₀ (IsCyclotomicExtension.Rat.galEquivZMod d Ld σ) := by
      rw [← DirichletCharacter.changeLevel_primitiveCharacter ψ,
        DirichletCharacter.changeLevel_eq_cast_of_dvd]
      change ψ₀ ((ZMod.unitsMap hd_dvd (IsCyclotomicExtension.Rat.galEquivZMod n L σL) : (ZMod d)ˣ) : ZMod d) = _
      rw [← IsCyclotomicExtension.Rat.galEquivZMod_restrictNormal_apply n L Ld hd_dvd σL, hσL]
    rw [← hψeq, hψ_eval]
    change χM (eGalM (resMd σ)) = χM (eGalM (eF.autCongr.symm (resF σL)))
    congr 2
    symm
    apply AlgEquiv.ext
    intro x
    apply eF.injective
    have h1 : eF (eF.autCongr.symm (resF σL) x) = resF σL (eF x) := by
      change eF (eF.symm (resF σL (eF x))) = resF σL (eF x)
      exact eF.apply_symm_apply _
    rw [h1]
    apply Subtype.ext
    change algebraMap Fsub L (σL.restrictNormal Fsub (eF x)) = (eF (resMd σ x) : L)
    rw [AlgEquiv.restrictNormal_commutes σL Fsub (eF x)]
    have h2 : (eF (resMd σ x) : L) = algebraMap Ld L (ιFLd (eF (resMd σ x))) := rfl
    rw [h2]
    have h3 : ιFLd (eF (resMd σ x)) = σ (ιFLd (eF x)) :=
      AlgEquiv.restrictNormal_commutes σ M x
    rw [h3, ← hσL]
    exact (AlgEquiv.restrictNormal_commutes σL Ld (ιFLd (eF x))).symm
  -- Step A: For every nonzero prime p ∉ S of 𝓞 k, χ (frob k K p) = ψ₀ (Ideal.absNorm p)
  have hfrob_eq : ∀ p : Ideal (𝓞 k), p.IsPrime → p ≠ ⊥ → p ∉ S →
      χ (frob k K p) = ψ₀ (Ideal.absNorm p) := by
    intro p hp hp0 hpS
    let pn : Nat.Primes := ⟨Ideal.absNorm p, absNorm_prime_of_isPrime k hdim p hp hp0⟩
    let pZ : Ideal ℤ := Ideal.span {(pn.val : ℤ)}
    have : pZ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp pn.prop).irreducible
    obtain ⟨Q, hQmax, hQover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Ld) pZ
    have : Q.IsMaximal := hQmax
    have : Q.IsPrime := hQmax.isPrime
    have : Q.LiesOver pZ := hQover
    let qM : Ideal (𝓞 M) := Q.comap (algebraMap (𝓞 M) (𝓞 Ld))
    have : qM.IsPrime := Ideal.IsPrime.comap _
    have hqM_over_p : qM.LiesOver p := by
      rw [Ideal.liesOver_iff]
      let eO := intEquivRingOfIntegers k hdim
      have h1 : (qM.comap (algebraMap (𝓞 k) (𝓞 M))).comap eO.toRingHom =
          p.comap eO.toRingHom := by
        rw [Ideal.comap_comap]
        have hcomp : (algebraMap (𝓞 k) (𝓞 M)).comp eO.toRingHom = algebraMap ℤ (𝓞 M) :=
          RingHom.ext_int _ _
        rw [hcomp]
        change (Q.comap (algebraMap (𝓞 M) (𝓞 Ld))).comap (algebraMap ℤ (𝓞 M)) = p.comap eO.toRingHom
        rw [Ideal.comap_comap]
        have hcomp2 : (algebraMap (𝓞 M) (𝓞 Ld)).comp (algebraMap ℤ (𝓞 M)) = algebraMap ℤ (𝓞 Ld) :=
          RingHom.ext_int _ _
        rw [hcomp2]
        change Ideal.under ℤ Q = p.comap eO.toRingHom
        rw [← Ideal.over_def Q pZ]
        have hpeq : natToIdeal k hdim pn.val = p := natToIdeal_absNorm k hdim p
        conv_rhs => rw [← hpeq]
        exact (Ideal.comap_map_of_bijective eO.toRingHom eO.bijective).symm
      have h2 := congrArg (Ideal.map eO.toRingHom) h1
      rw [Ideal.map_comap_of_surjective eO.toRingHom eO.surjective,
        Ideal.map_comap_of_surjective eO.toRingHom eO.surjective] at h2
      exact h2.symm
    have : p.IsMaximal := Ideal.IsPrime.isMaximal hp hp0
    have : qM.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal qM p
    -- Show ¬ pn.val ∣ d (otherwise p ramifies in M, hence in K, so p ∈ S)
    have hndvd : ¬ pn.val ∣ d := by
      intro hpd
      obtain ⟨τ, hτ_in, hτ_ne⟩ :=
        ramified_inertia_nontrivial k M χM hdim d Ld ψ₀ hψ₀_prim hχ_resMd pn hpd Q
      -- τ ∈ Ideal.inertia (M ≃ₐ[k] M) qM and τ ≠ 1 ⇒ qM.ramificationIdx (𝓞 k) ≥ 2
      have hτ_mem : τ ∈ Ideal.inertia (M ≃ₐ[k] M) qM := hτ_in
      have : IsGaloisGroup (M ≃ₐ[k] M) (𝓞 k) (𝓞 M) :=
        IsGaloisGroup.of_isFractionRing (M ≃ₐ[k] M) (𝓞 k) (𝓞 M) k M
      have hcard_in_ge2 : 2 ≤ Nat.card (Ideal.inertia (M ≃ₐ[k] M) qM) := by
        have hne1 : Nat.card (Ideal.inertia (M ≃ₐ[k] M) qM) ≠ 1 := by
          intro h1
          have hsub := (Nat.card_eq_one_iff_unique.mp h1).1
          exact hτ_ne (congrArg Subtype.val (hsub.elim ⟨τ, hτ_mem⟩ 1))
        have hpos : 0 < Nat.card (Ideal.inertia (M ≃ₐ[k] M) qM) := Nat.card_pos
        omega
      have hram_qM : 2 ≤ qM.ramificationIdx (𝓞 k) := by
        rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p qM (M ≃ₐ[k] M),
          ← Ideal.card_inertia_eq_ramificationIdxIn (G := M ≃ₐ[k] M) p qM]
        exact hcard_in_ge2
      obtain ⟨⟨P, hPp, hPl⟩⟩ := (inferInstance : Nonempty (qM.primesOver (𝓞 K)))
      have hP_over_p : P.LiesOver p := Ideal.LiesOver.trans P qM p
      have hram_P : 2 ≤ P.ramificationIdx (𝓞 k) := by
        have htw : P.ramificationIdx (𝓞 k) = qM.ramificationIdx (𝓞 k) * P.ramificationIdx (𝓞 M) :=
          Ideal.ramificationIdx_tower qM P
        have hpos : 0 < P.ramificationIdx (𝓞 M) := by
          have : IsGalois M K := IsGalois.tower_top_of_isGalois k M K
          have : IsGaloisGroup (K ≃ₐ[M] K) (𝓞 M) (𝓞 K) :=
            IsGaloisGroup.of_isFractionRing (K ≃ₐ[M] K) (𝓞 M) (𝓞 K) M K
          rw [← Ideal.ramificationIdxIn_eq_ramificationIdx qM P (K ≃ₐ[M] K),
            ← Ideal.card_inertia_eq_ramificationIdxIn (G := K ≃ₐ[M] K) qM P]
          exact Nat.card_pos
        nlinarith only [htw, hram_qM, hpos]
      have hmap_ne : p.map (algebraMap (𝓞 k) (𝓞 K)) ≠ ⊥ := fun h0 =>
        hp0 ((Ideal.map_eq_bot_iff_of_injective
          (FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 K))).mp h0)
      have hPne : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
      have hP_prime : Prime P := (Ideal.prime_iff_isPrime hPne).mpr hPp
      have hcount_ge2 : 2 ≤ (UniqueFactorizationMonoid.normalizedFactors
          (p.map (algebraMap (𝓞 k) (𝓞 K)))).count P := by
        rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p P hmap_ne]
        exact hram_P
      have hdvd_P2 : P ^ 2 ∣ p.map (algebraMap (𝓞 k) (𝓞 K)) := by
        rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero 2 hPne) hmap_ne,
          UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible,
          normalize_eq, Multiset.le_iff_count]
        intro I
        rw [Multiset.count_nsmul, Multiset.count_singleton]
        split_ifs with hIP
        · subst hIP; simpa using hcount_ge2
        · simp
      have hram_K : IsRamified k K p :=
        ⟨P, hPp, hP_over_p.over.symm, Ideal.dvd_iff_le.mp hdvd_P2⟩
      exact hpS (hS_ram p hp hp0 hram_K)
    -- Since ¬ pn.val ∣ d, inertia at qM in M is trivial and ∃ σ₀ frob at qM with χM σ₀ = ψ₀ pn.val
    obtain ⟨hin_triv, σ₀, hσ₀_frob, hχM_σ₀⟩ :=
      unramified_inertia_triv_and_frob k M χM hdim d Ld ψ₀ hχ_resMd pn hndvd Q
    obtain ⟨⟨P, hPp, hPl⟩⟩ := (inferInstance : Nonempty (qM.primesOver (𝓞 K)))
    have hP_over_p : P.LiesOver p := Ideal.LiesOver.trans P qM p
    have hex_fr := exists_isFrobAt_of_abelian k K hab p hp hp0
    have hfrob_spec : IsFrobAt k K (frob k K p) p := by
      unfold frob
      rw [dif_pos hex_fr]
      exact hex_fr.choose_spec
    have hfrob_P : ∀ x : 𝓞 K, res k K (frob k K p) x - x ^ pn.val ∈ P :=
      hfrob_spec P hPp hP_over_p.over.symm
    have hres_frob_qM : ∀ y : 𝓞 M, resM (frob k K p) • y - y ^ pn.val ∈ qM := by
      intro y
      have h1 := hfrob_P (algebraMap (𝓞 M) (𝓞 K) y)
      rw [hPl.over]
      change algebraMap (𝓞 M) (𝓞 K) (resM (frob k K p) • y - y ^ pn.val) ∈ P
      rw [map_sub, map_pow]
      have hcomm : algebraMap (𝓞 M) (𝓞 K) (resM (frob k K p) • y) =
          res k K (frob k K p) (algebraMap (𝓞 M) (𝓞 K) y) := by
        apply Subtype.ext
        change (algebraMap (↥M) K) ((resM (frob k K p)) (y : M)) =
          algebraMap (𝓞 K) K (res k K (frob k K p) (algebraMap (𝓞 M) (𝓞 K) y))
        unfold res
        rw [algebraMap_galRestrict_apply (𝓞 k)]
        exact hresM_comm (frob k K p) (y : M)
      rw [hcomm]
      exact h1
    have hdiff_in : ∀ y : 𝓞 M, (σ₀⁻¹ * resM (frob k K p)) • y - y ∈ qM := by
      intro y
      have h1 := hres_frob_qM y
      have h2 := hσ₀_frob y
      have hsub : resM (frob k K p) • y - σ₀ • y ∈ qM := by
        have : resM (frob k K p) • y - σ₀ • y =
            (resM (frob k K p) • y - y ^ pn.val) - (σ₀ • y - y ^ pn.val) := by ring
        rw [this]
        exact qM.sub_mem h1 h2
      -- σ₀ preserves qM (since σ₀ • y ≡ y ^ p mod qM, so y ∈ qM ↔ σ₀ • y ∈ qM!)
      have hσ₀_stab : ∀ z : 𝓞 M, z ∈ qM → σ₀⁻¹ • z ∈ qM := by
        intro z hz
        have h3 := hσ₀_frob (σ₀⁻¹ • z)
        rw [smul_inv_smul] at h3
        have hpow : (σ₀⁻¹ • z) ^ pn.val ∈ qM := by
          have : (σ₀⁻¹ • z) ^ pn.val = z - (z - (σ₀⁻¹ • z) ^ pn.val) := by ring
          rw [this]
          exact qM.sub_mem hz h3
        exact Ideal.IsPrime.mem_of_pow_mem inferInstance pn.val hpow
      have h4 := hσ₀_stab _ hsub
      rwa [smul_sub, ← mul_smul, inv_smul_smul] at h4
    have heq_σ : resM (frob k K p) = σ₀ :=
      (eq_of_inv_mul_eq_one (hin_triv _ hdiff_in)).symm
    rw [← hχM_comp (frob k K p), heq_σ, hχM_σ₀]
  -- Step B: Extend multiplicatively to all nonzero I prime to S
  refine ⟨d, inferInstance, ψ₀, hψ₀_ne_one, hψ₀_even, fun I hI0 hIS => ?_⟩
  have hprod_eq : (UniqueFactorizationMonoid.normalizedFactors I).prod = I :=
    Ideal.prod_normalizedFactors_eq_self hI0
  have hlist_prod : ((UniqueFactorizationMonoid.normalizedFactors I).toList).prod = I := by
    rw [Multiset.prod_toList, hprod_eq]
  have hall_ok : ∀ q ∈ (UniqueFactorizationMonoid.normalizedFactors I).toList,
      q.IsPrime ∧ q ≠ ⊥ ∧ q ∉ S := by
    intro q hq
    have hq_mem : q ∈ UniqueFactorizationMonoid.normalizedFactors I :=
      Multiset.mem_toList.mp hq
    have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq_mem
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq0 : q ≠ ⊥ := hq_prime.ne_zero
    have hqP : q.IsPrime := (Ideal.prime_iff_isPrime hq0).mp hq_prime
    have hqS : q ∉ S := fun hm =>
      hIS q hm (Ideal.dvd_iff_le.mp (hprod_eq ▸ Multiset.dvd_prod hq_mem))
    exact ⟨hqP, hq0, hqS⟩
  rw [artin, map_list_prod, List.map_map]
  conv_rhs => rw [← hlist_prod]
  rw [map_list_prod, Nat.cast_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨hqP, hq0, hqS⟩ := hall_ok q hq
  exact hfrob_eq q hqP hq0 hqS

end RatArtinReciprocity

section DirichletAnalyticAndFourier

/-- For any even nontrivial Dirichlet character `ψ₀`, `LFunction ψ₀ 0 = 0`. -/
private lemma LFunction_even_zero {d : ℕ} [NeZero d]
    (ψ₀ : DirichletCharacter ℂ d) (hψ₀_ne : ψ₀ ≠ 1) (hψ₀_even : ψ₀.Even) :
    DirichletCharacter.LFunction ψ₀ 0 = 0 := by
  have hd1 : d ≠ 1 := fun h => hψ₀_ne (DirichletCharacter.level_one' _ h)
  have hG0 : Complex.Gammaℝ 0 = 0 := Complex.Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ₀ 0 (Or.inr hd1),
    hψ₀_even.gammaFactor_def, hG0, div_zero]

/-- Absolute summability of a bounded Dirichlet series for `1 < s.re`. -/
private lemma summable_dirichlet_bounded (f : ℕ → ℂ) (hf0 : f 0 = 0)
    (hfb : ∀ m : ℕ, ‖f m‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Summable fun m : ℕ => f m * (m : ℂ) ^ (-s) := by
  have hreal : Summable fun m : ℕ => ((m : ℝ) ^ s.re)⁻¹ := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hs
  refine Summable.of_norm_bounded hreal fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hf0, Real.rpow_nonneg (le_refl 0)]
  · rw [norm_mul, Complex.norm_natCast_cpow_of_pos hm, Complex.neg_re, Real.rpow_neg (Nat.cast_nonneg m)]
    have h1 := hfb m
    have hnonneg : 0 ≤ ((m : ℝ) ^ s.re)⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    nlinarith only [h1, hnonneg]

/-- Removing finite Euler factors at primes `S_nat` from a Dirichlet `L`-series for `1 < s.re`. -/
private lemma LFunction_mul_euler_factors {d : ℕ} [NeZero d]
    (ψ₀ : DirichletCharacter ℂ d) (S_nat : Finset ℕ) (hS : ∀ p ∈ S_nat, p.Prime)
    {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction ψ₀ s * ∏ p ∈ S_nat, (1 - ψ₀ p * (p : ℂ) ^ (-s)) =
      ∑' m : ℕ, if m ≠ 0 ∧ (∀ p ∈ S_nat, ¬ p ∣ m) then ψ₀ m * (m : ℂ) ^ (-s) else 0 := by
  have hψ_norm : ∀ m : ℕ, ‖ψ₀ m‖ ≤ 1 := fun m => by
    by_cases hu : IsUnit (m : ZMod d)
    · have hpow : (ψ₀ m) ^ (Fintype.card (ZMod d)ˣ) = 1 := by
        obtain ⟨u, hu'⟩ := hu
        rw [← hu', ← map_pow]
        have h1 : u ^ Fintype.card (ZMod d)ˣ = 1 := pow_card_eq_one
        have h2 : (u : ZMod d) ^ Fintype.card (ZMod d)ˣ = 1 := by
          rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
        rw [h2, map_one]
      have hnorm_pow : ‖ψ₀ m‖ ^ Fintype.card (ZMod d)ˣ = 1 := by
        rw [← norm_pow, hpow, norm_one]
      by_contra hgt
      push Not at hgt
      have h1 : 1 < ‖ψ₀ m‖ ^ Fintype.card (ZMod d)ˣ :=
        one_lt_pow₀ hgt (Fintype.card_pos).ne'
      linarith only [hnorm_pow, h1]
    · rw [MulChar.map_nonunit _ hu, norm_zero]
      exact zero_le_one
  revert hS
  induction S_nat using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty, mul_one, DirichletCharacter.LFunction_eq_LSeries ψ₀ hs]
    unfold LSeries
    refine tsum_congr fun m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [LSeries.term]
    · simp [LSeries.term, hm.ne', div_eq_mul_inv, Complex.cpow_neg]
  | insert p T hpT ih =>
    intro hS
    have hp : p.Prime := hS p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpT, mul_left_comm, ih hT, mul_comm (1 - ψ₀ p * (p : ℂ) ^ (-s))]
    let g : ℕ → ℂ := fun m => if m ≠ 0 ∧ (∀ q ∈ T, ¬ q ∣ m) then ψ₀ m else 0
    have hg_sum : Summable fun m : ℕ => g m * (m : ℂ) ^ (-s) := by
      refine summable_dirichlet_bounded g (by simp [g]) (fun m => ?_) hs
      dsimp only [g]
      split_ifs
      · exact hψ_norm m
      · simp
    have hterm_eq : (fun m : ℕ => if m ≠ 0 ∧ (∀ q ∈ T, ¬ q ∣ m) then ψ₀ m * (m : ℂ) ^ (-s) else 0) =
        fun m : ℕ => g m * (m : ℂ) ^ (-s) := by
      ext m; dsimp only [g]; split_ifs <;> simp
    rw [hterm_eq, mul_sub, mul_one, ← tsum_mul_right]
    -- Reindex the subtracted sum via k ↦ p * k
    have hmul_sum : (∑' k : ℕ, g k * (k : ℂ) ^ (-s) * (ψ₀ p * (p : ℂ) ^ (-s))) =
        ∑' m : ℕ, if p ∣ m then g m * (m : ℂ) ^ (-s) else 0 := by
      have hinj : Function.Injective (fun k : ℕ => p * k) := mul_right_injective₀ hp.ne_zero
      trans (∑' k : ℕ, if p ∣ p * k then g (p * k) * ((p * k : ℕ) : ℂ) ^ (-s) else 0)
      · refine tsum_congr fun k => ?_
        rw [if_pos (dvd_mul_right p k)]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [g]
        · have hpk0 : p * k ≠ 0 := mul_ne_zero hp.ne_zero hk.ne'
          have hcpow : ((p * k : ℕ) : ℂ) ^ (-s) = (p : ℂ) ^ (-s) * (k : ℂ) ^ (-s) := by
            rw [Nat.cast_mul, ← Complex.ofReal_natCast p, ← Complex.ofReal_natCast k,
              Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg k)]
          have hcop_T : ∀ q ∈ T, (¬ q ∣ p * k) ↔ (¬ q ∣ k) := fun q hq => by
            have hqp : q ≠ p := fun heq => hpT (heq ▸ hq)
            have hqP : q.Prime := hT q hq
            have hqndvd : ¬ q ∣ p := fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hqP hp).mp hd)
            exact not_congr ⟨fun h => (hqP.dvd_mul.mp h).resolve_left hqndvd, fun h => dvd_mul_of_dvd_right h p⟩
          have hall_iff : (∀ q ∈ T, ¬ q ∣ p * k) ↔ (∀ q ∈ T, ¬ q ∣ k) :=
            forall₂_congr fun q hq => hcop_T q hq
          dsimp only [g]
          by_cases hTk : ∀ q ∈ T, ¬ q ∣ k
          · rw [if_pos ⟨hk.ne', hTk⟩, if_pos ⟨hpk0, hall_iff.mpr hTk⟩, hcpow, Nat.cast_mul, map_mul]
            ring
          · rw [if_neg (fun h => hTk h.2), if_neg (fun h => hTk (hall_iff.mp h.2))]
            ring
      · refine Function.Injective.tsum_eq (f := fun m : ℕ => if p ∣ m then g m * (m : ℂ) ^ (-s) else 0) hinj ?_
        intro m hm
        by_cases hpm : p ∣ m
        · rcases hpm with ⟨k, rfl⟩
          exact ⟨k, rfl⟩
        · simp [Function.mem_support, hpm] at hm
    rw [hmul_sum]
    have hdiv_sum : Summable fun m : ℕ => if p ∣ m then g m * (m : ℂ) ^ (-s) else 0 := by
      have h1 : Summable fun m : ℕ => (if p ∣ m then g m else 0) * (m : ℂ) ^ (-s) := by
        refine summable_dirichlet_bounded (fun m => if p ∣ m then g m else 0) (by simp [g]) ?_ hs
        intro m
        dsimp only [g]
        split_ifs
        · exact hψ_norm m
        · simp
        · simp
      refine h1.congr fun m => ?_
      split_ifs <;> simp
    rw [← hg_sum.tsum_sub hdiv_sum]
    refine tsum_congr fun m => ?_
    dsimp only [g]
    by_cases hpm : p ∣ m
    · rw [if_pos hpm, sub_self, if_neg]
      intro ⟨_, hall⟩
      exact hall p (Finset.mem_insert_self p T) hpm
    · rw [if_neg hpm, sub_zero]
      by_cases hmT : m ≠ 0 ∧ ∀ q ∈ T, ¬ q ∣ m
      · rw [if_pos hmT, if_pos ⟨hmT.1, fun q hq => by
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact hpm
          · exact hmT.2 q hq'⟩]
      · rw [if_neg hmT, zero_mul, if_neg]
        intro ⟨hm0, hall⟩
        exact hmT ⟨hm0, fun q hq => hall q (Finset.mem_insert_of_mem hq)⟩

/-- For every character `χ : Gal(K/k) →* ℂ` of a totally real abelian extension `K/k` with
`[k : ℚ] = 1`, there exists `F : ℂ → ℂ` holomorphic on `ℂ \ {1}`, agreeing with
`∑ σ, χ σ * partialZetaSeries k K S σ s` for `1 < s.re`, and vanishing at `s = 0`. -/
private lemma exists_character_L_vanishing_at_zero
    (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K]
    (hdim : Module.finrank ℚ k = 1)
    (hab : ∀ σ τ : K ≃ₐ[k] K, σ * τ = τ * σ)
    (htr : ∀ (φ : K →+* ℂ) (x : K), (φ x).im = 0)
    (S : Finset (Ideal (𝓞 k)))
    (hS_prime : ∀ p ∈ S, p.IsPrime ∧ p ≠ ⊥)
    (hS_ram : ∀ p : Ideal (𝓞 k), p.IsPrime → p ≠ ⊥ → IsRamified k K p → p ∈ S)
    (hS_nonempty : S.Nonempty)
    (χ : (K ≃ₐ[k] K) →* ℂ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | s ≠ 1} ∧
      (∀ s : ℂ, 1 < s.re → F s = ∑ σ : K ≃ₐ[k] K, χ σ * partialZetaSeries k K S σ s) ∧
      F 0 = 0 := by
  let S_nat : Finset ℕ := S.image Ideal.absNorm
  have hS_nat_prime : ∀ p ∈ S_nat, p.Prime := by
    intro p hp
    obtain ⟨𝔭, h𝔭S, rfl⟩ := Finset.mem_image.mp hp
    exact absNorm_prime_of_isPrime k hdim 𝔭 (hS_prime 𝔭 h𝔭S).1 (hS_prime 𝔭 h𝔭S).2
  have hS_nat_nonempty : S_nat.Nonempty := hS_nonempty.image Ideal.absNorm
  have hcop_iff : ∀ I : Ideal (𝓞 k),
      (∀ p ∈ S, ¬ I ≤ p) ↔ (∀ p ∈ S_nat, ¬ p ∣ Ideal.absNorm I) := by
    intro I
    constructor
    · intro h p hp
      obtain ⟨𝔭, h𝔭S, rfl⟩ := Finset.mem_image.mp hp
      intro hdvd
      apply h 𝔭 h𝔭S
      rw [← natToIdeal_absNorm k hdim I, ← natToIdeal_absNorm k hdim 𝔭]
      exact (natToIdeal_le_iff_dvd k hdim _ _).mpr hdvd
    · intro h 𝔭 h𝔭S hle
      apply h (Ideal.absNorm 𝔭) (Finset.mem_image_of_mem Ideal.absNorm h𝔭S)
      rw [← natToIdeal_absNorm k hdim I, ← natToIdeal_absNorm k hdim 𝔭] at hle
      exact (natToIdeal_le_iff_dvd k hdim _ _).mp hle
  -- Helper converting `∑ σ, χ σ * partialZetaSeries` into a single `tsum` over `ℕ`
  have hsum_to_nat : ∀ (d : ℕ) [NeZero d] (ψ₀ : DirichletCharacter ℂ d),
      (∀ I : Ideal (𝓞 k), I ≠ ⊥ → (∀ p ∈ S, ¬ I ≤ p) → χ (artin k K I) = ψ₀ (Ideal.absNorm I)) →
      ∀ s : ℂ, 1 < s.re →
        ∑ σ : K ≃ₐ[k] K, χ σ * partialZetaSeries k K S σ s =
          ∑' m : ℕ, if m ≠ 0 ∧ (∀ p ∈ S_nat, ¬ p ∣ m) then ψ₀ m * (m : ℂ) ^ (-s) else 0 := by
    intro d _ ψ₀ hψ_artin s hs
    have hterm_summable : ∀ σ : K ≃ₐ[k] K, Summable fun I : Ideal (𝓞 k) =>
        χ σ * (if I ≠ ⊥ ∧ (∀ p ∈ S, ¬ I ≤ p) ∧ artin k K I = σ then (Ideal.absNorm I : ℂ) ^ (-s) else 0) := by
      intro σ
      let f_nat : ℕ → ℂ := fun m =>
        if m ≠ 0 ∧ (∀ p ∈ S_nat, ¬ p ∣ m) ∧ artin k K (natToIdeal k hdim m) = σ then 1 else 0
      have hsn : Summable fun m : ℕ => f_nat m * (m : ℂ) ^ (-s) :=
        summable_dirichlet_bounded f_nat (by simp [f_nat]) (fun m => by dsimp only [f_nat]; split_ifs <;> simp) hs
      have hsi : Summable fun I : Ideal (𝓞 k) =>
          if I ≠ ⊥ ∧ (∀ p ∈ S, ¬ I ≤ p) ∧ artin k K I = σ then (Ideal.absNorm I : ℂ) ^ (-s) else 0 := by
        rw [← (natEquivIdeal k hdim).summable_iff]
        refine hsn.congr fun m => ?_
        change f_nat m * (m : ℂ) ^ (-s) =
          if natToIdeal k hdim m ≠ ⊥ ∧ (∀ p ∈ S, ¬ natToIdeal k hdim m ≤ p) ∧
              artin k K (natToIdeal k hdim m) = σ then
            (Ideal.absNorm (natToIdeal k hdim m) : ℂ) ^ (-s) else 0
        dsimp only [f_nat]
        have hiff : (m ≠ 0 ∧ (∀ p ∈ S_nat, ¬ p ∣ m) ∧ artin k K (natToIdeal k hdim m) = σ) ↔
            (natToIdeal k hdim m ≠ ⊥ ∧ (∀ p ∈ S, ¬ natToIdeal k hdim m ≤ p) ∧
              artin k K (natToIdeal k hdim m) = σ) := by
          rw [natToIdeal_ne_bot_iff, hcop_iff, absNorm_natToIdeal]
        by_cases hcond : m ≠ 0 ∧ (∀ p ∈ S_nat, ¬ p ∣ m) ∧ artin k K (natToIdeal k hdim m) = σ
        · rw [if_pos hcond, if_pos (hiff.mp hcond), absNorm_natToIdeal, one_mul]
        · rw [if_neg hcond, if_neg (fun h => hcond (hiff.mpr h)), zero_mul]
      exact hsi.mul_left (χ σ)
    have hstep1 : ∑ σ : K ≃ₐ[k] K, χ σ * partialZetaSeries k K S σ s =
        ∑' I : Ideal (𝓞 k), ∑ σ : K ≃ₐ[k] K,
          χ σ * (if I ≠ ⊥ ∧ (∀ p ∈ S, ¬ I ≤ p) ∧ artin k K I = σ then (Ideal.absNorm I : ℂ) ^ (-s) else 0) := by
      trans (∑ σ : K ≃ₐ[k] K, ∑' I : Ideal (𝓞 k),
        χ σ * (if I ≠ ⊥ ∧ (∀ p ∈ S, ¬ I ≤ p) ∧ artin k K I = σ then (Ideal.absNorm I : ℂ) ^ (-s) else 0))
      · refine Finset.sum_congr rfl fun σ _ => ?_
        unfold partialZetaSeries
        rw [tsum_mul_left]
      · exact (Summable.tsum_finsetSum fun σ _ => hterm_summable σ).symm
    rw [hstep1, ← Equiv.tsum_eq (natEquivIdeal k hdim)]
    refine tsum_congr fun m => ?_
    let I := natToIdeal k hdim m
    have hIabs : Ideal.absNorm I = m := absNorm_natToIdeal k hdim m
    have hIne : I ≠ ⊥ ↔ m ≠ 0 := natToIdeal_ne_bot_iff k hdim m
    have hIcop : (∀ p ∈ S, ¬ I ≤ p) ↔ (∀ p ∈ S_nat, ¬ p ∣ m) := by rw [hcop_iff, hIabs]
    change ∑ σ : K ≃ₐ[k] K, χ σ * (if I ≠ ⊥ ∧ (∀ p ∈ S, ¬ I ≤ p) ∧ artin k K I = σ then (Ideal.absNorm I : ℂ) ^ (-s) else 0) = _
    by_cases hm : m ≠ 0 ∧ ∀ p ∈ S_nat, ¬ p ∣ m
    · rw [if_pos hm]
      rw [Finset.sum_eq_single (artin k K I)]
      · rw [if_pos ⟨hIne.mpr hm.1, hIcop.mpr hm.2, rfl⟩, hIabs, hψ_artin I (hIne.mpr hm.1) (hIcop.mpr hm.2), hIabs]
      · intro σ _ hσne
        rw [if_neg (fun h => hσne h.2.2.symm), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hm]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [if_neg (fun h => hm ⟨hIne.mp h.1, hIcop.mp h.2.1⟩), mul_zero]
  -- Helper: finite Euler product is entire
  have hprod_diff : ∀ (d : ℕ) [NeZero d] (ψ₀ : DirichletCharacter ℂ d),
      Differentiable ℂ (fun s : ℂ => ∏ p ∈ S_nat, (1 - ψ₀ p * (p : ℂ) ^ (-s))) := by
    intro d _ ψ₀
    have hstep : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime) →
        Differentiable ℂ (fun s : ℂ => ∏ p ∈ T, (1 - ψ₀ p * (p : ℂ) ^ (-s))) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp [differentiable_const]
      | insert p T hpT ih =>
        intro hT
        have hp_pos : 0 < p := (hT p (Finset.mem_insert_self p T)).pos
        have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
        have hcp : Differentiable ℂ (fun s : ℂ => (p : ℂ) ^ (-s)) := by
          have heq : (fun s : ℂ => (p : ℂ) ^ (-s)) = fun s : ℂ => Complex.exp (Complex.log (p : ℂ) * (-s)) := by
            ext s; exact Complex.cpow_def_of_ne_zero hp_ne (-s)
          rw [heq]
          exact Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_neg)
        have h1 : Differentiable ℂ (fun s : ℂ => 1 - ψ₀ p * (p : ℂ) ^ (-s)) :=
          (differentiable_const (1 : ℂ)).sub ((differentiable_const (ψ₀ p)).mul hcp)
        intro s
        have hmul := (h1 s).mul (ih (fun q hq => hT q (Finset.mem_insert_of_mem hq)) s)
        have hfun : (fun z : ℂ => ∏ q ∈ insert p T, (1 - ψ₀ q * (q : ℂ) ^ (-z))) =
            (fun z : ℂ => 1 - ψ₀ p * (p : ℂ) ^ (-z)) *
              (fun z : ℂ => ∏ q ∈ T, (1 - ψ₀ q * (q : ℂ) ^ (-z))) := by
          ext z
          exact Finset.prod_insert hpT
        rw [hfun]
        exact hmul
    exact hstep S_nat hS_nat_prime
  by_cases hχ1 : χ = 1
  · let ψ₀ : DirichletCharacter ℂ 1 := 1
    let F : ℂ → ℂ := fun s => DirichletCharacter.LFunction ψ₀ s * ∏ p ∈ S_nat, (1 - ψ₀ p * (p : ℂ) ^ (-s))
    refine ⟨F, ?_, ?_, ?_⟩
    · intro s hs
      have h1 : DifferentiableAt ℂ (DirichletCharacter.LFunction ψ₀) s :=
        DirichletCharacter.differentiableAt_LFunction ψ₀ s (Or.inl hs)
      exact (h1.mul (hprod_diff 1 ψ₀ s)).differentiableWithinAt
    · intro s hs
      rw [hsum_to_nat 1 ψ₀ (fun I _ _ => by
        subst hχ1
        have h1 : ψ₀ (Ideal.absNorm I) = 1 :=
          MulChar.one_apply (by simp [Subsingleton.elim ((Ideal.absNorm I : ℕ) : ZMod 1) 1])
        simp [h1]) s hs]
      exact LFunction_mul_euler_factors ψ₀ S_nat hS_nat_prime hs
    · obtain ⟨p, hp⟩ := hS_nat_nonempty
      have hfac0 : ∏ q ∈ S_nat, (1 - ψ₀ q * (q : ℂ) ^ (-(0 : ℂ))) = 0 := by
        refine Finset.prod_eq_zero hp ?_
        have h1 : ψ₀ p = 1 := MulChar.one_apply (by simp [Subsingleton.elim (p : ZMod 1) 1])
        simp [h1]
      dsimp only [F]
      rw [hfac0, mul_zero]
  · -- Nontrivial character χ ≠ 1: use even primitive ψ₀ mod d; LFunction ψ₀ 0 = 0
    obtain ⟨d, _, ψ₀, hψ₀_ne, hψ₀_even, hψ₀_artin⟩ :=
      chi_artin_eq_even_primitive k K hdim hab htr S hS_ram χ hχ1
    let F : ℂ → ℂ := fun s => DirichletCharacter.LFunction ψ₀ s * ∏ p ∈ S_nat, (1 - ψ₀ p * (p : ℂ) ^ (-s))
    refine ⟨F, ?_, ?_, ?_⟩
    · exact ((DirichletCharacter.differentiable_LFunction hψ₀_ne).mul (hprod_diff d ψ₀)).differentiableOn
    · intro s hs
      rw [hsum_to_nat d ψ₀ hψ₀_artin s hs]
      exact LFunction_mul_euler_factors ψ₀ S_nat hS_nat_prime hs
    · dsimp only [F]
      rw [LFunction_even_zero ψ₀ hψ₀_ne hψ₀_even, zero_mul]

/-- Fourier orthogonality for any finite abelian group `G`. -/
private lemma finite_abelian_fourier_orthogonality (G : Type) [CommGroup G] [Fintype G] :
    ∃ (ι' : Type) (_ : Fintype ι') (χ : ι' → (G →* ℂ)),
      ∀ σ₀ σ : G, ∑ a : ι', (χ a σ₀)⁻¹ * χ a σ = if σ = σ₀ then (Fintype.card G : ℂ) else 0 := by
  obtain ⟨ι, _, m, hm, ⟨φ⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have hmi_pos : ∀ i : ι, 0 < m i := fun i => by have := hm i; omega
  have hneZ : ∀ i : ι, NeZero (m i) := fun i => ⟨(hmi_pos i).ne'⟩
  let _ : ∀ i : ι, Fintype (ZMod (m i)) := fun i =>
    have := hneZ i; inferInstance
  let ι' := ∀ i : ι, ZMod (m i)
  have hcardG : (Fintype.card G : ℂ) = ∏ i : ι, (m i : ℂ) := by
    rw [Fintype.card_congr φ.toEquiv, Fintype.card_pi, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := hneZ i
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  -- Root of unity factor for a single coordinate
  let ζ : ∀ i : ι, ℂ := fun i => Complex.exp (2 * Real.pi * Complex.I / (m i : ℂ))
  have hζ_pow : ∀ (i : ι) (k : ℕ), ζ i ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m i : ℂ)) := by
    intro i k
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hζ_mi : ∀ i : ι, ζ i ^ m i = 1 := by
    intro i
    rw [hζ_pow]
    have hmi0 : (m i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hmi_pos i).ne'
    have hsimp : 2 * Real.pi * Complex.I * (m i : ℂ) / (m i : ℂ) = (1 : ℤ) * (2 * Real.pi * Complex.I) := by
      field_simp [hmi0]; ring
    rw [hsimp, Complex.exp_int_mul_two_pi_mul_I]
  have hζ_zmod_add : ∀ (i : ι) (a b : ZMod (m i)),
      ζ i ^ (a + b).val = ζ i ^ a.val * ζ i ^ b.val := by
    intro i a b
    have := hneZ i
    rw [ZMod.val_add, ← pow_add]
    have hdiv := Nat.div_add_mod (a.val + b.val) (m i)
    have h1 : ζ i ^ (a.val + b.val) = ζ i ^ (m i * ((a.val + b.val) / m i) + (a.val + b.val) % m i) :=
      congrArg (ζ i ^ ·) hdiv.symm
    rw [h1, pow_add, pow_mul, hζ_mi, one_pow, one_mul]
  let coordChar : ∀ (i : ι) (c : ZMod (m i)), Multiplicative (ZMod (m i)) →* ℂ := fun i c =>
    { toFun := fun x => ζ i ^ (c * Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        change ζ i ^ (c * (Multiplicative.toAdd x + Multiplicative.toAdd y)).val = _
        rw [mul_add, hζ_zmod_add] }
  let χ : ι' → (G →* ℂ) := fun a =>
    { toFun := fun g => ∏ i : ι, coordChar i (a i) (φ g i)
      map_one' := by simp
      map_mul' := fun g h => by
        simp only [map_mul, Pi.mul_apply, ← Finset.prod_mul_distrib] }
  refine ⟨ι', inferInstance, χ, fun σ₀ σ => ?_⟩
  have hinv_eq : ∀ (a : ι'), (χ a σ₀)⁻¹ * χ a σ = ∏ i : ι, coordChar i (a i) (φ (σ₀⁻¹ * σ) i) := by
    intro a
    have hne0 : χ a σ₀ ≠ 0 := by
      change (∏ i : ι, ζ i ^ (a i * Multiplicative.toAdd (φ σ₀ i)).val) ≠ 0
      exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Complex.exp_ne_zero _)
    have hmul : χ a σ₀ * (∏ i : ι, coordChar i (a i) (φ (σ₀⁻¹ * σ) i)) = χ a σ := by
      change χ a σ₀ * χ a (σ₀⁻¹ * σ) = χ a σ
      rw [← map_mul, mul_inv_cancel_left]
    exact (inv_mul_eq_iff_eq_mul₀ hne0).mpr hmul.symm
  simp_rw [hinv_eq]
  rw [← Fintype.prod_sum (fun i c => coordChar i c (φ (σ₀⁻¹ * σ) i))]
  by_cases hEq : σ = σ₀
  · subst hEq
    rw [if_pos rfl, inv_mul_cancel, hcardG]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := hneZ i
    simp [coordChar, ZMod.card]
  · rw [if_neg hEq]
    have hne1 : φ (σ₀⁻¹ * σ) ≠ 1 := fun h1 =>
      hEq ((inv_mul_eq_one.mp (φ.injective (h1.trans (map_one φ).symm))).symm)
    have hex_i : ∃ i : ι, φ (σ₀⁻¹ * σ) i ≠ 1 := by
      by_contra hall; push Not at hall; apply hne1; ext i; exact hall i
    obtain ⟨i₀, hi₀⟩ := hex_i
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have := hneZ i₀
    let x : ZMod (m i₀) := Multiplicative.toAdd (φ (σ₀⁻¹ * σ) i₀)
    have hx0 : x ≠ 0 := fun h0 => hi₀ (Multiplicative.toAdd.injective (by simpa [x] using h0))
    have hx_val_pos : 0 < x.val := Nat.pos_of_ne_zero fun h0 => hx0 ((ZMod.val_eq_zero x).mp h0)
    have hx_val_lt : x.val < m i₀ := ZMod.val_lt x
    let w : ℂ := ζ i₀ ^ x.val
    have hw_ne1 : w ≠ 1 := by
      intro hw1
      dsimp only [w] at hw1
      rw [hζ_pow, Complex.exp_eq_one_iff] at hw1
      rcases hw1 with ⟨n, hn⟩
      have hmi0 : (m i₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hmi_pos i₀).ne'
      have h2pi0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have h1 : (x.val : ℂ) = (n : ℂ) * (m i₀ : ℂ) := by
        have h2 : 2 * Real.pi * Complex.I * (x.val : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) * (m i₀ : ℂ) := by
          exact (div_eq_iff hmi0).mp hn
        have h3 : 2 * Real.pi * Complex.I * (x.val : ℂ) = 2 * Real.pi * Complex.I * ((n : ℂ) * (m i₀ : ℂ)) := by
          rw [h2]; ring
        exact mul_left_cancel₀ h2pi0 h3
      have hZ : (x.val : ℤ) = n * (m i₀ : ℤ) := by exact_mod_cast h1
      have hdvd : (m i₀ : ℤ) ∣ (x.val : ℤ) := ⟨n, by linarith⟩
      have hdvdN : m i₀ ∣ x.val := Int.ofNat_dvd.mp hdvd
      have hle : m i₀ ≤ x.val := Nat.le_of_dvd hx_val_pos hdvdN
      omega
    have hw_pow : w ^ m i₀ = 1 := by
      dsimp only [w]
      rw [← pow_mul, mul_comm, pow_mul, hζ_mi, one_pow]
    have hsum_eq : ∑ c : ZMod (m i₀), coordChar i₀ c (φ (σ₀⁻¹ * σ) i₀) =
        ∑ k ∈ Finset.range (m i₀), w ^ k := by
      have hterm : ∀ c : ZMod (m i₀), coordChar i₀ c (φ (σ₀⁻¹ * σ) i₀) = w ^ c.val := fun c => by
        change ζ i₀ ^ (c * x).val = (ζ i₀ ^ x.val) ^ c.val
        rw [ZMod.val_mul, ← pow_mul]
        have hdiv := Nat.div_add_mod (c.val * x.val) (m i₀)
        have h1 : ζ i₀ ^ (c.val * x.val) =
            ζ i₀ ^ (m i₀ * ((c.val * x.val) / m i₀) + (c.val * x.val) % m i₀) :=
          congrArg (ζ i₀ ^ ·) hdiv.symm
        rw [mul_comm x.val c.val, h1, pow_add, pow_mul, hζ_mi, one_pow, one_mul]
      simp_rw [hterm]
      refine Finset.sum_bij (fun c _ => c.val) (fun c _ => Finset.mem_range.mpr (ZMod.val_lt c))
        (fun a _ b _ hab => ZMod.val_injective (m i₀) hab)
        (fun k hk => ⟨(k : ZMod (m i₀)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ => rfl)
    rw [hsum_eq]
    have hgeom := geom_sum_mul w (m i₀)
    rw [hw_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw_ne1)

/-- Complete proof of the `k = ℚ` (`Module.finrank ℚ k = 1`) totally real case of Brumer-Stark:
every zeta value `Z σ 0` vanishes, forcing `n σ = 0` for all `σ`, contradicting the
non-vanishing Stickelberger valuation hypothesis. -/
private lemma brumer_stark_rat_totallyReal_false
    (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K]
    (hdim : Module.finrank ℚ k = 1)
    (hab : ∀ σ τ : K ≃ₐ[k] K, σ * τ = τ * σ)
    (htr : ∀ (φ : K →+* ℂ) (x : K), (φ x).im = 0)
    (S : Finset (Ideal (𝓞 k)))
    (hS_prime : ∀ p ∈ S, p.IsPrime ∧ p ≠ ⊥)
    (hS_ram : ∀ p : Ideal (𝓞 k), p.IsPrime → p ≠ ⊥ → IsRamified k K p → p ∈ S)
    (hS_card : 2 ≤ Fintype.card (InfinitePlace k) + S.card)
    (Z : (K ≃ₐ[k] K) → ℂ → ℂ) (hZ : IsPartialZeta k K S Z)
    (n : (K ≃ₐ[k] K) → ℤ) (hn : ∀ σ, (Units.torsionOrder K : ℂ) * Z σ 0 = n σ)
    (I : FractionalIdeal (𝓞 K)⁰ K)
    (hne0 : ∃ v : HeightOneSpectrum (𝓞 K),
      (∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
        (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) ≠ 0) :
    False := by
  have hinf1 : Fintype.card (InfinitePlace k) = 1 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one hdim,
      InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one hdim]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let _ : CommGroup (K ≃ₐ[k] K) := { (inferInstance : Group (K ≃ₐ[k] K)) with mul_comm := hab }
  obtain ⟨ι', _, χ, horth⟩ := finite_abelian_fourier_orthogonality (K ≃ₐ[k] K)
  have hexF : ∀ a : ι', ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | s ≠ 1} ∧
      (∀ s : ℂ, 1 < s.re → F s = ∑ σ : K ≃ₐ[k] K, χ a σ * partialZetaSeries k K S σ s) ∧
      F 0 = 0 := fun a =>
    exists_character_L_vanishing_at_zero k K hdim hab htr S hS_prime hS_ram hS_ne (χ a)
  let F : ι' → ℂ → ℂ := fun a => Classical.choose (hexF a)
  have hF_diff : ∀ a : ι', DifferentiableOn ℂ (F a) {s : ℂ | s ≠ 1} :=
    fun a => (Classical.choose_spec (hexF a)).1
  have hF_eq : ∀ (a : ι') (s : ℂ), 1 < s.re →
      F a s = ∑ σ : K ≃ₐ[k] K, χ a σ * partialZetaSeries k K S σ s :=
    fun a => (Classical.choose_spec (hexF a)).2.1
  have hF_zero : ∀ a : ι', F a 0 = 0 := fun a => (Classical.choose_spec (hexF a)).2.2
  -- Build analytic continuation Z' of partialZetaSeries via Fourier inversion
  let Z' : (K ≃ₐ[k] K) → ℂ → ℂ := fun σ₀ s =>
    (Fintype.card (K ≃ₐ[k] K) : ℂ)⁻¹ * ∑ a : ι', (χ a σ₀)⁻¹ * F a s
  have hZ'_is : IsPartialZeta k K S Z' := by
    intro σ₀
    constructor
    · refine DifferentiableOn.const_mul ?_ _
      exact DifferentiableOn.fun_sum fun a _ => (hF_diff a).const_mul _
    · intro s hs
      dsimp only [Z']
      have hcard0 : (Fintype.card (K ≃ₐ[k] K) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      have hsum : ∑ a : ι', (χ a σ₀)⁻¹ * F a s =
          (Fintype.card (K ≃ₐ[k] K) : ℂ) * partialZetaSeries k K S σ₀ s := by
        simp_rw [hF_eq _ s hs, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner : ∀ σ : K ≃ₐ[k] K,
            ∑ a : ι', (χ a σ₀)⁻¹ * (χ a σ * partialZetaSeries k K S σ s) =
            (if σ = σ₀ then (Fintype.card (K ≃ₐ[k] K) : ℂ) else 0) * partialZetaSeries k K S σ s := by
          intro σ
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul, horth σ₀ σ]
        simp_rw [hinner]
        simp
      rw [hsum, inv_mul_cancel_left₀ hcard0]
  -- By identity theorem on ℂ \ {1}, Z σ 0 = Z' σ 0 = 0 for all σ
  have hZ_zero : ∀ σ : K ≃ₐ[k] K, Z σ 0 = 0 := by
    intro σ
    have hU : ({z : ℂ | z ≠ 1} : Set ℂ) = ({1}ᶜ : Set ℂ) := by ext z; simp
    have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank
        (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (1 : ℂ)).isPreconnected
    have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
    have han₁ : AnalyticOnNhd ℂ (Z σ) ({1}ᶜ : Set ℂ) :=
      (by simpa only [← hU] using (hZ σ).1 : DifferentiableOn ℂ (Z σ) ({1}ᶜ : Set ℂ)).analyticOnNhd
        isOpen_compl_singleton
    have han₂ : AnalyticOnNhd ℂ (Z' σ) ({1}ᶜ : Set ℂ) :=
      (by simpa only [← hU] using (hZ'_is σ).1 : DifferentiableOn ℂ (Z' σ) ({1}ᶜ : Set ℂ)).analyticOnNhd
        isOpen_compl_singleton
    have hev : Z σ =ᶠ[nhds (2 : ℂ)] Z' σ := by
      refine Filter.eventually_of_mem ?_ (fun t (ht : 1 < t.re) => ?_)
      · exact (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
          (by norm_num : (1 : ℝ) < (2 : ℂ).re)
      · rw [(hZ σ).2 t ht, (hZ'_is σ).2 t ht]
    have h0eq : Z σ 0 = Z' σ 0 := han₁.eqOn_of_preconnected_of_eventuallyEq han₂ hpc h2 hev zero_ne_one
    rw [h0eq]
    simp [Z', hF_zero]
  have hn_zero : ∀ σ : K ≃ₐ[k] K, n σ = 0 := fun σ => by
    have h1 := hn σ
    rw [hZ_zero σ, mul_zero] at h1
    exact Int.cast_eq_zero.mp h1.symm
  obtain ⟨v, hv⟩ := hne0
  apply hv
  exact Finset.sum_eq_zero fun σ _ => by rw [hn_zero σ, zero_mul]

end DirichletAnalyticAndFourier

def H1 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    [IsGalois k K], Module.finrank ℚ k = 1 → (∃ (φ : K →+* ℂ) (x : K), (φ x).im ≠ 0) →
    (∀ σ τ : K ≃ₐ[k] K, σ * τ = τ * σ) →
    Even (Nat.card (K ≃ₐ[k] K)) →
    ∀ S : Finset (Ideal (𝓞 k)),
      (∀ p ∈ S, p.IsPrime ∧ p ≠ ⊥) →
      (∀ p : Ideal (𝓞 k), p.IsPrime → p ≠ ⊥ → IsRamified k K p → p ∈ S) →
      2 ≤ Fintype.card (InfinitePlace k) + S.card →
    ∀ Z : (K ≃ₐ[k] K) → ℂ → ℂ, IsPartialZeta k K S Z →
    ∀ n : (K ≃ₐ[k] K) → ℤ, (∀ σ, (Units.torsionOrder K : ℂ) * Z σ 0 = n σ) →
    ∀ I : FractionalIdeal (𝓞 K)⁰ K, I ≠ 0 → I ≠ 1 →
      (∃ v : HeightOneSpectrum (𝓞 K),
        (∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
          (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) ≠ 0) →
      ∃ ε : K, (∀ φ : K →+* ℂ, ‖φ ε‖ = 1) ∧
        (∀ v : HeightOneSpectrum (𝓞 K),
          FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ ε) =
            ∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
              (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) ∧
        AbelianRootExtension k K ε (Units.torsionOrder K)

def H2 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    [IsGalois k K], Module.finrank ℚ k = 2 →
    (∀ σ τ : K ≃ₐ[k] K, σ * τ = τ * σ) →
    Even (Nat.card (K ≃ₐ[k] K)) →
    ∀ S : Finset (Ideal (𝓞 k)),
      (∀ p ∈ S, p.IsPrime ∧ p ≠ ⊥) →
      (∀ p : Ideal (𝓞 k), p.IsPrime → p ≠ ⊥ → IsRamified k K p → p ∈ S) →
      2 ≤ Fintype.card (InfinitePlace k) + S.card →
    ∀ Z : (K ≃ₐ[k] K) → ℂ → ℂ, IsPartialZeta k K S Z →
    ∀ n : (K ≃ₐ[k] K) → ℤ, (∀ σ, (Units.torsionOrder K : ℂ) * Z σ 0 = n σ) →
    ∀ I : FractionalIdeal (𝓞 K)⁰ K, I ≠ 0 → I ≠ 1 →
      (∃ v : HeightOneSpectrum (𝓞 K),
        (∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
          (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) ≠ 0) →
      ∃ ε : K, (∀ φ : K →+* ℂ, ‖φ ε‖ = 1) ∧
        (∀ v : HeightOneSpectrum (𝓞 K),
          FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ ε) =
            ∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
              (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) ∧
        AbelianRootExtension k K ε (Units.torsionOrder K)

theorem main : H1 → H2 → OMA.R_wp_brumer_stark_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 k K _ _ _ _ _ _ hle hab heven S hSp hSram hScard Z hZ n hn I hI0 hI1 hne0
  have hpos : 0 < Module.finrank ℚ k := Module.finrank_pos
  have hcases : Module.finrank ℚ k = 1 ∨ Module.finrank ℚ k = 2 := by omega
  rcases hcases with hdim1 | hdim2
  · by_cases htr : ∀ (φ : K →+* ℂ) (x : K), (φ x).im = 0
    · exact False.elim
        (brumer_stark_rat_totallyReal_false k K hdim1 hab htr S hSp hSram hScard Z hZ n hn I hne0)
    · rw [not_forall] at htr
      obtain ⟨φ, hφ⟩ := htr
      rw [not_forall] at hφ
      exact h1 k K hdim1 ⟨φ, hφ⟩ hab heven S hSp hSram hScard Z hZ n hn I hI0 hI1 hne0
  · exact h2 k K hdim2 hab heven S hSp hSram hScard Z hZ n hn I hI0 hI1 hne0

end OMA.R_wp_brumer_stark_conjecture_R1_H2_R1_H1_R1
