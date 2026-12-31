import OMAReductions.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
Split H1 at Nat.card L = 100.
-/

namespace OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1_H1_R1

open OMA.S_wp_dade_s_conjecture

def H1 : Prop :=
  ∀ (L : Type) [Group L] [Finite L] (p : ℕ), Nat.card L ≤ 100 → p.Prime →
    padicValNat p (Nat.card L) = 1 →
    ∀ (A : Subgroup L), A.Normal → Nat.card A = p →
    ∀ φ : IrreducibleCharacter L, ¬ p ∣ φ.degree

def H2 : Prop :=
  ∀ (L : Type) [Group L] [Finite L] (p : ℕ), 100 < Nat.card L → p.Prime →
    padicValNat p (Nat.card L) = 1 →
    ∀ (A : Subgroup L), A.Normal → Nat.card A = p →
    ∀ φ : IrreducibleCharacter L, ¬ p ∣ φ.degree

theorem main : H1 → H2 → OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 L _ _ p
  by_cases h : Nat.card L ≤ 100
  · exact h1 L p h
  · exact h2 L p (Nat.lt_of_not_ge h)

end OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1_H1_R1

section

-- Step wp-dade-s-conjecture.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction wp-dade-s-conjecture.R1.H2.R1.H2.R1.H1.R1
-- Credit: @benfavre

open OMA.S_wp_dade_s_conjecture
open scoped BigOperators

section ItoPrime

private lemma isIntegral_character {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G) :
    IsIntegral ℤ (ρ.character g) := by
  let b := Module.finBasis ℂ V
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b,
    Matrix.trace_eq_sum_roots_charpoly, LinearMap.charpoly_toMatrix]
  apply IsIntegral.multiset_sum
  intro x hx
  have eigen := (Module.End.hasEigenvalue_iff_isRoot_charpoly (ρ g) x).mpr
    ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp hx)
  have h := eigen.pow (Nat.card G)
  rw [← map_pow, pow_card_eq_one', map_one] at h
  apply IsIntegral.of_pow (Nat.card_pos (α := G))
  obtain ⟨v, hv, hn⟩ := h.exists_hasEigenvector
  have hv' : v = x ^ Nat.card G • v := Module.End.mem_eigenspace_iff.mp hv
  have h1 : x ^ Nat.card G = 1 :=
    smul_left_injective ℂ hn (hv'.symm.trans (one_smul ℂ v).symm)
  rw [h1]
  exact isIntegral_one

private lemma nontrivial_of_isIrreducible {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible] :
    Nontrivial V := by
  by_contra hnt
  rw [not_nontrivial_iff_subsingleton] at hnt
  have hsub : Subsingleton (Subrepresentation ρ) := by
    refine ⟨fun S T => ?_⟩
    ext v
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv
    simp [S.toSubmodule.zero_mem, T.toSubmodule.zero_mem]
  exact not_subsingleton (Subrepresentation ρ) hsub

private lemma finrank_pos_of_isIrreducible {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible] :
    0 < Module.finrank ℂ V := by
  have : Nontrivial V := nontrivial_of_isIrreducible ρ
  exact Module.finrank_pos

private lemma isIntegral_classSum_scalar {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible] (g : G) :
    IsIntegral ℤ
      ((Nat.card {h : G // IsConj g h} : ℂ) * ρ.character g / (Module.finrank ℂ V : ℂ)) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  have : Nontrivial V := nontrivial_of_isIrreducible ρ
  have hfin_pos : 0 < Module.finrank ℂ V := Module.finrank_pos
  have hfin_ne : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hfin_pos.ne'
  let classFinset (c : ConjClasses G) : Finset G :=
    Finset.univ.filter (fun x : G => ConjClasses.mk x = c)
  let classSum (c : ConjClasses G) : V →ₗ[ℂ] V :=
    ∑ x ∈ classFinset c, ρ x
  have hcomm (c : ConjClasses G) (h : G) : ρ h ∘ₗ classSum c = classSum c ∘ₗ ρ h := by
    ext v
    simp only [classSum, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    have hbij :
        ∑ x ∈ classFinset c, ρ h (ρ x v) =
          ∑ x ∈ classFinset c, ρ (h * x * h⁻¹) (ρ h v) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      change (ρ h * ρ x) v = (ρ (h * x * h⁻¹) * ρ h) v
      rw [← map_mul, ← map_mul]
      simp [mul_assoc]
    rw [hbij]
    refine Finset.sum_bij (fun x _ => h * x * h⁻¹) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [classFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← hx]
      exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h, rfl⟩).symm
    · intro x₁ _ x₂ _ h12
      have h1 : h * x₁ = h * x₂ := mul_right_cancel h12
      exact mul_left_cancel h1
    · intro y hy
      refine ⟨h⁻¹ * y * h, ?_, by group⟩
      simp only [classFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [← hy]
      exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h⁻¹, by simp⟩).symm
    · intro x _
      rfl
  have hscalar (c : ConjClasses G) : ∃ ω : ℂ, classSum c = ω • LinearMap.id := by
    let T : Representation.IntertwiningMap ρ ρ :=
      { toLinearMap := classSum c
        isIntertwining' := fun h => (hcomm c h).symm }
    obtain ⟨ω, hω⟩ :=
      (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
        (ρ := ρ)).surjective T
    refine ⟨ω, ?_⟩
    have hlin := congrArg Representation.IntertwiningMap.toLinearMap hω
    exact hlin.symm
  choose ω hω using hscalar
  have hω_eval (x : G) :
      ω (ConjClasses.mk x) =
        (Nat.card {h : G // IsConj x h} : ℂ) * ρ.character x / (Module.finrank ℂ V : ℂ) := by
    have htr := congrArg (LinearMap.trace ℂ V) (hω (ConjClasses.mk x))
    simp only [classSum, map_sum, map_smul, LinearMap.trace_id, smul_eq_mul] at htr
    have hsum :
        ∑ y ∈ classFinset (ConjClasses.mk x), (LinearMap.trace ℂ V) (ρ y) =
          ((classFinset (ConjClasses.mk x)).card : ℂ) * ρ.character x := by
      have hcongr : ∀ y ∈ classFinset (ConjClasses.mk x),
          (LinearMap.trace ℂ V) (ρ y) = ρ.character x := by
        intro y hy
        simp only [classFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        obtain ⟨u, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hy.symm)
        exact ρ.char_conj x u
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hsum] at htr
    have hcard : (classFinset (ConjClasses.mk x)).card = Nat.card {h : G // IsConj x h} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext y
      simp only [classFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        ConjClasses.mk_eq_mk_iff_isConj, eq_comm]
    rw [hcard] at htr
    exact (eq_div_iff hfin_ne).mpr htr.symm
  have hω_one : ω (ConjClasses.mk (1 : G)) = 1 := by
    rw [hω_eval 1, ρ.char_one]
    have hcard1 : Nat.card {h : G // IsConj (1 : G) h} = 1 := by
      rw [Nat.card_eq_fintype_card]
      let _ : Unique {h : G // IsConj (1 : G) h} :=
        { default := ⟨1, IsConj.refl 1⟩
          uniq := fun ⟨h, hh⟩ => by
            ext
            obtain ⟨u, hu⟩ := isConj_iff.mp hh
            simp at hu
            exact hu.symm }
      exact Fintype.card_unique
    rw [hcard1]
    simp [hfin_ne]
  have hrep : ∀ c : ConjClasses G, ∃ z : G, ConjClasses.mk z = c :=
    ConjClasses.mk_surjective
  choose rep hrep using hrep
  let m (c₁ c₂ c₃ : ConjClasses G) : ℕ :=
    ((classFinset c₁ ×ˢ classFinset c₂).filter (fun p => p.1 * p.2 = rep c₃)).card
  have hm_eq (c₁ c₂ c₃ : ConjClasses G) (z : G) (hz : ConjClasses.mk z = c₃) :
      ((classFinset c₁ ×ˢ classFinset c₂).filter (fun p => p.1 * p.2 = z)).card =
        m c₁ c₂ c₃ := by
    have hconj : IsConj (rep c₃) z :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (by rw [hrep c₃, hz])
    obtain ⟨u, rfl⟩ := isConj_iff.mp hconj
    refine Finset.card_bij (fun p _ => (u⁻¹ * p.1 * u, u⁻¹ * p.2 * u)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, classFinset, Finset.mem_univ,
        true_and] at hp ⊢
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← hp.1.1]
        exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨u⁻¹, by simp⟩).symm
      · rw [← hp.1.2]
        exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨u⁻¹, by simp⟩).symm
      · calc u⁻¹ * p.1 * u * (u⁻¹ * p.2 * u)
            = u⁻¹ * (p.1 * p.2) * u := by group
          _ = u⁻¹ * (u * rep c₃ * u⁻¹) * u := by rw [hp.2]
          _ = rep c₃ := by group
    · intro p₁ _ p₂ _ h12
      simp only [Prod.mk.injEq] at h12
      ext
      · exact mul_left_cancel (mul_right_cancel h12.1)
      · exact mul_left_cancel (mul_right_cancel h12.2)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, classFinset, Finset.mem_univ,
        true_and] at hq
      refine ⟨(u * q.1 * u⁻¹, u * q.2 * u⁻¹), ?_, by ext <;> group⟩
      simp only [Finset.mem_filter, Finset.mem_product, classFinset, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← hq.1.1]
        exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨u, rfl⟩).symm
      · rw [← hq.1.2]
        exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨u, rfl⟩).symm
      · calc u * q.1 * u⁻¹ * (u * q.2 * u⁻¹)
            = u * (q.1 * q.2) * u⁻¹ := by group
          _ = u * rep c₃ * u⁻¹ := by rw [hq.2]
  have hmul (c₁ c₂ : ConjClasses G) :
      ω c₁ * ω c₂ = ∑ c₃ : ConjClasses G, (m c₁ c₂ c₃ : ℂ) * ω c₃ := by
    have hop : classSum c₁ ∘ₗ classSum c₂ =
        ∑ c₃ : ConjClasses G, (m c₁ c₂ c₃ : ℂ) • classSum c₃ := by
      have h1 : classSum c₁ ∘ₗ classSum c₂ =
          ∑ p ∈ classFinset c₁ ×ˢ classFinset c₂, ρ (p.1 * p.2) := by
        ext v
        simp only [classSum, LinearMap.comp_apply, LinearMap.sum_apply, Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul]
        rfl
      have h2 : ∑ p ∈ classFinset c₁ ×ˢ classFinset c₂, ρ (p.1 * p.2) =
          ∑ z : G, ((classFinset c₁ ×ˢ classFinset c₂).filter (fun p => p.1 * p.2 = z)).card • ρ z := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : G × G => p.1 * p.2)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
          Finset.sum_const]
      have h3 : ∑ z : G, ((classFinset c₁ ×ˢ classFinset c₂).filter (fun p => p.1 * p.2 = z)).card • ρ z =
          ∑ c₃ : ConjClasses G, (m c₁ c₂ c₃ : ℂ) • classSum c₃ := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun c₃ _ => ?_
        have hinner :
            ∑ z ∈ Finset.univ.filter (fun z : G => ConjClasses.mk z = c₃),
              ((classFinset c₁ ×ˢ classFinset c₂).filter (fun p => p.1 * p.2 = z)).card • ρ z =
            ∑ z ∈ classFinset c₃, (m c₁ c₂ c₃ : ℂ) • ρ z := by
          refine Finset.sum_congr rfl fun z hz => ?_
          have hz' : ConjClasses.mk z = c₃ := (Finset.mem_filter.mp hz).2
          rw [hm_eq c₁ c₂ c₃ z hz', Nat.cast_smul_eq_nsmul]
        rw [hinner, ← Finset.smul_sum]
      exact h1.trans (h2.trans h3)
    rw [hω c₁, hω c₂] at hop
    simp only [hω] at hop
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hv_eq := congrArg (fun f : V →ₗ[ℂ] V => f v) hop
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      smul_smul, ← Finset.sum_smul] at hv_eq
    exact smul_left_injective ℂ hv hv_eq
  rw [← hω_eval g]
  set c₁ := ConjClasses.mk g
  let M : Matrix (ConjClasses G) (ConjClasses G) ℤ := fun c₂ c₃ => (m c₁ c₂ c₃ : ℤ)
  let Mℂ : Matrix (ConjClasses G) (ConjClasses G) ℂ := fun c₂ c₃ => (m c₁ c₂ c₃ : ℂ)
  have heig : (Matrix.scalar (ConjClasses G) (ω c₁) - Mℂ).mulVec ω = 0 := by
    ext c₂
    have hsub' : ω c₁ * ω c₂ - ∑ c₃ : ConjClasses G, (m c₁ c₂ c₃ : ℂ) * ω c₃ = 0 :=
      sub_eq_zero.mpr (hmul c₁ c₂)
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal]
    simpa [Matrix.mulVec, dotProduct, Mℂ] using hsub'
  have hω_ne : ω ≠ 0 := by
    intro h0
    have := congrFun h0 (ConjClasses.mk (1 : G))
    rw [hω_one] at this
    exact one_ne_zero this
  have hdet0 : (Matrix.scalar (ConjClasses G) (ω c₁) - Mℂ).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨ω, hω_ne, heig⟩
  refine ⟨M.charpoly, Matrix.charpoly_monic M, ?_⟩
  unfold Matrix.charpoly Matrix.charmatrix
  change (Polynomial.eval₂RingHom (algebraMap ℤ ℂ) (ω c₁)) _ = 0
  rw [RingHom.map_det]
  convert hdet0 using 2
  ext i j
  change Polynomial.eval₂ (algebraMap ℤ ℂ) (ω c₁)
    ((Matrix.scalar (ConjClasses G) Polynomial.X) i j - Polynomial.C (M i j)) =
    (Matrix.scalar (ConjClasses G) (ω c₁)) i j - Mℂ i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.scalar_apply, M, Mℂ]
  · simp [Matrix.scalar_apply, hij, M, Mℂ]

private lemma nat_dvd_of_isIntegral_div_complex {m d : ℕ} (hd : 0 < d)
    (hint : IsIntegral ℤ ((m : ℂ) / (d : ℂ))) : d ∣ m := by
  have hq : IsIntegral ℤ ((m : ℚ) / (d : ℚ)) := by
    rw [← isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective]
    simpa [map_div₀] using hint
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  have hk' : (k : ℚ) = (m : ℚ) / (d : ℚ) := hk
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hmul : (k : ℚ) * (d : ℚ) = (m : ℚ) := by
    rw [hk', div_mul_cancel₀ _ hd_ne]
  have hmul_z : k * (d : ℤ) = (m : ℤ) := by exact_mod_cast hmul
  have hmul_n : k.natAbs * d = m := by
    have := congrArg Int.natAbs hmul_z
    simpa [Int.natAbs_mul] using this
  exact ⟨k.natAbs, by rw [mul_comm]; exact hmul_n.symm⟩

private lemma finrank_dvd_index_of_scalar_inj {G V : Type*} [Group G] [Finite G]
    (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G)
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible]
    (μ : Z →* ℂˣ) (hμ_inj : Function.Injective μ)
    (hscalar : ∀ z : Z, ρ (z : G) = (μ z : ℂ) • LinearMap.id) :
    Module.finrank ℂ V ∣ Z.index := by
  classical
  have : Z.Normal :=
    { conj_mem := fun z hz g => by
        have hc := Subgroup.mem_center_iff.mp (hZ hz) g
        have : g * z * g⁻¹ = z := by rw [hc, mul_inv_cancel_right]
        rw [this]
        exact hz }
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype Z := Fintype.ofFinite Z
  let _ : Fintype (G ⧸ Z) := Fintype.ofFinite (G ⧸ Z)
  let _ : Fintype (ConjClasses (G ⧸ Z)) := Fintype.ofFinite (ConjClasses (G ⧸ Z))
  have hd_pos : 0 < Module.finrank ℂ V := finrank_pos_of_isIrreducible ρ
  have hd_ne : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hchar_mul (g : G) (z : Z) :
      ρ.character (g * (z : G)) = (μ z : ℂ) * ρ.character g := by
    simp only [Representation.character, map_mul, hscalar z]
    change (LinearMap.trace ℂ V) (ρ g ∘ₗ ((μ z : ℂ) • LinearMap.id)) = _
    rw [LinearMap.comp_smul, LinearMap.comp_id, map_smul, smul_eq_mul]
  have hpair_mul (g : G) (z : Z) :
      ρ.character (g * (z : G)) * ρ.character (g * (z : G))⁻¹ =
        ρ.character g * ρ.character g⁻¹ := by
    have hinv : (g * (z : G))⁻¹ = g⁻¹ * ((z⁻¹ : Z) : G) := by
      have hc := Subgroup.mem_center_iff.mp (hZ z⁻¹.2) g⁻¹
      simp only [mul_inv_rev, Subgroup.coe_inv]
      exact hc.symm
    rw [hinv, hchar_mul g z, hchar_mul g⁻¹ z⁻¹, map_inv]
    have hne : (μ z : ℂ) ≠ 0 := Units.ne_zero _
    simp only [Units.val_inv_eq_inv_val]
    field_simp [hne]
  let f : G ⧸ Z → ℂ := fun q =>
    Quotient.liftOn' q (fun g : G => ρ.character g * ρ.character g⁻¹) (by
      intro g₁ g₂ hrel
      rw [QuotientGroup.leftRel_apply] at hrel
      have heq : g₂ = g₁ * (⟨g₁⁻¹ * g₂, hrel⟩ : Z) := by group
      conv_rhs => rw [heq]
      exact (hpair_mul g₁ ⟨g₁⁻¹ * g₂, hrel⟩).symm)
  have hf_mk (g : G) : f (QuotientGroup.mk g) = ρ.character g * ρ.character g⁻¹ := rfl
  have hf_conj {q₁ q₂ : G ⧸ Z} (h : IsConj q₁ q₂) : f q₁ = f q₂ := by
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    obtain ⟨u, hu⟩ := isConj_iff.mp h
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective u
    have hrel : QuotientGroup.mk (t * g₁ * t⁻¹) = QuotientGroup.mk (s := Z) g₂ := by
      simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hu
    rw [← hrel, hf_mk, hf_mk, ρ.char_conj]
    have hinv : (t * g₁ * t⁻¹)⁻¹ = t * g₁⁻¹ * t⁻¹ := by group
    rw [hinv, ρ.char_conj]
  have hclass_int (c : ConjClasses (G ⧸ Z)) :
      IsIntegral ℤ
        (∑ q ∈ Finset.univ.filter (fun q : G ⧸ Z => ConjClasses.mk q = c),
          f q / (Module.finrank ℂ V : ℂ)) := by
    obtain ⟨q₀, rfl⟩ := ConjClasses.mk_surjective c
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q₀
    by_cases hχ0 : ρ.character g = 0
    · have hzero :
          ∑ q ∈ Finset.univ.filter (fun q : G ⧸ Z => ConjClasses.mk q = ConjClasses.mk (QuotientGroup.mk g)),
            f q / (Module.finrank ℂ V : ℂ) = 0 := by
        apply Finset.sum_eq_zero
        intro q hq
        have hconj : IsConj (QuotientGroup.mk g) q :=
          ConjClasses.mk_eq_mk_iff_isConj.mp (Finset.mem_filter.mp hq).2.symm
        rw [← hf_conj hconj, hf_mk, hχ0, zero_mul, zero_div]
      rw [hzero]
      exact isIntegral_zero
    · have hcard :
          (Finset.univ.filter (fun q : G ⧸ Z => ConjClasses.mk q = ConjClasses.mk (QuotientGroup.mk g))).card =
            Nat.card {h : G // IsConj g h} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        symm
        refine Finset.card_bij (fun h _ => QuotientGroup.mk h) ?_ ?_ ?_
        · intro h hh
          have hconj : IsConj g h := (Finset.mem_filter.mp hh).2
          obtain ⟨t, rfl⟩ := isConj_iff.mp hconj
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          apply ConjClasses.mk_eq_mk_iff_isConj.mpr
          rw [isConj_iff]
          refine ⟨QuotientGroup.mk t⁻¹, ?_⟩
          simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_assoc]
        · intro h₁ hh₁ h₂ hh₂ heq
          have hc₁ : IsConj g h₁ := (Finset.mem_filter.mp hh₁).2
          have hc₂ : IsConj g h₂ := (Finset.mem_filter.mp hh₂).2
          have hmem : h₁⁻¹ * h₂ ∈ Z := QuotientGroup.eq.mp heq
          let z : Z := ⟨h₁⁻¹ * h₂, hmem⟩
          have h21 : h₂ = h₁ * (z : G) := by simp [z]
          have hχ1 : ρ.character h₁ = ρ.character g := by
            obtain ⟨t, rfl⟩ := isConj_iff.mp hc₁
            exact ρ.char_conj g t
          have hχ2 : ρ.character h₂ = ρ.character g := by
            obtain ⟨t, rfl⟩ := isConj_iff.mp hc₂
            exact ρ.char_conj g t
          have hμz : (μ z : ℂ) * ρ.character g = ρ.character g := calc
            (μ z : ℂ) * ρ.character g = (μ z : ℂ) * ρ.character h₁ := by rw [hχ1]
            _ = ρ.character (h₁ * (z : G)) := (hchar_mul h₁ z).symm
            _ = ρ.character h₂ := by rw [← h21]
            _ = ρ.character g := hχ2
          have hμ1 : (μ z : ℂ) = 1 :=
            mul_right_cancel₀ hχ0 (by simpa using hμz)
          have hz1 : z = 1 := hμ_inj (by ext; simpa using hμ1)
          have : (z : G) = 1 := congrArg Subtype.val hz1
          rw [h21, this, mul_one]
        · intro q hq
          have hconj : IsConj (QuotientGroup.mk g) q :=
            ConjClasses.mk_eq_mk_iff_isConj.mp (Finset.mem_filter.mp hq).2.symm
          obtain ⟨u, hu⟩ := isConj_iff.mp hconj
          obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective u
          refine ⟨t * g * t⁻¹, ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isConj_iff.mpr ⟨t, rfl⟩⟩
          · simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hu
      have hsum_eq :
          ∑ q ∈ Finset.univ.filter (fun q : G ⧸ Z => ConjClasses.mk q = ConjClasses.mk (QuotientGroup.mk g)),
            f q / (Module.finrank ℂ V : ℂ) =
          ((Nat.card {h : G // IsConj g h} : ℂ) * ρ.character g / (Module.finrank ℂ V : ℂ)) *
            ρ.character g⁻¹ := by
        have hconst : ∀ q ∈ Finset.univ.filter
            (fun q : G ⧸ Z => ConjClasses.mk q = ConjClasses.mk (QuotientGroup.mk g)),
            f q / (Module.finrank ℂ V : ℂ) =
              ρ.character g * ρ.character g⁻¹ / (Module.finrank ℂ V : ℂ) := by
          intro q hq
          have hconj : IsConj (QuotientGroup.mk g) q :=
            ConjClasses.mk_eq_mk_iff_isConj.mp (Finset.mem_filter.mp hq).2.symm
          rw [← hf_conj hconj, hf_mk]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard]
        ring
      rw [hsum_eq]
      exact (isIntegral_classSum_scalar ρ g).mul (isIntegral_character ρ g⁻¹)
  have htot_int : IsIntegral ℤ (∑ q : G ⧸ Z, f q / (Module.finrank ℂ V : ℂ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hsum_int : ∀ s : Finset (ConjClasses (G ⧸ Z)),
        IsIntegral ℤ (∑ c ∈ s, ∑ q ∈ Finset.univ.filter (fun q : G ⧸ Z => ConjClasses.mk q = c),
          f q / (Module.finrank ℂ V : ℂ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using isIntegral_zero
      | @insert c s hcs ih =>
        rw [Finset.sum_insert hcs]
        exact (hclass_int c).add ih
    exact hsum_int Finset.univ
  have hsum_G : ∑ g : G, ρ.character g * ρ.character g⁻¹ = (Nat.card G : ℂ) := by
    have hn : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    let _ := invertibleOfNonzero hn
    have h₁ := Representation.char_orthonormal ρ ρ
    rw [if_pos (show Nonempty (ρ.Equiv ρ) from ⟨.refl ρ⟩)] at h₁
    simpa [mul_inv_cancel_left₀ hn] using congrArg ((Nat.card G : ℂ) * ·) h₁
  have hsum_rel : (Nat.card Z : ℂ) * ∑ q : G ⧸ Z, f q = ∑ g : G, ρ.character g * ρ.character g⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := (QuotientGroup.mk : G → G ⧸ Z))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
    have hcongr : ∀ g ∈ Finset.univ.filter (fun g : G => QuotientGroup.mk (s := Z) g = QuotientGroup.mk g₀),
        ρ.character g * ρ.character g⁻¹ = f (QuotientGroup.mk g₀) := by
      intro g hg
      have hq : QuotientGroup.mk (s := Z) g = QuotientGroup.mk g₀ := (Finset.mem_filter.mp hg).2
      rw [← hq, hf_mk]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard_fib :
        (Finset.univ.filter (fun g : G => QuotientGroup.mk (s := Z) g = QuotientGroup.mk g₀)).card =
          Nat.card Z := by
      rw [Nat.card_eq_fintype_card]
      symm
      refine Finset.card_bij (fun (z : Z) _ => g₀ * (z : G)) ?_ ?_ ?_
      · intro z _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [QuotientGroup.eq]
        simp [z.2]
      · intro z₁ _ z₂ _ h12
        exact Subtype.ext (mul_left_cancel h12)
      · intro g hg
        have hmem : g₀⁻¹ * g ∈ Z := QuotientGroup.eq.mp (Finset.mem_filter.mp hg).2.symm
        exact ⟨⟨g₀⁻¹ * g, hmem⟩, Finset.mem_univ _, by group⟩
    rw [hcard_fib]
  have hcard_mul : Nat.card G = Nat.card Z * Z.index := by
    rw [mul_comm, Subgroup.index_mul_card Z]
  have hZ_ne : (Nat.card Z : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hsum_q : ∑ q : G ⧸ Z, f q = (Z.index : ℂ) := by
    apply mul_left_cancel₀ hZ_ne
    rw [hsum_rel, hsum_G, hcard_mul, Nat.cast_mul]
  have hval : ∑ q : G ⧸ Z, f q / (Module.finrank ℂ V : ℂ) = (Z.index : ℂ) / (Module.finrank ℂ V : ℂ) := by
    rw [← Finset.sum_div, hsum_q]
  rw [hval] at htot_int
  exact nat_dvd_of_isIntegral_div_complex hd_pos htot_int

private lemma finrank_dvd_index_of_normal_prime {L V : Type*} [Group L] [Finite L]
    {p : ℕ} (hp : p.Prime) (A : Subgroup L) [hAnorm : A.Normal] (hAcard : Nat.card A = p)
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ L V) [hρ : ρ.IsIrreducible] :
    Module.finrank ℂ V ∣ A.index := by
  classical
  have : Nontrivial V := nontrivial_of_isIrreducible ρ
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic A := isCyclic_of_prime_card hAcard
  obtain ⟨a, ha_gen⟩ := IsCyclic.exists_generator (α := A)
  have ha_pow_A : a ^ p = 1 := by rw [← hAcard]; exact pow_card_eq_one'
  have ha_pow : (a : L) ^ p = 1 := by exact_mod_cast ha_pow_A
  obtain ⟨ζ₀, hζ₀⟩ := Module.End.exists_eigenvalue (ρ (a : L))
  have hζ₀_pow : ζ₀ ^ p = 1 := by
    have hpow := hζ₀.pow p
    rw [← map_pow, ha_pow, map_one] at hpow
    obtain ⟨v, hv, hvn⟩ := hpow.exists_hasEigenvector
    have hv' : v = ζ₀ ^ p • v := Module.End.mem_eigenspace_iff.mp hv
    exact smul_left_injective ℂ hvn (hv'.symm.trans (one_smul ℂ v).symm)
  let E (ζ : ℂ) : Submodule ℂ V := Module.End.eigenspace (ρ (a : L)) ζ
  have hE0_ne : E ζ₀ ≠ ⊥ := hζ₀
  have hgen_pow : ∀ x : A, ∃ k : ℕ, (x : L) = (a : L) ^ k := by
    intro x
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (ha_gen x)
    rcases le_or_gt (0 : ℤ) n with hnn | hneg
    · refine ⟨n.toNat, ?_⟩
      have h1 : a ^ n.toNat = x := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn, hn]
      exact_mod_cast h1.symm
    · let m : ℕ := (-n).toNat
      have hm : n = -(m : ℤ) := by
        have hnn : 0 ≤ -n := by omega
        have := Int.toNat_of_nonneg hnn
        omega
      have hle : m ≤ p * m := Nat.le_mul_of_pos_left m hp.pos
      refine ⟨p * m - m, ?_⟩
      have h1 : a ^ (p * m - m) = x := by
        rw [← hn, hm, zpow_neg, zpow_natCast]
        symm
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_add, Nat.add_sub_of_le hle, pow_mul, ha_pow_A, one_pow]
      exact_mod_cast h1.symm
  by_cases hζ1 : ζ₀ = 1
  · subst hζ1
    have hE1_inv : ∀ g : L, ∀ v ∈ E 1, ρ g v ∈ E 1 := by
      intro g v hv
      rw [Module.End.mem_eigenspace_iff, one_smul] at hv ⊢
      have hconj_mem : g⁻¹ * (a : L) * g ∈ A := by
        simpa [mul_assoc] using hAnorm.conj_mem (a : L) a.2 g⁻¹
      obtain ⟨k, hk⟩ := hgen_pow ⟨g⁻¹ * (a : L) * g, hconj_mem⟩
      have hcomm : (a : L) * g = g * (a : L) ^ k := by
        have hk' : g⁻¹ * (a : L) * g = (a : L) ^ k := hk
        calc (a : L) * g = g * (g⁻¹ * (a : L) * g) := by group
          _ = g * (a : L) ^ k := by rw [hk']
      have hpow_v : ∀ m : ℕ, ρ ((a : L) ^ m) v = v := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', map_mul]
          change ρ (a : L) (ρ ((a : L) ^ m) v) = v
          rw [ih, hv]
      calc ρ (a : L) (ρ g v) = ρ ((a : L) * g) v := by rw [map_mul]; rfl
        _ = ρ (g * (a : L) ^ k) v := by rw [hcomm]
        _ = ρ g (ρ ((a : L) ^ k) v) := by rw [map_mul]; rfl
        _ = ρ g v := by rw [hpow_v k]
    let S : Subrepresentation ρ :=
      { toSubmodule := E 1
        apply_mem_toSubmodule := hE1_inv }
    have hS_ne : S ≠ ⊥ := by
      intro hbot
      apply hE0_ne
      exact congrArg Subrepresentation.toSubmodule hbot
    have hS_top : S = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top S).resolve_left hS_ne
    have hE1_top : E 1 = ⊤ := congrArg Subrepresentation.toSubmodule hS_top
    have hρA : ∀ x ∈ A, ρ x = 1 := by
      intro x hx
      obtain ⟨k, hk⟩ := hgen_pow ⟨x, hx⟩
      have ha1 : ρ (a : L) = 1 := by
        ext v
        have hv : v ∈ E 1 := by rw [hE1_top]; trivial
        simpa [E, Module.End.mem_eigenspace_iff] using hv
      change ρ x = 1
      rw [show x = (a : L) ^ k from hk, map_pow, ha1, one_pow]
    let ρQ : Representation ℂ (L ⧸ A) V :=
      QuotientGroup.lift A ρ hρA
    have hρQ_irr : ρQ.IsIrreducible := by
      have : Nontrivial (Subrepresentation ρQ) := ⟨⟨⊥, ⊤, fun h =>
        bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩⟩
      refine ⟨fun U => ?_⟩
      let U' : Subrepresentation ρ :=
        { toSubmodule := U.toSubmodule
          apply_mem_toSubmodule := fun g v hv => U.apply_mem_toSubmodule (QuotientGroup.mk g) hv }
      rcases IsSimpleOrder.eq_bot_or_eq_top U' with hbot | htop
      · left
        exact Subrepresentation.toSubmodule_injective
          (show U.toSubmodule = (⊥ : Subrepresentation ρQ).toSubmodule from
            congrArg (Subrepresentation.toSubmodule (ρ := ρ)) hbot)
      · right
        exact Subrepresentation.toSubmodule_injective
          (show U.toSubmodule = (⊤ : Subrepresentation ρQ).toSubmodule from
            congrArg (Subrepresentation.toSubmodule (ρ := ρ)) htop)
    have hdvd := finrank_dvd_index_of_scalar_inj
      (G := L ⧸ A) (Z := ⊥) (by simp) ρQ
      (μ := 1) (fun x y _ => Subsingleton.elim x y)
      (fun z => by
        have hz : (z : L ⧸ A) = 1 := z.2
        ext v
        simp [hz])
    have hidx : (⊥ : Subgroup (L ⧸ A)).index = A.index := by
      rw [Subgroup.index_bot, Subgroup.index_eq_card]
    rwa [hidx] at hdvd
  · have hζ_ord : orderOf ζ₀ = p := by
      have hdvd : orderOf ζ₀ ∣ p := orderOf_dvd_of_pow_eq_one hζ₀_pow
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
      · exact absurd (orderOf_eq_one_iff.mp h1) hζ1
      · exact hp'
    let I : Subgroup L := Subgroup.centralizer (A : Set L)
    have hAI : A ≤ I := by
      intro x hx y hy
      obtain ⟨k₁, hk₁⟩ := hgen_pow ⟨x, hx⟩
      obtain ⟨k₂, hk₂⟩ := hgen_pow ⟨y, hy⟩
      have hx' : x = (a : L) ^ k₁ := hk₁
      have hy' : y = (a : L) ^ k₂ := hk₂
      rw [hx', hy', ← pow_add, ← pow_add, add_comm]
    have hInorm : I.Normal :=
      { conj_mem := fun h hh g => by
          intro x hx
          have hgx : g⁻¹ * x * g ∈ A := by
            simpa [mul_assoc] using hAnorm.conj_mem x hx g⁻¹
          have hc := hh (g⁻¹ * x * g) hgx
          calc x * (g * h * g⁻¹) = g * ((g⁻¹ * x * g) * h) * g⁻¹ := by group
            _ = g * (h * (g⁻¹ * x * g)) * g⁻¹ := by rw [hc]
            _ = g * h * g⁻¹ * x := by group }
    have hmap_eig (g : L) : ∃ k : ℕ, g⁻¹ * (a : L) * g = (a : L) ^ k ∧
        (E ζ₀).map (ρ g) ≤ E (ζ₀ ^ k) := by
      have hconj_mem : g⁻¹ * (a : L) * g ∈ A := by
        simpa [mul_assoc] using hAnorm.conj_mem (a : L) a.2 g⁻¹
      obtain ⟨k, hk⟩ := hgen_pow ⟨g⁻¹ * (a : L) * g, hconj_mem⟩
      refine ⟨k, hk, ?_⟩
      rintro w ⟨v, hv, rfl⟩
      simp only [SetLike.mem_coe, E, Module.End.mem_eigenspace_iff] at hv ⊢
      have hpow_v : ∀ m : ℕ, ρ ((a : L) ^ m) v = ζ₀ ^ m • v := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', map_mul]
          change ρ (a : L) (ρ ((a : L) ^ m) v) = _
          rw [ih, map_smul, hv, smul_smul, mul_comm, pow_succ']
      have hcomm : (a : L) * g = g * (a : L) ^ k := by
        have hk' : g⁻¹ * (a : L) * g = (a : L) ^ k := hk
        calc (a : L) * g = g * (g⁻¹ * (a : L) * g) := by group
          _ = g * (a : L) ^ k := by rw [hk']
      calc ρ (a : L) (ρ g v) = ρ ((a : L) * g) v := by rw [map_mul]; rfl
        _ = ρ (g * (a : L) ^ k) v := by rw [hcomm]
        _ = ρ g (ρ ((a : L) ^ k) v) := by rw [map_mul]; rfl
        _ = ρ g (ζ₀ ^ k • v) := by rw [hpow_v k]
        _ = ζ₀ ^ k • ρ g v := map_smul _ _ _
    have hI_pres (h : L) (hh : h ∈ I) : (E ζ₀).map (ρ h) = E ζ₀ := by
      have hc : (a : L) * h = h * (a : L) := hh (a : L) a.2
      have hle : ∀ u : L, (a : L) * u = u * (a : L) → (E ζ₀).map (ρ u) ≤ E ζ₀ := by
        rintro u hu w ⟨v, hv, rfl⟩
        simp only [SetLike.mem_coe, E, Module.End.mem_eigenspace_iff] at hv ⊢
        calc ρ (a : L) (ρ u v) = ρ ((a : L) * u) v := by rw [map_mul]; rfl
          _ = ρ (u * (a : L)) v := by rw [hu]
          _ = ρ u (ρ (a : L) v) := by rw [map_mul]; rfl
          _ = ρ u (ζ₀ • v) := by rw [hv]
          _ = ζ₀ • ρ u v := map_smul _ _ _
      apply le_antisymm (hle h hc)
      intro v hv
      have hcinv : (a : L) * h⁻¹ = h⁻¹ * (a : L) := by
        calc (a : L) * h⁻¹ = h⁻¹ * (h * (a : L)) * h⁻¹ := by group
          _ = h⁻¹ * ((a : L) * h) * h⁻¹ := by rw [← hc]
          _ = h⁻¹ * (a : L) := by group
      refine ⟨ρ h⁻¹ v, hle h⁻¹ hcinv ⟨v, hv, rfl⟩, ?_⟩
      change (ρ h * ρ h⁻¹) v = v
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    let W : L ⧸ I → Submodule ℂ V := fun q =>
      Quotient.liftOn' q (fun g : L => (E ζ₀).map (ρ g)) (by
        intro g₁ g₂ hrel
        rw [QuotientGroup.leftRel_apply] at hrel
        have heq : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
        conv_rhs => rw [heq, map_mul]
        change (E ζ₀).map (ρ g₁) = (E ζ₀).map (ρ g₁ ∘ₗ ρ (g₁⁻¹ * g₂))
        rw [Submodule.map_comp, hI_pres _ hrel])
    have hW_mk (g : L) : W (QuotientGroup.mk g) = (E ζ₀).map (ρ g) := rfl
    have hW_indep : iSupIndep W := by
      have heig_choose (q : L ⧸ I) : ∃ ζ : ℂ, W q ≤ E ζ ∧
          ∀ g : L, QuotientGroup.mk g = q →
            ∃ k : ℕ, g⁻¹ * (a : L) * g = (a : L) ^ k ∧ ζ = ζ₀ ^ k := by
        obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨k₀, hk₀, hle₀⟩ := hmap_eig g₀
        refine ⟨ζ₀ ^ k₀, hle₀, fun g hg => ?_⟩
        obtain ⟨k, hk, _⟩ := hmap_eig g
        have hmem : g₀⁻¹ * g ∈ I := QuotientGroup.eq.mp hg.symm
        have hcomm : g * g₀⁻¹ ∈ I := by
          have := hInorm.conj_mem (g₀⁻¹ * g) hmem g
          simpa [mul_assoc] using this
        have haeq : g⁻¹ * (a : L) * g = g₀⁻¹ * (a : L) * g₀ := by
          have hc := hcomm (a : L) a.2
          calc g⁻¹ * (a : L) * g = g⁻¹ * ((a : L) * (g * g₀⁻¹)) * g₀ := by group
            _ = g⁻¹ * ((g * g₀⁻¹) * (a : L)) * g₀ := by rw [hc]
            _ = g₀⁻¹ * (a : L) * g₀ := by group
        have hpow_eq : (a : L) ^ k = (a : L) ^ k₀ := by rw [← hk, haeq, hk₀]
        have ha_ord : orderOf (a : L) = p := by
          have hdvd : orderOf (a : L) ∣ p := orderOf_dvd_of_pow_eq_one ha_pow
          rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
          · exfalso
            have ha1 : a = 1 := Subtype.ext (orderOf_eq_one_iff.mp h1)
            have hsub : Subsingleton A := ⟨fun x y => by
              obtain ⟨k₁, hk₁⟩ := hgen_pow x
              obtain ⟨k₂, hk₂⟩ := hgen_pow y
              apply Subtype.ext
              rw [hk₁, hk₂, show (a : L) = 1 from congrArg Subtype.val ha1, one_pow, one_pow]⟩
            have hcard1 : Nat.card A = 1 := Nat.card_unique
            have := hp.one_lt
            omega
          · exact hp'
        have hmod : k ≡ k₀ [MOD p] := by
          rw [← ha_ord]
          exact pow_eq_pow_iff_modEq.mp hpow_eq
        refine ⟨k, hk, ?_⟩
        calc ζ₀ ^ k₀ = ζ₀ ^ (p * (k₀ / p) + k₀ % p) := by rw [Nat.div_add_mod]
          _ = (ζ₀ ^ p) ^ (k₀ / p) * ζ₀ ^ (k₀ % p) := by rw [pow_add, pow_mul]
          _ = ζ₀ ^ (k₀ % p) := by rw [hζ₀_pow, one_pow, one_mul]
          _ = ζ₀ ^ (k % p) := by rw [hmod.symm]
          _ = (ζ₀ ^ p) ^ (k / p) * ζ₀ ^ (k % p) := by rw [hζ₀_pow, one_pow, one_mul]
          _ = ζ₀ ^ (p * (k / p) + k % p) := by rw [pow_add, pow_mul]
          _ = ζ₀ ^ k := by rw [Nat.div_add_mod]
      choose ζ hWle hζspec using heig_choose
      have hζ_inj : Function.Injective ζ := by
        intro q₁ q₂ h12
        obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
        obtain ⟨k₁, hk₁, hζ₁⟩ := hζspec (QuotientGroup.mk g₁) g₁ rfl
        obtain ⟨k₂, hk₂, hζ₂⟩ := hζspec (QuotientGroup.mk g₂) g₂ rfl
        have hpow_ζ : ζ₀ ^ k₁ = ζ₀ ^ k₂ := by rw [← hζ₁, ← hζ₂, h12]
        have hmod : k₁ % p = k₂ % p := by
          have hζ_ne : ζ₀ ≠ 0 := by
            intro h0
            rw [h0, zero_pow hp.ne_zero] at hζ₀_pow
            exact zero_ne_one hζ₀_pow
          have hred (m : ℕ) : ζ₀ ^ m = ζ₀ ^ (m % p) := by
            calc ζ₀ ^ m = ζ₀ ^ (p * (m / p) + m % p) := by rw [Nat.div_add_mod]
              _ = (ζ₀ ^ p) ^ (m / p) * ζ₀ ^ (m % p) := by rw [pow_add, pow_mul]
              _ = ζ₀ ^ (m % p) := by rw [hζ₀_pow, one_pow, one_mul]
          have hreq : ζ₀ ^ (k₁ % p) = ζ₀ ^ (k₂ % p) := by rwa [hred k₁, hred k₂] at hpow_ζ
          have hlt1 : k₁ % p < p := Nat.mod_lt k₁ hp.pos
          have hlt2 : k₂ % p < p := Nat.mod_lt k₂ hp.pos
          have hdiff (r₁ r₂ : ℕ) (hle : r₁ ≤ r₂) (hr2 : r₂ < p) (heq : ζ₀ ^ r₁ = ζ₀ ^ r₂) :
              r₁ = r₂ := by
            have h1 : ζ₀ ^ (r₂ - r₁) = 1 := by
              apply mul_left_cancel₀ (pow_ne_zero r₁ hζ_ne)
              rw [← pow_add, Nat.add_sub_of_le hle, mul_one, heq]
            have hdvd : p ∣ r₂ - r₁ := by
              rw [← hζ_ord]
              exact orderOf_dvd_of_pow_eq_one h1
            have hzero : r₂ - r₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
            omega
          rcases le_total (k₁ % p) (k₂ % p) with hle | hle
          · exact hdiff _ _ hle hlt2 hreq
          · exact (hdiff _ _ hle hlt1 hreq.symm).symm
        have hpow_a : (a : L) ^ k₁ = (a : L) ^ k₂ := by
          calc (a : L) ^ k₁ = (a : L) ^ (p * (k₁ / p) + k₁ % p) := by rw [Nat.div_add_mod]
            _ = ((a : L) ^ p) ^ (k₁ / p) * (a : L) ^ (k₁ % p) := by rw [pow_add, pow_mul]
            _ = (a : L) ^ (k₁ % p) := by rw [ha_pow, one_pow, one_mul]
            _ = (a : L) ^ (k₂ % p) := by rw [hmod]
            _ = ((a : L) ^ p) ^ (k₂ / p) * (a : L) ^ (k₂ % p) := by rw [ha_pow, one_pow, one_mul]
            _ = (a : L) ^ (p * (k₂ / p) + k₂ % p) := by rw [pow_add, pow_mul]
            _ = (a : L) ^ k₂ := by rw [Nat.div_add_mod]
        have haeq : g₁⁻¹ * (a : L) * g₁ = g₂⁻¹ * (a : L) * g₂ := by
          rw [hk₁, hk₂, hpow_a]
        have hcomm_a : (a : L) * (g₁ * g₂⁻¹) = (g₁ * g₂⁻¹) * (a : L) := by
          calc (a : L) * (g₁ * g₂⁻¹) = g₁ * (g₁⁻¹ * (a : L) * g₁) * g₂⁻¹ := by group
            _ = g₁ * (g₂⁻¹ * (a : L) * g₂) * g₂⁻¹ := by rw [haeq]
            _ = g₁ * g₂⁻¹ * (a : L) := by group
        have hmem_inv : g₁ * g₂⁻¹ ∈ I := by
          intro x hx
          obtain ⟨m, hm⟩ := hgen_pow ⟨x, hx⟩
          have hx' : x = (a : L) ^ m := hm
          rw [hx']
          exact Commute.pow_left hcomm_a m
        have hmem : g₁⁻¹ * g₂ ∈ I := by
          have h1 : (g₁ * g₂⁻¹)⁻¹ ∈ I := I.inv_mem hmem_inv
          have h2 := hInorm.conj_mem _ h1 g₁⁻¹
          simpa [mul_assoc] using h2
        exact QuotientGroup.eq.mpr hmem
      exact (Module.End.eigenspaces_iSupIndep (ρ (a : L))).comp hζ_inj |>.mono hWle
    have hW_sup : ⨆ q : L ⧸ I, W q = ⊤ := by
      let S : Subrepresentation ρ :=
        { toSubmodule := ⨆ q : L ⧸ I, W q
          apply_mem_toSubmodule := fun h v hv => by
            have hle : (⨆ q : L ⧸ I, W q).map (ρ h) ≤ ⨆ q : L ⧸ I, W q := by
              rw [Submodule.map_iSup]
              refine iSup_le fun q => ?_
              obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
              rw [hW_mk]
              have hcomp : ((E ζ₀).map (ρ g)).map (ρ h) = W (QuotientGroup.mk (h * g)) := by
                rw [hW_mk, ← Submodule.map_comp]
                congr 1
                rw [map_mul]
                rfl
              rw [hcomp]
              exact le_iSup W (QuotientGroup.mk (h * g))
            exact hle ⟨v, hv, rfl⟩ }
      have hS_ne : S ≠ ⊥ := by
        intro hbot
        apply hE0_ne
        have hle : E ζ₀ ≤ S.toSubmodule := by
          have : E ζ₀ = W (QuotientGroup.mk 1) := by
            rw [hW_mk, map_one]
            exact (Submodule.map_id (E ζ₀)).symm
          rw [this]
          exact le_iSup W (QuotientGroup.mk 1)
        rw [congrArg Subrepresentation.toSubmodule hbot] at hle
        exact le_bot_iff.mp hle
      exact congrArg Subrepresentation.toSubmodule
        ((IsSimpleOrder.eq_bot_or_eq_top S).resolve_left hS_ne)
    let _ : Fintype (L ⧸ I) := Fintype.ofFinite (L ⧸ I)
    have hfin_eq : Module.finrank ℂ V = I.index * Module.finrank ℂ (E ζ₀) := by
      have hfin_biSup : ∀ s : Finset (L ⧸ I),
          Module.finrank ℂ (⨆ q ∈ s, W q : Submodule ℂ V) =
            ∑ q ∈ s, Module.finrank ℂ (W q) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.sum_insert hx, ← ih]
          have hsup : (⨆ q ∈ insert x s, W q : Submodule ℂ V) = W x ⊔ ⨆ q ∈ s, W q := by
            simp [iSup_or, iSup_sup_eq]
          have hdisj : Disjoint (W x) (⨆ q ∈ s, W q) := by
            have hd := hW_indep.disjoint_biSup (show x ∉ (s : Set (L ⧸ I)) from hx)
            simpa only [Finset.mem_coe] using hd
          have hadd := Submodule.finrank_sup_add_finrank_inf_eq (W x) (⨆ q ∈ s, W q)
          rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
          rw [hsup, hadd]
      have h1 : Module.finrank ℂ (⨆ q : L ⧸ I, W q : Submodule ℂ V) =
          ∑ q : L ⧸ I, Module.finrank ℂ (W q) := by
        have h := hfin_biSup Finset.univ
        have huniv : (⨆ q ∈ (Finset.univ : Finset (L ⧸ I)), W q : Submodule ℂ V) = ⨆ q : L ⧸ I, W q := by
          simp
        rw [huniv] at h
        exact h
      rw [hW_sup, finrank_top] at h1
      have h2 : ∀ q : L ⧸ I, Module.finrank ℂ (W q) = Module.finrank ℂ (E ζ₀) := by
        intro q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        rw [hW_mk]
        let e : V ≃ₗ[ℂ] V := LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
          (by ext v; change (ρ g * ρ g⁻¹) v = v; rw [← map_mul, mul_inv_cancel, map_one]; rfl)
          (by ext v; change (ρ g⁻¹ * ρ g) v = v; rw [← map_mul, inv_mul_cancel, map_one]; rfl)
        exact LinearEquiv.finrank_eq (e.submoduleMap (E ζ₀)).symm
      rw [Finset.sum_congr rfl (fun q _ => h2 q), Finset.sum_const, Finset.card_univ,
        smul_eq_mul, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card] at h1
      exact h1
    let ρI : Representation ℂ I (E ζ₀) :=
      { toFun := fun h =>
          (ρ (h : L)).restrict (fun v hv => by
            rw [← hI_pres h.1 h.2]
            exact ⟨v, hv, rfl⟩)
        map_one' := by ext v; simp
        map_mul' := fun h₁ h₂ => by ext v; simp [map_mul] }
    have hρI_irr : ρI.IsIrreducible := by
      have hE0_nt : Nontrivial (E ζ₀) := by
        rw [Submodule.nontrivial_iff_ne_bot]
        exact hE0_ne
      have : Nontrivial (Subrepresentation ρI) := ⟨⟨⊥, ⊤, fun h =>
        bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩⟩
      refine ⟨fun U => ?_⟩
      by_cases hU0 : U = ⊥
      · exact Or.inl hU0
      · right
        let U₀ : Submodule ℂ V := U.toSubmodule.map (E ζ₀).subtype
        have hU₀_le : U₀ ≤ E ζ₀ := Submodule.map_subtype_le _ _
        have hU₀_ne : U₀ ≠ ⊥ := by
          intro hbot
          apply hU0
          apply Subrepresentation.toSubmodule_injective
          change U.toSubmodule = ⊥
          rw [eq_bot_iff]
          intro v hv
          have hv0 : (v : V) ∈ U₀ := ⟨v, hv, rfl⟩
          rw [hbot] at hv0
          exact Subtype.ext hv0
        let M : Subrepresentation ρ :=
          { toSubmodule := ⨆ g : L, U₀.map (ρ g)
            apply_mem_toSubmodule := fun h v hv => by
              have hle : (⨆ g : L, U₀.map (ρ g)).map (ρ h) ≤ ⨆ g : L, U₀.map (ρ g) := by
                rw [Submodule.map_iSup]
                refine iSup_le fun g => ?_
                have hcomp : (U₀.map (ρ g)).map (ρ h) = U₀.map (ρ (h * g)) := by
                  rw [← Submodule.map_comp]
                  congr 1
                  rw [map_mul]
                  rfl
                rw [hcomp]
                exact le_iSup (fun x : L => U₀.map (ρ x)) (h * g)
              exact hle ⟨v, hv, rfl⟩ }
        have hM_ne : M ≠ ⊥ := by
          intro hbot
          apply hU₀_ne
          have hle : U₀ ≤ M.toSubmodule := by
            have : U₀ = U₀.map (ρ 1) := by
              rw [map_one]
              exact (Submodule.map_id U₀).symm
            rw [this]
            exact le_iSup (fun x : L => U₀.map (ρ x)) 1
          rw [congrArg Subrepresentation.toSubmodule hbot] at hle
          exact le_bot_iff.mp hle
        have hM_top : M.toSubmodule = ⊤ :=
          congrArg Subrepresentation.toSubmodule
            ((IsSimpleOrder.eq_bot_or_eq_top M).resolve_left hM_ne)
        have hM_le : M.toSubmodule ≤ U₀ ⊔ ⨆ (q : L ⧸ I) (_ : q ≠ 1), W q := by
          refine iSup_le fun g => ?_
          by_cases hg : g ∈ I
          · refine le_trans ?_ le_sup_left
            rintro w ⟨_, ⟨v, hv, rfl⟩, rfl⟩
            exact ⟨ρI ⟨g, hg⟩ v, U.apply_mem_toSubmodule ⟨g, hg⟩ hv, rfl⟩
          · refine le_trans ?_ le_sup_right
            have hqne : QuotientGroup.mk (s := I) g ≠ 1 := by
              intro h1
              exact hg ((QuotientGroup.eq_one_iff g).mp h1)
            refine le_trans (Submodule.map_mono hU₀_le) ?_
            rw [← hW_mk g]
            exact le_iSup₂ (f := fun (q : L ⧸ I) (_ : q ≠ 1) => W q) (QuotientGroup.mk g) hqne
        have hdisj : Disjoint (W 1) (⨆ (q : L ⧸ I) (_ : q ≠ 1), W q) :=
          hW_indep.disjoint_biSup (show (1 : L ⧸ I) ∉ {q : L ⧸ I | q ≠ 1} from fun h => h rfl)
        have hW1 : W 1 = E ζ₀ := by
          change W (QuotientGroup.mk 1) = E ζ₀
          rw [hW_mk, map_one]
          exact Submodule.map_id (E ζ₀)
        have hE0_le_U0 : E ζ₀ ≤ U₀ := by
          intro v hv
          have hvM : v ∈ U₀ ⊔ ⨆ (q : L ⧸ I) (_ : q ≠ 1), W q := hM_le (by rw [hM_top]; trivial)
          rcases Submodule.mem_sup.mp hvM with ⟨u, hu, w, hw, rfl⟩
          have hwE : w ∈ E ζ₀ := by
            have := (E ζ₀).sub_mem hv (hU₀_le hu)
            simpa using this
          have hw0 : w = 0 := by
            have hmem_inf : w ∈ W 1 ⊓ ⨆ (q : L ⧸ I) (_ : q ≠ 1), W q := ⟨hW1 ▸ hwE, hw⟩
            rw [hdisj.eq_bot] at hmem_inf
            exact hmem_inf
          simpa [hw0] using hu
        apply Subrepresentation.toSubmodule_injective
        change U.toSubmodule = ⊤
        rw [eq_top_iff]
        intro v _
        have hv : (v : V) ∈ U₀ := hE0_le_U0 v.2
        rcases hv with ⟨u, hu, huv⟩
        have : u = v := Subtype.ext huv
        rwa [← this]
    let Z : Subgroup I := A.subgroupOf I
    have hZ_center : Z ≤ Subgroup.center I := by
      intro z hz
      rw [Subgroup.mem_center_iff]
      intro h
      ext
      exact (h.2 z.1 hz).symm
    have hZ_card : Nat.card Z = p := by
      have hle : A ≤ I := hAI
      have hcard_eq : Nat.card Z = Nat.card A := by
        apply Nat.card_congr
        exact
          { toFun := fun z => ⟨z.1.1, z.2⟩
            invFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hcard_eq, hAcard]
    have hscalar_Z : ∀ z : Z, ∃ c : ℂˣ, ρI (z : I) = (c : ℂ) • LinearMap.id := by
      intro z
      obtain ⟨k, hk⟩ := hgen_pow ⟨z.1.1, z.2⟩
      have hζ_ne : ζ₀ ≠ 0 := by
        intro h0
        rw [h0, zero_pow hp.ne_zero] at hζ₀_pow
        exact zero_ne_one hζ₀_pow
      refine ⟨Units.mk0 (ζ₀ ^ k) (pow_ne_zero k hζ_ne), ?_⟩
      ext v
      simp only [ρI, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.restrict_apply,
        LinearMap.smul_apply, LinearMap.id_apply, Units.val_mk0]
      change ρ z.1.1 v.1 = ζ₀ ^ k • v.1
      have hpow_v : ∀ m : ℕ, ρ ((a : L) ^ m) v.1 = ζ₀ ^ m • v.1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', map_mul]
          change ρ (a : L) (ρ ((a : L) ^ m) v.1) = _
          rw [ih, map_smul, Module.End.mem_eigenspace_iff.mp v.2, smul_smul, mul_comm, pow_succ']
      rw [show (z.1.1 : L) = (a : L) ^ k from hk, hpow_v k]
    choose μfun hμfun using hscalar_Z
    have hE0_nt : Nontrivial (E ζ₀) := by
      rw [Submodule.nontrivial_iff_ne_bot]
      exact hE0_ne
    let μ : Z →* ℂˣ :=
      { toFun := μfun
        map_one' := by
          obtain ⟨v, hv⟩ := exists_ne (0 : E ζ₀)
          have h1 := congrArg (fun f : E ζ₀ →ₗ[ℂ] E ζ₀ => f v) (hμfun 1)
          simp only [Subgroup.coe_one, map_one, LinearMap.smul_apply, LinearMap.id_apply] at h1
          change v = (μfun 1 : ℂ) • v at h1
          ext
          exact (smul_left_injective ℂ hv (h1.symm.trans (one_smul ℂ v).symm))
        map_mul' := fun z₁ z₂ => by
          obtain ⟨v, hv⟩ := exists_ne (0 : E ζ₀)
          have h12 := congrArg (fun f : E ζ₀ →ₗ[ℂ] E ζ₀ => f v) (hμfun (z₁ * z₂))
          rw [Subgroup.coe_mul, map_mul] at h12
          change ρI z₁ (ρI z₂ v) = _ at h12
          rw [hμfun z₁, hμfun z₂] at h12
          simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul] at h12
          ext
          exact (smul_left_injective ℂ hv h12).symm }
    have hμ_inj : Function.Injective μ := by
      rw [← MonoidHom.ker_eq_bot_iff]
      have hker_dvd : Nat.card μ.ker ∣ p := by
        rw [← hZ_card]
        exact Subgroup.card_subgroup_dvd_card μ.ker
      rcases hp.eq_one_or_self_of_dvd _ hker_dvd with h1 | hp'
      · exact Subgroup.eq_bot_of_card_eq μ.ker h1
      · exfalso
        have hker_top : μ.ker = ⊤ := Subgroup.eq_top_of_card_eq μ.ker (hp'.trans hZ_card.symm)
        let za : Z := ⟨⟨(a : L), hAI a.2⟩, a.2⟩
        have hza_ker : μ za = 1 := by
          have : za ∈ μ.ker := by rw [hker_top]; trivial
          exact this
        obtain ⟨v, hv⟩ := exists_ne (0 : E ζ₀)
        have h1 := congrArg (fun f : E ζ₀ →ₗ[ℂ] E ζ₀ => f v) (hμfun za)
        have hval : (μ za : ℂ) = 1 := by rw [hza_ker]; rfl
        have hval' : (μfun za : ℂ) = 1 := hval
        rw [hval', one_smul] at h1
        have hv1 : ρ (a : L) v.1 = v.1 := congrArg Subtype.val h1
        have hv2 : ρ (a : L) v.1 = ζ₀ • v.1 := Module.End.mem_eigenspace_iff.mp v.2
        have hv_ne : (v : V) ≠ 0 := fun h0 => hv (Subtype.ext h0)
        have : ζ₀ = 1 := smul_left_injective ℂ hv_ne ((hv2.symm.trans hv1).trans (one_smul ℂ (v : V)).symm)
        exact hζ1 this
    have hdvd_I : Module.finrank ℂ (E ζ₀) ∣ Z.index :=
      finrank_dvd_index_of_scalar_inj Z hZ_center ρI μ hμ_inj hμfun
    have hidx_mul : I.index * Z.index = A.index := by
      have h1 : Nat.card L = Nat.card A * A.index := by
        rw [mul_comm, Subgroup.index_mul_card A]
      have h2 : Nat.card L = Nat.card I * I.index := by
        rw [mul_comm, Subgroup.index_mul_card I]
      have h3 : Nat.card I = Nat.card Z * Z.index := by
        rw [mul_comm, Subgroup.index_mul_card Z]
      rw [h3, hZ_card, ← hAcard] at h2
      have hA_pos : 0 < Nat.card A := Nat.card_pos
      have : Nat.card A * (I.index * Z.index) = Nat.card A * A.index := by
        calc Nat.card A * (I.index * Z.index)
            = Nat.card A * Z.index * I.index := by ring
          _ = Nat.card L := h2.symm
          _ = Nat.card A * A.index := h1
      exact mul_left_cancel₀ hA_pos.ne' this
    rw [hfin_eq, ← hidx_mul]
    exact mul_dvd_mul_left I.index hdvd_I

end ItoPrime

theorem omaChildProof0 : OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro L _ _ p _ hp hv A hAnorm hAcard φ hpdvd
  obtain ⟨ρ, hρ, _⟩ := φ.realized
  have hdvd : Module.finrank ℂ (Fin φ.degree → ℂ) ∣ A.index :=
    finrank_dvd_index_of_normal_prime hp A hAcard ρ
  rw [Module.finrank_fin_fun] at hdvd
  have hp_idx : p ∣ A.index := dvd_trans hpdvd hdvd
  have hmul : Nat.card L = p * A.index := by
    rw [← hAcard, mul_comm, Subgroup.index_mul_card A]
  have hsq : p ^ 2 ∣ Nat.card L := by
    rw [sq, hmul]
    exact mul_dvd_mul_left p hp_idx
  have hL_ne : Nat.card L ≠ 0 := Nat.card_pos.ne'
  have : Fact p.Prime := ⟨hp⟩
  have hle : 2 ≤ padicValNat p (Nat.card L) :=
    (padicValNat_dvd_iff_le hL_ne).mp hsq
  omega

end

section

-- Step wp-dade-s-conjecture.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction wp-dade-s-conjecture.R1.H2.R1.H2.R1.H1.R1
-- Credit: @benfavre

open OMA.S_wp_dade_s_conjecture
open scoped BigOperators


theorem omaChildProof1 : OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro L _ _ p _ hp hv A hAnorm hAcard φ hpdvd
  obtain ⟨ρ, hρ, _⟩ := φ.realized
  have hdvd : Module.finrank ℂ (Fin φ.degree → ℂ) ∣ A.index :=
    finrank_dvd_index_of_normal_prime hp A hAcard ρ
  rw [Module.finrank_fin_fun] at hdvd
  have hp_idx : p ∣ A.index := dvd_trans hpdvd hdvd
  have hmul : Nat.card L = p * A.index := by
    rw [← hAcard, mul_comm, Subgroup.index_mul_card A]
  have hsq : p ^ 2 ∣ Nat.card L := by
    rw [sq, hmul]
    exact mul_dvd_mul_left p hp_idx
  have hL_ne : Nat.card L ≠ 0 := Nat.card_pos.ne'
  have : Fact p.Prime := ⟨hp⟩
  have hle : 2 ≤ padicValNat p (Nat.card L) :=
    (padicValNat_dvd_iff_le hL_ne).mp hsq
  omega

end

theorem OMA.solution : OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1.H1 :=
  OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1_H1_R1.main _root_.omaChildProof0 _root_.omaChildProof1
