import OMAReductions.R_arxiv_2608_27718_R1_H1_R1

-- Credit: @dchaplinsky
/-!
Use a singularity test with integer coefficients. A nonzero integer labelling
whose sum over every translate of the class is zero gives a nonzero vector
in the kernel of the class operator. Extract a minimal positive dimension
representation killed by this operator, and take its trace. The argument
works for every finite group and uses no classification of irreducibles.

See Defant, Hariharan, Lau and Ono, arXiv:2608.27718, Prop. 3.1 (Duro)
and Sec. 7 for the distinction between long cycles and the remaining pairs.
-/

namespace OMA.R_arxiv_2608_27718_R1_H1_R1_H2_R1

open OMA.S_arxiv_2608_27718
open Representation

section ClassOperator
variable {G : Type} [Group G] [Fintype G]

/-- Restrict to a stable space where the operator vanishes, then choose coordinates. -/
theorem restrictCoords {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (σ : G) (U : Subrepresentation ρ)
    (hu : U.toSubmodule ≠ ⊥)
    (hz : ∀ v ∈ U.toSubmodule, (∑ g : G, ρ (g * σ * g⁻¹) v) = 0) :
    0 < Module.finrank ℂ U.toSubmodule ∧
    ∃ τ : Representation ℂ G (Fin (Module.finrank ℂ U.toSubmodule) → ℂ),
      (∑ g : G, τ (g * σ * g⁻¹)) = 0 := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv, hne⟩ := (Submodule.ne_bot_iff _).mp hu
    exact Module.finrank_pos_iff.mpr ⟨⟨⟨v, hv⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
  · have hs : (∑ g : G, U.toRepresentation (g * σ * g⁻¹)) = 0 := by
      apply LinearMap.ext
      intro v
      rw [LinearMap.sum_apply, LinearMap.zero_apply]
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact hz v.val v.property
    let e := (Module.finBasis ℂ U.toSubmodule).equivFun
    let c := LinearEquiv.conjAlgEquiv ℂ e
    refine ⟨c.toAlgHom.toMonoidHom.comp U.toRepresentation, ?_⟩
    change (∑ g : G, c (U.toRepresentation (g * σ * g⁻¹))) = 0
    rw [← map_sum, hs, map_zero]

/-- Among nonzero representations killed by the operator, take one of least dimension. -/
theorem findVanishing (σ : G)
    (h : ∃ d : ℕ, 0 < d ∧ ∃ τ : Representation ℂ G (Fin d → ℂ),
      (∑ g : G, τ (g * σ * g⁻¹)) = 0) :
    ∃ d : ℕ, ∃ τ : Representation ℂ G (Fin d → ℂ),
      τ.IsIrreducible ∧ τ.character σ = 0 := by
  classical
  let d := Nat.find h
  obtain ⟨hd, τ, hz⟩ := Nat.find_spec h
  refine ⟨d, τ, ?_, ?_⟩
  · let _ : NeZero d := ⟨Nat.ne_of_gt hd⟩
    apply (isSimpleOrder_iff _).mpr
    refine ⟨⟨⟨⊥, ⊤, ?_⟩⟩, ?_⟩
    · intro he
      have hb : (⊥ : Submodule ℂ (Fin d → ℂ)) = ⊤ :=
        congrArg Subrepresentation.toSubmodule he
      exact bot_ne_top hb
    · intro U
      by_cases hb : U.toSubmodule = ⊥
      · exact Or.inl (Subrepresentation.toSubmodule_injective hb)
      right
      apply Subrepresentation.toSubmodule_injective
      change U.toSubmodule = ⊤
      by_contra ht
      have hlt : Module.finrank ℂ U.toSubmodule < d := by
        simpa only [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_lt ht
      apply (Nat.not_le_of_lt hlt)
      apply Nat.find_min' h
      apply restrictCoords τ σ U hb
      intro v _
      rw [← LinearMap.sum_apply, hz, LinearMap.zero_apply]
  · have ht := congrArg (LinearMap.trace ℂ (Fin d → ℂ)) hz
    rw [map_sum, map_zero] at ht
    change (∑ g : G, τ.character (g * σ * g⁻¹)) = 0 at ht
    simpa [nsmul_eq_mul, Fintype.card_ne_zero] using ht

/-- A nonzero vector killed by the operator suffices. Its kernel is stable
because the sum over conjugating elements commutes with every group element. -/
theorem kernelWitness {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (σ : G) (v : V) (hv : v ≠ 0)
    (hz : (∑ g : G, ρ (g * σ * g⁻¹) v) = 0) :
    ∃ d : ℕ, ∃ τ : Representation ℂ G (Fin d → ℂ),
      τ.IsIrreducible ∧ τ.character σ = 0 := by
  classical
  let L := ∑ g : G, ρ (g * σ * g⁻¹)
  have he (h : G) (w : V) : L (ρ h w) = ρ h (L w) := by
    unfold L
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft h)
    intro g
    change ρ h (ρ (g * σ * g⁻¹) w) = ρ (h * g * σ * (h * g)⁻¹) (ρ h w)
    have hg : h * g * σ * (h * g)⁻¹ * h = h * (g * σ * g⁻¹) := by group
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hg]
  let U : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker L
      apply_mem_toSubmodule := by
        intro h w hw
        rw [LinearMap.mem_ker, he, LinearMap.mem_ker.mp hw, map_zero] }
  apply findVanishing σ
  refine ⟨Module.finrank ℂ U.toSubmodule, restrictCoords ρ σ U ?_ ?_⟩
  · apply (Submodule.ne_bot_iff _).mpr
    exact ⟨v, LinearMap.mem_ker.mpr (by simpa only [L, LinearMap.sum_apply] using hz), hv⟩
  · intro w hw
    rw [← LinearMap.sum_apply]
    exact LinearMap.mem_ker.mp hw

/-- An integer certificate of singularity gives an irreducible character zero. -/
theorem integerCertificate (σ : G) (f : G → ℤ) (hf : f ≠ 0)
    (hs : ∀ x : G, (∑ g : G, f ((g * σ * g⁻¹)⁻¹ * x)) = 0) :
    ∃ d : ℕ, ∃ τ : Representation ℂ G (Fin d → ℂ),
      τ.IsIrreducible ∧ τ.character σ = 0 := by
  classical
  let ρ : Representation ℂ G (G → ℂ) :=
    { toFun := fun g =>
        { toFun := fun w x => w (g⁻¹ * x)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by
        apply LinearMap.ext
        intro v
        funext x
        change v ((1 : G)⁻¹ * x) = v x
        simp
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro v
        funext x
        change v ((g * h)⁻¹ * x) = v (h⁻¹ * (g⁻¹ * x))
        rw [mul_inv_rev, mul_assoc] }
  apply kernelWitness ρ σ (fun y => (f y : ℂ))
  · intro hz
    apply hf
    funext y
    have hy : (f y : ℂ) = 0 := congrFun hz y
    exact_mod_cast hy
  · funext x
    rw [Finset.sum_apply]
    change (∑ g : G, (f ((g * σ * g⁻¹)⁻¹ * x) : ℂ)) = 0
    exact_mod_cast hs x

end ClassOperator

open Equiv.Perm

/-- An odd cycle moving all but at most one letter has even centralizer. -/
theorem evenCentralizer {n : ℕ} (hn : 3 ≤ n) :
    ∃ c : SymmetricGroup n, ∀ h : SymmetricGroup n, h * c = c * h → sign h = 1 := by
  obtain ⟨m, hm, hmn, hnm, ho⟩ :
      ∃ m : ℕ, 2 ≤ m ∧ m ≤ n ∧ n ≤ m + 1 ∧ Odd m := by
    by_cases h : Odd n
    · exact ⟨n, by omega, le_rfl, by omega, h⟩
    · rw [Nat.odd_iff] at h
      exact ⟨n-1, by omega, by omega, by omega, Nat.odd_iff.mpr (by omega)⟩
  obtain ⟨c, hc⟩ := (exists_with_cycleType_iff (Fin n) (m := {m})).mpr
    (by simpa using And.intro hmn hm)
  have he : Subgroup.centralizer {c} ≤ alternatingGroup (Fin n) := by
    rw [centralizer_le_alternating_iff, hc]
    simp [ho, hnm, Multiset.count_singleton]
    intro i
    split <;> omega
  exact ⟨c, fun _ h => mem_alternatingGroup.mp (he (Subgroup.mem_centralizer_singleton_iff.mpr h))⟩

/-- Alternating signs on a conjugation orbit give a nonzero integer labelling. -/
theorem skewOrbit {n : ℕ} (hn : 3 ≤ n) :
    ∃ f : SymmetricGroup n → ℤ, f ≠ 0 ∧
      ∀ x y, f (x * y * x⁻¹) = (sign x : ℤ) * f y := by
  classical
  obtain ⟨c, hc⟩ := evenCentralizer hn
  let f := fun y : SymmetricGroup n =>
    ∑ h : SymmetricGroup n, if h * c * h⁻¹ = y then (sign h : ℤ) else 0
  refine ⟨f, ?_, ?_⟩
  · have hpos : 0 < f c := by
      apply Finset.sum_pos'
      · intro h _
        split
        · next hfix =>
            have hs := hc h ((mul_inv_eq_iff_eq_mul).mp hfix)
            rw [hs]
            norm_num
        · exact le_rfl
      · exact ⟨1, Finset.mem_univ _, by simp⟩
    intro he
    exact hpos.ne' (congrFun he c)
  · intro x y
    unfold f
    rw [Finset.mul_sum]
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft x)
    intro h
    have hh : x * h * c * (x * h)⁻¹ = x * (h * c * h⁻¹) * x⁻¹ := by group
    change (sign x : ℤ) * (if h * c * h⁻¹ = y then (sign h : ℤ) else 0) =
      if x * h * c * (x * h)⁻¹ = x * y * x⁻¹ then (sign (x * h) : ℤ) else 0
    simp only [hh, mul_left_inj, mul_right_inj, map_mul, Units.val_mul]
    split <;> simp

/-- Every odd permutation in degree at least three has an explicit integer
kernel witness. This avoids any assumption about Specht modules. -/
theorem oddCertificate {n : ℕ} (hn : 3 ≤ n) (σ : SymmetricGroup n) (hs : sign σ = -1) :
    ∃ f : SymmetricGroup n → ℤ, f ≠ 0 ∧
      ∀ x, (∑ g : SymmetricGroup n, f ((g * σ * g⁻¹)⁻¹ * x)) = 0 := by
  classical
  obtain ⟨f, hf, he⟩ := skewOrbit hn
  have zeroOdd (y : SymmetricGroup n) (hy : sign y = -1) : f y = 0 := by
    have h := he y y
    simp [hy, mul_assoc] at h
    omega
  refine ⟨f, hf, fun x => ?_⟩
  rcases Int.units_eq_one_or (sign x) with hx | hx
  · apply Finset.sum_eq_zero
    intro g _
    apply zeroOdd
    simp [map_mul, map_inv, hx, hs, mul_assoc]
  · let t := fun g : SymmetricGroup n => f ((g * σ * g⁻¹)⁻¹ * x)
    have hsum : (∑ g, -t g) = ∑ g, t g := by
      apply Fintype.sum_equiv (Equiv.mulLeft x)
      intro g
      have hh : (x * g * σ * (x * g)⁻¹)⁻¹ * x =
          x * ((g * σ * g⁻¹)⁻¹ * x) * x⁻¹ := by group
      change -t g = f ((x * g * σ * (x * g)⁻¹)⁻¹ * x)
      rw [hh, he, hx]
      unfold t
      simp
    rw [Finset.sum_neg_distrib] at hsum
    change (∑ g, t g) = 0
    omega

theorem zeroFreeEven {n : ℕ} (hn : 3 ≤ n) (σ : SymmetricGroup n)
    (hz : ZeroFree (ConjClasses.mk σ)) : sign σ = 1 := by
  rcases Int.units_eq_one_or (sign σ) with h | h
  · exact h
  obtain ⟨f, hf, hs⟩ := oddCertificate hn σ h
  obtain ⟨d, ρ, hirr, he⟩ := integerCertificate σ f hf hs
  exact (hz σ rfl d ρ hirr he).elim

/-- Long cycles. The remaining cases here are even permutations only. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ σ : SymmetricGroup n, sign σ = 1 →
    (∃ m ∈ σ.cycleType, 4 ≤ m) →
      ∃ f : SymmetricGroup n → ℤ, f ≠ 0 ∧
        ∀ x, (∑ g : SymmetricGroup n, f ((g * σ * g⁻¹)⁻¹ * x)) = 0

/-- Sparse exceptional pairs for the integer translate equations. -/
def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ S : Finset (ℕ × ℕ), S.card ^ k ≤ n ∧
      ∀ σ : SymmetricGroup n, sign σ = 1 →
        (∀ m ∈ σ.cycleType, m = 2 ∨ m = 3) →
        (σ.cycleType.count 2, σ.cycleType.count 3) ∉ S →
          ∃ f : SymmetricGroup n → ℤ, f ≠ 0 ∧
            ∀ x, (∑ g : SymmetricGroup n, f ((g * σ * g⁻¹)⁻¹ * x)) = 0

theorem main : H1 → H2 → OMA.R_arxiv_2608_27718_R1_H1_R1.H2 := by
  intro long short k hk
  obtain ⟨N, hN⟩ := short k hk
  refine ⟨max 3 N, fun n hn => ?_⟩
  obtain ⟨h3, hn'⟩ := max_le_iff.mp hn
  obtain ⟨S, hsize, hs⟩ := hN n hn'
  refine ⟨S, hsize, fun σ hz => ?_⟩
  have he := zeroFreeEven h3 σ hz
  have impossible : ¬ ∃ f : SymmetricGroup n → ℤ, f ≠ 0 ∧
      ∀ x, (∑ g : SymmetricGroup n, f ((g * σ * g⁻¹)⁻¹ * x)) = 0 := by
    rintro ⟨f, hf, ht⟩
    obtain ⟨d, ρ, hirr, hv⟩ := integerCertificate σ f hf ht
    exact hz σ rfl d ρ hirr hv
  have htype : ∀ m ∈ σ.cycleType, m = 2 ∨ m = 3 := by
    intro m hm
    have hlow := two_le_of_mem_cycleType hm
    have hu : ¬ 4 ≤ m := fun h => impossible (long n h3 σ he ⟨m, hm, h⟩)
    omega
  exact ⟨htype, Classical.byContradiction fun h => impossible (hs σ he htype h)⟩

end OMA.R_arxiv_2608_27718_R1_H1_R1_H2_R1

