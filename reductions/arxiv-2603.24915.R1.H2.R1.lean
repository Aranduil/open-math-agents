import OMAReductions.R_arxiv_2603_24915_R1
import Mathlib

/-!
# Fixed-level sieve density from permutation characters

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
For the fixed-level term of Conjecture 2 of Hamakiotes, Lee, Mayle and
Wang, arXiv:2603.24915, rational Chebotarev suffices. We only need the
complement of a finite union of open subgroups, invariant by conjugacy.
Each subgroup is the simultaneous stabilizer of a pair of points.

H1 expresses that counting principle for any finite quotient written
as a finite set of images. H2 is the single-curve Frobenius comparison,
with the same choice of Frobenius for all curves and all levels.
H3 identifies the quotient and the stabilizers for this sieve.
There is no hypothesis on the relative images or the large-prime tail.
-/

open Filter WeierstrassCurve NumberField OMA.S_arxiv_2603_24915
open scoped Classical Topology

namespace OMA.R_arxiv_2603_24915_R1_H2_R1

def H1 : Prop :=
  ∀ (φ : ℕ → (Qbar ≃ₐ[ℚ] Qbar)),
    (∀ p : ℕ, p.Prime → ∃ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime ∧ (p : 𝓞 Qbar) ∈ 𝔓 ∧
      ∀ x : 𝓞 Qbar, φ p • x - x ^ p ∈ 𝔓) →
    ∀ (I : Type) [Finite I] (r : (Qbar ≃ₐ[ℚ] Qbar) → I), Function.Surjective r →
      (∀ x y, r x = r y → ∀ g, r (x * g) = r (y * g)) →
      ∀ (J : Type) [Finite J] (U : J → Subgroup (Qbar ≃ₐ[ℚ] Qbar)),
      (∀ j, IsOpen (U j : Set (Qbar ≃ₐ[ℚ] Qbar))) →
      (∀ j x y, r x = r y → x ∈ U j → y ∈ U j) →
      ∀ P : I → Prop, (∀ σ, P (r σ) ↔ ∀ j, σ ∉ U j) →
      (∀ σ τ, P (r (σ * τ)) ↔ P (r (τ * σ))) →
        Tendsto (fun x : ℝ =>
          (((Nat.primesLE ⌊x⌋₊).filter fun p => P (r (φ p))).card : ℝ) / (x / Real.log x))
          atTop (𝓝 ((Nat.card {i // P i} : ℝ) / (Nat.card I : ℝ)))

def H2 : Prop :=
  ∃ φ : ℕ → (Qbar ≃ₐ[ℚ] Qbar),
    (∀ p : ℕ, p.Prime → ∃ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime ∧ (p : 𝓞 Qbar) ∈ 𝔓 ∧
      ∀ x : 𝓞 Qbar, φ p • x - x ^ p ∈ 𝔓) ∧
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      (∀ m : ℕ, m ≠ 0 → Finite (Torsion E m)) ∧
      (∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
        (localModel E p).HasGoodReduction (PadicInt p)) ∧
      ∀ ℓ : ℕ, ℓ.Prime → ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
        ((∃ T : Points E, T ≠ 0 ∧ ℓ • T = 0 ∧ Affine.Point.map (W' := E) (φ p).toAlgHom T = T)
          ↔ ℓ ∣ reductionCard E p)

def H3 : Prop :=
  ∀ (E F : WeierstrassCurve ℚ) (n : ℕ),
    Finite (Torsion E n.factorial) → Finite (Torsion F n.factorial) →
    let I := OMA.S_arxiv_2603_24915.image E F n.factorial
    let r := fun σ : Qbar ≃ₐ[ℚ] Qbar => (⟨_,σ,rfl⟩ : I)
    let P := fun a : I => ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ n →
      ¬ (HasFixedTorsion a.val.1 ℓ ∧ HasFixedTorsion a.val.2 ℓ)
    Finite I ∧ (∀ x y, r x = r y → ∀ g, r (x * g) = r (y * g)) ∧
    (∀ σ τ, P (r (σ * τ)) ↔ P (r (τ * σ))) ∧
    ∃ (J : Type) (_ : Finite J) (U : J → Subgroup (Qbar ≃ₐ[ℚ] Qbar)),
      (∀ j, IsOpen (U j : Set (Qbar ≃ₐ[ℚ] Qbar))) ∧
      (∀ j x y, r x = r y → x ∈ U j → y ∈ U j) ∧
      (∀ σ, P (r σ) ↔ ∀ j, σ ∉ U j)

theorem finite_change (S P : ℕ → Prop)
    (h : ∀ᶠ p : ℕ in atTop, S p ↔ p.Prime ∧ P p)
    {d : ℝ} (lim : Tendsto (fun x : ℝ => (((Nat.primesLE ⌊x⌋₊).filter P).card : ℝ) /
        (x / Real.log x)) atTop (𝓝 d)) :
    Tendsto (fun x : ℝ => (((Finset.range (⌊x⌋₊+1)).filter S).card : ℝ) /
        (x / Real.log x)) atTop (𝓝 d) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let A (x : ℝ) := (Finset.range (⌊x⌋₊+1)).filter S
  let B (x : ℝ) := (Nat.primesLE ⌊x⌋₊).filter P
  have err (x : ℝ) : |((A x).card : ℝ) - (B x).card| ≤ N := by
    have a : A x ⊆ B x ∪ Finset.range N := by
      intro p hp
      obtain ⟨m,s⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_union, Finset.mem_range]
      exact or_iff_not_imp_right.mpr fun k =>
        let b := (hN p (le_of_not_gt k)).mp s
        Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ (Finset.mem_range.mp m),b.1⟩,b.2⟩
    have b : B x ⊆ A x ∪ Finset.range N := by
      intro p hp
      obtain ⟨m,s⟩ := Finset.mem_filter.mp hp
      obtain ⟨u,v⟩ := Nat.mem_primesLE.mp m
      rw [Finset.mem_union, Finset.mem_range]
      exact or_iff_not_imp_right.mpr fun k => Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le u),(hN p (le_of_not_gt k)).mpr ⟨v,s⟩⟩
    have l := (Finset.card_le_card a).trans (Finset.card_union_le _ _)
    have r := (Finset.card_le_card b).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at l r
    rw [abs_sub_le_iff,sub_le_iff_le_add,sub_le_iff_le_add]
    norm_cast
    omega
  have zero : Tendsto (fun x : ℝ => ((A x).card - ((B x).card : ℝ)) / (x / Real.log x))
      atTop (𝓝 0) := by
    have t := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.norm.const_mul (N : ℝ)
    rw [norm_zero,mul_zero] at t
    refine squeeze_zero_norm (fun x => ?_) t
    rw [div_div_eq_mul_div, mul_div_assoc, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (err x) (norm_nonneg _)
  simpa only [sub_div, sub_add_cancel, zero_add, A, B] using zero.add lim

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2603_24915_R1.H2 := by
  rintro count ⟨φ,frob,local'⟩ quotient E F _ _ _ _ _ D S A n
  let I := OMA.S_arxiv_2603_24915.image E F n.factorial
  let r := fun σ : Qbar ≃ₐ[ℚ] Qbar => (⟨_,σ,rfl⟩ : I)
  let P := fun a : I => ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ n →
    ¬ (HasFixedTorsion a.val.1 ℓ ∧ HasFixedTorsion a.val.2 ℓ)
  obtain ⟨finite,right,cyclic,J,fJ,U,o,u,s⟩ :=
    quotient E F n ((local' E).1 _ (Nat.factorial_ne_zero n))
      ((local' F).1 _ (Nat.factorial_ne_zero n))
  have onto : Function.Surjective r := by
    rintro ⟨_,g,rfl⟩
    exact ⟨g,rfl⟩
  have eventuallyEqual : ∀ᶠ p : ℕ in atTop, S n p ↔ p.Prime ∧ P (r (φ p)) := by
    have key (W : WeierstrassCurve ℚ) [W.IsElliptic] :
        ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
          ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ n →
            (HasFixedTorsion (E := W) (d := n.factorial)
              (fun X => Affine.Point.map (W' := W) (φ p).toAlgHom X.val) ℓ ↔
                ℓ ∣ reductionCard W p) := by
      have k : ∀ᶠ p : ℕ in atTop, ∀ ℓ ∈ Finset.range (n+1), ℓ.Prime →
          ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
            ((∃ T : Points W, T ≠ 0 ∧ ℓ • T = 0 ∧
              Affine.Point.map (W' := W) (φ p).toAlgHom T = T) ↔ ℓ ∣ reductionCard W p) := by
        refine (Filter.eventually_all_finset _).mpr ?_
        intro ℓ _
        by_cases hl : ℓ.Prime
        · exact ((local' W).2.2 ℓ hl).mono fun _ h _ => h
        · exact Eventually.of_forall fun _ h => (hl h).elim
      filter_upwards [k] with p h hp ℓ hl l
      rw [← h ℓ (Finset.mem_range.mpr (by omega)) hl hp]
      constructor
      · rintro ⟨X,a,b,c⟩
        exact ⟨X.val,a,b,c⟩
      · rintro ⟨X,a,b,c⟩
        obtain ⟨m,hm⟩ := Nat.dvd_factorial hl.pos l
        exact ⟨⟨X, by rw [hm, mul_comm, mul_smul, b, nsmul_zero]⟩,a,b,c⟩
    filter_upwards [key E, key F, (local' E).2.1,(local' F).2.1] with p e f eg fg
    constructor
    · rintro ⟨hp,-,-,good⟩
      exact ⟨hp,fun ℓ h k a => good ℓ h k ⟨(e hp ℓ h k).mp a.1, (f hp ℓ h k).mp a.2⟩⟩
    · rintro ⟨hp,pass⟩
      exact ⟨hp,eg hp,fg hp,fun ℓ h k a => pass ℓ h k
        ⟨(e hp ℓ h k).mpr a.1, (f hp ℓ h k).mpr a.2⟩⟩
  convert finite_change (S n) (fun p => P (r (φ p))) eventuallyEqual
    (count φ frob I r onto right J U o u P s cyclic) using 1
  · funext x
    dsimp [A]
    congr 4

end OMA.R_arxiv_2603_24915_R1_H2_R1
