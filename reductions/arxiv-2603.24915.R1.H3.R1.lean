import OMAReductions.R_arxiv_2603_24915_R1
import Mathlib

/-!
# The finite obstruction in the two-curve coprimality problem

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
For Conjecture 2 of Hamakiotes, Lee, Mayle and Wang, arXiv:2603.24915,
one needs an absolute bound when the finite sieve is empty. A density
zero statement by itself would be insufficient.

H1 is the prime-level form of the Tate-module comparison. Its Frobenius
choice is independent of the curve and of the torsion prime. Compare
constantterm/gln, GaussianModel/Foundations/Statement/TateModules.lean.
H2 is an elementary step from prime torsion to arbitrary torsion.
H3 detects a fixed vector using the characteristic polynomial at 1.
The proof works without any assumption on the images, CM or isogenies.
-/

open Filter WeierstrassCurve OMA.S_arxiv_2603_24915 Matrix
open scoped Classical

namespace OMA.R_arxiv_2603_24915_R1_H3_R1

def H1 : Prop :=
  ∃ φ : ℕ → (Qbar ≃ₐ[ℚ] Qbar),
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (ℓ : ℕ), ℓ.Prime →
    ∃ e : (Fin 2 → ZMod ℓ) → Points E, Function.Injective e ∧ e 0 = 0 ∧
      (∀ T, ℓ • T = 0 ↔ T ∈ Set.range e) ∧
      ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
        (localModel E p).HasGoodReduction (PadicInt p) ∧
        ∃ M : Matrix (Fin 2) (Fin 2) (ZMod ℓ),
          (∀ v, Affine.Point.map (W' := E) (φ p).toAlgHom (e v) = e (M *ᵥ v)) ∧
          (M - 1).det = (reductionCard E p : ZMod ℓ)

def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A],
    (∀ ℓ : ℕ, ℓ.Prime → Finite {x : A // ℓ • x = 0}) →
    ∀ m : ℕ, m ≠ 0 → Finite {x : A // m • x = 0}

def H3 : Prop :=
  ∀ (ℓ : ℕ), ℓ.Prime → ∀ (A : Type) [AddCommGroup A]
    (f : A →+ A) (e : (Fin 2 → ZMod ℓ) → A), Function.Injective e → e 0 = 0 →
    (∀ T, ℓ • T = 0 ↔ T ∈ Set.range e) →
    ∀ (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) (r : ℕ),
    (∀ v, f (e v) = e (M *ᵥ v)) → (M - 1).det = (r : ZMod ℓ) →
      ((∃ T : A, T ≠ 0 ∧ ℓ • T = 0 ∧ f T = T) ↔ ℓ ∣ r)

theorem all_levels (basis : H1) (ext : H2) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (m : ℕ) (hm : m ≠ 0) : Finite (Torsion E m) := by
  refine ext (Points E) ?_ m hm
  intro ℓ h
  have : NeZero ℓ := ⟨h.ne_zero⟩
  obtain ⟨φ,t⟩ := basis
  obtain ⟨e,-,-,cover,-⟩ := t E ℓ h
  exact ((Set.finite_range e).subset (t := {T : Points E | ℓ • T = 0})
    fun T hT => (cover T).mp hT).to_subtype

-- The image containment is adapted from the sibling factorial-sieve
-- reduction arxiv-2603.24915.R1.H1.R1, lemma finite_image.
theorem finite_image (basis : H1) (ext : H2) (E F : WeierstrassCurve ℚ) [E.IsElliptic] [F.IsElliptic]
    (m : ℕ) (hm : m ≠ 0) : Finite (OMA.S_arxiv_2603_24915.image E F m) := by
  let _ := all_levels basis ext E m hm
  let _ := all_levels basis ext F m hm
  let u := fun (a : (Torsion E m → Torsion E m) × (Torsion F m → Torsion F m)) =>
    ((fun x => (a.1 x).val),(fun x => (a.2 x).val))
  suffices h : OMA.S_arxiv_2603_24915.image E F m ⊆ Set.range u from
    ((Set.finite_range u).subset h).to_subtype
  rintro _ ⟨g,rfl⟩
  refine ⟨((fun x => ⟨Affine.Point.map (W':=E) g.toAlgHom x.val,?_⟩),
    (fun x => ⟨Affine.Point.map (W':=F) g.toAlgHom x.val,?_⟩)),rfl⟩
  · rw [← map_nsmul,x.property,_root_.map_zero]
  · rw [← map_nsmul,x.property,_root_.map_zero]

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2603_24915_R1.H3 := by
  intro basis ext test E F _ _ _ _ _
  let I := fun n : ℕ => OMA.S_arxiv_2603_24915.image E F n.factorial
  intro D S A n hz
  obtain ⟨φ,base⟩ := id basis
  have good (W : WeierstrassCurve ℚ) [W.IsElliptic] :
      ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
        ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ n →
          (HasFixedTorsion (E := W) (d := n.factorial)
            (fun P => Affine.Point.map (W' := W) (φ p).toAlgHom P.val) ℓ ↔
              ℓ ∣ reductionCard W p) := by
    have z : ∀ᶠ p : ℕ in atTop, ∀ ℓ ∈ Finset.range (n+1), ℓ.Prime →
        ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
          ((∃ T : Points W, T ≠ 0 ∧ ℓ • T = 0 ∧
            Affine.Point.map (W' := W) (φ p).toAlgHom T = T) ↔ ℓ ∣ reductionCard W p) := by
      refine (Filter.eventually_all_finset _).mpr ?_
      intro ℓ _
      by_cases hl : ℓ.Prime
      · obtain ⟨e,ie,zero,onto,t⟩ := base W ℓ hl
        filter_upwards [t] with p h _ hp
        have : Fact p.Prime := ⟨hp⟩
        obtain ⟨M,m,r⟩ := (h hp).2
        exact test ℓ hl _ _ e ie zero onto M _ m r
      · exact Eventually.of_forall fun _ h => (hl h).elim
    filter_upwards [z] with p h hp ℓ hl k
    rw [← h ℓ (Finset.mem_range.mpr (by omega)) hl hp]
    constructor
    · rintro ⟨P,a,b,c⟩
      exact ⟨P.val,a,b,c⟩
    · rintro ⟨P,a,b,c⟩
      obtain ⟨m,hm⟩ := Nat.dvd_factorial hl.pos k
      exact ⟨⟨P, by rw [hm, mul_comm, mul_smul, b, nsmul_zero]⟩,a,b,c⟩
  have none : ∀ᶠ p : ℕ in atTop, ¬ S n p := by
    filter_upwards [good E,good F] with p e f hs
    obtain ⟨hp,-,-,ok⟩ := hs
    have : Fact p.Prime := ⟨hp⟩
    let a : I n := ⟨_,φ p,rfl⟩
    let U := {a : I n // ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ n →
      ¬ (HasFixedTorsion a.val.1 ℓ ∧ HasFixedTorsion a.val.2 ℓ)}
    have hu : Nonempty U := ⟨a, fun ℓ h k t => ok ℓ h k
      ⟨(e hp ℓ h k).mp t.1,(f hp ℓ h k).mp t.2⟩⟩
    have hi : Nonempty (I n) := ⟨a⟩
    have fi : Finite (I n) := finite_image basis ext E F _ (Nat.factorial_ne_zero n)
    change (Nat.card U : ℝ) / (Nat.card (I n) : ℝ) = 0 at hz
    exact (div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) hz
  obtain ⟨N,hN⟩ := eventually_atTop.1 none
  refine ⟨N,fun x _ => ?_⟩
  change (((Finset.range (⌊x⌋₊ + 1)).filter (S n)).card : ℝ) ≤ (N : ℝ)
  norm_cast
  apply le_trans _ (Finset.card_range N).le
  exact Finset.card_le_card fun p h => Finset.mem_range.mpr
    (lt_of_not_ge fun k => hN p k (Finset.mem_filter.mp h).2)

end OMA.R_arxiv_2603_24915_R1_H3_R1
