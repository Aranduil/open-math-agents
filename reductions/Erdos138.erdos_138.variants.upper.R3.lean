import FormalConjectures.ErdosProblems.«138»
import Mathlib

-- Credit: @kent234535
/-!
Erdős Problem 138: Gowers's quantitative upper bound for van der Waerden numbers W(k).
Adapted from:
- VladimirReshetnikov/ProveIt (Combinatorics/Ramsey/Lean/GowersSzemeredi, MIT-0 license)
- OpenAI, openai/math (commit adc7f1241b42e322a6451854ab7e4b4c146bf78a, Apache-2.0 license)
Distributed under the Apache License 2.0 (see LICENSE).
-/

noncomputable section

namespace LeanProofs.GowersSzemeredi

section
open scoped BigOperators Pointwise ZMod
open Finset

public def IsPartition {X : Type*} [DecidableEq X] {m : Nat}
    (P : Fin m → Finset X) (S : Finset X) : Prop :=
  (∀ x, x ∈ S ↔ ∃ i, x ∈ P i) ∧
    ∀ i j, i != j → Disjoint (P i) (P j)

public def averageCellSize {X : Type*} {m : Nat} (P : Fin m → Finset X) : Real :=
  (∑ i, (P i).card : Nat) / (m : Real)

public structure ModAP (N : Nat) where
  start : ZMod N
  step : ZMod N
  length : Nat

public def ModAP.carrier {N : Nat} (P : ModAP N) : Finset (ZMod N) := by
  classical
  exact Finset.univ.image (fun i : Fin P.length => P.start + (i : Nat) * P.step)

public def ModAP.IsProper {N : Nat} (P : ModAP N) : Prop :=
  P.carrier.card = P.length

public def HasNatAP (A : Finset Nat) (k : Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ ∀ i, i < k → a + i * d ∈ A

public def DiscValued {X : Type*} (f : X → Complex) : Prop :=
  ∀ x, ‖f x‖ ≤ 1

public def difference {N : Nat} (f : ZMod N → Complex) (a s : ZMod N) : Complex :=
  f s * star (f (s - a))

public def iteratedDifference {N : Nat} (f : ZMod N → Complex) :
    List (ZMod N) → ZMod N → Complex
  | [], s => f s
  | a :: as, s => difference (iteratedDifference f as) a s

public abbrev Point (N d : Nat) := Fin d → ZMod N

public def cubeDifference {N d : Nat} (f : ZMod N → Complex) (a : Point N d) :
    ZMod N → Complex :=
  iteratedDifference f (List.ofFn a)

public def UniformOfDegree {N : Nat} [NeZero N]
    (f : ZMod N → Complex) (alpha : Real) (d : Nat) : Prop :=
  ∑ a : Point N d, ‖∑ s : ZMod N, cubeDifference f a s‖ ^ 2 ≤
    alpha * (N : Real) ^ (d + 2)

public def IsMultilinear {N k : Nat} (mu : Point N k → ZMod N) : Prop :=
  ∃ c : (Fin k → Bool) → ZMod N, ∀ x,
    mu x = ∑ e, c e * ∏ i, if e i then x i else 1

public structure Box (N k : Nat) where
  axis : Fin k → ModAP N
  commonDiff : ZMod N
  axis_step : ∀ i, (axis i).step = commonDiff

public def Box.IsProper {N k : Nat} (P : Box N k) : Prop :=
  ∀ i, (P.axis i).IsProper

public def Box.carrier {N k : Nat} [NeZero N]
    (P : Box N k) : Finset (Point N k) := by
  classical
  exact Finset.univ.filter (fun x => ∀ i, x i ∈ (P.axis i).carrier)

public def Box.width {N k : Nat} (P : Box N k) : Nat := by
  classical
  exact if h : k = 0 then 0
    else by
      let i : Fin k := ⟨0, Nat.pos_of_ne_zero h⟩
      have hu : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i, Finset.mem_univ i⟩
      exact (Finset.univ.image fun j : Fin k => (P.axis j).length).min'
        (hu.image fun j : Fin k => (P.axis j).length)

public def IsBoxPartition {N k m : Nat} [NeZero N]
    (Q : Fin m → Box N k) (P : Box N k) : Prop :=
  IsPartition (fun i => (Q i).carrier) P.carrier

public def centeredAbs {N : Nat} (x : ZMod N) : Nat :=
  x.valMinAbs.natAbs

public def IsAdditiveQuadruple {G : Type*} [Add G] (q : Fin 4 → G) : Prop :=
  q 0 + q 1 = q 2 + q 3

public def replaceCoordinate {N k : Nat} (y : Point N k) (j : Fin k) (x : ZMod N) :
    Point N k :=
  Function.update y j x

public def coordinateRestriction {N k : Nat} (phi : Point N k → ZMod N)
    (y : Point N k) (j : Fin k) : ZMod N → ZMod N :=
  fun x => phi (replaceCoordinate y j x)

public def weightedSimultaneousAdditiveEnergy {N p : Nat} [NeZero N]
    (E : Finset (ZMod N)) (theta : ZMod N → Real)
    (psi : Fin p → ZMod N → ZMod N) : Real := by
  classical
  exact ∑ q : Fin 4 → ZMod N,
    if (∀ t, q t ∈ E) ∧ IsAdditiveQuadruple q ∧
        ∀ i, IsAdditiveQuadruple (fun t => psi i (q t)) then
      ∏ t, theta (q t)
    else 0

public def HasProductProperty {N k : Nat} [NeZero N]
    (B : Finset (Point N k)) (phi : Point N k → ZMod N) (gamma : Real) : Prop :=
  ∀ (p : Nat) (j : Fin k) (y : Fin p → Point N k)
      (E : Finset (ZMod N)) (theta : ZMod N → Real),
    (∀ x, 0 ≤ theta x) →
    (∀ i x, x ∈ E → replaceCoordinate (y i) j x ∈ B) →
    gamma ^ (8 * p) * (N : Real)⁻¹ * (∑ x ∈ E, theta x) ^ 4 ≤
      weightedSimultaneousAdditiveEnergy E theta
        (fun i => coordinateRestriction phi (y i) j)

public def GraphContained {N k : Nat} (B : Finset (Point N k))
    (phi : Point N k → ZMod N) (Gamma : Finset (Point N k × ZMod N)) : Prop :=
  ∀ x, x ∈ B → (x, phi x) ∈ Gamma

public def RelationProductProperty {N k : Nat} [NeZero N] (gamma : Real)
    (Gamma : Finset (Point N k × ZMod N)) : Prop :=
  ∀ (B : Finset (Point N k)) (phi : Point N k → ZMod N),
    GraphContained B phi Gamma → HasProductProperty B phi gamma

public def restrictRelation {N k : Nat}
    (Gamma : Finset (Point N k × ZMod N)) (J : Finset (Point N k)) :
    Finset (Point N k × ZMod N) := by
  classical
  exact Gamma.filter fun z => z.1 ∈ J

public def MultiplyLinearWith {N k : Nat} [NeZero N] (Qb Eb : Real → Real)
    (Gamma : Finset (Point N k × ZMod N)) : Prop :=
  ∀ theta : Real, 0 < theta → theta ≤ 1 → ∀ P : Box N k, P.IsProper →
    ∃ M q : Nat, ∃ H : Finset (Point N k), ∃ Q : Fin M → Box N k,
      ∃ mu : Fin M → Fin q → Point N k → ZMod N,
        H ⊆ P.carrier ∧ (1 - theta) * P.carrier.card ≤ H.card ∧
        IsBoxPartition Q P ∧ (∀ j, (Q j).IsProper) ∧
        (q : Real) ≤ Qb theta ∧
        (∀ j, (P.width : Real) ^ (Eb theta) ≤ (Q j).width) ∧
        (∀ j i, IsMultilinear (mu j i)) ∧
        ∀ j x, x ∈ (Q j).carrier → x ∈ H → ∀ y,
          (x, y) ∈ Gamma → ∃ i, y = mu j i x

public def PolyCoverAt (l : Nat) (Qb Eb : Real → Real → Real → Real) : Prop :=
  ∀ (N : Nat) [NeZero N] [Fact N.Prime] (gamma theta : Real), 0 < gamma → gamma ≤ 1 →
    0 < theta → theta ≤ 1 →
    ∀ Gamma : Finset (Point N l × ZMod N),
      (Gamma.card : Real) ≤ gamma ^ (-(2 : Int)) * (N : Real) ^ l →
      RelationProductProperty gamma Gamma →
      ∃ J : Finset (Point N l), (1 - theta) * (N : Real) ^ l ≤ J.card ∧
        MultiplyLinearWith (Qb gamma theta) (Eb gamma theta) (restrictRelation Gamma J)

public def Section16RecurrenceProfileWith (k : Nat) (Thr : Nat → Nat) (Exp : Nat → Real) : Prop :=
  ∀ (N q m : Nat) [NeZero N] (P : Box N k), P.IsProper →
    ∀ mu : Fin q → Point N k → ZMod N, (∀ i, IsMultilinear (mu i)) →
    Thr q ≤ m → m ≤ P.width →
    ∃ M : Nat, ∃ Q : Fin M → Box N k,
      IsBoxPartition Q P ∧ (∀ j, (Q j).IsProper) ∧
      (∀ j, (m : Real) ^ Exp q ≤ (Q j).width) ∧
      ∀ i j x, x ∈ (Q j).carrier →
        (centeredAbs (mu i x * (Q j).commonDiff) : Real) ≤ 2 * (m : Real) ^ (-Exp q) * N

public def familyRecThr (k K p q : Nat) : Nat :=
  (K * (q + 1)) ^ (2 * (p * (q + 1) ^ (2 * (2 ^ (k + 1)))))

public def familyRecExp (k p q : Nat) : Real :=
  ((2 * (p * (q + 1) ^ (2 * (2 ^ (k + 1)))) : Nat) : Real)⁻¹

public def uniformBase (V : Real) (n : Nat) (theta gamma rho : Real) : Real :=
  ((n : Real) + 1) * V * (2 / (gamma * theta * rho))

public def classV (Kc pc : Nat → Nat) (k : Nat) : Real :=
  1 + ∑ j ∈ Finset.range k, ((Kc j : Real) + pc j)

public def uCount (V : Real) (D : Nat) : Real → Real → Real → Real :=
  fun gamma theta rho => max 1 (uniformBase V 1 theta gamma rho ^ D)

public def uExp (V : Real) (D : Nat) : Real → Real → Real → Real :=
  fun gamma theta rho => (uCount V D gamma theta rho)⁻¹

public def uDeg68 (l : Nat) : Nat := 2 ^ (68 * 2 ^ l)

public def FunctionDiscrepancyBound (degree : Nat) (alpha beta sigma T : Real) : Prop :=
  ∀ (N : Nat) [NeZero N] [Fact N.Prime], T ≤ N →
    ∀ f : ZMod N → Complex, DiscValued f → ¬ UniformOfDegree f alpha degree →
      ∃ M : Nat, ∃ Q : Fin M → ModAP N,
        IsPartition (fun i => (Q i).carrier) Finset.univ ∧
        (∀ i, (Q i).IsProper) ∧
        (N : Real) ^ sigma ≤ averageCellSize (fun i => (Q i).carrier) ∧
        beta * N ≤ ∑ i, ‖∑ x ∈ (Q i).carrier, f x‖

public def EnvBound (d μ : Nat) : Prop :=
  ∀ alpha : Real, 0 < alpha → alpha ≤ 1 / 2 →
    ∃ beta sigma T : Real, FunctionDiscrepancyBound d alpha beta sigma T ∧
      0 < beta ∧ beta ≤ 1 ∧ 0 < sigma ∧ sigma ≤ 16 ∧
      beta⁻¹ ≤ (2 / alpha) ^ (2 ^ μ) ∧ sigma⁻¹ ≤ Real.exp ((2 / alpha) ^ (2 ^ μ)) ∧
      T ≤ Real.exp (Real.exp ((2 / alpha) ^ (2 ^ μ)))

public def szemerediThresholdAt (c : Nat) (delta : Real) (k : Nat) : Real :=
  (2 : Real) ^
    ((2 : Real) ^
      (delta⁻¹ ^ ((2 : Real) ^ ((2 : Real) ^ (k + c : Nat)))))

public def Theorem182AtSharp (c k : Nat) : Prop :=
  ∀ (delta : Real) (N : Nat), 0 < delta → delta ≤ 1 / 2 →
    szemerediThresholdAt c delta k ≤ N →
    ∀ A : Finset Nat, A ⊆ Finset.Icc 1 N → delta * N ≤ A.card → HasNatAP A k

end

end LeanProofs.GowersSzemeredi

section Erdos138Bridge
open Erdos138 LeanProofs.GowersSzemeredi

private lemma nat_two_pow_eq_rpow (n : Nat) : ((2 ^ n : Nat) : Real) = (2 : Real) ^ (n : Real) := by
  rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

private lemma one_le_gowers_tower (k : Nat) : 1 ≤ 2 ^ (2 ^ (2 ^ 2 ^ 2 ^ (k + 9))) :=
  Nat.one_le_two_pow

private theorem upper_from_long_progressions
    (hlong : ∀ L : Nat, 6 ≤ L → Theorem182AtSharp 5 L) :
    type_of% @Erdos138.erdos_138.variants.upper := by
  classical
  intro k
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : 0 ∈ monoAP_guarantee_set 2 0 := fun _ =>
      ⟨0, ∅, ⟨0, 1, by simp, by ext x; simp⟩, by simp⟩
    exact (Nat.sInf_le h0).trans (Nat.zero_le _)
  by_cases hk1 : k = 1
  · subst hk1
    have h1 : 1 ∈ monoAP_guarantee_set 2 1 := fun χ => by
      let x1 : Finset.Icc 1 1 := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
      refine ⟨χ x1, {x1}, ?_, by simp⟩
      have himg : (fun x : Finset.Icc 1 1 => x.val) '' {x1} = {(1 : Nat)} := by simp [x1]
      refine (congrArg (fun s : Set Nat => s.IsAPOfLength 1) himg).mpr ?_
      refine ⟨1, 1, by simp, ?_⟩
      ext y
      constructor
      · intro hy
        have hy1 : y = 1 := by simpa using hy
        subst hy1
        exact ⟨0, by norm_num, by simp⟩
      · rintro ⟨i, hi, rfl⟩
        have : i < 1 := by exact_mod_cast (hi : (i : ENat) < (1 : ENat))
        simp [show i = 0 by omega]
    exact (Nat.sInf_le h1).trans (one_le_gowers_tower 1)
  have hk2 : 2 ≤ k := by omega
  let N : Nat := 2 ^ (2 ^ (2 ^ 2 ^ 2 ^ (k + 9)))
  apply Nat.sInf_le (s := monoAP_guarantee_set 2 k) (m := N)
  intro χ
  let A0 : Finset Nat := (Finset.Icc 1 N).filter (fun n => ∃ h : n ∈ Finset.Icc 1 N, χ ⟨n, h⟩ = 0)
  let A1 : Finset Nat := (Finset.Icc 1 N).filter (fun n => ∃ h : n ∈ Finset.Icc 1 N, χ ⟨n, h⟩ = 1)
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro n hn0 hn1
    obtain ⟨_, h0, hc0⟩ := Finset.mem_filter.mp hn0
    obtain ⟨_, h1, hc1⟩ := Finset.mem_filter.mp hn1
    have : (0 : Fin 2) = 1 := hc0.symm.trans hc1
    exact Fin.zero_ne_one this
  have hunion : A0 ∪ A1 = Finset.Icc 1 N := by
    ext n
    simp only [Finset.mem_union, A0, A1, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hn
      have hc : χ ⟨n, hn⟩ = 0 ∨ χ ⟨n, hn⟩ = 1 := by
        have hv : (χ ⟨n, hn⟩).val = 0 ∨ (χ ⟨n, hn⟩).val = 1 := by omega
        rcases hv with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      rcases hc with h0 | h1
      · exact Or.inl ⟨hn, hn, h0⟩
      · exact Or.inr ⟨hn, hn, h1⟩
  have hsum : A0.card + A1.card = N := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]
    simp
  have hhalf : (∃ c : Fin 2, ∃ A : Finset Nat, A ⊆ Finset.Icc 1 N ∧
      ((1 / 2 : Real) * (N : Real) ≤ (A.card : Real)) ∧
      ∀ n ∈ A, ∃ h : n ∈ Finset.Icc 1 N, χ ⟨n, h⟩ = c) := by
    by_cases h0 : (1 / 2 : Real) * (N : Real) ≤ (A0.card : Real)
    · exact ⟨0, A0, Finset.filter_subset _ _, h0, fun n hn => (Finset.mem_filter.mp hn).2⟩
    · refine ⟨1, A1, Finset.filter_subset _ _, ?_, fun n hn => (Finset.mem_filter.mp hn).2⟩
      have hsumR : (A0.card : Real) + (A1.card : Real) = (N : Real) := by exact_mod_cast hsum
      linarith
  obtain ⟨c, A, hAsub, hAcard, hAcol⟩ := hhalf
  have hshift : max k 6 + 5 ≤ k + 9 := by omega
  have hthr : szemerediThresholdAt 5 (1 / 2) (max k 6) ≤ (N : Real) := by
    have hnat : 2 ^ (2 ^ (2 ^ (2 ^ (2 ^ (max k 6 + 5))))) ≤ N := by
      dsimp only [N]
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
          (Nat.pow_le_pow_right (by decide) hshift))))
    refine le_trans ?_ (Nat.cast_le.mpr hnat)
    unfold szemerediThresholdAt
    have hinv : ((1 / 2 : Real)⁻¹) = (2 : Real) := by norm_num
    rw [hinv]
    simp only [nat_two_pow_eq_rpow, Real.rpow_natCast, le_refl]
  obtain ⟨a, d, hd, hmem⟩ := hlong (max k 6) (le_max_right _ _) (1 / 2) N
    (by norm_num) (by norm_num) hthr A hAsub hAcard
  have hmemk : ∀ i < k, a + i * d ∈ A := fun i hi => hmem i (lt_of_lt_of_le hi (le_max_left _ _))
  let g (i : Fin k) : Finset.Icc 1 N := ⟨a + i.val * d, hAsub (hmemk i.val i.isLt)⟩
  let p (i : Fin k) : Nat := a + i.val * d
  have hp : Function.Injective p :=
    fun _ _ e => Fin.ext (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel e))
  refine ⟨c, Set.range g, ?_, ?_⟩
  · have hi : (fun x : Finset.Icc 1 N => x.val) '' Set.range g = Set.range p :=
      (Set.range_comp (g := fun x : Finset.Icc 1 N => x.val) (f := g)).symm
    refine (congrArg (fun s : Set Nat => s.IsAPOfLength k) hi).mpr ?_
    refine ⟨a, d, ?_, ?_⟩
    · rw [ENat.card_congr (Equiv.ofInjective p hp).symm, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin]
    · ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, by exact_mod_cast i.isLt, by simp [p]⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, by exact_mod_cast hi⟩, by simp [p]⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨hmemIcc, hcol⟩ := hAcol (a + i.val * d) (hmemk i.val i.isLt)
    exact hcol

end Erdos138Bridge

namespace OMA.R_Erdos138_erdos_138_variants_upper_R3

open LeanProofs.GowersSzemeredi

/-- Explicit Section 16 multiaffine recurrence profiles with triple-exponential constants. -/
def H1 : Prop :=
  ∃ (Kc pc : Nat → Nat),
    (∀ k, 2 ≤ Kc k) ∧ (∀ k, 0 < pc k) ∧
    (∀ k, 1 ≤ k →
      Section16RecurrenceProfileWith k (familyRecThr k (Kc k) (pc k)) (familyRecExp k (pc k))) ∧
    (∀ k, (Kc k : Real) + pc k ≤ 2 ^ ((2 : Nat) ^ ((2 : Nat) ^ (k + 5))))

/-- Degree-three inverse discrepancy envelope (Fejér cubic base case). -/
def H2 : Prop :=
  EnvBound 3 62

/-- Higher-dimensional uniform polynomial covers from Section 16 recurrence profiles. -/
def H3 : Prop :=
  ∀ (Kc pc : Nat → Nat), (∀ k, 2 ≤ Kc k) → (∀ k, 0 < pc k) →
    (∀ k, 1 ≤ k →
      Section16RecurrenceProfileWith k (familyRecThr k (Kc k) (pc k)) (familyRecExp k (pc k))) →
    ∀ k, 2 ≤ k → ∀ l, 1 ≤ l → l ≤ k →
      PolyCoverAt l (uCount (classV Kc pc k) (uDeg68 l)) (uExp (classV Kc pc k) (uDeg68 l))

/-- Inductive higher-degree inverse bound and density iteration yielding Gowers's L+5 threshold. -/
def H4 : Prop :=
  EnvBound 3 62 →
  ∀ (Kc pc : Nat → Nat), (∀ k, 2 ≤ Kc k) → (∀ k, 0 < pc k) →
    (∀ k, 1 ≤ k →
      Section16RecurrenceProfileWith k (familyRecThr k (Kc k) (pc k)) (familyRecExp k (pc k))) →
    (∀ k, (Kc k : Real) + pc k ≤ 2 ^ ((2 : Nat) ^ ((2 : Nat) ^ (k + 5)))) →
    (∀ k, 2 ≤ k → ∀ l, 1 ≤ l → l ≤ k →
      PolyCoverAt l (uCount (classV Kc pc k) (uDeg68 l)) (uExp (classV Kc pc k) (uDeg68 l))) →
    ∀ L : Nat, 6 ≤ L → Theorem182AtSharp 5 L

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos138.erdos_138.variants.upper := by
  intro h1 h2 h3 h4
  obtain ⟨Kc, pc, hK, hp, hrec, hconst⟩ := h1
  exact upper_from_long_progressions (h4 h2 Kc pc hK hp hrec hconst (h3 Kc pc hK hp hrec))

end OMA.R_Erdos138_erdos_138_variants_upper_R3

end
