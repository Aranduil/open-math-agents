import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1
import Mathlib

/-!
Reduction R2 of EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R2.H3.R1.H2.R1.H3

Decomposes the Davenport-Heilbronn L^1 upper bound on 3-torsion of quadratic class groups into
three independent, elementary pillars via the Eisenstein-Bhargava binary cubic correspondence
and Davenport reduction theory:
1. H1: Algebraic map from nontrivial 3-torsion classes in Cl(Q(sqrt(d)))[3] into
   GL_2(Z)-orbits of irreducible integral binary cubic forms of discriminant -27 * fundDisc(d),
   with fibers contained in {x, x^-1}.
2. H2: Davenport Part I upper bound: the set of GL_2(Z)-orbits of irreducible integral binary
   cubic forms with 0 < Disc(f) <= Y is finite of size <= C * Y.
3. H3: Davenport Part II upper bound: the set of GL_2(Z)-orbits of irreducible integral binary
   cubic forms with -Y <= Disc(f) < 0 is finite of size <= C * Y.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2

open Finset
open scoped BigOperators Classical

private def cubicEval (f : ℤ × ℤ × ℤ × ℤ) (x y : ℤ) : ℤ :=
  f.1 * x ^ 3 + f.2.1 * x ^ 2 * y + f.2.2.1 * x * y ^ 2 + f.2.2.2 * y ^ 3

private def cubicDisc (f : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  f.2.1 ^ 2 * f.2.2.1 ^ 2 - 4 * f.1 * f.2.2.1 ^ 3 - 4 * f.2.1 ^ 3 * f.2.2.2 -
    27 * f.1 ^ 2 * f.2.2.2 ^ 2 + 18 * f.1 * f.2.1 * f.2.2.1 * f.2.2.2

private def cubicAct (p q r s : ℤ) (f : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  ( f.1 * p ^ 3 + f.2.1 * p ^ 2 * r + f.2.2.1 * p * r ^ 2 + f.2.2.2 * r ^ 3,
    3 * f.1 * p ^ 2 * q + f.2.1 * (2 * p * q * r + p ^ 2 * s) +
      f.2.2.1 * (q * r ^ 2 + 2 * p * r * s) + 3 * f.2.2.2 * r ^ 2 * s,
    3 * f.1 * p * q ^ 2 + f.2.1 * (q ^ 2 * r + 2 * p * q * s) +
      f.2.2.1 * (2 * q * r * s + p * s ^ 2) + 3 * f.2.2.2 * r * s ^ 2,
    f.1 * q ^ 3 + f.2.1 * q ^ 2 * s + f.2.2.1 * q * s ^ 2 + f.2.2.2 * s ^ 3 )

private def cubicEquiv (f₁ f₂ : ℤ × ℤ × ℤ × ℤ) : Prop :=
  ∃ p q r s : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧ cubicAct p q r s f₁ = f₂

private def cubicOrbit (f : ℤ × ℤ × ℤ × ℤ) : Set (ℤ × ℤ × ℤ × ℤ) :=
  {g : ℤ × ℤ × ℤ × ℤ | cubicEquiv f g}

private def cubicIrred (f : ℤ × ℤ × ℤ × ℤ) : Prop :=
  ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → cubicEval f x y ≠ 0

private def fundDisc (d : ℤ) : ℤ :=
  if d % 4 = 1 then d else 4 * d

private lemma cubicAct_id (f : ℤ × ℤ × ℤ × ℤ) : cubicAct 1 0 0 1 f = f := by
  rcases f with ⟨a, b, c, d⟩
  simp only [cubicAct]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma cubicDisc_act (p q r s : ℤ) (f : ℤ × ℤ × ℤ × ℤ) :
    cubicDisc (cubicAct p q r s f) = (p * s - q * r) ^ 6 * cubicDisc f := by
  rcases f with ⟨a, b, c, d⟩
  simp only [cubicDisc, cubicAct]
  ring

private lemma cubicDisc_eq_of_equiv {f₁ f₂ : ℤ × ℤ × ℤ × ℤ} (h : cubicEquiv f₁ f₂) :
    cubicDisc f₁ = cubicDisc f₂ := by
  rcases h with ⟨p, q, r, s, hdet, rfl⟩
  rw [cubicDisc_act]
  rcases hdet with h1 | h1 <;> simp [h1]

private lemma mem_cubicOrbit_self (f : ℤ × ℤ × ℤ × ℤ) : f ∈ cubicOrbit f :=
  ⟨1, 0, 0, 1, Or.inl (by ring), cubicAct_id f⟩

private lemma fundDisc_injective : Function.Injective fundDisc := by
  intro d₁ d₂ h
  dsimp only [fundDisc] at h
  split_ifs at h with h1 h2 h2
  · exact h
  · omega
  · omega
  · omega

private lemma sum_ncard_disjoint_le {α β : Type*} (s : Finset α) (F : α → Set β) (T : Set β)
    (hT : T.Finite) (hsub : ∀ a ∈ s, F a ⊆ T)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (F a) (F b)) :
    (∑ a ∈ s, (F a).ncard) ≤ T.ncard := by
  classical
  have hFfin : ∀ a ∈ s, (F a).Finite := fun a ha => hT.subset (hsub a ha)
  have hsum_eq : (∑ a ∈ s, (F a).ncard) =
      (s.biUnion fun a => if h : a ∈ s then (hFfin a h).toFinset else ∅).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [dif_pos ha, Set.ncard_eq_toFinset_card (F a) (hFfin a ha)]
    · intro a ha b hb hab
      rw [Finset.mem_coe] at ha hb
      dsimp only [Function.onFun]
      rw [dif_pos ha, dif_pos hb, Finset.disjoint_left]
      intro x hxa hxb
      rw [Set.Finite.mem_toFinset] at hxa hxb
      exact Set.disjoint_left.mp (hdisj a ha b hb hab) hxa hxb
  rw [hsum_eq, Set.ncard_eq_toFinset_card T hT]
  refine Finset.card_le_card ?_
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨a, ha, hxa⟩
  rw [dif_pos ha, Set.Finite.mem_toFinset] at hxa
  exact (Set.Finite.mem_toFinset hT).mpr (hsub a ha hxa)

private lemma card_torsion_sub_one_le_two_mul_ncard {G β : Type*} [Group G]
    (T : Set β) (hT : T.Finite)
    (φ : {x : G // x ^ 3 = 1 ∧ x ≠ 1} → β)
    (hmap : ∀ x, φ x ∈ T)
    (hfiber : ∀ x y, φ x = φ y → y.1 = x.1 ∨ y.1 = x.1⁻¹) :
    Nat.card {x : G // x ^ 3 = 1} - 1 ≤ 2 * T.ncard := by
  classical
  let A := {x : G // x ^ 3 = 1 ∧ x ≠ 1}
  let B := {x : G // x ^ 3 = 1}
  let rep : β → Option A := fun t =>
    if h : ∃ x : A, φ x = t then some (Classical.choose h) else none
  let g : A → hT.toFinset × Bool := fun x =>
    (⟨φ x, (Set.Finite.mem_toFinset hT).mpr (hmap x)⟩, decide (some x = rep (φ x)))
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hφ : φ x = φ y := congrArg (fun p => p.1.1) hxy
    have hb : decide (some x = rep (φ x)) = decide (some y = rep (φ y)) :=
      congrArg Prod.snd hxy
    rw [← hφ] at hb
    have hex : ∃ z : A, φ z = φ x := ⟨x, rfl⟩
    let x₀ : A := Classical.choose hex
    have hx₀ : φ x₀ = φ x := Classical.choose_spec hex
    have hrep : rep (φ x) = some x₀ := dif_pos hex
    rw [hrep] at hb
    have hiff : x = x₀ ↔ y = x₀ := by
      have := decide_eq_decide.mp hb
      simpa [Option.some.injEq] using this
    by_cases hx : x = x₀
    · exact hx.trans (hiff.mp hx).symm
    · have hy : y ≠ x₀ := fun h => hx (hiff.mpr h)
      have hx1 : x.1 = x₀.1 ∨ x.1 = x₀.1⁻¹ := hfiber x₀ x hx₀
      have hy1 : y.1 = x₀.1 ∨ y.1 = x₀.1⁻¹ := hfiber x₀ y (hx₀.trans hφ)
      have hxn : x.1 ≠ x₀.1 := fun h => hx (Subtype.ext h)
      have hyn : y.1 ≠ x₀.1 := fun h => hy (Subtype.ext h)
      rcases hx1 with h | hxinv
      · exact absurd h hxn
      · rcases hy1 with h | hyinv
        · exact absurd h hyn
        · exact Subtype.ext (hxinv.trans hyinv.symm)
  have hA_fin : Finite A := Finite.of_injective g hg_inj
  have hA_le : Nat.card A ≤ 2 * T.ncard := by
    have h1 : Nat.card A ≤ Nat.card (hT.toFinset × Bool) := Nat.card_le_card_of_injective g hg_inj
    have h2 : Nat.card (hT.toFinset × Bool) = 2 * T.ncard := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := hT.toFinset), Fintype.card_coe,
        Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
        Set.ncard_eq_toFinset_card T hT, mul_comm]
    omega
  let e : B ≃ Option A :=
    { toFun := fun x => if h : x.1 = 1 then none else some ⟨x.1, x.2, h⟩
      invFun := fun o => match o with
        | none => ⟨1, one_pow 3⟩
        | some a => ⟨a.1, a.2.1⟩
      left_inv := fun x => by
        dsimp only
        split_ifs with h
        · exact Subtype.ext h.symm
        · rfl
      right_inv := fun o => by
        cases o with
        | none => simp
        | some a => simp [a.2.2] }
  have hB_card : Nat.card B = Nat.card A + 1 := by
    rw [Nat.card_congr e]
    letI : Fintype A := Fintype.ofFinite A
    rw [Nat.card_eq_fintype_card (α := Option A), Fintype.card_option,
      Nat.card_eq_fintype_card (α := A)]
  change Nat.card B - 1 ≤ 2 * T.ncard
  omega

/-- Algebraic Eisenstein-Bhargava map: nontrivial 3-torsion elements of Cl(Q(sqrt(d))) map
with fibers contained in {x, x^-1} into GL_2(Z)-orbits of irreducible integral binary cubic
forms of discriminant -27 * fundDisc(d). -/
def H1 : Prop :=
  ∀ d : ℤ, Squarefree d → ∀ h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)),
    letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨h⟩
    ∃ φ : {x : ClassGroup (NumberField.RingOfIntegers
      (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) // x ^ 3 = 1 ∧ x ≠ 1} →
        Set (ℤ × ℤ × ℤ × ℤ),
      (∀ x, ∃ f : ℤ × ℤ × ℤ × ℤ,
        φ x = {g | ∃ p q r s : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧
          ( f.1 * p ^ 3 + f.2.1 * p ^ 2 * r + f.2.2.1 * p * r ^ 2 + f.2.2.2 * r ^ 3,
            3 * f.1 * p ^ 2 * q + f.2.1 * (2 * p * q * r + p ^ 2 * s) +
              f.2.2.1 * (q * r ^ 2 + 2 * p * r * s) + 3 * f.2.2.2 * r ^ 2 * s,
            3 * f.1 * p * q ^ 2 + f.2.1 * (q ^ 2 * r + 2 * p * q * s) +
              f.2.2.1 * (2 * q * r * s + p * s ^ 2) + 3 * f.2.2.2 * r * s ^ 2,
            f.1 * q ^ 3 + f.2.1 * q ^ 2 * s + f.2.2.1 * q * s ^ 2 + f.2.2.2 * s ^ 3 ) = g} ∧
        (∀ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) →
          f.1 * u ^ 3 + f.2.1 * u ^ 2 * v + f.2.2.1 * u * v ^ 2 + f.2.2.2 * v ^ 3 ≠ 0) ∧
        f.2.1 ^ 2 * f.2.2.1 ^ 2 - 4 * f.1 * f.2.2.1 ^ 3 - 4 * f.2.1 ^ 3 * f.2.2.2 -
          27 * f.1 ^ 2 * f.2.2.2 ^ 2 + 18 * f.1 * f.2.1 * f.2.2.1 * f.2.2.2 =
          -27 * (if d % 4 = 1 then d else 4 * d)) ∧
      (∀ x y, φ x = φ y → y.1 = x.1 ∨ y.1 = x.1⁻¹)

/-- Davenport Part I upper bound on GL_2(Z)-orbits of irreducible integral binary cubic forms
with positive discriminant 0 < Disc(f) <= Y. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ Y : ℕ, 1 ≤ Y →
    let disc : ℤ × ℤ × ℤ × ℤ → ℤ := fun f =>
      f.2.1 ^ 2 * f.2.2.1 ^ 2 - 4 * f.1 * f.2.2.1 ^ 3 - 4 * f.2.1 ^ 3 * f.2.2.2 -
        27 * f.1 ^ 2 * f.2.2.2 ^ 2 + 18 * f.1 * f.2.1 * f.2.2.1 * f.2.2.2
    let S : Set (Set (ℤ × ℤ × ℤ × ℤ)) :=
      {O | ∃ f : ℤ × ℤ × ℤ × ℤ,
        O = {g | ∃ p q r s : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧
          ( f.1 * p ^ 3 + f.2.1 * p ^ 2 * r + f.2.2.1 * p * r ^ 2 + f.2.2.2 * r ^ 3,
            3 * f.1 * p ^ 2 * q + f.2.1 * (2 * p * q * r + p ^ 2 * s) +
              f.2.2.1 * (q * r ^ 2 + 2 * p * r * s) + 3 * f.2.2.2 * r ^ 2 * s,
            3 * f.1 * p * q ^ 2 + f.2.1 * (q ^ 2 * r + 2 * p * q * s) +
              f.2.2.1 * (2 * q * r * s + p * s ^ 2) + 3 * f.2.2.2 * r * s ^ 2,
            f.1 * q ^ 3 + f.2.1 * q ^ 2 * s + f.2.2.1 * q * s ^ 2 + f.2.2.2 * s ^ 3 ) = g} ∧
        (∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) →
          f.1 * x ^ 3 + f.2.1 * x ^ 2 * y + f.2.2.1 * x * y ^ 2 + f.2.2.2 * y ^ 3 ≠ 0) ∧
        0 < disc f ∧ disc f ≤ (Y : ℤ)}
    S.Finite ∧ (S.ncard : ℝ) ≤ C * (Y : ℝ)

/-- Davenport Part II upper bound on GL_2(Z)-orbits of irreducible integral binary cubic forms
with negative discriminant -Y <= Disc(f) < 0. -/
def H3 : Prop :=
  ∃ C : ℝ, ∀ Y : ℕ, 1 ≤ Y →
    let disc : ℤ × ℤ × ℤ × ℤ → ℤ := fun f =>
      f.2.1 ^ 2 * f.2.2.1 ^ 2 - 4 * f.1 * f.2.2.1 ^ 3 - 4 * f.2.1 ^ 3 * f.2.2.2 -
        27 * f.1 ^ 2 * f.2.2.2 ^ 2 + 18 * f.1 * f.2.1 * f.2.2.1 * f.2.2.2
    let S : Set (Set (ℤ × ℤ × ℤ × ℤ)) :=
      {O | ∃ f : ℤ × ℤ × ℤ × ℤ,
        O = {g | ∃ p q r s : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧
          ( f.1 * p ^ 3 + f.2.1 * p ^ 2 * r + f.2.2.1 * p * r ^ 2 + f.2.2.2 * r ^ 3,
            3 * f.1 * p ^ 2 * q + f.2.1 * (2 * p * q * r + p ^ 2 * s) +
              f.2.2.1 * (q * r ^ 2 + 2 * p * r * s) + 3 * f.2.2.2 * r ^ 2 * s,
            3 * f.1 * p * q ^ 2 + f.2.1 * (q ^ 2 * r + 2 * p * q * s) +
              f.2.2.1 * (2 * q * r * s + p * s ^ 2) + 3 * f.2.2.2 * r * s ^ 2,
            f.1 * q ^ 3 + f.2.1 * q ^ 2 * s + f.2.2.1 * q * s ^ 2 + f.2.2.2 * s ^ 3 ) = g} ∧
        (∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) →
          f.1 * x ^ 3 + f.2.1 * x ^ 2 * y + f.2.2.1 * x * y ^ 2 + f.2.2.2 * y ^ 3 ≠ 0) ∧
        -((Y : ℤ)) ≤ disc f ∧ disc f < 0}
    S.Finite ∧ (S.ncard : ℝ) ≤ C * (Y : ℝ)

theorem main : H1 → H2 → H3 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1.H3 := by
  classical
  rintro hAlg ⟨C₂, hPos⟩ ⟨C₃, hNeg⟩
  set C₂' : ℝ := max C₂ 0
  set C₃' : ℝ := max C₃ 0
  refine ⟨2 + 216 * C₂' + 216 * C₃', fun X hX => ?_⟩
  let S : Set ℤ := {d : ℤ | d.natAbs ≤ X ∧ Squarefree d}
  have hS_fin : S.Finite := by
    refine (Set.finite_Icc (-(X : ℤ)) (X : ℤ)).subset fun d hd => ?_
    have := hd.1
    exact ⟨by omega, by omega⟩
  let val : ℤ → ℕ := fun d =>
    if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) then
      letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨h⟩
      Nat.card {x : ClassGroup (NumberField.RingOfIntegers
        (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) // x ^ 3 = 1}
    else 1
  rw [finsum_set_coe_eq_finsum_mem (f := fun d => (val d : ℝ)),
    finsum_mem_eq_finite_toFinset_sum (fun d => (val d : ℝ)) hS_fin]
  have hsplit1 : (∑ d ∈ hS_fin.toFinset, (val d : ℝ)) ≤
      (hS_fin.toFinset.card : ℝ) + ∑ d ∈ hS_fin.toFinset, ((val d - 1 : ℕ) : ℝ) := by
    have hpt : ∀ d ∈ hS_fin.toFinset, (val d : ℝ) ≤ 1 + ((val d - 1 : ℕ) : ℝ) := by
      intro d _
      have hnat : val d ≤ 1 + (val d - 1) := by omega
      exact_mod_cast hnat
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact hsum
  have hcard_S : (hS_fin.toFinset.card : ℝ) ≤ 2 * (X : ℝ) := by
    have hsub : hS_fin.toFinset ⊆ Finset.Icc (-(X : ℤ)) (-1) ∪ Finset.Icc (1 : ℤ) (X : ℤ) := by
      intro d hd
      rw [Set.Finite.mem_toFinset] at hd
      have hne : d ≠ 0 := hd.2.ne_zero
      have hle : d.natAbs ≤ X := hd.1
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
      omega
    have hnat : hS_fin.toFinset.card ≤ 2 * X := by
      calc hS_fin.toFinset.card
          ≤ (Finset.Icc (-(X : ℤ)) (-1) ∪ Finset.Icc (1 : ℤ) (X : ℤ)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc (-(X : ℤ)) (-1)).card + (Finset.Icc (1 : ℤ) (X : ℤ)).card := Finset.card_union_le _ _
        _ ≤ 2 * X := by simp only [Int.card_Icc]; omega
    exact_mod_cast hnat
  let Sneg : Finset ℤ := hS_fin.toFinset.filter fun d => d < 0
  let Spos : Finset ℤ := hS_fin.toFinset.filter fun d => ¬ d < 0
  have hpart : (∑ d ∈ hS_fin.toFinset, ((val d - 1 : ℕ) : ℝ)) =
      (∑ d ∈ Sneg, ((val d - 1 : ℕ) : ℝ)) + (∑ d ∈ Spos, ((val d - 1 : ℕ) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not hS_fin.toFinset (fun d => d < 0) _).symm
  let F : ℤ → Set (Set (ℤ × ℤ × ℤ × ℤ)) := fun d =>
    {O : Set (ℤ × ℤ × ℤ × ℤ) |
      ∃ f : ℤ × ℤ × ℤ × ℤ, O = cubicOrbit f ∧ cubicIrred f ∧ cubicDisc f = -27 * fundDisc d}
  have hF_disj : ∀ d₁ d₂ : ℤ, d₁ ≠ d₂ → Disjoint (F d₁) (F d₂) := by
    intro d₁ d₂ hne
    rw [Set.disjoint_left]
    rintro O ⟨f₁, rfl, _, hdisc₁⟩ ⟨f₂, hO, _, hdisc₂⟩
    have hmem : f₁ ∈ cubicOrbit f₂ := by
      have : f₁ ∈ cubicOrbit f₁ := mem_cubicOrbit_self f₁
      rwa [hO] at this
    have hd : cubicDisc f₂ = cubicDisc f₁ := cubicDisc_eq_of_equiv hmem
    have hfd : fundDisc d₁ = fundDisc d₂ := by linarith
    exact hne (fundDisc_injective hfd)
  have hpt_alg : ∀ d ∈ hS_fin.toFinset, (F d).Finite → val d - 1 ≤ 2 * (F d).ncard := by
    intro d hd hFd
    have hsq : Squarefree d := ((Set.Finite.mem_toFinset hS_fin).mp hd).2
    dsimp only [val]
    split_ifs with hirr
    · letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨hirr⟩
      obtain ⟨φ, hmap, hfiber⟩ := hAlg d hsq hirr
      exact card_torsion_sub_one_le_two_mul_ncard (F d) hFd φ hmap hfiber
    · omega
  obtain ⟨hTpos_fin, hTpos_card⟩ := hPos (108 * X) (by omega)
  let Tpos : Set (Set (ℤ × ℤ × ℤ × ℤ)) :=
    {O : Set (ℤ × ℤ × ℤ × ℤ) |
      ∃ f : ℤ × ℤ × ℤ × ℤ, O = cubicOrbit f ∧ cubicIrred f ∧
        0 < cubicDisc f ∧ cubicDisc f ≤ ((108 * X : ℕ) : ℤ)}
  have hSneg_bound : (∑ d ∈ Sneg, ((val d - 1 : ℕ) : ℝ)) ≤ 216 * C₂' * (X : ℝ) := by
    have hsub : ∀ d ∈ Sneg, F d ⊆ Tpos := by
      intro d hd O ⟨f, hO, hirr, hdisc⟩
      obtain ⟨hdS, hdlt⟩ := Finset.mem_filter.mp hd
      have hle : d.natAbs ≤ X := ((Set.Finite.mem_toFinset hS_fin).mp hdS).1
      have hfd_neg : fundDisc d < 0 := by dsimp only [fundDisc]; split_ifs <;> omega
      have hfd_ge : -(4 * (X : ℤ)) ≤ fundDisc d := by dsimp only [fundDisc]; split_ifs <;> omega
      refine ⟨f, hO, hirr, by omega, by push_cast; omega⟩
    have hnat : (∑ d ∈ Sneg, (val d - 1)) ≤ 2 * Tpos.ncard := by
      calc (∑ d ∈ Sneg, (val d - 1))
          ≤ ∑ d ∈ Sneg, (2 * (F d).ncard) :=
            Finset.sum_le_sum fun d hd =>
              hpt_alg d (Finset.mem_filter.mp hd).1 (hTpos_fin.subset (hsub d hd))
        _ = 2 * ∑ d ∈ Sneg, (F d).ncard := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * Tpos.ncard := Nat.mul_le_mul_left 2
            (sum_ncard_disjoint_le Sneg F Tpos hTpos_fin hsub fun a _ b _ hab => hF_disj a b hab)
    have hR : (∑ d ∈ Sneg, ((val d - 1 : ℕ) : ℝ)) ≤ 2 * (Tpos.ncard : ℝ) := by
      exact_mod_cast hnat
    have hC2_le : C₂ ≤ C₂' := le_max_left C₂ 0
    have hTpos_le : (Tpos.ncard : ℝ) ≤ C₂' * ((108 * X : ℕ) : ℝ) :=
      hTpos_card.trans (mul_le_mul_of_nonneg_right hC2_le (Nat.cast_nonneg _))
    push_cast at hTpos_le
    linarith
  obtain ⟨hTneg_fin, hTneg_card⟩ := hNeg (108 * X) (by omega)
  let Tneg : Set (Set (ℤ × ℤ × ℤ × ℤ)) :=
    {O : Set (ℤ × ℤ × ℤ × ℤ) |
      ∃ f : ℤ × ℤ × ℤ × ℤ, O = cubicOrbit f ∧ cubicIrred f ∧
        -((108 * X : ℕ) : ℤ) ≤ cubicDisc f ∧ cubicDisc f < 0}
  have hSpos_bound : (∑ d ∈ Spos, ((val d - 1 : ℕ) : ℝ)) ≤ 216 * C₃' * (X : ℝ) := by
    have hsub : ∀ d ∈ Spos, F d ⊆ Tneg := by
      intro d hd O ⟨f, hO, hirr, hdisc⟩
      obtain ⟨hdS, hdnotlt⟩ := Finset.mem_filter.mp hd
      have hd_mem := (Set.Finite.mem_toFinset hS_fin).mp hdS
      have hne : d ≠ 0 := hd_mem.2.ne_zero
      have hle : d.natAbs ≤ X := hd_mem.1
      have hdgt : 0 < d := by omega
      have hfd_pos : 0 < fundDisc d := by dsimp only [fundDisc]; split_ifs <;> omega
      have hfd_le : fundDisc d ≤ 4 * (X : ℤ) := by dsimp only [fundDisc]; split_ifs <;> omega
      refine ⟨f, hO, hirr, by push_cast; omega, by omega⟩
    have hnat : (∑ d ∈ Spos, (val d - 1)) ≤ 2 * Tneg.ncard := by
      calc (∑ d ∈ Spos, (val d - 1))
          ≤ ∑ d ∈ Spos, (2 * (F d).ncard) :=
            Finset.sum_le_sum fun d hd =>
              hpt_alg d (Finset.mem_filter.mp hd).1 (hTneg_fin.subset (hsub d hd))
        _ = 2 * ∑ d ∈ Spos, (F d).ncard := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * Tneg.ncard := Nat.mul_le_mul_left 2
            (sum_ncard_disjoint_le Spos F Tneg hTneg_fin hsub fun a _ b _ hab => hF_disj a b hab)
    have hR : (∑ d ∈ Spos, ((val d - 1 : ℕ) : ℝ)) ≤ 2 * (Tneg.ncard : ℝ) := by
      exact_mod_cast hnat
    have hC3_le : C₃ ≤ C₃' := le_max_left C₃ 0
    have hTneg_le : (Tneg.ncard : ℝ) ≤ C₃' * ((108 * X : ℕ) : ℝ) :=
      hTneg_card.trans (mul_le_mul_of_nonneg_right hC3_le (Nat.cast_nonneg _))
    push_cast at hTneg_le
    linarith
  linarith

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2

section

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2_H1

open scoped BigOperators Classical nonZeroDivisors

private def cubicEval (f : ℤ × ℤ × ℤ × ℤ) (x y : ℤ) : ℤ :=
  f.1 * x ^ 3 + f.2.1 * x ^ 2 * y + f.2.2.1 * x * y ^ 2 + f.2.2.2 * y ^ 3

private def cubicDisc (f : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  f.2.1 ^ 2 * f.2.2.1 ^ 2 - 4 * f.1 * f.2.2.1 ^ 3 - 4 * f.2.1 ^ 3 * f.2.2.2 -
    27 * f.1 ^ 2 * f.2.2.2 ^ 2 + 18 * f.1 * f.2.1 * f.2.2.1 * f.2.2.2

private def cubicAct (p q r s : ℤ) (f : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  ( f.1 * p ^ 3 + f.2.1 * p ^ 2 * r + f.2.2.1 * p * r ^ 2 + f.2.2.2 * r ^ 3,
    3 * f.1 * p ^ 2 * q + f.2.1 * (2 * p * q * r + p ^ 2 * s) +
      f.2.2.1 * (q * r ^ 2 + 2 * p * r * s) + 3 * f.2.2.2 * r ^ 2 * s,
    3 * f.1 * p * q ^ 2 + f.2.1 * (q ^ 2 * r + 2 * p * q * s) +
      f.2.2.1 * (2 * q * r * s + p * s ^ 2) + 3 * f.2.2.2 * r * s ^ 2,
    f.1 * q ^ 3 + f.2.1 * q ^ 2 * s + f.2.2.1 * q * s ^ 2 + f.2.2.2 * s ^ 3 )

private def cubicEquiv (f₁ f₂ : ℤ × ℤ × ℤ × ℤ) : Prop :=
  ∃ p q r s : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧ cubicAct p q r s f₁ = f₂

private def cubicOrbit (f : ℤ × ℤ × ℤ × ℤ) : Set (ℤ × ℤ × ℤ × ℤ) :=
  {g : ℤ × ℤ × ℤ × ℤ | cubicEquiv f g}

private def cubicIrred (f : ℤ × ℤ × ℤ × ℤ) : Prop :=
  ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → cubicEval f x y ≠ 0

private def hessP (f : ℤ × ℤ × ℤ × ℤ) : ℤ := f.2.1 ^ 2 - 3 * f.1 * f.2.2.1
private def hessQ (f : ℤ × ℤ × ℤ × ℤ) : ℤ := f.2.1 * f.2.2.1 - 9 * f.1 * f.2.2.2
private def hessR (f : ℤ × ℤ × ℤ × ℤ) : ℤ := f.2.2.1 ^ 2 - 3 * f.2.1 * f.2.2.2

private def hessEval (f : ℤ × ℤ × ℤ × ℤ) (x y : ℤ) : ℤ :=
  hessP f * x ^ 2 + hessQ f * x * y + hessR f * y ^ 2

private def fundDisc (d : ℤ) : ℤ :=
  if d % 4 = 1 then d else 4 * d

private lemma cubicAct_id (f : ℤ × ℤ × ℤ × ℤ) : cubicAct 1 0 0 1 f = f := by
  rcases f with ⟨a, b, c, d⟩; simp only [cubicAct]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma mem_cubicOrbit_self (f : ℤ × ℤ × ℤ × ℤ) : f ∈ cubicOrbit f :=
  ⟨1, 0, 0, 1, Or.inl (by ring), cubicAct_id f⟩

private lemma hessEval_act (p q r s : ℤ) (f : ℤ × ℤ × ℤ × ℤ) (x y : ℤ) :
    hessEval (cubicAct p q r s f) x y =
      (p * s - q * r) ^ 2 * hessEval f (p * x + q * y) (r * x + s * y) := by
  rcases f with ⟨a, b, c, d⟩
  simp only [hessEval, hessP, hessQ, hessR, cubicAct]
  ring

private lemma ring_disc_identity {R : Type*} [CommRing R] (A B u₁ u₂ v₁ v₂ : R) :
    let a' := B * u₁ ^ 3 - A * v₁ ^ 3
    let b' := 3 * (B * u₁ ^ 2 * u₂ - A * v₁ ^ 2 * v₂)
    let c' := 3 * (B * u₁ * u₂ ^ 2 - A * v₁ * v₂ ^ 2)
    let d' := B * u₂ ^ 3 - A * v₂ ^ 3
    b' ^ 2 * c' ^ 2 - 4 * a' * c' ^ 3 - 4 * b' ^ 3 * d' -
      27 * a' ^ 2 * d' ^ 2 + 18 * a' * b' * c' * d' =
      -27 * A ^ 2 * B ^ 2 * (u₁ * v₂ - v₁ * u₂) ^ 6 := by
  dsimp only; ring

private lemma ring_hessP_identity {R : Type*} [CommRing R] (A B u₁ u₂ v₁ v₂ : R) :
    let a' := B * u₁ ^ 3 - A * v₁ ^ 3
    let b' := 3 * (B * u₁ ^ 2 * u₂ - A * v₁ ^ 2 * v₂)
    let c' := 3 * (B * u₁ * u₂ ^ 2 - A * v₁ * v₂ ^ 2)
    b' ^ 2 - 3 * a' * c' = 9 * A * B * (u₁ * v₂ - v₁ * u₂) ^ 2 * (u₁ * v₁) := by
  dsimp only; ring

private lemma ring_hessQ_identity {R : Type*} [CommRing R] (A B u₁ u₂ v₁ v₂ : R) :
    let a' := B * u₁ ^ 3 - A * v₁ ^ 3
    let b' := 3 * (B * u₁ ^ 2 * u₂ - A * v₁ ^ 2 * v₂)
    let c' := 3 * (B * u₁ * u₂ ^ 2 - A * v₁ * v₂ ^ 2)
    let d' := B * u₂ ^ 3 - A * v₂ ^ 3
    b' * c' - 9 * a' * d' = 9 * A * B * (u₁ * v₂ - v₁ * u₂) ^ 2 * (u₁ * v₂ + v₁ * u₂) := by
  dsimp only; ring

private lemma ring_hessR_identity {R : Type*} [CommRing R] (A B u₁ u₂ v₁ v₂ : R) :
    let b' := 3 * (B * u₁ ^ 2 * u₂ - A * v₁ ^ 2 * v₂)
    let c' := 3 * (B * u₁ * u₂ ^ 2 - A * v₁ * v₂ ^ 2)
    let d' := B * u₂ ^ 3 - A * v₂ ^ 3
    c' ^ 2 - 3 * b' * d' = 9 * A * B * (u₁ * v₂ - v₁ * u₂) ^ 2 * (u₂ * v₂) := by
  dsimp only; ring

private lemma mod4_sq_sub (p q d : ℤ) (h : (4 : ℤ) ∣ p ^ 2 - d * q ^ 2) :
    (d % 4 = 1 → (2 : ℤ) ∣ p - q) ∧ ((d % 4 = 2 ∨ d % 4 = 3) → (2 : ℤ) ∣ p ∧ (2 : ℤ) ∣ q) := by
  obtain ⟨k, hk⟩ := h
  have hp2 : p = 2 * (p / 2) + p % 2 := by omega
  have hq2 : q = 2 * (q / 2) + q % 2 := by omega
  have hd4 : d = 4 * (d / 4) + d % 4 := by omega
  have hmod : (4 : ℤ) ∣ (p % 2) ^ 2 - (d % 4) * (q % 2) ^ 2 := by
    refine ⟨k - (p / 2) ^ 2 - (p / 2) * (p % 2) + (d / 4) * q ^ 2 +
      (d % 4) * ((q / 2) ^ 2 + (q / 2) * (q % 2)), ?_⟩
    linear_combination hk - (p + 2 * (p / 2) + p % 2) * hp2 +
      (d % 4) * (q + 2 * (q / 2) + q % 2) * hq2 + q ^ 2 * hd4
  obtain ⟨m, hm⟩ := hmod
  have hbp : p % 2 = 0 ∨ p % 2 = 1 := by omega
  have hbq : q % 2 = 0 ∨ q % 2 = 1 := by omega
  constructor
  · intro hd1
    rw [hd1] at hm
    rcases hbp with hp0 | hp1 <;> rcases hbq with hq0 | hq1
    · omega
    · rw [hp0, hq1] at hm; omega
    · rw [hp1, hq0] at hm; omega
    · omega
  · intro hd23
    rcases hd23 with hd2 | hd3
    · rw [hd2] at hm
      rcases hbp with hp0 | hp1 <;> rcases hbq with hq0 | hq1
      · exact ⟨by omega, by omega⟩
      · rw [hp0, hq1] at hm; omega
      · rw [hp1, hq0] at hm; omega
      · rw [hp1, hq1] at hm; omega
    · rw [hd3] at hm
      rcases hbp with hp0 | hp1 <;> rcases hbq with hq0 | hq1
      · exact ⟨by omega, by omega⟩
      · rw [hp0, hq1] at hm; omega
      · rw [hp1, hq0] at hm; omega
      · rw [hp1, hq1] at hm; omega

private lemma int_of_rat_sq_mul_squarefree (d : ℤ) (hd_sq : Squarefree d) {q : ℚ}
    (hq : ∃ k : ℤ, q ^ 2 * (d : ℚ) = (k : ℚ)) : ∃ m : ℤ, q = (m : ℚ) := by
  rcases hq with ⟨k, hk⟩
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := q.num_div_den.symm
  rw [hq_eq] at hk
  have hint_q : ((q.num ^ 2 * d : ℤ) : ℚ) = (((q.den : ℤ) ^ 2 * k : ℤ) : ℚ) := by
    push_cast
    have hmul := congrArg (fun x : ℚ => x * (q.den : ℚ) ^ 2) hk
    field_simp [hden_ne] at hmul
    linarith
  have hint : q.num ^ 2 * d = (q.den : ℤ) ^ 2 * k := Int.cast_injective hint_q
  have hdvd : (q.den : ℤ) * (q.den : ℤ) ∣ q.num ^ 2 * d := ⟨k, by linarith⟩
  have hcop_nat : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := (q.reduced.symm).pow 2 2
  have hdvd_nat : q.den ^ 2 ∣ q.num.natAbs ^ 2 * d.natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa [Int.natAbs_mul, Int.natAbs_pow, sq] using h1
  have hden2_dvd_d : q.den ^ 2 ∣ d.natAbs := hcop_nat.dvd_of_dvd_mul_left hdvd_nat
  have hden_unit_nat : IsUnit (q.den : ℤ) := by
    apply hd_sq (q.den : ℤ)
    have h2 : ((q.den ^ 2 : ℕ) : ℤ) ∣ (d.natAbs : ℤ) := Int.ofNat_dvd.mpr hden2_dvd_d
    have h3 : (d.natAbs : ℤ) ∣ d := by
      rcases Int.natAbs_eq d with h | h
      · exact ⟨1, by linarith⟩
      · exact ⟨-1, by linarith⟩
    have h4 : (q.den : ℤ) * (q.den : ℤ) = ((q.den ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h4]
    exact h2.trans h3
  have hden1 : q.den = 1 := by
    have := Int.isUnit_iff_natAbs_eq.mp hden_unit_nat
    simpa using this
  refine ⟨q.num, ?_⟩
  rw [hq_eq, hden1]; simp

private lemma P_monic (d : ℤ) : (Polynomial.X ^ 2 - Polynomial.C (d : ℚ) : Polynomial ℚ).Monic := by
  simpa using Polynomial.monic_X_pow_sub_C (d : ℚ) (by norm_num : 2 ≠ 0)

private lemma P_ne_zero (d : ℤ) : (Polynomial.X ^ 2 - Polynomial.C (d : ℚ) : Polynomial ℚ) ≠ 0 :=
  (P_monic d).ne_zero

private lemma P_natDegree (d : ℤ) : (Polynomial.X ^ 2 - Polynomial.C (d : ℚ) : Polynomial ℚ).natDegree = 2 := by
  simpa using Polynomial.natDegree_X_pow_sub_C (n := 2) (r := (d : ℚ))

private lemma pb_dim (d : ℤ) : (AdjoinRoot.powerBasis (P_ne_zero d)).dim = 2 := by
  rw [AdjoinRoot.powerBasis_dim, P_natDegree]

section QuadField

variable (d : ℤ) [hfact : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))]

private lemma d_not_rat_sq (q : ℚ) : q ^ 2 ≠ (d : ℚ) := by
  intro hq
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) := hfact.out
  have hroot : Polynomial.IsRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) q := by
    simp [Polynomial.IsRoot, hq]
  have hdvd : Polynomial.X - Polynomial.C q ∣ Polynomial.X ^ 2 - Polynomial.C (d : ℚ) :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨g, hg⟩
  rcases hirr.isUnit_or_isUnit hg with hu | hu
  · have hdeg : (Polynomial.X - Polynomial.C q).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    simp at hdeg
  · have hdeg := congrArg Polynomial.natDegree hg
    rw [P_natDegree, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero q) hu.ne_zero,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu] at hdeg
    omega

private noncomputable def θ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) :=
  AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))

private lemma θ_sq : (θ d) ^ 2 = ((d : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  have h1 : (θ d) ^ 2 = AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) (d : ℚ) :=
    sub_eq_zero.mp h
  simpa [Rat.cast_def] using h1

private noncomputable def basisK :
    Module.Basis (Fin 2) ℚ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
  (AdjoinRoot.powerBasis (P_ne_zero d)).basis.reindex (finCongr (pb_dim d))

private lemma basisK_zero : basisK d 0 = 1 := by
  dsimp only [basisK]
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  have hval : ((finCongr (pb_dim d)).symm 0 : ℕ) = 0 := rfl
  rw [hval, pow_zero]

private lemma basisK_one : basisK d 1 = θ d := by
  dsimp only [basisK]
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  have hval : ((finCongr (pb_dim d)).symm 1 : ℕ) = 1 := rfl
  rw [hval, pow_one, AdjoinRoot.powerBasis_gen]
  rfl

private noncomputable def reK : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) →ₗ[ℚ] ℚ :=
  (basisK d).coord 0

private noncomputable def imK : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) →ₗ[ℚ] ℚ :=
  (basisK d).coord 1

private lemma eq_reK_add_imK (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    z = (reK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) +
      (imK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d := by
  have h := ((basisK d).sum_repr z).symm
  rw [Fin.sum_univ_two, basisK_zero, basisK_one] at h
  simpa [reK, imK, Algebra.smul_def] using h

private lemma reK_ratCast (q : ℚ) :
    reK d (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = q := by
  have h : (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = q • basisK d 0 := by
    rw [basisK_zero, Algebra.smul_def, mul_one]; rfl
  rw [h, map_smul]; simp [reK]

private lemma imK_ratCast (q : ℚ) :
    imK d (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = 0 := by
  have h : (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = q • basisK d 0 := by
    rw [basisK_zero, Algebra.smul_def, mul_one]; rfl
  rw [h, map_smul]; simp [imK]

private lemma reK_θ : reK d (θ d) = 0 := by
  rw [← basisK_one]; simp [reK]

private lemma imK_θ : imK d (θ d) = 1 := by
  rw [← basisK_one]; simp [imK]

private lemma eq_of_reK_imK {z w : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))}
    (h1 : reK d z = reK d w) (h2 : imK d z = imK d w) : z = w := by
  rw [eq_reK_add_imK d z, eq_reK_add_imK d w, h1, h2]

private lemma mul_expand (z w : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    z * w =
      ((reK d z * reK d w + (d : ℚ) * imK d z * imK d w : ℚ) :
        AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) +
      (reK d z * imK d w + imK d z * reK d w) • θ d := by
  conv_lhs => rw [eq_reK_add_imK d z, eq_reK_add_imK d w]
  have hθ2 : θ d * θ d = (d : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := by
    rw [← pow_two (θ d), θ_sq, Rat.cast_intCast]
  have hsmul : ∀ q : ℚ, q • θ d = (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d :=
    fun q => by rw [Algebra.smul_def]; rfl
  rw [hsmul]
  push_cast
  linear_combination ((imK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) *
    (imK d w : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) * hθ2

private lemma reK_mul (z w : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    reK d (z * w) = reK d z * reK d w + (d : ℚ) * imK d z * imK d w := by
  rw [mul_expand, map_add, map_smul, reK_ratCast, reK_θ]; ring

private lemma imK_mul (z w : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    imK d (z * w) = reK d z * imK d w + imK d z * reK d w := by
  rw [mul_expand, map_add, map_smul, imK_ratCast, imK_θ]; ring

private noncomputable def normK (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) : ℚ :=
  (reK d z) ^ 2 - (d : ℚ) * (imK d z) ^ 2

private lemma normK_mul (z w : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    normK d (z * w) = normK d z * normK d w := by
  simp only [normK, reK_mul, imK_mul]; ring

private lemma normK_ratCast (q : ℚ) :
    normK d (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = q ^ 2 := by
  dsimp only [normK]; rw [reK_ratCast, imK_ratCast]; ring

private lemma normK_eq_zero_iff (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    normK d z = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_cases him : imK d z = 0
    · have hre : reK d z = 0 := by simp only [normK, him] at h; nlinarith
      exact eq_of_reK_imK d (by simpa using hre) (by simpa using him)
    · exfalso
      apply d_not_rat_sq d (reK d z / imK d z)
      field_simp [him]; dsimp only [normK] at h; linarith
  · rintro rfl; simp [normK]

private noncomputable def conjKHom :
    AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) →ₐ[ℚ]
      AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) :=
  AdjoinRoot.liftAlgHom (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) (Algebra.ofId ℚ _) (-(θ d)) (by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, neg_sq, θ_sq]
    simp)

private lemma conjKHom_θ : conjKHom d (θ d) = -(θ d) := by
  dsimp only [conjKHom, θ]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

private lemma conjKHom_ratCast (q : ℚ) :
    conjKHom d (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = q :=
  map_ratCast (conjKHom d) q

private lemma conjKHom_inv (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    conjKHom d (conjKHom d z) = z := by
  conv_lhs => rw [eq_reK_add_imK d z]
  rw [map_add, map_mul, conjKHom_ratCast, conjKHom_ratCast, conjKHom_θ,
    map_add, map_mul, conjKHom_ratCast, conjKHom_ratCast, map_neg, conjKHom_θ, neg_neg,
    ← eq_reK_add_imK d z]

private noncomputable def conjK :
    AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) ≃ₐ[ℚ]
      AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) :=
  AlgEquiv.ofAlgHom (conjKHom d) (conjKHom d) (AlgHom.ext (conjKHom_inv d)) (AlgHom.ext (conjKHom_inv d))

private lemma conjK_θ : conjK d (θ d) = -(θ d) := conjKHom_θ d

private lemma conjK_ratCast (q : ℚ) :
    conjK d (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = q :=
  map_ratCast (conjK d) q

private lemma conjK_conjK (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    conjK d (conjK d z) = z := conjKHom_inv d z

private lemma reK_conjK (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    reK d (conjK d z) = reK d z := by
  conv_lhs => rw [eq_reK_add_imK d z]
  rw [map_add, map_mul, conjK_ratCast, conjK_ratCast, conjK_θ, mul_neg, map_add, map_neg]
  have h : (imK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d = (imK d z) • θ d := by
    rw [Algebra.smul_def]; rfl
  rw [h, map_smul, reK_ratCast, reK_θ]; ring

private lemma imK_conjK (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    imK d (conjK d z) = -(imK d z) := by
  conv_lhs => rw [eq_reK_add_imK d z]
  rw [map_add, map_mul, conjK_ratCast, conjK_ratCast, conjK_θ, mul_neg, map_add, map_neg]
  have h : (imK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d = (imK d z) • θ d := by
    rw [Algebra.smul_def]; rfl
  rw [h, map_smul, imK_ratCast, imK_θ]; ring

private lemma mul_conjK (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    z * conjK d z = (normK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := by
  apply eq_of_reK_imK d
  · rw [reK_mul, reK_conjK, imK_conjK, reK_ratCast, normK]; ring
  · rw [imK_mul, reK_conjK, imK_conjK, imK_ratCast]; ring

private lemma sub_conjK (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    z - conjK d z = ((2 * imK d z : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d := by
  apply eq_of_reK_imK d
  · rw [map_sub, reK_conjK, sub_self, reK_mul, reK_ratCast, reK_θ, imK_ratCast]; ring
  · rw [map_sub, imK_conjK, imK_mul, reK_ratCast, imK_θ, imK_ratCast]; ring

private lemma aeval_charPoly (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    Polynomial.aeval z
      (Polynomial.X ^ 2 - Polynomial.C (2 * reK d z) * Polynomial.X + Polynomial.C (normK d z)) = 0 := by
  rw [Polynomial.aeval_add, Polynomial.aeval_sub, Polynomial.aeval_mul, Polynomial.aeval_X_pow,
    Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
  change z ^ 2 - ((2 * reK d z : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * z +
    (normK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = 0
  apply eq_of_reK_imK d
  · rw [map_add, map_sub, pow_two z, reK_mul, reK_mul, reK_ratCast, imK_ratCast, reK_ratCast, map_zero, normK]
    ring
  · rw [map_add, map_sub, pow_two z, imK_mul, imK_mul, reK_ratCast, imK_ratCast, imK_ratCast, map_zero]
    ring

private lemma isIntegral_iff_trace_norm
    (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    IsIntegral ℤ z ↔ (∃ t : ℤ, (2 * reK d z : ℚ) = (t : ℚ)) ∧ (∃ n : ℤ, normK d z = (n : ℚ)) := by
  constructor
  · intro hz
    by_cases him : imK d z = 0
    · have hz_eq : z = algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) (reK d z) := by
        change z = (reK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
        conv_lhs => rw [eq_reK_add_imK d z, him]
        simp
      have hq_int : IsIntegral ℤ (reK d z) := by
        rw [hz_eq] at hz
        exact (isIntegral_algebraMap_iff (algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))).injective).mp hz
      obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
      have ha' : (a : ℚ) = reK d z := ha
      refine ⟨⟨2 * a, ?_⟩, ⟨a ^ 2, ?_⟩⟩
      · rw [← ha']; push_cast; rfl
      · simp only [normK, him, ← ha']; push_cast; ring
    · let Q : Polynomial ℚ :=
        Polynomial.X ^ 2 - Polynomial.C (2 * reK d z) * Polynomial.X + Polynomial.C (normK d z)
      have hQ1_deg : (Polynomial.C (2 * reK d z) * Polynomial.X : Polynomial ℚ).degree < (Polynomial.X ^ 2 : Polynomial ℚ).degree := by
        calc (Polynomial.C (2 * reK d z) * Polynomial.X).degree
            ≤ (Polynomial.C (2 * reK d z)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < (Polynomial.X ^ 2 : Polynomial ℚ).degree := by simp
      have hQ_monic : Q.Monic := by
        dsimp only [Q]
        have h1 : (Polynomial.X ^ 2 - Polynomial.C (2 * reK d z) * Polynomial.X : Polynomial ℚ).Monic :=
          (Polynomial.monic_X_pow 2).sub_of_left hQ1_deg
        refine h1.add_of_left ?_
        calc (Polynomial.C (normK d z)).degree ≤ 0 := Polynomial.degree_C_le
          _ < (Polynomial.X ^ 2 - Polynomial.C (2 * reK d z) * Polynomial.X : Polynomial ℚ).degree := by
              rw [Polynomial.degree_sub_eq_left_of_degree_lt hQ1_deg]; simp
      have hQ_deg : Q.natDegree = 2 := by
        dsimp only [Q]
        have hdeg1 : (Polynomial.X ^ 2 - Polynomial.C (2 * reK d z) * Polynomial.X : Polynomial ℚ).natDegree = 2 := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · simp
          · calc (Polynomial.C (2 * reK d z) * Polynomial.X).natDegree
                ≤ (Polynomial.C (2 * reK d z)).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
              _ = 0 + 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
              _ < (Polynomial.X ^ 2 : Polynomial ℚ).natDegree := by simp
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact hdeg1
        · rw [hdeg1, Polynomial.natDegree_C]; omega
      have hQ_root : Polynomial.aeval z Q = 0 := aeval_charPoly d z
      have hdvd : minpoly ℚ z ∣ Q := minpoly.dvd ℚ z hQ_root
      have hmin_monic : (minpoly ℚ z).Monic := minpoly.monic hz.tower_top
      have hmin_ne : minpoly ℚ z ≠ 0 := hmin_monic.ne_zero
      have hmin_deg_le : (minpoly ℚ z).natDegree ≤ 2 :=
        (Polynomial.natDegree_le_of_dvd hdvd hQ_monic.ne_zero).trans_eq hQ_deg
      have hmin_deg_ge : 2 ≤ (minpoly ℚ z).natDegree := by
        by_contra hlt
        have hpos : 0 < (minpoly ℚ z).natDegree := minpoly.natDegree_pos hz.tower_top
        have hdeg1 : (minpoly ℚ z).natDegree = 1 := by omega
        have hlin : minpoly ℚ z = Polynomial.X + Polynomial.C ((minpoly ℚ z).coeff 0) := by
          ext k
          rcases k with _ | _ | k
          · simp
          · have hc1 : (minpoly ℚ z).coeff 1 = 1 := by
              rw [← hdeg1]; exact hmin_monic.coeff_natDegree
            simp [hc1]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (minpoly ℚ z).natDegree < k + 2)]
            simp [Polynomial.coeff_X]
        have hroot := minpoly.aeval ℚ z
        rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hroot
        have hz_rat : z = ((-((minpoly ℚ z).coeff 0) : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := by
          change z = algebraMap ℚ _ (-((minpoly ℚ z).coeff 0))
          rw [map_neg]; exact eq_neg_of_add_eq_zero_left hroot
        have : imK d z = 0 := by rw [hz_rat, imK_ratCast]
        exact him this
      have hmin_deg : (minpoly ℚ z).natDegree = 2 := le_antisymm hmin_deg_le hmin_deg_ge
      have hmin_eq_Q : minpoly ℚ z = Q := by
        rcases hdvd with ⟨g, hg⟩
        have hg_ne : g ≠ 0 := fun h0 => hQ_monic.ne_zero (by rw [hg, h0, mul_zero])
        have hg_deg : g.natDegree = 0 := by
          have := congrArg Polynomial.natDegree hg
          rw [hQ_deg, Polynomial.natDegree_mul hmin_ne hg_ne, hmin_deg] at this
          omega
        have hg_lc : g.leadingCoeff = 1 := by
          have := congrArg Polynomial.leadingCoeff hg
          rw [hQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hmin_monic.leadingCoeff, one_mul] at this
          exact this.symm
        have hg_one : g = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg]
          have : g.coeff 0 = 1 := by rw [← hg_deg]; exact hg_lc
          rw [this, map_one]
        rw [hg, hg_one, mul_one]
      have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (K := ℚ) hz
      rw [hmin_eq_Q] at hmap
      have hc1 : Q.coeff 1 = -(2 * reK d z) := by
        dsimp only [Q]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_C]
      have hc0 : Q.coeff 0 = normK d z := by
        dsimp only [Q]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_C]
      have hm1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) hmap
      have hm0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) hmap
      rw [hc1, Polynomial.coeff_map] at hm1
      rw [hc0, Polynomial.coeff_map] at hm0
      refine ⟨⟨-((minpoly ℤ z).coeff 1), ?_⟩, ⟨(minpoly ℤ z).coeff 0, ?_⟩⟩
      · push_cast; linarith [show -(2 * reK d z) = (((minpoly ℤ z).coeff 1 : ℤ) : ℚ) from hm1]
      · exact hm0
  · rintro ⟨⟨t, ht⟩, ⟨n, hn⟩⟩
    refine ⟨Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C n, ?_, ?_⟩
    · have h1deg : (Polynomial.C t * Polynomial.X : Polynomial ℤ).degree < (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
        calc (Polynomial.C t * Polynomial.X).degree
            ≤ (Polynomial.C t).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < (Polynomial.X ^ 2 : Polynomial ℤ).degree := by simp
      have h1 : (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X : Polynomial ℤ).Monic :=
        (Polynomial.monic_X_pow 2).sub_of_left h1deg
      refine h1.add_of_left ?_
      calc (Polynomial.C n).degree ≤ 0 := Polynomial.degree_C_le
        _ < (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X : Polynomial ℤ).degree := by
            rw [Polynomial.degree_sub_eq_left_of_degree_lt h1deg]; simp
    · have h0 := aeval_charPoly d z
      rw [ht, hn] at h0
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
      rw [Polynomial.aeval_add, Polynomial.aeval_sub, Polynomial.aeval_mul, Polynomial.aeval_X_pow,
        Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X] at h0
      simpa using h0

private noncomputable def δ₀ : ℚ := if d % 4 = 1 then 1 else 2

private noncomputable def ωK : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) :=
  if d % 4 = 1 then ((1 / 2 : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) +
    ((1 / 2 : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d else θ d

private lemma reK_ωK : reK d (ωK d) = if d % 4 = 1 then (1 / 2 : ℚ) else 0 := by
  dsimp only [ωK]
  split_ifs
  · have h : ((1 / 2 : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d = (1 / 2 : ℚ) • θ d := by
      rw [Algebra.smul_def]; rfl
    rw [h, map_add, map_smul, reK_ratCast, reK_θ]; ring
  · exact reK_θ d

private lemma imK_ωK : imK d (ωK d) = if d % 4 = 1 then (1 / 2 : ℚ) else 1 := by
  dsimp only [ωK]
  split_ifs
  · have h : ((1 / 2 : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d = (1 / 2 : ℚ) • θ d := by
      rw [Algebra.smul_def]; rfl
    rw [h, map_add, map_smul, imK_ratCast, imK_θ]; ring
  · exact imK_θ d

private lemma ωK_isIntegral : IsIntegral ℤ (ωK d) := by
  rw [isIntegral_iff_trace_norm d]
  simp only [normK, reK_ωK, imK_ωK]
  split_ifs with h1
  · refine ⟨⟨1, by norm_num⟩, ⟨(1 - d) / 4, ?_⟩⟩
    have hd4 : (4 : ℤ) ∣ 1 - d := by omega
    have hq : (((1 - d) / 4 : ℤ) : ℚ) * 4 = (1 - d : ℚ) := by
      have : ((1 - d) / 4 : ℤ) * 4 = 1 - d := Int.ediv_mul_cancel hd4
      exact_mod_cast this
    linarith
  · refine ⟨⟨0, by norm_num⟩, ⟨-d, by push_cast; ring⟩⟩

private lemma integral_coords_exists (hd_sq : Squarefree d)
    (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) (hz : IsIntegral ℤ z) :
    ∃ m n : ℤ, z = (m : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) +
      (n : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * ωK d := by
  obtain ⟨⟨p, hp⟩, ⟨r, hr⟩⟩ := (isIntegral_iff_trace_norm d z).mp hz
  have hq2d : (2 * imK d z) ^ 2 * (d : ℚ) = ((p ^ 2 - 4 * r : ℤ) : ℚ) := by
    push_cast
    have hr' : (reK d z) ^ 2 - (d : ℚ) * (imK d z) ^ 2 = (r : ℚ) := hr
    linear_combination -4 * hr' + (2 * reK d z + (p : ℚ)) * hp
  obtain ⟨q, hq⟩ := int_of_rat_sq_mul_squarefree d hd_sq ⟨p ^ 2 - 4 * r, hq2d⟩
  have h4div : (4 : ℤ) ∣ p ^ 2 - d * q ^ 2 := by
    refine ⟨r, ?_⟩
    have h1 : ((p ^ 2 - d * q ^ 2 : ℤ) : ℚ) = ((4 * r : ℤ) : ℚ) := by
      push_cast
      have hq2d' : (2 * imK d z) ^ 2 * (d : ℚ) = (p : ℚ) ^ 2 - 4 * (r : ℚ) := by
        simpa using hq2d
      linear_combination -hq2d' + (d : ℚ) * (2 * imK d z + (q : ℚ)) * hq
    exact Int.cast_injective h1
  by_cases h1 : d % 4 = 1
  · have hpq : (2 : ℤ) ∣ p - q := (mod4_sq_sub p q d h4div).1 h1
    refine ⟨(p - q) / 2, q, ?_⟩
    apply eq_of_reK_imK d
    · have hmul : ((q : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * ωK d =
          (q : ℚ) • ωK d := by rw [Algebra.smul_def]; rfl
      have hc1 : (((p - q) / 2 : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
          ((((p - q) / 2 : ℤ) : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
        (Rat.cast_intCast _).symm
      have hc2 : (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
          ((q : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
        (Rat.cast_intCast _).symm
      rw [hc1, hc2, hmul, map_add, map_smul, reK_ratCast, reK_ωK, if_pos h1, smul_eq_mul]
      have h2 : (((p - q) / 2 : ℤ) : ℚ) * 2 = (p - q : ℚ) := by
        have : ((p - q) / 2 : ℤ) * 2 = p - q := Int.ediv_mul_cancel hpq
        exact_mod_cast this
      linarith
    · have hmul : ((q : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * ωK d =
          (q : ℚ) • ωK d := by rw [Algebra.smul_def]; rfl
      have hc1 : (((p - q) / 2 : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
          ((((p - q) / 2 : ℤ) : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
        (Rat.cast_intCast _).symm
      have hc2 : (q : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
          ((q : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
        (Rat.cast_intCast _).symm
      rw [hc1, hc2, hmul, map_add, map_smul, imK_ratCast, imK_ωK, if_pos h1, smul_eq_mul]
      linarith
  · have hd_not4 : ¬ ((4 : ℤ) ∣ d) := by
      intro h4
      have hu : IsUnit (2 : ℤ) := hd_sq 2 (by simpa using h4)
      have := Int.isUnit_iff_natAbs_eq.mp hu
      omega
    have hd_mod : d % 4 = 2 ∨ d % 4 = 3 := by omega
    have hpq_even : (2 : ℤ) ∣ p ∧ (2 : ℤ) ∣ q := (mod4_sq_sub p q d h4div).2 hd_mod
    refine ⟨p / 2, q / 2, ?_⟩
    apply eq_of_reK_imK d
    · have hmul : (((q / 2 : ℤ) : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * ωK d =
          ((q / 2 : ℤ) : ℚ) • ωK d := by rw [Algebra.smul_def]; rfl
      have hc1 : ((p / 2 : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
          (((p / 2 : ℤ) : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
        (Rat.cast_intCast _).symm
      have hc2 : ((q / 2 : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
          (((q / 2 : ℤ) : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
        (Rat.cast_intCast _).symm
      rw [hc1, hc2, hmul, map_add, map_smul, reK_ratCast, reK_ωK, if_neg h1, smul_eq_mul]
      have h2 : ((p / 2 : ℤ) : ℚ) * 2 = (p : ℚ) := by
        have : (p / 2 : ℤ) * 2 = p := Int.ediv_mul_cancel hpq_even.1
        exact_mod_cast this
      linarith
    · have hmul : (((q / 2 : ℤ) : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * ωK d =
          ((q / 2 : ℤ) : ℚ) • ωK d := by rw [Algebra.smul_def]; rfl
      have hc1 : ((p / 2 : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
          (((p / 2 : ℤ) : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
        (Rat.cast_intCast _).symm
      have hc2 : ((q / 2 : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
          (((q / 2 : ℤ) : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
        (Rat.cast_intCast _).symm
      rw [hc1, hc2, hmul, map_add, map_smul, imK_ratCast, imK_ωK, if_neg h1, smul_eq_mul]
      have h2 : ((q / 2 : ℤ) : ℚ) * 2 = (q : ℚ) := by
        have : (q / 2 : ℤ) * 2 = q := Int.ediv_mul_cancel hpq_even.2
        exact_mod_cast this
      linarith

private noncomputable def ωOK :
    NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
  ⟨ωK d, ωK_isIntegral d⟩

private lemma ok_coe_intCast (k : ℤ) :
    ((k : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))).1) =
      ((k : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := by
  change (k : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
    ((k : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
  exact (Rat.cast_intCast k).symm

private lemma ωOK_sq :
    (ωOK d) ^ 2 = (if d % 4 = 1 then (1 : ℤ) else 0) • ωOK d -
      ((if d % 4 = 1 then (1 - d) / 4 else -d : ℤ) :
        NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) := by
  apply Subtype.ext
  split_ifs with h1
  · change (ωK d) ^ 2 = (1 : ℤ) • ωK d - (((1 - d) / 4 : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
    rw [one_zsmul, ← Rat.cast_intCast ((1 - d) / 4)]
    apply eq_of_reK_imK d
    · rw [pow_two (ωK d), reK_mul, map_sub, reK_ωK, imK_ωK, reK_ratCast]
      simp only [if_pos h1]
      have hd4 : (4 : ℤ) ∣ 1 - d := by omega
      have hq : (((1 - d) / 4 : ℤ) : ℚ) * 4 = (1 - d : ℚ) := by
        have : ((1 - d) / 4 : ℤ) * 4 = 1 - d := Int.ediv_mul_cancel hd4
        exact_mod_cast this
      linarith
    · rw [pow_two (ωK d), imK_mul, map_sub, reK_ωK, imK_ωK, imK_ratCast]
      simp only [if_pos h1]; ring
  · change (ωK d) ^ 2 = (0 : ℤ) • ωK d - ((-d : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
    rw [zero_zsmul, zero_sub, Int.cast_neg, neg_neg]
    dsimp only [ωK]; rw [if_neg h1, θ_sq, Rat.cast_intCast]

private noncomputable def conjOK :
    NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ≃+*
      NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
  { toFun := fun x => ⟨conjK d x.1, IsIntegral.map (conjK d).toAlgHom x.2⟩
    invFun := fun x => ⟨conjK d x.1, IsIntegral.map (conjK d).toAlgHom x.2⟩
    left_inv := fun x => Subtype.ext (conjK_conjK d x.1)
    right_inv := fun x => Subtype.ext (conjK_conjK d x.1)
    map_mul' := fun x y => Subtype.ext (map_mul (conjK d) x.1 y.1)
    map_add' := fun x y => Subtype.ext (map_add (conjK d) x.1 y.1) }

private lemma conjOK_coe (x : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) :
    ((conjOK d x : NumberField.RingOfIntegers _) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
      conjK d x.1 := rfl

private lemma conjOK_intCast (m : ℤ) :
    conjOK d (m : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) = m :=
  map_intCast (conjOK d) m

private lemma ok_decomp_unique (m₁ n₁ m₂ n₂ : ℤ)
    (h : ((m₁ : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) +
          (n₁ : NumberField.RingOfIntegers _) * ωOK d) =
         ((m₂ : NumberField.RingOfIntegers _) + (n₂ : NumberField.RingOfIntegers _) * ωOK d)) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  have hK : ((m₁ : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) +
      (n₁ : ℚ) • ωK d = ((m₂ : ℚ) : AdjoinRoot _) + (n₂ : ℚ) • ωK d := by
    have h1 : (m₁ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) +
        (n₁ : AdjoinRoot _) * ωK d =
        (m₂ : AdjoinRoot _) + (n₂ : AdjoinRoot _) * ωK d := congrArg Subtype.val h
    have hsm : ∀ k : ℤ, ((k : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * ωK d =
        (k : ℚ) • ωK d := fun k => by rw [Algebra.smul_def]; rfl
    rw [← Rat.cast_intCast m₁, ← Rat.cast_intCast n₁, ← Rat.cast_intCast m₂, ← Rat.cast_intCast n₂,
      hsm n₁, hsm n₂] at h1
    exact h1
  have him := congrArg (imK d) hK
  rw [map_add, map_add, map_smul, map_smul, imK_ratCast, imK_ratCast, imK_ωK, smul_eq_mul, smul_eq_mul] at him
  have hn_q : (n₁ : ℚ) = (n₂ : ℚ) := by
    split_ifs at him <;> linarith
  have hn : n₁ = n₂ := Int.cast_injective hn_q
  subst hn
  have hre := congrArg (reK d) hK
  rw [map_add, map_add, map_smul, reK_ratCast, reK_ratCast, smul_eq_mul] at hre
  have hm_q : (m₁ : ℚ) = (m₂ : ℚ) := by linarith
  exact ⟨Int.cast_injective hm_q, rfl⟩

private noncomputable def coord1 (hd_sq : Squarefree d)
    (x : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) : ℤ :=
  (integral_coords_exists d hd_sq x.1 x.2).choose

private noncomputable def coord2 (hd_sq : Squarefree d)
    (x : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) : ℤ :=
  (integral_coords_exists d hd_sq x.1 x.2).choose_spec.choose

private lemma ok_eq_coords (hd_sq : Squarefree d)
    (x : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) :
    x = (coord1 d hd_sq x : NumberField.RingOfIntegers _) +
      (coord2 d hd_sq x : NumberField.RingOfIntegers _) * ωOK d := by
  apply Subtype.ext
  exact (integral_coords_exists d hd_sq x.1 x.2).choose_spec.choose_spec

private lemma coords_of_add_mul (hd_sq : Squarefree d) (m n : ℤ) :
    coord1 d hd_sq ((m : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) +
      (n : NumberField.RingOfIntegers _) * ωOK d) = m ∧
    coord2 d hd_sq ((m : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) +
      (n : NumberField.RingOfIntegers _) * ωOK d) = n :=
  ok_decomp_unique d _ _ m n (ok_eq_coords d hd_sq _).symm

private lemma coord1_add (hd_sq : Squarefree d)
    (x y : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) :
    coord1 d hd_sq (x + y) = coord1 d hd_sq x + coord1 d hd_sq y := by
  have hx := ok_eq_coords d hd_sq x
  have hy := ok_eq_coords d hd_sq y
  have hxy : x + y = ((coord1 d hd_sq x + coord1 d hd_sq y : ℤ) : NumberField.RingOfIntegers _) +
      ((coord2 d hd_sq x + coord2 d hd_sq y : ℤ) : NumberField.RingOfIntegers _) * ωOK d := by
    conv_lhs => rw [hx, hy]
    push_cast; ring
  rw [hxy]
  exact (coords_of_add_mul d hd_sq _ _).1

private lemma coord2_add (hd_sq : Squarefree d)
    (x y : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) :
    coord2 d hd_sq (x + y) = coord2 d hd_sq x + coord2 d hd_sq y := by
  have hx := ok_eq_coords d hd_sq x
  have hy := ok_eq_coords d hd_sq y
  have hxy : x + y = ((coord1 d hd_sq x + coord1 d hd_sq y : ℤ) : NumberField.RingOfIntegers _) +
      ((coord2 d hd_sq x + coord2 d hd_sq y : ℤ) : NumberField.RingOfIntegers _) * ωOK d := by
    conv_lhs => rw [hx, hy]
    push_cast; ring
  rw [hxy]
  exact (coords_of_add_mul d hd_sq _ _).2

private lemma coord1_zsmul (hd_sq : Squarefree d) (k : ℤ)
    (x : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) :
    coord1 d hd_sq (k • x) = k * coord1 d hd_sq x := by
  have hx := ok_eq_coords d hd_sq x
  have hkx : k • x = ((k * coord1 d hd_sq x : ℤ) : NumberField.RingOfIntegers _) +
      ((k * coord2 d hd_sq x : ℤ) : NumberField.RingOfIntegers _) * ωOK d := by
    conv_lhs => rw [hx]
    rw [zsmul_eq_mul]; push_cast; ring
  rw [hkx]
  exact (coords_of_add_mul d hd_sq _ _).1

private lemma coord2_zsmul (hd_sq : Squarefree d) (k : ℤ)
    (x : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) :
    coord2 d hd_sq (k • x) = k * coord2 d hd_sq x := by
  have hx := ok_eq_coords d hd_sq x
  have hkx : k • x = ((k * coord1 d hd_sq x : ℤ) : NumberField.RingOfIntegers _) +
      ((k * coord2 d hd_sq x : ℤ) : NumberField.RingOfIntegers _) * ωOK d := by
    conv_lhs => rw [hx]
    rw [zsmul_eq_mul]; push_cast; ring
  rw [hkx]
  exact (coords_of_add_mul d hd_sq _ _).2

private lemma sub_conjK_eq_coord2 (hd_sq : Squarefree d)
    (x : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) :
    (x.1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) - conjK d x.1 =
      ((coord2 d hd_sq x : ℤ) : AdjoinRoot _) * ((δ₀ d : AdjoinRoot _) * θ d) := by
  have hx : x.1 = ((coord1 d hd_sq x : ℚ) : AdjoinRoot _) + ((coord2 d hd_sq x : ℚ) : AdjoinRoot _) * ωK d := by
    have h1 : x.1 = (coord1 d hd_sq x : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) +
        (coord2 d hd_sq x : AdjoinRoot _) * ωK d := congrArg Subtype.val (ok_eq_coords d hd_sq x)
    rwa [← Rat.cast_intCast (coord1 d hd_sq x), ← Rat.cast_intCast (coord2 d hd_sq x)] at h1
  have him : imK d x.1 = (coord2 d hd_sq x : ℚ) * imK d (ωK d) := by
    rw [hx]
    have hmul : ((coord2 d hd_sq x : ℚ) : AdjoinRoot _) * ωK d = (coord2 d hd_sq x : ℚ) • ωK d := by
      rw [Algebra.smul_def]; rfl
    rw [hmul, map_add, map_smul, imK_ratCast, smul_eq_mul]; ring
  rw [sub_conjK d x.1, him, imK_ωK]
  dsimp only [δ₀]
  split_ifs
  · push_cast; ring
  · push_cast; ring

private lemma delta0_theta_sq :
    (((δ₀ d : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d) ^ 2) =
      ((fundDisc d : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := by
  dsimp only [δ₀, fundDisc]
  split_ifs
  · simp [θ_sq]
  · rw [mul_pow, θ_sq]; push_cast; ring

private lemma delta0_theta_ne_zero (hd_sq : Squarefree d) :
    ((δ₀ d : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d) ≠ 0 := by
  intro h0
  have hsq := delta0_theta_sq d
  rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq
  have hfd : fundDisc d ≠ 0 := by
    have hd0 : d ≠ 0 := hd_sq.ne_zero
    dsimp only [fundDisc]; split_ifs <;> omega
  have : ((fundDisc d : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ≠ 0 :=
    Int.cast_ne_zero.mpr hfd
  exact this hsq.symm

private lemma ok_finrank (hd_sq : Squarefree d) :
    Module.finrank ℤ (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) = 2 := by
  let e : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun x i => if i = 0 then coord1 d hd_sq x else coord2 d hd_sq x
      invFun := fun v => (v 0 : NumberField.RingOfIntegers _) + (v 1 : NumberField.RingOfIntegers _) * ωOK d
      map_add' := fun x y => by ext i; fin_cases i <;> simp [coord1_add, coord2_add]
      map_smul' := fun k x => by
        ext i; fin_cases i
        · exact coord1_zsmul d hd_sq k x
        · exact coord2_zsmul d hd_sq k x
      left_inv := fun x => (ok_eq_coords d hd_sq x).symm
      right_inv := fun v => by
        ext i; fin_cases i
        · simp [(coords_of_add_mul d hd_sq (v 0) (v 1)).1]
        · simp [(coords_of_add_mul d hd_sq (v 0) (v 1)).2] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

private lemma instNumberFieldK :
    NumberField (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := by
  have : Module.Finite ℚ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
    Module.Finite.of_basis (basisK d)
  exact ⟨⟩

private lemma ideal_eq_of_le_of_absNorm_eq
    {I J : Ideal (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))))}
    (hle : I ≤ J) (hI : I ≠ ⊥) (hnorm : Ideal.absNorm I = Ideal.absNorm J) : I = J := by
  have := instNumberFieldK d
  have hIpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hcardI : Nat.card (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ⧸ I) =
      Ideal.absNorm I := rfl
  have hcardJ : Nat.card (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ⧸ J) =
      Ideal.absNorm J := rfl
  have hfinI : Finite (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ⧸ I) :=
    Nat.finite_of_card_ne_zero (by rw [hcardI]; omega)
  have hfinJ : Finite (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ⧸ J) :=
    Nat.finite_of_card_ne_zero (by rw [hcardJ, ← hnorm]; omega)
  let q : (NumberField.RingOfIntegers _ ⧸ I) →+* (NumberField.RingOfIntegers _ ⧸ J) :=
    Ideal.Quotient.factor hle
  have hsurj : Function.Surjective q := Ideal.Quotient.factor_surjective hle
  have hinj : Function.Injective q := by
    let : Fintype (NumberField.RingOfIntegers _ ⧸ I) := Fintype.ofFinite _
    let : Fintype (NumberField.RingOfIntegers _ ⧸ J) := Fintype.ofFinite _
    have hfc : Fintype.card (NumberField.RingOfIntegers _ ⧸ I) =
        Fintype.card (NumberField.RingOfIntegers _ ⧸ J) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardI, hcardJ, hnorm]
    exact (Fintype.bijective_iff_surjective_and_card q).mpr ⟨hsurj, hfc⟩ |>.1
  apply le_antisymm hle
  intro x hx
  have hq0 : q (Ideal.Quotient.mk I x) = 0 := by
    change Ideal.Quotient.mk J x = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hmk0 : Ideal.Quotient.mk I x = 0 := hinj (by rw [hq0, map_zero])
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0

private lemma absNorm_map_conjOK
    (I : Ideal (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))))) :
    Ideal.absNorm (I.map (conjOK d).toRingHom) = Ideal.absNorm I := by
  have := instNumberFieldK d
  change Nat.card (_ ⧸ I.map (conjOK d).toRingHom) = Nat.card (_ ⧸ I)
  let e : (_ ⧸ I) ≃+* (_ ⧸ I.map (conjOK d).toRingHom) :=
    Ideal.quotientEquiv I (I.map (conjOK d).toRingHom) (conjOK d) rfl
  exact (Nat.card_congr e.toEquiv).symm

private lemma mem_map_conjOK_iff
    (I : Ideal (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))))
    (y : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) :
    y ∈ I.map (conjOK d).toRingHom ↔ conjOK d y ∈ I := by
  constructor
  · intro hy
    have h1 : (conjOK d).symm y ∈ (I.map (conjOK d).toRingHom).map (conjOK d).symm.toRingHom :=
      Ideal.mem_map_of_mem _ hy
    rw [Ideal.map_map] at h1
    have hcomp : (conjOK d).symm.toRingHom.comp (conjOK d).toRingHom = RingHom.id _ :=
      RingHom.ext fun x => (conjOK d).symm_apply_apply x
    rw [hcomp, Ideal.map_id] at h1
    exact h1
  · intro hy
    have h1 := Ideal.mem_map_of_mem (conjOK d).toRingHom hy
    have h2 : (conjOK d).toRingHom (conjOK d y) = y := Subtype.ext (conjK_conjK d y.1)
    rwa [h2] at h1

private lemma exists_hermite_basis (hd_sq : Squarefree d)
    (I : Ideal (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))))
    (hI : I ≠ ⊥) :
    ∃ (a₀ b₀ : ℕ) (e₂ : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))),
      0 < a₀ ∧ 0 < b₀ ∧
      ((a₀ : ℤ) : NumberField.RingOfIntegers _) ∈ I ∧
      e₂ ∈ I ∧
      coord2 d hd_sq e₂ = (b₀ : ℤ) ∧
      (∀ z ∈ I, ∃ x y : ℤ, z = x • ((a₀ : ℤ) : NumberField.RingOfIntegers _) + y • e₂) ∧
      Ideal.absNorm I = a₀ * b₀ ∧
      I * I.map (conjOK d).toRingHom = Ideal.span {((a₀ * b₀ : ℕ) : NumberField.RingOfIntegers _)} := by
  have := instNumberFieldK d
  have hex_a : ∃ a : ℕ, 0 < a ∧ ((a : ℤ) : NumberField.RingOfIntegers _) ∈ I := by
    have hne : ∃ γ ∈ I, γ ≠ 0 := by
      by_contra h
      apply hI
      exact le_antisymm (fun x hx => by
        by_contra hx0
        exact h ⟨x, hx, hx0⟩) bot_le
    obtain ⟨γ, hγI, hγ0⟩ := hne
    have hγc : γ * conjOK d γ ∈ I := I.mul_mem_right _ hγI
    obtain ⟨_, ⟨n, hn⟩⟩ := (isIntegral_iff_trace_norm d γ.1).mp γ.2
    have hmul_eq : γ * conjOK d γ = (n : NumberField.RingOfIntegers _) := by
      apply Subtype.ext
      change γ.1 * conjK d γ.1 = (n : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
      rw [mul_conjK, hn, Rat.cast_intCast]
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0] at hn
      have : γ.1 = 0 := (normK_eq_zero_iff d γ.1).mp (by simpa using hn)
      exact hγ0 (Subtype.ext this)
    refine ⟨n.natAbs, Int.natAbs_pos.mpr hn0, ?_⟩
    rw [hmul_eq] at hγc
    rcases Int.natAbs_eq n with h | h
    · rwa [← h]
    · have : ((n.natAbs : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) =
          -(n : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) := by
        have h1 : (n.natAbs : ℤ) = -n := by linarith
        rw [h1, Int.cast_neg]
      rw [this]; exact I.neg_mem hγc
  let a₀ : ℕ := Nat.find hex_a
  have ha₀_pos : 0 < a₀ := (Nat.find_spec hex_a).1
  have ha₀_mem : ((a₀ : ℤ) : NumberField.RingOfIntegers _) ∈ I := (Nat.find_spec hex_a).2
  have ha₀_dvd : ∀ m : ℤ, (m : NumberField.RingOfIntegers _) ∈ I → (a₀ : ℤ) ∣ m := by
    intro m hm
    let r : ℤ := m % (a₀ : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg m (by exact_mod_cast ha₀_pos.ne')
    have hr_lt : r < (a₀ : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast ha₀_pos)
    have hr_mem : (r : NumberField.RingOfIntegers _) ∈ I := by
      have hdiv : r = m - (a₀ : ℤ) * (m / (a₀ : ℤ)) := by
        have := Int.mul_ediv_add_emod m (a₀ : ℤ); linarith
      rw [hdiv, Int.cast_sub, Int.cast_mul]
      exact I.sub_mem hm (I.mul_mem_right _ ha₀_mem)
    have hr0 : r = 0 := by
      by_contra hne
      have hr_pos : 0 < r.toNat := by omega
      have hr_lt_nat : r.toNat < a₀ := by omega
      have hmem' : ((r.toNat : ℤ) : NumberField.RingOfIntegers _) ∈ I := by
        rwa [Int.toNat_of_nonneg hr_nn]
      exact Nat.find_min hex_a hr_lt_nat ⟨hr_pos, hmem'⟩
    exact Int.dvd_of_emod_eq_zero hr0
  have hex_b : ∃ b : ℕ, 0 < b ∧ ∃ x ∈ I, coord2 d hd_sq x = (b : ℤ) := by
    refine ⟨a₀, ha₀_pos, ((a₀ : ℤ) : NumberField.RingOfIntegers _) * ωOK d, I.mul_mem_right _ ha₀_mem, ?_⟩
    have := (coords_of_add_mul d hd_sq 0 (a₀ : ℤ)).2
    simpa using this
  let b₀ : ℕ := Nat.find hex_b
  have hb₀_pos : 0 < b₀ := (Nat.find_spec hex_b).1
  obtain ⟨e₂, he₂_mem, he₂_c2⟩ := (Nat.find_spec hex_b).2
  have hzsmul_mem : ∀ (k : ℤ) (v : NumberField.RingOfIntegers _), v ∈ I → k • v ∈ I := by
    intro k v hv; rw [zsmul_eq_mul]; exact I.mul_mem_left _ hv
  have hb₀_dvd : ∀ x ∈ I, (b₀ : ℤ) ∣ coord2 d hd_sq x := by
    intro x hx
    let r : ℤ := coord2 d hd_sq x % (b₀ : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hb₀_pos.ne')
    have hr_lt : r < (b₀ : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hb₀_pos)
    let y : NumberField.RingOfIntegers _ := x - (coord2 d hd_sq x / (b₀ : ℤ)) • e₂
    have hy_mem : y ∈ I := I.sub_mem hx (hzsmul_mem _ _ he₂_mem)
    have hy_c2 : coord2 d hd_sq y = r := by
      dsimp only [y, r]
      rw [sub_eq_add_neg, coord2_add, ← neg_one_zsmul, coord2_zsmul, coord2_zsmul, he₂_c2]
      have := Int.mul_ediv_add_emod (coord2 d hd_sq x) (b₀ : ℤ); linarith
    have hr0 : r = 0 := by
      by_contra hne
      have hr_pos : 0 < r.toNat := by omega
      have hr_lt_nat : r.toNat < b₀ := by omega
      have hc2' : coord2 d hd_sq y = (r.toNat : ℤ) := by rw [hy_c2, Int.toNat_of_nonneg hr_nn]
      exact Nat.find_min hex_b hr_lt_nat ⟨hr_pos, y, hy_mem, hc2'⟩
    exact Int.dvd_of_emod_eq_zero hr0
  have hspan : ∀ z ∈ I, ∃ x y : ℤ, z = x • ((a₀ : ℤ) : NumberField.RingOfIntegers _) + y • e₂ := by
    intro z hz
    obtain ⟨y, hy⟩ := hb₀_dvd z hz
    let w : NumberField.RingOfIntegers _ := z - y • e₂
    have hw_mem : w ∈ I := I.sub_mem hz (hzsmul_mem _ _ he₂_mem)
    have hw_c2 : coord2 d hd_sq w = 0 := by
      dsimp only [w]
      rw [sub_eq_add_neg, coord2_add, ← neg_one_zsmul, coord2_zsmul, coord2_zsmul, he₂_c2, hy]; ring
    have hw_eq : w = (coord1 d hd_sq w : NumberField.RingOfIntegers _) := by
      have := ok_eq_coords d hd_sq w; rw [hw_c2] at this; simpa using this
    rw [hw_eq] at hw_mem
    obtain ⟨x, hx⟩ := ha₀_dvd (coord1 d hd_sq w) hw_mem
    refine ⟨x, y, ?_⟩
    have : z = w + y • e₂ := by dsimp only [w]; abel
    rw [this, hw_eq, hx, Int.cast_mul, zsmul_eq_mul]; ring
  have habsNorm : Ideal.absNorm I = a₀ * b₀ := by
    change Nat.card (_ ⧸ I) = a₀ * b₀
    let f : Fin a₀ × Fin b₀ → (NumberField.RingOfIntegers _ ⧸ I) := fun p =>
      Ideal.Quotient.mk I (((p.1.1 : ℤ) : NumberField.RingOfIntegers _) +
        ((p.2.1 : ℤ) : NumberField.RingOfIntegers _) * ωOK d)
    have hf_bij : Function.Bijective f := by
      constructor
      · rintro ⟨⟨r₁, hr₁⟩, ⟨s₁, hs₁⟩⟩ ⟨⟨r₂, hr₂⟩, ⟨s₂, hs₂⟩⟩ hEq
        dsimp only [f] at hEq
        have hdiff : (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : NumberField.RingOfIntegers _) +
            (((s₁ : ℤ) - (s₂ : ℤ) : ℤ) : NumberField.RingOfIntegers _) * ωOK d ∈ I := by
          have hsub := Ideal.Quotient.eq.mp hEq
          convert hsub using 1; push_cast; ring
        have hs_dvd : (b₀ : ℤ) ∣ (s₁ : ℤ) - (s₂ : ℤ) := by
          have := hb₀_dvd _ hdiff
          rwa [(coords_of_add_mul d hd_sq _ _).2] at this
        have hs_eq : s₁ = s₂ := by
          rcases hs_dvd with ⟨k, hk⟩
          have hk0 : k = 0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          have : (s₁ : ℤ) = (s₂ : ℤ) := by rw [hk0, mul_zero] at hk; linarith
          exact Int.ofNat.inj this
        subst hs_eq
        simp only [sub_self, Int.cast_zero, zero_mul, add_zero] at hdiff
        have hr_dvd : (a₀ : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) := ha₀_dvd _ hdiff
        have hr_eq : r₁ = r₂ := by
          rcases hr_dvd with ⟨k, hk⟩
          have hk0 : k = 0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          have : (r₁ : ℤ) = (r₂ : ℤ) := by rw [hk0, mul_zero] at hk; linarith
          exact Int.ofNat.inj this
        subst hr_eq; rfl
      · intro q
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
        let s : ℤ := coord2 d hd_sq z % (b₀ : ℤ)
        have hs_nn : 0 ≤ s := Int.emod_nonneg _ (by exact_mod_cast hb₀_pos.ne')
        have hs_lt : s < (b₀ : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hb₀_pos)
        let z₁ : NumberField.RingOfIntegers _ := z - (coord2 d hd_sq z / (b₀ : ℤ)) • e₂
        have hz₁_c2 : coord2 d hd_sq z₁ = s := by
          dsimp only [z₁, s]
          rw [sub_eq_add_neg, coord2_add, ← neg_one_zsmul, coord2_zsmul, coord2_zsmul, he₂_c2]
          have := Int.mul_ediv_add_emod (coord2 d hd_sq z) (b₀ : ℤ); linarith
        let r : ℤ := coord1 d hd_sq z₁ % (a₀ : ℤ)
        have hr_nn : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast ha₀_pos.ne')
        have hr_lt : r < (a₀ : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast ha₀_pos)
        refine ⟨(⟨r.toNat, by omega⟩, ⟨s.toNat, by omega⟩), ?_⟩
        dsimp only [f]
        rw [Int.toNat_of_nonneg hr_nn, Int.toNat_of_nonneg hs_nn, Ideal.Quotient.eq]
        have hz₁_eq := ok_eq_coords d hd_sq z₁
        rw [hz₁_c2] at hz₁_eq
        have hdiff_eq : ((r : NumberField.RingOfIntegers _) + (s : NumberField.RingOfIntegers _) * ωOK d) - z =
            (-(coord1 d hd_sq z₁ / (a₀ : ℤ))) • ((a₀ : ℤ) : NumberField.RingOfIntegers _) +
            (-(coord2 d hd_sq z / (b₀ : ℤ))) • e₂ := by
          have hz_eq : z = z₁ + (coord2 d hd_sq z / (b₀ : ℤ)) • e₂ := by dsimp only [z₁]; abel
          have hr_eq : r - coord1 d hd_sq z₁ = -(coord1 d hd_sq z₁ / (a₀ : ℤ)) * (a₀ : ℤ) := by
            have := Int.mul_ediv_add_emod (coord1 d hd_sq z₁) (a₀ : ℤ); dsimp only [r]; linarith
          conv_lhs => rw [hz_eq, hz₁_eq]
          rw [zsmul_eq_mul, zsmul_eq_mul]
          have hrc : (r : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) -
              (coord1 d hd_sq z₁ : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) =
              (-(coord1 d hd_sq z₁ / (a₀ : ℤ)) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) *
              ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) := by
            exact_mod_cast hr_eq
          linear_combination hrc
        rw [hdiff_eq]
        exact I.add_mem (hzsmul_mem _ _ ha₀_mem) (hzsmul_mem _ _ he₂_mem)
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod,
      Nat.card_eq_fintype_card (α := Fin a₀), Fintype.card_fin,
      Nat.card_eq_fintype_card (α := Fin b₀), Fintype.card_fin]
  have hb₀_dvd_a₀ : (b₀ : ℤ) ∣ (a₀ : ℤ) := by
    have hmem : ((a₀ : ℤ) : NumberField.RingOfIntegers _) * ωOK d ∈ I := I.mul_mem_right _ ha₀_mem
    have := hb₀_dvd _ hmem
    have hc : coord2 d hd_sq (((a₀ : ℤ) : NumberField.RingOfIntegers _) * ωOK d) = (a₀ : ℤ) := by
      have := (coords_of_add_mul d hd_sq 0 (a₀ : ℤ)).2; simpa using this
    rwa [hc] at this
  have hb₀_dvd_c₁ : (b₀ : ℤ) ∣ coord1 d hd_sq e₂ := by
    have hmem : e₂ * ωOK d ∈ I := I.mul_mem_right _ he₂_mem
    have he₂_eq := ok_eq_coords d hd_sq e₂
    rw [he₂_c2] at he₂_eq
    have hmul : e₂ * ωOK d =
        ((-(b₀ : ℤ) * (if d % 4 = 1 then (1 - d) / 4 else -d) : ℤ) : NumberField.RingOfIntegers _) +
        ((coord1 d hd_sq e₂ + (b₀ : ℤ) * (if d % 4 = 1 then (1 : ℤ) else 0) : ℤ) : NumberField.RingOfIntegers _) * ωOK d := by
      conv_lhs => rw [he₂_eq]
      rw [add_mul, mul_assoc, ← pow_two (ωOK d), ωOK_sq d]
      split_ifs <;> simp <;> ring
    have hc2 := hb₀_dvd _ hmem
    rw [hmul, (coords_of_add_mul d hd_sq _ _).2] at hc2
    obtain ⟨k, hk⟩ := hc2
    refine ⟨k - (if d % 4 = 1 then 1 else 0), ?_⟩
    linarith
  obtain ⟨A, hA⟩ := hb₀_dvd_a₀
  obtain ⟨B, hB⟩ := hb₀_dvd_c₁
  have he₂_fac : e₂ = ((b₀ : ℤ) : NumberField.RingOfIntegers _) *
      ((B : NumberField.RingOfIntegers _) + ωOK d) := by
    have := ok_eq_coords d hd_sq e₂
    rw [he₂_c2, hB] at this
    rw [this]; push_cast; ring
  have hA_dvd_norm : (A : ℤ) ∣ coord1 d hd_sq (((B : NumberField.RingOfIntegers _) + ωOK d) *
      conjOK d ((B : NumberField.RingOfIntegers _) + ωOK d)) := by
    let u : NumberField.RingOfIntegers _ := (B : NumberField.RingOfIntegers _) + ωOK d
    have hmem : e₂ * conjOK d u ∈ I := I.mul_mem_right _ he₂_mem
    have hu_norm : ∃ N : ℤ, u * conjOK d u = (N : NumberField.RingOfIntegers _) := by
      obtain ⟨_, ⟨N, hN⟩⟩ := (isIntegral_iff_trace_norm d u.1).mp u.2
      refine ⟨N, Subtype.ext ?_⟩
      change u.1 * conjK d u.1 = (N : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
      rw [mul_conjK, hN, Rat.cast_intCast]
    obtain ⟨N, hN⟩ := hu_norm
    have hN_eq : coord1 d hd_sq (u * conjOK d u) = N := by
      rw [hN]; have := (coords_of_add_mul d hd_sq N 0).1; simpa using this
    rw [hN_eq]
    have hmem2 : (((b₀ : ℤ) * N : ℤ) : NumberField.RingOfIntegers _) ∈ I := by
      have : e₂ * conjOK d u = (((b₀ : ℤ) * N : ℤ) : NumberField.RingOfIntegers _) := by
        rw [he₂_fac, mul_assoc, hN]; push_cast; rfl
      rwa [← this]
    obtain ⟨k, hk⟩ := ha₀_dvd _ hmem2
    rw [hA] at hk
    have hb0_ne : (b₀ : ℤ) ≠ 0 := by exact_mod_cast hb₀_pos.ne'
    exact ⟨k, mul_left_cancel₀ hb0_ne (by linarith)⟩
  have hprod_le : I * I.map (conjOK d).toRingHom ≤ Ideal.span {((a₀ * b₀ : ℕ) : NumberField.RingOfIntegers _)} := by
    rw [Ideal.mul_le]
    intro r hr s hs
    have ht_mem : conjOK d s ∈ I := (mem_map_conjOK_iff d I s).mp hs
    have hs_eq : conjOK d (conjOK d s) = s := Subtype.ext (conjK_conjK d s.1)
    rw [← hs_eq]
    obtain ⟨x₁, y₁, rfl⟩ := hspan r hr
    obtain ⟨x₂, y₂, hts⟩ := hspan (conjOK d s) ht_mem
    rw [hts, Ideal.mem_span_singleton]
    let u : NumberField.RingOfIntegers _ := (B : NumberField.RingOfIntegers _) + ωOK d
    obtain ⟨_, ⟨N, hN⟩⟩ := (isIntegral_iff_trace_norm d u.1).mp u.2
    have huN : u * conjOK d u = (N : NumberField.RingOfIntegers _) := by
      apply Subtype.ext
      change u.1 * conjK d u.1 = (N : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
      rw [mul_conjK, hN, Rat.cast_intCast]
    have hA_dvd_N : (A : ℤ) ∣ N := by
      have h1 : coord1 d hd_sq (u * conjOK d u) = N := by
        rw [huN]; have := (coords_of_add_mul d hd_sq N 0).1; simpa using this
      rwa [h1] at hA_dvd_norm
    obtain ⟨C, hC⟩ := hA_dvd_N
    refine ⟨((x₁ * x₂ * A : ℤ) : NumberField.RingOfIntegers _) +
        ((x₁ * y₂ : ℤ) : NumberField.RingOfIntegers _) * conjOK d u +
        ((y₁ * x₂ : ℤ) : NumberField.RingOfIntegers _) * u +
        ((y₁ * y₂ * C : ℤ) : NumberField.RingOfIntegers _), ?_⟩
    let OK := NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
    have ha0_eq : ((a₀ : ℤ) : OK) = ((b₀ : ℤ) : OK) * (A : OK) := by
      rw [hA, Int.cast_mul]
    have hab_eq : ((a₀ * b₀ : ℕ) : OK) = ((b₀ : ℤ) : OK) ^ 2 * (A : OK) := by
      have h1 : ((a₀ * b₀ : ℕ) : ℤ) = (b₀ : ℤ) ^ 2 * A := by push_cast; rw [hA]; ring
      rw [← Int.cast_natCast (a₀ * b₀), h1]; push_cast; ring
    have hconj_a : conjOK d ((a₀ : ℤ) : OK) = ((a₀ : ℤ) : OK) := conjOK_intCast d _
    have hconj_b : conjOK d ((b₀ : ℤ) : OK) = ((b₀ : ℤ) : OK) := conjOK_intCast d _
    have hconj_e2 : conjOK d e₂ = ((b₀ : ℤ) : OK) * conjOK d u := by
      rw [he₂_fac, map_mul, hconj_b]
    have hN_cast : (N : OK) = (A : OK) * (C : OK) := by
      rw [hC, Int.cast_mul]
    rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul,
      hconj_a, hconj_e2, he₂_fac, ha0_eq, hab_eq]
    push_cast
    linear_combination (((y₁ : OK) * (y₂ : OK)) * ((b₀ : OK) ^ 2)) * (huN.trans hN_cast)
  have hprod_eq : I * I.map (conjOK d).toRingHom =
      Ideal.span {((a₀ * b₀ : ℕ) : NumberField.RingOfIntegers _)} := by
    apply ideal_eq_of_le_of_absNorm_eq d hprod_le
    · intro hbot
      rcases mul_eq_zero.mp hbot with h1 | h2
      · exact hI h1
      · have hnorm0 := congrArg Ideal.absNorm h2
        rw [absNorm_map_conjOK, habsNorm, map_zero] at hnorm0
        nlinarith
    · rw [map_mul, absNorm_map_conjOK, habsNorm, Ideal.absNorm_span_natCast, ok_finrank d hd_sq]
      ring
  exact ⟨a₀, b₀, e₂, ha₀_pos, hb₀_pos, ha₀_mem, he₂_mem, he₂_c2, hspan, habsNorm, hprod_eq⟩

private lemma ideal_cube_inj
    {I J : Ideal (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))))}
    (h : I ^ 3 = J ^ 3) : I = J := by
  have := instNumberFieldK d
  have h1 : I ∣ J := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp ⟨1, by rw [h, mul_one]⟩
  have h2 : J ∣ I := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp ⟨1, by rw [h, mul_one]⟩
  exact le_antisymm (Ideal.dvd_iff_le.mp h2) (Ideal.dvd_iff_le.mp h1)

private lemma normK_sq_of_cube_principal
    {I : Ideal (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))))}
    {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hprod : I * I.map (conjOK d).toRingHom = Ideal.span {((a₀ * b₀ : ℕ) : NumberField.RingOfIntegers _)})
    {α : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))}
    (hcube : I ^ 3 = Ideal.span {α}) :
    (normK d α.1) ^ 2 = ((a₀ * b₀ : ℕ) : ℚ) ^ 6 := by
  have := instNumberFieldK d
  obtain ⟨_, ⟨Nα, hNα⟩⟩ := (isIntegral_iff_trace_norm d α.1).mp α.2
  have hα_mul : α * conjOK d α = (Nα : NumberField.RingOfIntegers _) := by
    apply Subtype.ext
    change α.1 * conjK d α.1 = (Nα : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
    rw [mul_conjK, hNα, Rat.cast_intCast]
  have hmap_cube : (I.map (conjOK d).toRingHom) ^ 3 = Ideal.span {conjOK d α} := by
    rw [← Ideal.map_pow, hcube, Ideal.map_span, Set.image_singleton]; rfl
  let OK := NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
  have hspan_eq : Ideal.span {(Nα : OK)} = Ideal.span {(((a₀ * b₀) ^ 3 : ℕ) : OK)} := by
    calc Ideal.span {(Nα : OK)}
        = Ideal.span {α * conjOK d α} := by rw [hα_mul]
      _ = Ideal.span {α} * Ideal.span {conjOK d α} := (Ideal.span_singleton_mul_span_singleton α (conjOK d α)).symm
      _ = I ^ 3 * (I.map (conjOK d).toRingHom) ^ 3 := by rw [← hcube, ← hmap_cube]
      _ = (I * I.map (conjOK d).toRingHom) ^ 3 := (mul_pow _ _ 3).symm
      _ = Ideal.span {((a₀ * b₀ : ℕ) : OK)} ^ 3 := by rw [hprod]
      _ = Ideal.span {(((a₀ * b₀) ^ 3 : ℕ) : OK)} := by
          rw [Ideal.span_singleton_pow, Nat.cast_pow]
  have hmem1 : (Nα : OK) ∈ Ideal.span {(((a₀ * b₀) ^ 3 : ℕ) : OK)} := by
    rw [← hspan_eq]; exact Ideal.subset_span (Set.mem_singleton _)
  have hmem2 : (((a₀ * b₀) ^ 3 : ℕ) : OK) ∈ Ideal.span {(Nα : OK)} := by
    rw [hspan_eq]; exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem1
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hmem2
  have huv1 : u * v = 1 := by
    have hmul : (((a₀ * b₀) ^ 3 : ℕ) : OK) * (u * v) = (((a₀ * b₀) ^ 3 : ℕ) : OK) * 1 := by
      calc (((a₀ * b₀) ^ 3 : ℕ) : OK) * (u * v)
          = ((((a₀ * b₀) ^ 3 : ℕ) : OK) * u) * v := by ring
        _ = (Nα : OK) * v := by rw [← hu]
        _ = (((a₀ * b₀) ^ 3 : ℕ) : OK) := hv.symm
        _ = (((a₀ * b₀) ^ 3 : ℕ) : OK) * 1 := (mul_one _).symm
    have hne : (((a₀ * b₀) ^ 3 : ℕ) : OK) ≠ 0 := by
      have hpos : 0 < (a₀ * b₀) ^ 3 := pow_pos (Nat.mul_pos ha₀ hb₀) 3
      exact Nat.cast_ne_zero.mpr hpos.ne'
    exact mul_left_cancel₀ hne hmul
  have hu_norm_int : ∃ nu : ℤ, normK d u.1 = (nu : ℚ) := (isIntegral_iff_trace_norm d u.1).mp u.2 |>.2
  have hv_norm_int : ∃ nv : ℤ, normK d v.1 = (nv : ℚ) := (isIntegral_iff_trace_norm d v.1).mp v.2 |>.2
  obtain ⟨nu, hnu⟩ := hu_norm_int
  obtain ⟨nv, hnv⟩ := hv_norm_int
  have hnunv : nu * nv = 1 := by
    have h1 : normK d (u.1 * v.1) = 1 := by
      have h2 : u.1 * v.1 = 1 := congrArg Subtype.val huv1
      rw [h2]; exact by simpa using normK_ratCast d 1
    rw [normK_mul, hnu, hnv] at h1
    exact Int.cast_injective (show ((nu * nv : ℤ) : ℚ) = ((1 : ℤ) : ℚ) by push_cast; exact h1)
  have hnu_sq : (nu : ℚ) = 1 ∨ (nu : ℚ) = -1 := by
    have : nu = 1 ∨ nu = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hnunv
    rcases this with rfl | rfl <;> [left; right] <;> norm_num
  have huK : ((Nα : ℚ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
      ((((a₀ * b₀) ^ 3 : ℕ) : ℚ) : AdjoinRoot _) * u.1 := by
    have h1 : (Nα : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) =
        ((((a₀ * b₀) ^ 3 : ℕ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) * u.1 :=
      congrArg Subtype.val hu
    rwa [← Rat.cast_intCast Nα, ← Rat.cast_natCast ((a₀ * b₀) ^ 3)] at h1
  have hnorm_eq := congrArg (normK d) huK
  rw [normK_ratCast, normK_mul, normK_ratCast, hnu] at hnorm_eq
  rw [hNα]
  rcases hnu_sq with h1 | hm1
  · rw [h1, mul_one] at hnorm_eq; push_cast at hnorm_eq ⊢; linarith
  · rw [hm1] at hnorm_eq
    have hpos : (0 : ℚ) < (((a₀ * b₀) ^ 3 : ℕ) : ℚ) ^ 2 := by
      have : 0 < (a₀ * b₀) ^ 3 := pow_pos (Nat.mul_pos ha₀ hb₀) 3
      positivity
    nlinarith

private lemma rat_linear_norm_isometry
    (L : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) →ₗ[ℚ]
      AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
    (lam : ℚ) (hlam : lam ≠ 0)
    (hnorm : ∀ z, normK d (L z) = lam * normK d z) :
    ∃ γ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)), γ ≠ 0 ∧
      ((∀ z, L z = γ * z) ∨ (∀ z, L z = γ * conjK d z)) := by
  let γ := L 1
  have hγ_norm : normK d γ = lam := by
    have := hnorm 1
    have h1 : normK d (1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = 1 := by
      simpa using normK_ratCast d 1
    rw [h1, mul_one] at this; exact this
  have hγ_ne : γ ≠ 0 := by
    intro h0; rw [h0] at hγ_norm; simp [normK] at hγ_norm; exact hlam hγ_norm.symm
  let w := γ⁻¹ * L (θ d)
  have hw_norm : normK d w = -(d : ℚ) := by
    have h1 : normK d (γ * w) = normK d (L (θ d)) := by
      congr 1; simp [w, mul_inv_cancel_left₀ hγ_ne]
    rw [normK_mul, hγ_norm, hnorm (θ d)] at h1
    have hθn : normK d (θ d) = -(d : ℚ) := by simp [normK, reK_θ, imK_θ]
    rw [hθn] at h1
    exact mul_left_cancel₀ hlam h1
  have hw1_norm : normK d (1 + w) = 1 - (d : ℚ) := by
    have h1 : normK d (γ * (1 + w)) = normK d (L (1 + θ d)) := by
      congr 1; rw [map_add, mul_add, mul_one]; simp only [w, mul_inv_cancel_left₀ hγ_ne]; rfl
    rw [normK_mul, hγ_norm, hnorm (1 + θ d)] at h1
    have hθ1 : normK d (1 + θ d) = 1 - (d : ℚ) := by
      simp only [normK, map_add, reK_θ, imK_θ]
      have hr1 : reK d (1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = 1 := by
        simpa using reK_ratCast d 1
      have hi1 : imK d (1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = 0 := by
        simpa using imK_ratCast d 1
      rw [hr1, hi1]; ring
    rw [hθ1] at h1
    exact mul_left_cancel₀ hlam h1
  have hw_re : reK d w = 0 := by
    have hexp : normK d (1 + w) = 1 + 2 * reK d w + normK d w := by
      simp only [normK, map_add]
      have hr1 : reK d (1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = 1 := by
        simpa using reK_ratCast d 1
      have hi1 : imK d (1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = 0 := by
        simpa using imK_ratCast d 1
      rw [hr1, hi1]; ring
    linarith
  have hd_ne : (d : ℚ) ≠ 0 := by
    intro h0; exact d_not_rat_sq d 0 (by simpa using h0.symm)
  have hw_im_sq : (imK d w) ^ 2 = 1 := by
    dsimp only [normK] at hw_norm
    rw [hw_re] at hw_norm
    have : (d : ℚ) * ((imK d w) ^ 2 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact absurd h0 hd_ne
    · linarith
  have hw_im : imK d w = 1 ∨ imK d w = -1 := sq_eq_one_iff.mp hw_im_sq
  refine ⟨γ, hγ_ne, ?_⟩
  rcases hw_im with h1 | hm1
  · left
    have hw_eq : w = θ d := eq_of_reK_imK d (by rw [hw_re, reK_θ]) (by rw [h1, imK_θ])
    have hLθ : L (θ d) = γ * θ d := by
      conv_rhs => rw [← hw_eq]
      simp [w, mul_inv_cancel_left₀ hγ_ne]
    intro z
    conv_lhs => rw [eq_reK_add_imK d z]
    have hq1 : (reK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = (reK d z) • (1 : AdjoinRoot _) := by
      rw [Algebra.smul_def, mul_one]; rfl
    have hq2 : (imK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d = (imK d z) • θ d := by
      rw [Algebra.smul_def]; rfl
    rw [hq1, hq2, map_add, map_smul, map_smul, hLθ]
    conv_rhs => rw [eq_reK_add_imK d z]
    simp only [Algebra.smul_def]; change (reK d z : AdjoinRoot _) * γ + (imK d z : AdjoinRoot _) * (γ * θ d) = _
    ring
  · right
    have hw_eq : w = -(θ d) := eq_of_reK_imK d (by rw [hw_re, map_neg, reK_θ, neg_zero]) (by rw [hm1, map_neg, imK_θ])
    have hLθ : L (θ d) = γ * -(θ d) := by
      conv_rhs => rw [← hw_eq]
      simp [w, mul_inv_cancel_left₀ hγ_ne]
    intro z
    conv_lhs => rw [eq_reK_add_imK d z]
    have hq1 : (reK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = (reK d z) • (1 : AdjoinRoot _) := by
      rw [Algebra.smul_def, mul_one]; rfl
    have hq2 : (imK d z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * θ d = (imK d z) • θ d := by
      rw [Algebra.smul_def]; rfl
    rw [hq1, hq2, map_add, map_smul, map_smul, hLθ]
    conv_rhs => rw [eq_reK_add_imK d z, map_add, map_mul, conjK_ratCast, conjK_ratCast, conjK_θ]
    simp only [Algebra.smul_def]; change (reK d z : AdjoinRoot _) * γ + (imK d z : AdjoinRoot _) * (γ * -(θ d)) = _
    ring

private lemma exists_int_mul_mem_ok (γ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    ∃ m : ℤ, m ≠ 0 ∧ IsIntegral ℤ ((m : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * γ) := by
  let a := reK d γ
  let b := imK d γ
  let m : ℤ := (a.den : ℤ) * (b.den : ℤ)
  have hm_ne : m ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr a.den_ne_zero) (Nat.cast_ne_zero.mpr b.den_ne_zero)
  refine ⟨m, hm_ne, ?_⟩
  rw [isIntegral_iff_trace_norm d]
  have hm_eq : (m : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * γ = (m : ℚ) • γ := by
    rw [Algebra.smul_def]; simp
  have hre : reK d ((m : AdjoinRoot _) * γ) = ((a.num * (b.den : ℤ) : ℤ) : ℚ) := by
    rw [hm_eq, map_smul, smul_eq_mul]
    dsimp only [m, a]
    push_cast
    have ha := a.mul_den_eq_num
    linear_combination (b.den : ℚ) * ha
  have him : imK d ((m : AdjoinRoot _) * γ) = (((a.den : ℤ) * b.num : ℤ) : ℚ) := by
    rw [hm_eq, map_smul, smul_eq_mul]
    dsimp only [m, b]
    push_cast
    have hb := b.mul_den_eq_num
    linear_combination (a.den : ℚ) * hb
  refine ⟨⟨2 * (a.num * (b.den : ℤ)), by rw [hre]; push_cast; ring⟩,
    ⟨(a.num * (b.den : ℤ)) ^ 2 - d * ((a.den : ℤ) * b.num) ^ 2, ?_⟩⟩
  dsimp only [normK]; rw [hre, him]; push_cast; ring

private lemma ok_zsmul_add_coe (a b : ℤ)
    (x y : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) :
    (a • x + b • y).1 = (a : ℚ) • x.1 + (b : ℚ) • y.1 := by
  rw [zsmul_eq_mul, zsmul_eq_mul]
  change (a : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * x.1 +
    (b : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) * y.1 =
    (a : ℚ) • x.1 + (b : ℚ) • y.1
  rw [Algebra.smul_def, Algebra.smul_def]
  change (a : AdjoinRoot _) * x.1 + (b : AdjoinRoot _) * y.1 =
    ((a : ℚ) : AdjoinRoot _) * x.1 + ((b : ℚ) : AdjoinRoot _) * y.1
  rw [Rat.cast_intCast, Rat.cast_intCast]

private lemma cubic_irred_of_ideal (hd_sq : Squarefree d)
    (I : (Ideal (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))))⁰)
    (hI_ne1 : ClassGroup.mk0 I ≠ 1)
    {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    {e₂ α w₀ w₁ w₂ w₃ : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))}
    (ha₀_mem : ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) ∈ I.1)
    (he₂_mem : e₂ ∈ I.1) (he₂_c2 : coord2 d hd_sq e₂ = (b₀ : ℤ))
    (hI3_span : I.1 ^ 3 = Ideal.span {α})
    (hw₀ : ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) ^ 3 = α * w₀)
    (hw₁ : ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) ^ 2 * e₂ = α * w₁)
    (hw₂ : ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) * e₂ ^ 2 = α * w₂)
    (hw₃ : e₂ ^ 3 = α * w₃) :
    cubicIrred (coord2 d hd_sq w₀, 3 * coord2 d hd_sq w₁, 3 * coord2 d hd_sq w₂, coord2 d hd_sq w₃) := by
  have := instNumberFieldK d
  let OK := NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
  have hI_ne : I.1 ≠ ⊥ := nonZeroDivisors.ne_zero I.2
  let e₁ : OK := ((a₀ : ℤ) : OK)
  intro u v huv hzero
  let z : OK := u • e₁ + v • e₂
  have hz_mem : z ∈ I.1 :=
    I.1.add_mem (by rw [zsmul_eq_mul]; exact I.1.mul_mem_left _ ha₀_mem)
      (by rw [zsmul_eq_mul]; exact I.1.mul_mem_left _ he₂_mem)
  have hz_ne : z ≠ 0 := by
    intro h0
    have hc2 := congrArg (coord2 d hd_sq) h0
    rw [coord2_add, coord2_zsmul, coord2_zsmul, he₂_c2] at hc2
    have he1_c2 : coord2 d hd_sq e₁ = 0 := by
      have := (coords_of_add_mul d hd_sq (a₀ : ℤ) 0).2; simpa [e₁] using this
    have h0_c2 : coord2 d hd_sq 0 = 0 := by
      have := (coords_of_add_mul d hd_sq 0 0).2; simpa using this
    rw [he1_c2, h0_c2] at hc2
    have hv0 : v = 0 := by
      have : v * (b₀ : ℤ) = 0 := by linarith
      rcases mul_eq_zero.mp this with hv | hb
      · exact hv
      · omega
    subst hv0
    dsimp only [z] at h0
    rw [zero_zsmul, add_zero] at h0
    have hc1 := congrArg (coord1 d hd_sq) h0
    rw [coord1_zsmul] at hc1
    have he1_c1 : coord1 d hd_sq e₁ = (a₀ : ℤ) := by
      have := (coords_of_add_mul d hd_sq (a₀ : ℤ) 0).1; simpa [e₁] using this
    have h0_c1 : coord1 d hd_sq 0 = 0 := by
      have := (coords_of_add_mul d hd_sq 0 0).1; simpa using this
    rw [he1_c1, h0_c1] at hc1
    have hu0 : u = 0 := by
      rcases mul_eq_zero.mp hc1 with hu | ha
      · exact hu
      · omega
    rcases huv with hu | hv
    · exact hu hu0
    · exact hv rfl
  let w : OK := (u ^ 3) • w₀ + (3 * u ^ 2 * v) • w₁ + (3 * u * v ^ 2) • w₂ + (v ^ 3) • w₃
  have hz3 : z ^ 3 = α * w := by
    dsimp only [z, w]
    simp only [zsmul_eq_mul]
    push_cast
    linear_combination (u : OK) ^ 3 * hw₀ +
      3 * (u : OK) ^ 2 * (v : OK) * hw₁ +
      3 * (u : OK) * (v : OK) ^ 2 * hw₂ +
      (v : OK) ^ 3 * hw₃
  have hw_c2 : coord2 d hd_sq w = 0 := by
    dsimp only [w]
    rw [coord2_add, coord2_add, coord2_add, coord2_zsmul, coord2_zsmul, coord2_zsmul, coord2_zsmul]
    dsimp only [cubicEval] at hzero
    linarith
  let m : ℤ := coord1 d hd_sq w
  have hw_eq : w = (m : OK) := by
    have := ok_eq_coords d hd_sq w; rw [hw_c2] at this; simpa [m] using this
  have hspan_z_le : Ideal.span {z} ≤ I.1 := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz_mem)
  obtain ⟨J, hJ_eq⟩ := Ideal.dvd_iff_le.mpr hspan_z_le
  have hJ_ne : J ≠ ⊥ := by
    intro hbot; rw [hbot, Ideal.mul_bot] at hJ_eq
    exact hz_ne (Ideal.span_singleton_eq_bot.mp hJ_eq)
  have hJ3_eq : J ^ 3 = Ideal.span {(m : OK)} := by
    have h1 : I.1 ^ 3 * J ^ 3 = I.1 ^ 3 * Ideal.span {(m : OK)} := by
      calc I.1 ^ 3 * J ^ 3
          = (I.1 * J) ^ 3 := (mul_pow _ _ 3).symm
        _ = Ideal.span {z} ^ 3 := by rw [← hJ_eq]
        _ = Ideal.span {z ^ 3} := Ideal.span_singleton_pow z 3
        _ = Ideal.span {α * (m : OK)} := by rw [hz3, hw_eq]
        _ = Ideal.span {α} * Ideal.span {(m : OK)} :=
            (Ideal.span_singleton_mul_span_singleton _ _).symm
        _ = I.1 ^ 3 * Ideal.span {(m : OK)} := by rw [← hI3_span]
    exact mul_left_cancel₀ (pow_ne_zero 3 hI_ne) h1
  have hJ_conj_cube : (J.map (conjOK d).toRingHom) ^ 3 = J ^ 3 := by
    rw [← Ideal.map_pow, hJ3_eq, Ideal.map_span, Set.image_singleton]
    change Ideal.span {conjOK d (m : OK)} = _
    rw [conjOK_intCast]
  have hJ_conj : J.map (conjOK d).toRingHom = J := ideal_cube_inj d hJ_conj_cube
  obtain ⟨aj, bj, _, _, _, _, _, _, _, _, hJ_prod⟩ := exists_hermite_basis d hd_sq J hJ_ne
  rw [hJ_conj, ← pow_two J] at hJ_prod
  let J0 : (Ideal OK)⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hJ_ne⟩
  have hj2 : ClassGroup.mk0 J0 ^ 2 = 1 := by
    rw [← map_pow, ClassGroup.mk0_eq_one_iff]
    exact ⟨((aj * bj : ℕ) : OK), hJ_prod⟩
  have hj3 : ClassGroup.mk0 J0 ^ 3 = 1 := by
    rw [← map_pow, ClassGroup.mk0_eq_one_iff]
    exact ⟨(m : OK), hJ3_eq⟩
  have hj1 : ClassGroup.mk0 J0 = 1 := by
    calc ClassGroup.mk0 J0
        = ClassGroup.mk0 J0 ^ 3 * (ClassGroup.mk0 J0 ^ 2)⁻¹ := by group
      _ = 1 * 1⁻¹ := by rw [hj3, hj2]
      _ = 1 := by group
  have hIJ1 : ClassGroup.mk0 (I * J0) = 1 := by
    rw [ClassGroup.mk0_eq_one_iff]
    exact ⟨z, hJ_eq.symm⟩
  rw [map_mul, hj1, mul_one] at hIJ1
  exact hI_ne1 hIJ1

private lemma cubic_disc_hess_of_ideal (hd_sq : Squarefree d)
    {a₀ b₀ : ℕ}
    {e₂ α w₀ w₁ w₂ w₃ : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))}
    (he₂_c2 : coord2 d hd_sq e₂ = (b₀ : ℤ))
    (hα_norm_ne : normK d α.1 ≠ 0)
    (hnorm_sq : (normK d α.1) ^ 2 = ((a₀ * b₀ : ℕ) : ℚ) ^ 6)
    (hw₀ : ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) ^ 3 = α * w₀)
    (hw₁ : ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) ^ 2 * e₂ = α * w₁)
    (hw₂ : ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) * e₂ ^ 2 = α * w₂)
    (hw₃ : e₂ ^ 3 = α * w₃) :
    let f : ℤ × ℤ × ℤ × ℤ :=
      (coord2 d hd_sq w₀, 3 * coord2 d hd_sq w₁, 3 * coord2 d hd_sq w₂, coord2 d hd_sq w₃)
    cubicDisc f = -27 * fundDisc d ∧
    ∀ u v : ℤ, (hessEval f u v : ℚ) * normK d α.1 =
      9 * ((a₀ * b₀ : ℕ) : ℚ) ^ 2 *
        normK d ((u • ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) + v • e₂).1) := by
  let K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
  let OK := NumberField.RingOfIntegers K
  let e₁ : OK := ((a₀ : ℤ) : OK)
  let f : ℤ × ℤ × ℤ × ℤ :=
    (coord2 d hd_sq w₀, 3 * coord2 d hd_sq w₁, 3 * coord2 d hd_sq w₂, coord2 d hd_sq w₃)
  let u₁ : K := e₁.1
  let u₂ : K := e₂.1
  let v₁ : K := conjK d u₁
  let v₂ : K := conjK d u₂
  let AK : K := α.1
  let BK : K := conjK d AK
  let S : K := (δ₀ d : K) * θ d
  have hS_ne : S ≠ 0 := delta0_theta_ne_zero d hd_sq
  have hS_sq : S ^ 2 = ((fundDisc d : ℤ) : K) := delta0_theta_sq d
  have hAB_eq : AK * BK = (normK d α.1 : K) := mul_conjK d α.1
  have hAB_ne : AK * BK ≠ 0 := by rw [hAB_eq]; exact Rat.cast_ne_zero.mpr hα_norm_ne
  have hdet : u₁ * v₂ - v₁ * u₂ = -(((a₀ * b₀ : ℕ) : K) * S) := by
    have hu1_eq : u₁ = ((a₀ : ℤ) : K) := rfl
    have hv1_eq : v₁ = ((a₀ : ℤ) : K) := by
      dsimp only [v₁]; rw [hu1_eq]; exact map_intCast (conjK d) (a₀ : ℤ)
    have hu2_sub : u₂ - v₂ = ((b₀ : ℤ) : K) * S := by
      have := sub_conjK_eq_coord2 d hd_sq e₂
      rwa [he₂_c2] at this
    rw [hu1_eq, hv1_eq]
    have : ((a₀ : ℤ) : K) * v₂ - ((a₀ : ℤ) : K) * u₂ = -(((a₀ : ℤ) : K) * (u₂ - v₂)) := by ring
    rw [this, hu2_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul]; ring
  have ha'_eq : BK * u₁ ^ 3 - AK * v₁ ^ 3 = (AK * BK) * S * (f.1 : K) := by
    have hw0K : u₁ ^ 3 = AK * w₀.1 := congrArg Subtype.val hw₀
    have hv0K : v₁ ^ 3 = BK * conjK d w₀.1 := by
      dsimp only [v₁, BK]; rw [← map_pow, hw0K, map_mul]
    rw [hw0K, hv0K]
    have hsub := sub_conjK_eq_coord2 d hd_sq w₀
    change _ = (AK * BK) * S * ((coord2 d hd_sq w₀ : ℤ) : K)
    linear_combination (AK * BK) * hsub
  have hb'_eq : 3 * (BK * u₁ ^ 2 * u₂ - AK * v₁ ^ 2 * v₂) = (AK * BK) * S * (f.2.1 : K) := by
    have hw1K : u₁ ^ 2 * u₂ = AK * w₁.1 := congrArg Subtype.val hw₁
    have hv1K : v₁ ^ 2 * v₂ = BK * conjK d w₁.1 := by
      dsimp only [v₁, v₂, BK]; rw [← map_pow, ← map_mul, hw1K, map_mul]
    have h1 : BK * u₁ ^ 2 * u₂ = BK * (u₁ ^ 2 * u₂) := by ring
    have h2 : AK * v₁ ^ 2 * v₂ = AK * (v₁ ^ 2 * v₂) := by ring
    rw [h1, h2, hw1K, hv1K]
    have hsub := sub_conjK_eq_coord2 d hd_sq w₁
    change _ = (AK * BK) * S * (((3 * coord2 d hd_sq w₁ : ℤ) : K))
    rw [Int.cast_mul, Int.cast_ofNat]
    linear_combination 3 * (AK * BK) * hsub
  have hc'_eq : 3 * (BK * u₁ * u₂ ^ 2 - AK * v₁ * v₂ ^ 2) = (AK * BK) * S * (f.2.2.1 : K) := by
    have hw2K : u₁ * u₂ ^ 2 = AK * w₂.1 := congrArg Subtype.val hw₂
    have hv2K : v₁ * v₂ ^ 2 = BK * conjK d w₂.1 := by
      dsimp only [v₁, v₂, BK]; rw [← map_pow, ← map_mul, hw2K, map_mul]
    have h1 : BK * u₁ * u₂ ^ 2 = BK * (u₁ * u₂ ^ 2) := by ring
    have h2 : AK * v₁ * v₂ ^ 2 = AK * (v₁ * v₂ ^ 2) := by ring
    rw [h1, h2, hw2K, hv2K]
    have hsub := sub_conjK_eq_coord2 d hd_sq w₂
    change _ = (AK * BK) * S * (((3 * coord2 d hd_sq w₂ : ℤ) : K))
    rw [Int.cast_mul, Int.cast_ofNat]
    linear_combination 3 * (AK * BK) * hsub
  have hd'_eq : BK * u₂ ^ 3 - AK * v₂ ^ 3 = (AK * BK) * S * (f.2.2.2 : K) := by
    have hw3K : u₂ ^ 3 = AK * w₃.1 := congrArg Subtype.val hw₃
    have hv3K : v₂ ^ 3 = BK * conjK d w₃.1 := by
      dsimp only [v₂, BK]; rw [← map_pow, hw3K, map_mul]
    rw [hw3K, hv3K]
    have hsub := sub_conjK_eq_coord2 d hd_sq w₃
    change _ = (AK * BK) * S * ((coord2 d hd_sq w₃ : ℤ) : K)
    linear_combination (AK * BK) * hsub
  constructor
  · have hrid := ring_disc_identity AK BK u₁ u₂ v₁ v₂
    dsimp only at hrid
    rw [ha'_eq, hb'_eq, hc'_eq, hd'_eq, hdet] at hrid
    have hAB2 : (AK * BK) ^ 2 = ((a₀ * b₀ : ℕ) : K) ^ 6 := by
      rw [hAB_eq]
      have h1 := congrArg (fun q : ℚ => (q : K)) hnorm_sq
      rw [Rat.cast_pow, Rat.cast_pow, Rat.cast_natCast] at h1
      exact h1
    have hlhs : ((AK * BK) * S) ^ 4 * (cubicDisc f : K) =
        ((AK * BK) * S) ^ 4 * ((-27 * fundDisc d : ℤ) : K) := by
      have h1 : ((AK * BK) * S) ^ 4 * (cubicDisc f : K) =
          -27 * AK ^ 2 * BK ^ 2 * (-(((a₀ * b₀ : ℕ) : K) * S)) ^ 6 := by
        have hcd : (cubicDisc f : K) =
            (f.2.1 : K) ^ 2 * (f.2.2.1 : K) ^ 2 - 4 * (f.1 : K) * (f.2.2.1 : K) ^ 3 -
            4 * (f.2.1 : K) ^ 3 * (f.2.2.2 : K) - 27 * (f.1 : K) ^ 2 * (f.2.2.2 : K) ^ 2 +
            18 * (f.1 : K) * (f.2.1 : K) * (f.2.2.1 : K) * (f.2.2.2 : K) := by
          dsimp only [cubicDisc]; push_cast; rfl
        rw [hcd]
        linear_combination hrid
      rw [h1]
      have h2 : (-(((a₀ * b₀ : ℕ) : K) * S)) ^ 6 = ((a₀ * b₀ : ℕ) : K) ^ 6 * (S ^ 2) * S ^ 4 := by ring
      rw [h2, ← hAB2, hS_sq, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
      ring
    have hfac_ne : ((AK * BK) * S) ^ 4 ≠ 0 := pow_ne_zero 4 (mul_ne_zero hAB_ne hS_ne)
    have hcast_eq : (cubicDisc f : K) = ((-27 * fundDisc d : ℤ) : K) :=
      mul_left_cancel₀ hfac_ne hlhs
    exact Int.cast_injective hcast_eq
  · have hP := ring_hessP_identity AK BK u₁ u₂ v₁ v₂
    have hQ := ring_hessQ_identity AK BK u₁ u₂ v₁ v₂
    have hR := ring_hessR_identity AK BK u₁ u₂ v₁ v₂
    dsimp only at hP hQ hR
    rw [ha'_eq, hb'_eq, hc'_eq, hdet] at hP
    rw [ha'_eq, hb'_eq, hc'_eq, hd'_eq, hdet] at hQ
    rw [hb'_eq, hc'_eq, hd'_eq, hdet] at hR
    intro u v
    have hK_eq : ((AK * BK) * S ^ 2) * ((hessEval f u v : K) * (AK * BK)) =
        ((AK * BK) * S ^ 2) * (9 * ((a₀ * b₀ : ℕ) : K) ^ 2 *
          (((u : K) * u₁ + (v : K) * u₂) * ((u : K) * v₁ + (v : K) * v₂))) := by
      have hhe : (hessEval f u v : K) =
          ((f.2.1 : K) ^ 2 - 3 * (f.1 : K) * (f.2.2.1 : K)) * (u : K) ^ 2 +
          ((f.2.1 : K) * (f.2.2.1 : K) - 9 * (f.1 : K) * (f.2.2.2 : K)) * (u : K) * (v : K) +
          ((f.2.2.1 : K) ^ 2 - 3 * (f.2.1 : K) * (f.2.2.2 : K)) * (v : K) ^ 2 := by
        dsimp only [hessEval, hessP, hessQ, hessR]; push_cast; rfl
      rw [hhe]
      linear_combination (u : K) ^ 2 * hP + (u : K) * (v : K) * hQ + (v : K) ^ 2 * hR
    have hfac_ne : (AK * BK) * S ^ 2 ≠ 0 := mul_ne_zero hAB_ne (pow_ne_zero 2 hS_ne)
    have hK2 := mul_left_cancel₀ hfac_ne hK_eq
    have hz_eq : (u • e₁ + v • e₂).1 = (u : K) * u₁ + (v : K) * u₂ := by
      rw [ok_zsmul_add_coe d u v e₁ e₂, Algebra.smul_def, Algebra.smul_def]
      change ((u : ℚ) : K) * u₁ + ((v : ℚ) : K) * u₂ = (u : K) * u₁ + (v : K) * u₂
      rw [Rat.cast_intCast, Rat.cast_intCast]
    have hz_conj : conjK d (u • e₁ + v • e₂).1 = (u : K) * v₁ + (v : K) * v₂ := by
      rw [hz_eq, map_add, map_mul, map_mul, map_intCast (conjK d) u, map_intCast (conjK d) v]
    have hprod_z : ((u : K) * u₁ + (v : K) * u₂) * ((u : K) * v₁ + (v : K) * v₂) =
        (normK d (u • e₁ + v • e₂).1 : K) := by
      rw [← hz_eq, ← hz_conj, mul_conjK]
    rw [hprod_z, hAB_eq] at hK2
    have hK3 : (((hessEval f u v : ℚ) * normK d α.1 : ℚ) : K) =
        ((9 * ((a₀ * b₀ : ℕ) : ℚ) ^ 2 * normK d (u • e₁ + v • e₂).1 : ℚ) : K) := by
      rw [Rat.cast_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat,
        Rat.cast_pow, Rat.cast_natCast]
      exact hK2
    exact Rat.cast_injective hK3

private lemma build_cubic_of_class (hd_sq : Squarefree d)
    (x : {x : ClassGroup (NumberField.RingOfIntegers
      (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) // x ^ 3 = 1 ∧ x ≠ 1}) :
    ∃ (I : (Ideal (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))))⁰)
      (a₀ b₀ : ℕ)
      (e₂ : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))))
      (α : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))))
      (f : ℤ × ℤ × ℤ × ℤ),
      ClassGroup.mk0 I = x.1 ∧
      0 < a₀ ∧ 0 < b₀ ∧
      ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) ∈ I.1 ∧
      e₂ ∈ I.1 ∧
      coord2 d hd_sq e₂ = (b₀ : ℤ) ∧
      (∀ z ∈ I.1, ∃ u v : ℤ, z = u • ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) + v • e₂) ∧
      I.1 * I.1.map (conjOK d).toRingHom =
        Ideal.span {((a₀ * b₀ : ℕ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))))} ∧
      normK d α.1 ≠ 0 ∧
      cubicIrred f ∧
      cubicDisc f = -27 * fundDisc d ∧
      (∀ u v : ℤ, (hessEval f u v : ℚ) * normK d α.1 =
        9 * ((a₀ * b₀ : ℕ) : ℚ) ^ 2 *
          normK d ((u • ((a₀ : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) + v • e₂).1)) := by
  have := instNumberFieldK d
  let OK := NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
  obtain ⟨I, hI_mk⟩ := ClassGroup.mk0_surjective x.1
  have hI_ne : I.1 ≠ ⊥ := nonZeroDivisors.ne_zero I.2
  have hI3_one : ClassGroup.mk0 (I ^ 3) = 1 := by
    rw [map_pow, hI_mk, x.2.1]
  have hI3_princ0 : ((I ^ 3 : (Ideal OK)⁰) : Ideal OK).IsPrincipal :=
    (ClassGroup.mk0_eq_one_iff (I ^ 3).2).mp hI3_one
  have hI3_princ : (I.1 ^ 3).IsPrincipal := by
    have hcoe : ((I ^ 3 : (Ideal OK)⁰) : Ideal OK) = I.1 ^ 3 := by
      simp [pow_succ, pow_zero]
    rwa [hcoe] at hI3_princ0
  obtain ⟨α, hI3_span⟩ := hI3_princ.principal
  change I.1 ^ 3 = Ideal.span {α} at hI3_span
  have hα_ne : α ≠ 0 := by
    intro h0
    have hbot : I.1 ^ 3 = ⊥ := by rw [hI3_span, h0, Ideal.span_singleton_zero]
    exact pow_ne_zero 3 hI_ne hbot
  have hα_norm_ne : normK d α.1 ≠ 0 := by
    intro h0
    exact hα_ne (Subtype.ext ((normK_eq_zero_iff d α.1).mp h0))
  obtain ⟨a₀, b₀, e₂, ha₀, hb₀, ha₀_mem, he₂_mem, he₂_c2, hspan, _, hprod⟩ :=
    exists_hermite_basis d hd_sq I.1 hI_ne
  let e₁ : OK := ((a₀ : ℤ) : OK)
  have hmem3 : ∀ z₁ ∈ I.1, ∀ z₂ ∈ I.1, ∀ z₃ ∈ I.1, z₁ * z₂ * z₃ ∈ Ideal.span {α} := by
    intro z₁ h₁ z₂ h₂ z₃ h₃
    rw [← hI3_span, show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, pow_two I.1]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul h₁ h₂) h₃
  obtain ⟨w₀, hw₀⟩ := Ideal.mem_span_singleton.mp (by
    have := hmem3 e₁ ha₀_mem e₁ ha₀_mem e₁ ha₀_mem; rwa [show e₁ * e₁ * e₁ = e₁ ^ 3 by ring] at this)
  obtain ⟨w₁, hw₁⟩ := Ideal.mem_span_singleton.mp (by
    have := hmem3 e₁ ha₀_mem e₁ ha₀_mem e₂ he₂_mem; rwa [show e₁ * e₁ * e₂ = e₁ ^ 2 * e₂ by ring] at this)
  obtain ⟨w₂, hw₂⟩ := Ideal.mem_span_singleton.mp (by
    have := hmem3 e₁ ha₀_mem e₂ he₂_mem e₂ he₂_mem; rwa [show e₁ * e₂ * e₂ = e₁ * e₂ ^ 2 by ring] at this)
  obtain ⟨w₃, hw₃⟩ := Ideal.mem_span_singleton.mp (by
    have := hmem3 e₂ he₂_mem e₂ he₂_mem e₂ he₂_mem; rwa [show e₂ * e₂ * e₂ = e₂ ^ 3 by ring] at this)
  have hnorm_sq : (normK d α.1) ^ 2 = ((a₀ * b₀ : ℕ) : ℚ) ^ 6 :=
    normK_sq_of_cube_principal d ha₀ hb₀ hprod hI3_span
  have hirr_f := cubic_irred_of_ideal d hd_sq I (hI_mk ▸ x.2.2) ha₀ hb₀ ha₀_mem he₂_mem he₂_c2
    hI3_span hw₀ hw₁ hw₂ hw₃
  obtain ⟨hdisc_f, hhess_f⟩ := cubic_disc_hess_of_ideal d hd_sq he₂_c2 hα_norm_ne hnorm_sq hw₀ hw₁ hw₂ hw₃
  exact ⟨I, a₀, b₀, e₂, α,
    (coord2 d hd_sq w₀, 3 * coord2 d hd_sq w₁, 3 * coord2 d hd_sq w₂, coord2 d hd_sq w₃),
    hI_mk, ha₀, hb₀, ha₀_mem, he₂_mem, he₂_c2, hspan, hprod, hα_norm_ne, hirr_f, hdisc_f, hhess_f⟩

private lemma main_H1_for_d (hd_sq : Squarefree d) :
    ∃ φ : {x : ClassGroup (NumberField.RingOfIntegers
      (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) // x ^ 3 = 1 ∧ x ≠ 1} →
        Set (ℤ × ℤ × ℤ × ℤ),
      (∀ x, ∃ f : ℤ × ℤ × ℤ × ℤ,
        φ x = cubicOrbit f ∧ cubicIrred f ∧ cubicDisc f = -27 * fundDisc d) ∧
      (∀ x y, φ x = φ y → y.1 = x.1 ∨ y.1 = x.1⁻¹) := by
  have := instNumberFieldK d
  let K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
  let OK := NumberField.RingOfIntegers K
  choose I a₀ b₀ e₂ α f hI_mk ha₀ hb₀ ha₀_mem he₂_mem he₂_c2 hspan hprod hα_ne hirr_f hdisc_f hhess_f using
    build_cubic_of_class d hd_sq
  refine ⟨fun x => cubicOrbit (f x), fun x => ⟨f x, rfl, hirr_f x, hdisc_f x⟩, ?_⟩
  intro x y hxy
  dsimp only at hxy
  have hmem : f y ∈ cubicOrbit (f x) := by rw [hxy]; exact mem_cubicOrbit_self (f y)
  rcases hmem with ⟨p, q, r, s, hdet, hact⟩
  have hdet_sq : (p * s - q * r) ^ 2 = 1 := by rcases hdet with h1 | h1 <;> rw [h1] <;> ring
  let e₁x : OK := ((a₀ x : ℤ) : OK)
  let e₁y : OK := ((a₀ y : ℤ) : OK)
  let w₁ : OK := p • e₁x + r • e₂ x
  let w₂ : OK := q • e₁x + s • e₂ x
  have hw1_mem : w₁ ∈ (I x).1 :=
    (I x).1.add_mem (by rw [zsmul_eq_mul]; exact (I x).1.mul_mem_left _ (ha₀_mem x))
      (by rw [zsmul_eq_mul]; exact (I x).1.mul_mem_left _ (he₂_mem x))
  have hw2_mem : w₂ ∈ (I x).1 :=
    (I x).1.add_mem (by rw [zsmul_eq_mul]; exact (I x).1.mul_mem_left _ (ha₀_mem x))
      (by rw [zsmul_eq_mul]; exact (I x).1.mul_mem_left _ (he₂_mem x))
  have hw_span : ∀ z ∈ (I x).1, ∃ u v : ℤ, z = u • w₁ + v • w₂ := by
    intro z hz
    obtain ⟨u', v', rfl⟩ := hspan x z hz
    let ε : ℤ := p * s - q * r
    have hε2 : ε * ε = 1 := by dsimp only [ε]; linarith
    refine ⟨ε * (s * u' - q * v'), ε * (-r * u' + p * v'), ?_⟩
    dsimp only [w₁, w₂, e₁x]
    simp only [zsmul_eq_mul]
    have hεc : (ε : OK) * (ε : OK) = 1 := by rw [← Int.cast_mul, hε2]; rfl
    have hdetc : (p : OK) * (s : OK) - (q : OK) * (r : OK) = (ε : OK) := by
      dsimp only [ε]; push_cast; rfl
    push_cast
    linear_combination -((u' : OK) * (a₀ x : OK) + (v' : OK) * e₂ x) * hεc -
      ((u' : OK) * (a₀ x : OK) + (v' : OK) * e₂ x) * ((ε : OK) * hdetc)
  let det_w : ℚ := reK d w₁.1 * imK d w₂.1 - imK d w₁.1 * reK d w₂.1
  have hdet_w_ne : det_w ≠ 0 := by
    have hw_det : det_w = (p * s - q * r : ℚ) * (reK d e₁x.1 * imK d (e₂ x).1 - imK d e₁x.1 * reK d (e₂ x).1) := by
      dsimp only [det_w, w₁, w₂]
      rw [ok_zsmul_add_coe d p r e₁x (e₂ x), ok_zsmul_add_coe d q s e₁x (e₂ x)]
      simp only [map_add, map_smul, smul_eq_mul]; ring
    have he1_coe : e₁x.1 = ((a₀ x : ℚ) : K) := by
      dsimp only [e₁x]; rw [ok_coe_intCast]; push_cast; rfl
    have he1_re : reK d e₁x.1 = (a₀ x : ℚ) := by rw [he1_coe, reK_ratCast]
    have he1_im : imK d e₁x.1 = 0 := by rw [he1_coe, imK_ratCast]
    have he2_im : imK d (e₂ x).1 = (b₀ x : ℚ) * imK d (ωK d) := by
      have hsub := sub_conjK_eq_coord2 d hd_sq (e₂ x)
      rw [he₂_c2 x, sub_conjK] at hsub
      have h1 := congrArg (imK d) hsub
      have hm1 : ((2 * imK d (e₂ x).1 : ℚ) : K) * θ d = (2 * imK d (e₂ x).1) • θ d := by
        rw [Algebra.smul_def]; rfl
      have hm2 : ((b₀ x : ℤ) : K) * ((δ₀ d : K) * θ d) = ((b₀ x : ℚ) * δ₀ d) • θ d := by
        rw [Algebra.smul_def]
        change ((b₀ x : ℤ) : K) * ((δ₀ d : K) * θ d) = (((b₀ x : ℚ) * δ₀ d : ℚ) : K) * θ d
        push_cast; ring
      rw [hm1, hm2, map_smul, map_smul, imK_θ, smul_eq_mul, smul_eq_mul] at h1
      dsimp only [δ₀] at h1; rw [imK_ωK]; split_ifs at h1 ⊢ <;> linarith
    rw [hw_det, he1_re, he1_im, he2_im]
    have hps_ne : (p : ℚ) * (s : ℚ) - (q : ℚ) * (r : ℚ) ≠ 0 := by
      have h1' : (p : ℚ) * (s : ℚ) - (q : ℚ) * (r : ℚ) = 1 ∨
          (p : ℚ) * (s : ℚ) - (q : ℚ) * (r : ℚ) = -1 := by
        rcases hdet with h1 | h1
        · left; exact_mod_cast h1
        · right; exact_mod_cast h1
      rcases h1' with h1 | h1 <;> rw [h1] <;> norm_num
    have ha_ne : (a₀ x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ha₀ x).ne'
    have hb_ne : (b₀ x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hb₀ x).ne'
    have him_ne : imK d (ωK d) ≠ 0 := by rw [imK_ωK]; split_ifs <;> norm_num
    have : (p * s - q * r : ℚ) * ((a₀ x : ℚ) * ((b₀ x : ℚ) * imK d (ωK d)) - 0 * reK d (e₂ x).1) =
        (p * s - q * r : ℚ) * (a₀ x : ℚ) * (b₀ x : ℚ) * imK d (ωK d) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hps_ne ha_ne) hb_ne) him_ne
  let c₁ : K →ₗ[ℚ] ℚ := (det_w⁻¹ * imK d w₂.1) • reK d - (det_w⁻¹ * reK d w₂.1) • imK d
  let c₂ : K →ₗ[ℚ] ℚ := (-(det_w⁻¹ * imK d w₁.1)) • reK d + (det_w⁻¹ * reK d w₁.1) • imK d
  have hc_w1 : c₁ w₁.1 = 1 ∧ c₂ w₁.1 = 0 := by
    constructor
    · dsimp only [c₁]; simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hdet_w_ne]; dsimp only [det_w]; ring
    · dsimp only [c₂]; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  have hc_w2 : c₁ w₂.1 = 0 ∧ c₂ w₂.1 = 1 := by
    constructor
    · dsimp only [c₁]; simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring
    · dsimp only [c₂]; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hdet_w_ne]; dsimp only [det_w]; ring
  have hdecomp : ∀ z : K, z = (c₁ z) • w₁.1 + (c₂ z) • w₂.1 := by
    intro z
    apply eq_of_reK_imK d
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [c₁, c₂]; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hdet_w_ne]; dsimp only [det_w]; ring
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [c₁, c₂]; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hdet_w_ne]; dsimp only [det_w]; ring
  let L : K →ₗ[ℚ] K := c₁.smulRight e₁y.1 + c₂.smulRight (e₂ y).1
  have hL_comb : ∀ u v : ℤ, L ((u • w₁ + v • w₂).1) = (u • e₁y + v • e₂ y).1 := by
    intro u v
    rw [ok_zsmul_add_coe d u v w₁ w₂, ok_zsmul_add_coe d u v e₁y (e₂ y)]
    dsimp only [L]
    simp only [LinearMap.add_apply, LinearMap.smulRight_apply, map_add, map_smul, hc_w1.1, hc_w1.2,
      hc_w2.1, hc_w2.2, one_smul, zero_smul, add_zero, zero_add]
  let lam : ℚ := ((a₀ x * b₀ x : ℕ) : ℚ) ^ 2 * normK d (α y).1 /
    (((a₀ y * b₀ y : ℕ) : ℚ) ^ 2 * normK d (α x).1)
  have hlam_ne : lam ≠ 0 := by
    dsimp only [lam]
    have h1 : ((a₀ x * b₀ x : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos (ha₀ x) (hb₀ x)).ne'
    have h2 : ((a₀ y * b₀ y : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos (ha₀ y) (hb₀ y)).ne'
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 h1) (hα_ne y)) (mul_ne_zero (pow_ne_zero 2 h2) (hα_ne x))
  have hnorm_int : ∀ u v : ℤ, normK d (L ((u • w₁ + v • w₂).1)) = lam * normK d ((u • w₁ + v • w₂).1) := by
    intro u v
    rw [hL_comb u v]
    have hhy := hhess_f y u v
    have hact_ev : hessEval (f y) u v = hessEval (f x) (p * u + q * v) (r * u + s * v) := by
      rw [← hact, hessEval_act, hdet_sq, one_mul]
    have hhx := hhess_f x (p * u + q * v) (r * u + s * v)
    have hcomb_eq : (p * u + q * v) • e₁x + (r * u + s * v) • e₂ x = u • w₁ + v • w₂ := by
      dsimp only [w₁, w₂]; simp only [zsmul_eq_mul]; push_cast; ring
    rw [hcomb_eq] at hhx
    rw [hact_ev] at hhy
    have h2 : ((a₀ y * b₀ y : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos (ha₀ y) (hb₀ y)).ne'
    have hden : ((a₀ y * b₀ y : ℕ) : ℚ) ^ 2 * normK d (α x).1 ≠ 0 := mul_ne_zero (pow_ne_zero 2 h2) (hα_ne x)
    have hmul9 : 9 * (((a₀ y * b₀ y : ℕ) : ℚ) ^ 2 * normK d (α x).1 * normK d (u • e₁y + v • e₂ y).1) =
        9 * (((a₀ x * b₀ x : ℕ) : ℚ) ^ 2 * normK d (α y).1 * normK d (u • w₁ + v • w₂).1) := by
      dsimp only [e₁y]
      linear_combination -(normK d (α x).1) * hhy + (normK d (α y).1) * hhx
    dsimp only [lam]
    field_simp [h2, hα_ne x]
    linarith
  have hnorm_all : ∀ z : K, normK d (L z) = lam * normK d z := by
    have h10 := hnorm_int 1 0
    have h01 := hnorm_int 0 1
    have h11 := hnorm_int 1 1
    simp only [one_zsmul, zero_zsmul, add_zero, zero_add] at h10 h01 h11
    have hcross : reK d (L w₁.1) * reK d (L w₂.1) - (d : ℚ) * imK d (L w₁.1) * imK d (L w₂.1) =
        lam * (reK d w₁.1 * reK d w₂.1 - (d : ℚ) * imK d w₁.1 * imK d w₂.1) := by
      have hexp : ∀ a b : K,
          normK d (a + b) = normK d a + normK d b + 2 * (reK d a * reK d b - (d : ℚ) * imK d a * imK d b) := by
        intro a b; simp only [normK, map_add]; ring
      have h11' : normK d (L w₁.1 + L w₂.1) = lam * normK d (w₁.1 + w₂.1) := by
        change normK d (L (w₁.1 + w₂.1)) = lam * normK d (w₁.1 + w₂.1) at h11
        rwa [map_add] at h11
      rw [hexp (L w₁.1) (L w₂.1), hexp w₁.1 w₂.1, h10, h01] at h11'
      linarith
    intro z
    have hdec := hdecomp z
    have hLz : L z = (c₁ z) • L w₁.1 + (c₂ z) • L w₂.1 := by
      conv_lhs => rw [hdec, map_add, map_smul, map_smul]
    have hquad : ∀ (a b : K) (s t : ℚ),
        normK d (s • a + t • b) = s ^ 2 * normK d a + t ^ 2 * normK d b +
          2 * s * t * (reK d a * reK d b - (d : ℚ) * imK d a * imK d b) := by
      intro a b s t; simp only [normK, map_add, map_smul, smul_eq_mul]; ring
    conv_lhs => rw [hLz, hquad]
    conv_rhs => rw [hdec, hquad]
    rw [h10, h01, hcross]; ring
  obtain ⟨γ, hγ_ne, hL_case⟩ := rat_linear_norm_isometry d L lam hlam_ne hnorm_all
  obtain ⟨m, hm_ne, hmγ_int⟩ := exists_int_mul_mem_ok d γ
  let uOK : OK := ⟨(m : K) * γ, hmγ_int⟩
  let vOK : OK := (m : OK)
  have huOK_ne : uOK ≠ 0 := by
    intro h0
    have h1 : (m : K) * γ = 0 := congrArg Subtype.val h0
    exact (mul_ne_zero (Int.cast_ne_zero.mpr hm_ne) hγ_ne) h1
  have hvOK_ne : vOK ≠ 0 := Int.cast_ne_zero.mpr hm_ne
  have hL_mem : ∀ z : OK, z ∈ (I x).1 → ∃ w ∈ (I y).1, L z.1 = w.1 := by
    intro z hz
    obtain ⟨u, v, rfl⟩ := hw_span z hz
    refine ⟨u • e₁y + v • e₂ y,
      (I y).1.add_mem (by rw [zsmul_eq_mul]; exact (I y).1.mul_mem_left _ (ha₀_mem y))
        (by rw [zsmul_eq_mul]; exact (I y).1.mul_mem_left _ (he₂_mem y)),
      hL_comb u v⟩
  have hL_surj : ∀ w : OK, w ∈ (I y).1 → ∃ z ∈ (I x).1, L z.1 = w.1 := by
    intro w hw
    obtain ⟨u, v, rfl⟩ := hspan y w hw
    refine ⟨u • w₁ + v • w₂,
      (I x).1.add_mem (by rw [zsmul_eq_mul]; exact (I x).1.mul_mem_left _ hw1_mem)
        (by rw [zsmul_eq_mul]; exact (I x).1.mul_mem_left _ hw2_mem),
      hL_comb u v⟩
  rcases hL_case with hL_id | hL_conj
  · left
    rw [← hI_mk x, ← hI_mk y, ClassGroup.mk0_eq_mk0_iff]
    refine ⟨vOK, uOK, hvOK_ne, huOK_ne, ?_⟩
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro a ha b hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      obtain ⟨z, hz, hLz⟩ := hL_surj b hb
      have heq : vOK * b = uOK * z := by
        apply Subtype.ext
        change (m : K) * b.1 = ((m : K) * γ) * z.1
        rw [← hLz, hL_id]; ring
      have h1 : vOK * r * b = uOK * (r * z) := by linear_combination r * heq
      rw [h1]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) ((I x).1.mul_mem_left r hz)
    · rw [Ideal.mul_le]
      intro a ha z hz
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      obtain ⟨w, hw, hLz⟩ := hL_mem z hz
      have heq : uOK * z = vOK * w := by
        apply Subtype.ext
        change ((m : K) * γ) * z.1 = (m : K) * w.1
        rw [← hLz, hL_id]; ring
      have h1 : uOK * r * z = vOK * (r * w) := by linear_combination r * heq
      rw [h1]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) ((I y).1.mul_mem_left r hw)
  · right
    let Ic_ideal : Ideal OK := (I x).1.map (conjOK d).toRingHom
    have hIc_ne : Ic_ideal ≠ ⊥ := by
      intro hbot
      have h1 := congrArg Ideal.absNorm hbot
      rw [absNorm_map_conjOK, Ideal.absNorm_bot] at h1
      exact (nonZeroDivisors.ne_zero (I x).2) (Ideal.absNorm_eq_zero_iff.mp h1)
    let Ic : (Ideal OK)⁰ := ⟨Ic_ideal, mem_nonZeroDivisors_of_ne_zero hIc_ne⟩
    have hIc_inv : ClassGroup.mk0 Ic = (ClassGroup.mk0 (I x))⁻¹ := by
      rw [ClassGroup.mk0_eq_mk0_inv_iff]
      refine ⟨((a₀ x * b₀ x : ℕ) : OK),
        Nat.cast_ne_zero.mpr (Nat.mul_pos (ha₀ x) (hb₀ x)).ne', ?_⟩
      rw [mul_comm]; exact hprod x
    rw [← hI_mk x, ← hI_mk y, ← hIc_inv, ClassGroup.mk0_eq_mk0_iff]
    refine ⟨vOK, uOK, hvOK_ne, huOK_ne, ?_⟩
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro a ha b hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      obtain ⟨z, hz, hLz⟩ := hL_surj b hb
      have hcz : conjOK d z ∈ Ic_ideal := Ideal.mem_map_of_mem _ hz
      have heq : vOK * b = uOK * conjOK d z := by
        apply Subtype.ext
        change (m : K) * b.1 = ((m : K) * γ) * conjK d z.1
        rw [← hLz, hL_conj]; ring
      have h1 : vOK * r * b = uOK * (r * conjOK d z) := by linear_combination r * heq
      rw [h1]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) (Ic_ideal.mul_mem_left r hcz)
    · rw [Ideal.mul_le]
      intro a ha z' hz'
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      have hz : conjOK d z' ∈ (I x).1 := (mem_map_conjOK_iff d (I x).1 z').mp hz'
      obtain ⟨w, hw, hLz⟩ := hL_mem (conjOK d z') hz
      have heq : uOK * z' = vOK * w := by
        apply Subtype.ext
        change ((m : K) * γ) * z'.1 = (m : K) * w.1
        rw [← hLz, hL_conj]
        change ((m : K) * γ) * z'.1 = (m : K) * (γ * conjK d (conjK d z'.1))
        rw [conjK_conjK]; ring
      have h1 : uOK * r * z' = vOK * (r * w) := by linear_combination r * heq
      rw [h1]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) ((I y).1.mul_mem_left r hw)

end QuadField

end OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2_H1

theorem omaChildProof0 :
    OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2.H1 := by
  intro d hd_sq hirr
  letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨hirr⟩
  exact OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2_H1.main_H1_for_d d hd_sq

end

section

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2_H2

open Finset

private def cubicEval (f : ℤ × ℤ × ℤ × ℤ) (x y : ℤ) : ℤ :=
  f.1 * x ^ 3 + f.2.1 * x ^ 2 * y + f.2.2.1 * x * y ^ 2 + f.2.2.2 * y ^ 3

private def cubicDisc (f : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  f.2.1 ^ 2 * f.2.2.1 ^ 2 - 4 * f.1 * f.2.2.1 ^ 3 - 4 * f.2.1 ^ 3 * f.2.2.2 -
    27 * f.1 ^ 2 * f.2.2.2 ^ 2 + 18 * f.1 * f.2.1 * f.2.2.1 * f.2.2.2

private def cubicAct (p q r s : ℤ) (f : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  ( f.1 * p ^ 3 + f.2.1 * p ^ 2 * r + f.2.2.1 * p * r ^ 2 + f.2.2.2 * r ^ 3,
    3 * f.1 * p ^ 2 * q + f.2.1 * (2 * p * q * r + p ^ 2 * s) +
      f.2.2.1 * (q * r ^ 2 + 2 * p * r * s) + 3 * f.2.2.2 * r ^ 2 * s,
    3 * f.1 * p * q ^ 2 + f.2.1 * (q ^ 2 * r + 2 * p * q * s) +
      f.2.2.1 * (2 * q * r * s + p * s ^ 2) + 3 * f.2.2.2 * r * s ^ 2,
    f.1 * q ^ 3 + f.2.1 * q ^ 2 * s + f.2.2.1 * q * s ^ 2 + f.2.2.2 * s ^ 3 )

private def cubicEquiv (f₁ f₂ : ℤ × ℤ × ℤ × ℤ) : Prop :=
  ∃ p q r s : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧ cubicAct p q r s f₁ = f₂

private def cubicOrbit (f : ℤ × ℤ × ℤ × ℤ) : Set (ℤ × ℤ × ℤ × ℤ) :=
  {g : ℤ × ℤ × ℤ × ℤ | cubicEquiv f g}

private def cubicIrred (f : ℤ × ℤ × ℤ × ℤ) : Prop :=
  ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → cubicEval f x y ≠ 0

private def hessP (f : ℤ × ℤ × ℤ × ℤ) : ℤ := f.2.1 ^ 2 - 3 * f.1 * f.2.2.1
private def hessQ (f : ℤ × ℤ × ℤ × ℤ) : ℤ := f.2.1 * f.2.2.1 - 9 * f.1 * f.2.2.2
private def hessR (f : ℤ × ℤ × ℤ × ℤ) : ℤ := f.2.2.1 ^ 2 - 3 * f.2.1 * f.2.2.2

private lemma natAbs_cast_real (b : ℤ) : (b.natAbs : ℝ) = |(b : ℝ)| := by
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]

private lemma toNat_cast_real {a : ℤ} (ha : 0 ≤ a) : (a.toNat : ℝ) = (a : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg ha

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma cubicAct_comp (p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : ℤ) (f : ℤ × ℤ × ℤ × ℤ) :
    cubicAct p₂ q₂ r₂ s₂ (cubicAct p₁ q₁ r₁ s₁ f) =
      cubicAct (p₁ * p₂ + q₁ * r₂) (p₁ * q₂ + q₁ * s₂)
               (r₁ * p₂ + s₁ * r₂) (r₁ * q₂ + s₁ * s₂) f := by
  rcases f with ⟨a, b, c, d⟩; simp only [cubicAct]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma cubicAct_id (f : ℤ × ℤ × ℤ × ℤ) : cubicAct 1 0 0 1 f = f := by
  rcases f with ⟨a, b, c, d⟩; simp only [cubicAct]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma cubicDisc_act (p q r s : ℤ) (f : ℤ × ℤ × ℤ × ℤ) :
    cubicDisc (cubicAct p q r s f) = (p * s - q * r) ^ 6 * cubicDisc f := by
  rcases f with ⟨a, b, c, d⟩; simp only [cubicDisc, cubicAct]; ring

private lemma cubicEval_act (p q r s : ℤ) (f : ℤ × ℤ × ℤ × ℤ) (x y : ℤ) :
    cubicEval (cubicAct p q r s f) x y = cubicEval f (p * x + q * y) (r * x + s * y) := by
  rcases f with ⟨a, b, c, d⟩; simp only [cubicEval, cubicAct]; ring

private lemma cubicEquiv_equivalence : Equivalence cubicEquiv where
  refl f := ⟨1, 0, 0, 1, Or.inl (by ring), cubicAct_id f⟩
  symm := by
    rintro f₁ f₂ ⟨p, q, r, s, hdet, rfl⟩
    rcases hdet with h1 | h1
    · refine ⟨s, -q, -r, p, Or.inl (by linarith), ?_⟩
      rw [cubicAct_comp]
      have e1 : p * s + q * -r = 1 := by linarith
      have e2 : p * -q + q * p = 0 := by ring
      have e3 : r * s + s * -r = 0 := by ring
      have e4 : r * -q + s * p = 1 := by linarith
      rw [e1, e2, e3, e4, cubicAct_id]
    · refine ⟨-s, q, r, -p, Or.inr (by linarith), ?_⟩
      rw [cubicAct_comp]
      have e1 : p * -s + q * r = 1 := by linarith
      have e2 : p * q + q * -p = 0 := by ring
      have e3 : r * -s + s * r = 0 := by ring
      have e4 : r * q + s * -p = 1 := by linarith
      rw [e1, e2, e3, e4, cubicAct_id]
  trans := by
    rintro f₁ f₂ f₃ ⟨p₁, q₁, r₁, s₁, hd₁, rfl⟩ ⟨p₂, q₂, r₂, s₂, hd₂, rfl⟩
    refine ⟨p₁ * p₂ + q₁ * r₂, p₁ * q₂ + q₁ * s₂, r₁ * p₂ + s₁ * r₂, r₁ * q₂ + s₁ * s₂, ?_,
      (cubicAct_comp p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ f₁).symm⟩
    have hmul : (p₁ * p₂ + q₁ * r₂) * (r₁ * q₂ + s₁ * s₂) -
        (p₁ * q₂ + q₁ * s₂) * (r₁ * p₂ + s₁ * r₂) =
        (p₁ * s₁ - q₁ * r₁) * (p₂ * s₂ - q₂ * r₂) := by ring
    rw [hmul]
    rcases hd₁ with h1 | h1 <;> rcases hd₂ with h2 | h2 <;> simp [h1, h2]

private lemma cubicOrbit_eq_of_equiv {f₁ f₂ : ℤ × ℤ × ℤ × ℤ} (h : cubicEquiv f₁ f₂) :
    cubicOrbit f₁ = cubicOrbit f₂ := by
  ext g
  exact ⟨fun h1 => cubicEquiv_equivalence.trans (cubicEquiv_equivalence.symm h) h1,
    fun h2 => cubicEquiv_equivalence.trans h h2⟩

private lemma hess_disc_identity (f : ℤ × ℤ × ℤ × ℤ) :
    4 * hessP f * hessR f - hessQ f ^ 2 = 3 * cubicDisc f := by
  rcases f with ⟨a, b, c, d⟩; simp only [hessP, hessQ, hessR, cubicDisc]; ring

private lemma syzygy_identity (f : ℤ × ℤ × ℤ × ℤ) :
    27 * f.1 ^ 2 * cubicDisc f + (2 * f.2.1 * hessP f - 3 * f.1 * hessQ f) ^ 2 =
      4 * hessP f ^ 3 := by
  rcases f with ⟨a, b, c, d⟩; simp only [hessP, hessQ, cubicDisc]; ring

private lemma syzygy_raw (a b c d : ℤ) :
    27 * a ^ 2 * cubicDisc (a, b, c, d) + (2 * b ^ 3 - 9 * a * b * c + 27 * a ^ 2 * d) ^ 2 =
      4 * (b ^ 2 - 3 * a * c) ^ 3 := by
  simp only [cubicDisc]; ring

private lemma hessP_act (p q r s : ℤ) (hdet : p * s - q * r = 1) (f : ℤ × ℤ × ℤ × ℤ) :
    hessP (cubicAct p q r s f) =
      hessP f * p ^ 2 + hessQ f * p * r + hessR f * r ^ 2 := by
  rcases f with ⟨a, b, c, d⟩; simp only [hessP, hessQ, hessR, cubicAct]
  have h1 : (p * s - q * r) ^ 2 = 1 := by rw [hdet]; ring
  linear_combination ((b ^ 2 - 3 * a * c) * p ^ 2 + (b * c - 9 * a * d) * p * r +
    (c ^ 2 - 3 * b * d) * r ^ 2) * h1

private lemma hessQ_act (p q r s : ℤ) (hdet : p * s - q * r = 1) (f : ℤ × ℤ × ℤ × ℤ) :
    hessQ (cubicAct p q r s f) =
      2 * hessP f * p * q + hessQ f * (p * s + q * r) + 2 * hessR f * r * s := by
  rcases f with ⟨a, b, c, d⟩; simp only [hessP, hessQ, hessR, cubicAct]
  have h1 : (p * s - q * r) ^ 2 = 1 := by rw [hdet]; ring
  linear_combination (2 * (b ^ 2 - 3 * a * c) * p * q + (b * c - 9 * a * d) * (p * s + q * r) +
    2 * (c ^ 2 - 3 * b * d) * r * s) * h1

private lemma hessR_act (p q r s : ℤ) (hdet : p * s - q * r = 1) (f : ℤ × ℤ × ℤ × ℤ) :
    hessR (cubicAct p q r s f) =
      hessP f * q ^ 2 + hessQ f * q * s + hessR f * s ^ 2 := by
  rcases f with ⟨a, b, c, d⟩; simp only [hessP, hessQ, hessR, cubicAct]
  have h1 : (p * s - q * r) ^ 2 = 1 := by rw [hdet]; ring
  linear_combination ((b ^ 2 - 3 * a * c) * q ^ 2 + (b * c - 9 * a * d) * q * s +
    (c ^ 2 - 3 * b * d) * s ^ 2) * h1

private lemma gauss_reduce_real_qf (A B C : ℝ) (hA : 0 < A) (hΔ : 0 < 4 * A * C - B ^ 2) :
    ∃ p q r s : ℤ, p * s - q * r = 1 ∧
      let A' := A * (p : ℝ) ^ 2 + B * (p : ℝ) * (r : ℝ) + C * (r : ℝ) ^ 2
      let B' := 2 * A * (p : ℝ) * (q : ℝ) + B * ((p : ℝ) * (s : ℝ) + (q : ℝ) * (r : ℝ)) +
        2 * C * (r : ℝ) * (s : ℝ)
      let C' := A * (q : ℝ) ^ 2 + B * (q : ℝ) * (s : ℝ) + C * (s : ℝ) ^ 2
      0 < A' ∧ |B'| ≤ A' ∧ A' ≤ C' := by
  set Q : ℤ × ℤ → ℝ := fun v => A * (v.1 : ℝ) ^ 2 + B * (v.1 : ℝ) * (v.2 : ℝ) + C * (v.2 : ℝ) ^ 2
  have hQ_pos : ∀ v : ℤ × ℤ, v ≠ (0, 0) → 0 < Q v := by
    rintro ⟨x, y⟩ hxy
    have h4 : 4 * A * Q (x, y) = (2 * A * (x : ℝ) + B * (y : ℝ)) ^ 2 + (4 * A * C - B ^ 2) * (y : ℝ) ^ 2 := by
      dsimp only [Q]; ring
    have hpos : 0 < 4 * A * Q (x, y) := by
      rw [h4]
      by_cases hy : y = 0
      · have hx : x ≠ 0 := fun h => hxy (Prod.ext h hy)
        have hxr : (x : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx
        have hsq : 0 < (2 * A * (x : ℝ)) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA.ne') hxr)
        simp only [hy, Int.cast_zero, mul_zero, add_zero, zero_pow two_ne_zero]
        exact hsq
      · have hyr : (y : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy
        have h2 : 0 < (4 * A * C - B ^ 2) * (y : ℝ) ^ 2 := mul_pos hΔ (sq_pos_of_ne_zero hyr)
        nlinarith [sq_nonneg (2 * A * (x : ℝ) + B * (y : ℝ))]
    nlinarith
  set Rmax : ℕ := Nat.ceil (2 * A / Real.sqrt (4 * A * C - B ^ 2)) + 1
  set Pmax : ℕ := Nat.ceil (1 + |B| * (Rmax : ℝ) / (2 * A)) + 1
  let box : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(Pmax : ℤ)) (Pmax : ℤ) ×ˢ Finset.Icc (-(Rmax : ℤ)) (Rmax : ℤ)).filter (fun v => v ≠ (0, 0))
  have h10 : ((1 : ℤ), (0 : ℤ)) ∈ box := by
    simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ne_eq, Prod.mk.injEq,
      one_ne_zero, and_true, not_false_eq_true]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  obtain ⟨⟨p, r⟩, hpr_mem, hpr_min⟩ := box.exists_min_image Q ⟨(1, 0), h10⟩
  have hpr_ne : (p, r) ≠ (0, 0) := (Finset.mem_filter.mp hpr_mem).2
  have hQ_le_A : Q (p, r) ≤ A := by
    have h1 := hpr_min (1, 0) h10
    have hQ10 : Q (1, 0) = A := by dsimp only [Q]; ring
    linarith
  have hglob : ∀ v : ℤ × ℤ, v ≠ (0, 0) → Q (p, r) ≤ Q v := by
    rintro ⟨x, y⟩ hxy
    by_cases hQxy : Q (x, y) ≤ A
    · have h4 : (2 * A * (x : ℝ) + B * (y : ℝ)) ^ 2 + (4 * A * C - B ^ 2) * (y : ℝ) ^ 2 ≤ 4 * A ^ 2 := by
        have hid : 4 * A * Q (x, y) = (2 * A * (x : ℝ) + B * (y : ℝ)) ^ 2 + (4 * A * C - B ^ 2) * (y : ℝ) ^ 2 := by
          dsimp only [Q]; ring
        nlinarith
      have hy_bound : |(y : ℝ)| ≤ (Rmax : ℝ) := by
        have hsq : (4 * A * C - B ^ 2) * (y : ℝ) ^ 2 ≤ (2 * A) ^ 2 := by
          nlinarith [sq_nonneg (2 * A * (x : ℝ) + B * (y : ℝ))]
        have hsq2 : (Real.sqrt (4 * A * C - B ^ 2) * |(y : ℝ)|) ^ 2 ≤ (2 * A) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hΔ.le, sq_abs]; exact hsq
        have hsqrt_pos : 0 < Real.sqrt (4 * A * C - B ^ 2) := Real.sqrt_pos.mpr hΔ
        have hle : Real.sqrt (4 * A * C - B ^ 2) * |(y : ℝ)| ≤ 2 * A := by
          nlinarith [mul_nonneg hsqrt_pos.le (abs_nonneg (y : ℝ))]
        have hdiv : |(y : ℝ)| ≤ 2 * A / Real.sqrt (4 * A * C - B ^ 2) := (le_div_iff₀' hsqrt_pos).mpr hle
        have hceil := Nat.le_ceil (2 * A / Real.sqrt (4 * A * C - B ^ 2))
        have hr : (Nat.ceil (2 * A / Real.sqrt (4 * A * C - B ^ 2)) : ℝ) ≤ (Rmax : ℝ) := by
          dsimp only [Rmax]; push_cast; linarith
        linarith
      have hx_bound : |(x : ℝ)| ≤ (Pmax : ℝ) := by
        have hsq : (2 * A * (x : ℝ) + B * (y : ℝ)) ^ 2 ≤ (2 * A) ^ 2 := by
          nlinarith [mul_nonneg hΔ.le (sq_nonneg (y : ℝ))]
        have habs : |2 * A * (x : ℝ) + B * (y : ℝ)| ≤ 2 * A := by
          rw [← sq_abs] at hsq; nlinarith [abs_nonneg (2 * A * (x : ℝ) + B * (y : ℝ))]
        have htri : (2 * A) * |(x : ℝ)| ≤ 2 * A + |B| * |(y : ℝ)| := by
          have h1 : |2 * A * (x : ℝ)| ≤ |2 * A * (x : ℝ) + B * (y : ℝ)| + |-(B * (y : ℝ))| := by
            have := abs_add_le (2 * A * (x : ℝ) + B * (y : ℝ)) (-(B * (y : ℝ)))
            simpa [add_neg_cancel_right] using this
          rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hA] at h1
          linarith
        have hBy : |B| * |(y : ℝ)| ≤ |B| * (Rmax : ℝ) := mul_le_mul_of_nonneg_left hy_bound (abs_nonneg B)
        have h2Ax : (2 * A) * |(x : ℝ)| ≤ (2 * A) * (1 + |B| * (Rmax : ℝ) / (2 * A)) := by
          have h2A_ne : (2 * A : ℝ) ≠ 0 := by linarith
          field_simp [h2A_ne]; linarith
        have hx1 : |(x : ℝ)| ≤ 1 + |B| * (Rmax : ℝ) / (2 * A) := by nlinarith
        have hceil := Nat.le_ceil (1 + |B| * (Rmax : ℝ) / (2 * A))
        have hp : (Nat.ceil (1 + |B| * (Rmax : ℝ) / (2 * A)) : ℝ) ≤ (Pmax : ℝ) := by
          dsimp only [Pmax]; push_cast; linarith
        linarith
      have hx_int : -(Pmax : ℤ) ≤ x ∧ x ≤ (Pmax : ℤ) := by
        obtain ⟨h1, h2⟩ := abs_le.mp hx_bound
        exact ⟨Int.cast_le (R := ℝ).mp (by push_cast; exact h1), Int.cast_le (R := ℝ).mp (by push_cast; exact h2)⟩
      have hy_int : -(Rmax : ℤ) ≤ y ∧ y ≤ (Rmax : ℤ) := by
        obtain ⟨h1, h2⟩ := abs_le.mp hy_bound
        exact ⟨Int.cast_le (R := ℝ).mp (by push_cast; exact h1), Int.cast_le (R := ℝ).mp (by push_cast; exact h2)⟩
      exact hpr_min (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hx_int, Finset.mem_Icc.mpr hy_int⟩, hxy⟩)
    · linarith
  have hgcd : Int.gcd p r = 1 := by
    set g : ℕ := Int.gcd p r
    have hg_pos : 0 < g := by
      rcases Nat.eq_zero_or_pos g with hg0 | hpos
      · exfalso; exact hpr_ne (Prod.ext (Int.gcd_eq_zero_iff.mp hg0).1 (Int.gcd_eq_zero_iff.mp hg0).2)
      · exact hpos
    by_contra hne1
    have hg2 : 2 ≤ g := by omega
    obtain ⟨p', hp'⟩ := Int.gcd_dvd_left p r
    obtain ⟨r', hr'⟩ := Int.gcd_dvd_right p r
    have hpr'_ne : (p', r') ≠ (0, 0) := by
      intro h0
      have hp'0 : p' = 0 := congrArg Prod.fst h0; have hr'0 : r' = 0 := congrArg Prod.snd h0
      rw [hp'0, mul_zero] at hp'; rw [hr'0, mul_zero] at hr'
      exact hpr_ne (Prod.ext hp' hr')
    have hQscale : Q (p, r) = (g : ℝ) ^ 2 * Q (p', r') := by
      dsimp only [Q]
      have hpR : (p : ℝ) = (g : ℝ) * (p' : ℝ) := by exact_mod_cast hp'
      have hrR : (r : ℝ) = (g : ℝ) * (r' : ℝ) := by exact_mod_cast hr'
      rw [hpR, hrR]; ring
    have hQ'_pos : 0 < Q (p', r') := hQ_pos (p', r') hpr'_ne
    have hQ_le : Q (p, r) ≤ Q (p', r') := hglob (p', r') hpr'_ne
    have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
    have hg2R : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hbez := Int.gcd_eq_gcd_ab p r
  rw [hgcd] at hbez; push_cast at hbez
  set s₀ : ℤ := Int.gcdA p r; set q₀ : ℤ := -(Int.gcdB p r)
  have hdet₀ : p * s₀ - q₀ * r = 1 := by dsimp only [s₀, q₀]; linarith
  set A₁ : ℝ := Q (p, r)
  set B₁ : ℝ := 2 * A * (p : ℝ) * (q₀ : ℝ) + B * ((p : ℝ) * (s₀ : ℝ) + (q₀ : ℝ) * (r : ℝ)) +
    2 * C * (r : ℝ) * (s₀ : ℝ)
  have hA₁_pos : 0 < A₁ := hQ_pos (p, r) hpr_ne
  set k : ℤ := round (-B₁ / (2 * A₁))
  set q : ℤ := q₀ + k * p; set s : ℤ := s₀ + k * r
  have hdet : p * s - q * r = 1 := by dsimp only [q, s]; linarith
  refine ⟨p, q, r, s, hdet, ?_⟩; dsimp only
  have hA_eq : A * (p : ℝ) ^ 2 + B * (p : ℝ) * (r : ℝ) + C * (r : ℝ) ^ 2 = A₁ := rfl
  have hB_eq : 2 * A * (p : ℝ) * (q : ℝ) + B * ((p : ℝ) * (s : ℝ) + (q : ℝ) * (r : ℝ)) +
      2 * C * (r : ℝ) * (s : ℝ) = B₁ + 2 * (k : ℝ) * A₁ := by
    have hqR : (q : ℝ) = (q₀ : ℝ) + (k : ℝ) * (p : ℝ) := by dsimp only [q]; push_cast; ring
    have hsR : (s : ℝ) = (s₀ : ℝ) + (k : ℝ) * (r : ℝ) := by dsimp only [s]; push_cast; ring
    rw [hqR, hsR]; dsimp only [A₁, B₁, Q]; ring
  have hqs_ne : (q, s) ≠ (0, 0) := by
    intro h0; have hq0 : q = 0 := congrArg Prod.fst h0; have hs0 : s = 0 := congrArg Prod.snd h0
    rw [hq0, hs0] at hdet; omega
  refine ⟨hA₁_pos, ?_, ?_⟩
  · rw [hA_eq, hB_eq]
    have hround : |(k : ℝ) - (-B₁ / (2 * A₁))| ≤ 1 / 2 := by
      simpa [abs_sub_comm] using abs_sub_round (-B₁ / (2 * A₁))
    have hmul : |2 * A₁| * |(k : ℝ) - (-B₁ / (2 * A₁))| ≤ |2 * A₁| * (1 / 2) :=
      mul_le_mul_of_nonneg_left hround (abs_nonneg _)
    rw [← abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * A₁)] at hmul
    have heq : 2 * A₁ * ((k : ℝ) - (-B₁ / (2 * A₁))) = B₁ + 2 * (k : ℝ) * A₁ := by
      have h2A : (2 * A₁ : ℝ) ≠ 0 := by linarith
      field_simp [h2A]; ring
    rw [heq] at hmul; linarith
  · rw [hA_eq]; exact hglob (q, s) hqs_ne

private lemma exists_reduced_pos (Y : ℕ) (f : ℤ × ℤ × ℤ × ℤ)
    (hirr : cubicIrred f) (hpos : 0 < cubicDisc f) (hle : cubicDisc f ≤ (Y : ℤ)) :
    ∃ g : ℤ × ℤ × ℤ × ℤ, cubicEquiv f g ∧ 1 ≤ g.1 ∧
      0 < cubicDisc g ∧ cubicDisc g ≤ (Y : ℤ) ∧ |hessQ g| ≤ hessP g ∧ hessP g ≤ hessR g := by
  have ha_ne : f.1 ≠ 0 := by have h := hirr 1 0 (Or.inl one_ne_zero); simpa [cubicEval] using h
  have hP_pos : 0 < hessP f := by
    have hsyz := syzygy_identity f
    have h27 : 0 < 27 * f.1 ^ 2 * cubicDisc f := mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero ha_ne)) hpos
    have h4P3 : 0 < 4 * hessP f ^ 3 := by nlinarith [sq_nonneg (2 * f.2.1 * hessP f - 3 * f.1 * hessQ f)]
    by_contra hle0
    have hP0 : hessP f ≤ 0 := not_lt.mp hle0
    have hP3 : hessP f ^ 3 ≤ 0 := by nlinarith [sq_nonneg (hessP f)]
    linarith
  have hΔ : (0 : ℝ) < 4 * (hessP f : ℝ) * (hessR f : ℝ) - (hessQ f : ℝ) ^ 2 := by
    have h1 : (4 * hessP f * hessR f - hessQ f ^ 2 : ℤ) = 3 * cubicDisc f := hess_disc_identity f
    have h2 : (0 : ℤ) < 3 * cubicDisc f := by omega
    have h3 : (0 : ℝ) < ((3 * cubicDisc f : ℤ) : ℝ) := by exact_mod_cast h2
    have h4 : ((4 * hessP f * hessR f - hessQ f ^ 2 : ℤ) : ℝ) =
        4 * (hessP f : ℝ) * (hessR f : ℝ) - (hessQ f : ℝ) ^ 2 := by push_cast; ring
    linarith [show ((4 * hessP f * hessR f - hessQ f ^ 2 : ℤ) : ℝ) = ((3 * cubicDisc f : ℤ) : ℝ) from by exact_mod_cast h1]
  obtain ⟨p, q, r, s, hdet, hA', hB', hC'⟩ :=
    gauss_reduce_real_qf (hessP f : ℝ) (hessQ f : ℝ) (hessR f : ℝ) (by exact_mod_cast hP_pos) hΔ
  let f₁ : ℤ × ℤ × ℤ × ℤ := cubicAct p q r s f
  have heq₁ : cubicEquiv f f₁ := ⟨p, q, r, s, Or.inl hdet, rfl⟩
  have hdisc₁ : cubicDisc f₁ = cubicDisc f := by dsimp only [f₁]; rw [cubicDisc_act, hdet]; ring
  have hP₁ : (hessP f₁ : ℝ) = (hessP f : ℝ) * (p : ℝ) ^ 2 + (hessQ f : ℝ) * (p : ℝ) * (r : ℝ) +
      (hessR f : ℝ) * (r : ℝ) ^ 2 := by dsimp only [f₁]; rw [hessP_act p q r s hdet]; push_cast; ring
  have hQ₁ : (hessQ f₁ : ℝ) = 2 * (hessP f : ℝ) * (p : ℝ) * (q : ℝ) +
      (hessQ f : ℝ) * ((p : ℝ) * (s : ℝ) + (q : ℝ) * (r : ℝ)) + 2 * (hessR f : ℝ) * (r : ℝ) * (s : ℝ) := by
    dsimp only [f₁]; rw [hessQ_act p q r s hdet]; push_cast; ring
  have hR₁ : (hessR f₁ : ℝ) = (hessP f : ℝ) * (q : ℝ) ^ 2 + (hessQ f : ℝ) * (q : ℝ) * (s : ℝ) +
      (hessR f : ℝ) * (s : ℝ) ^ 2 := by dsimp only [f₁]; rw [hessR_act p q r s hdet]; push_cast; ring
  have hQP₁ : |hessQ f₁| ≤ hessP f₁ := by
    have hR : |(hessQ f₁ : ℝ)| ≤ (hessP f₁ : ℝ) := by rw [hQ₁, hP₁]; exact hB'
    exact_mod_cast hR
  have hPR₁ : hessP f₁ ≤ hessR f₁ := by
    have hR : (hessP f₁ : ℝ) ≤ (hessR f₁ : ℝ) := by rw [hP₁, hR₁]; exact hC'
    exact_mod_cast hR
  have hf₁_ne : f₁.1 ≠ 0 := by
    have hpr_ne : p ≠ 0 ∨ r ≠ 0 := by by_contra h; push Not at h; rw [h.1, h.2] at hdet; omega
    have h := hirr p r hpr_ne
    intro h0
    apply h
    have hev : cubicEval f₁ 1 0 = cubicEval f p r := by dsimp only [f₁]; rw [cubicEval_act]; simp
    rw [← hev]; simp [cubicEval, h0]
  by_cases ha1 : 0 < f₁.1
  · exact ⟨f₁, heq₁, by omega, by rw [hdisc₁]; exact hpos, by rw [hdisc₁]; exact hle, hQP₁, hPR₁⟩
  · let f₂ : ℤ × ℤ × ℤ × ℤ := cubicAct (-1) 0 0 (-1) f₁
    have heq₂ : cubicEquiv f f₂ := cubicEquiv_equivalence.trans heq₁ ⟨-1, 0, 0, -1, Or.inl (by ring), rfl⟩
    have hf₂_eq : f₂ = (-f₁.1, -f₁.2.1, -f₁.2.2.1, -f₁.2.2.2) := by
      rcases f₁ with ⟨a1, b1, c1, d1⟩; dsimp only [f₂, cubicAct]
      refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
    have hdisc₂ : cubicDisc f₂ = cubicDisc f₁ := by dsimp only [f₂]; rw [cubicDisc_act]; ring
    have hP₂ : hessP f₂ = hessP f₁ := by rw [hf₂_eq]; simp only [hessP]; ring
    have hQ₂ : hessQ f₂ = hessQ f₁ := by rw [hf₂_eq]; simp only [hessQ]; ring
    have hR₂ : hessR f₂ = hessR f₁ := by rw [hf₂_eq]; simp only [hessR]; ring
    refine ⟨f₂, heq₂, ?_, by rw [hdisc₂, hdisc₁]; exact hpos, by rw [hdisc₂, hdisc₁]; exact hle,
      by rw [hQ₂, hP₂]; exact hQP₁, by rw [hP₂, hR₂]; exact hPR₁⟩
    rw [hf₂_eq]; dsimp only; omega

private lemma sum_rpow_neg_le_of_lt_one (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-α)) ≤ (1 / (1 - α)) * (N : ℝ) ^ (1 - α) := by
  have h1α : 0 < 1 - α := by linarith
  induction N with
  | zero => simp [Real.zero_rpow h1α.ne']
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [zero_add, Nat.cast_one, Real.one_rpow,
        Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero]
      rw [one_div, mul_one]; exact (one_le_inv₀ h1α).mpr (by linarith)
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos m)
      have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hdiff : ((m + 1 : ℕ) : ℝ) ^ (-α) ≤
          (1 / (1 - α)) * (((m + 1 : ℕ) : ℝ) ^ (1 - α) - (m : ℝ) ^ (1 - α)) := by
        have hcont : ContinuousOn (fun x : ℝ => x ^ (1 - α)) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
          intro x hx
          exact (Real.continuousAt_rpow_const x (1 - α) (Or.inl (lt_of_lt_of_le hm_pos hx.1).ne')).continuousWithinAt
        have hderiv : ∀ x ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
            HasDerivAt (fun t : ℝ => t ^ (1 - α)) ((1 - α) * x ^ (-α)) x := by
          intro x hx
          have hxp : (0 : ℝ) < x := lt_trans hm_pos hx.1
          simpa [show (1 - α) - 1 = -α by ring] using Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hxp.ne')
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - α))
          (fun t => (1 - α) * t ^ (-α)) hlt hcont hderiv
        have hsub1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
        rw [hsub1, div_one] at hslope
        have hc_pos : 0 < c := lt_trans hm_pos hc.1
        have hmono : ((m + 1 : ℕ) : ℝ) ^ (-α) ≤ c ^ (-α) := by
          have := Real.rpow_le_rpow hc_pos.le hc.2.le hα0.le
          rw [Real.rpow_neg hm1_pos.le, Real.rpow_neg hc_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos α) this
        have hmul : (1 - α) * ((m + 1 : ℕ) : ℝ) ^ (-α) ≤ ((m + 1 : ℕ) : ℝ) ^ (1 - α) - (m : ℝ) ^ (1 - α) := by
          rw [← hslope]; exact mul_le_mul_of_nonneg_left hmono h1α.le
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ h1α]; linarith
      linarith

private lemma sum_rpow_neg_tail_le (α : ℝ) (hα : 1 < α) (M N : ℕ) (hM : 1 ≤ M) :
    (∑ k ∈ Finset.Icc M N, (k : ℝ) ^ (-α)) ≤ (α / (α - 1)) * (M : ℝ) ^ (1 - α) := by
  have hα1 : 0 < α - 1 := by linarith
  have hα0 : 0 < α := by linarith
  have hstep : ∀ m : ℕ, 1 ≤ m →
      ((m + 1 : ℕ) : ℝ) ^ (-α) ≤
        (1 / (α - 1)) * ((m : ℝ) ^ (1 - α) - ((m + 1 : ℕ) : ℝ) ^ (1 - α)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos m)
    have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn (fun x : ℝ => x ^ (1 - α)) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
      intro x hx
      exact (Real.continuousAt_rpow_const x (1 - α) (Or.inl (lt_of_lt_of_le hm_pos hx.1).ne')).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => t ^ (1 - α)) ((1 - α) * x ^ (-α)) x := by
      intro x hx
      have hxp : (0 : ℝ) < x := lt_trans hm_pos hx.1
      simpa [show (1 - α) - 1 = -α by ring] using Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hxp.ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - α))
      (fun t => (1 - α) * t ^ (-α)) hlt hcont hderiv
    have hsub1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hslope
    have hc_pos : 0 < c := lt_trans hm_pos hc.1
    have hmono : ((m + 1 : ℕ) : ℝ) ^ (-α) ≤ c ^ (-α) := by
      have := Real.rpow_le_rpow hc_pos.le hc.2.le hα0.le
      rw [Real.rpow_neg hm1_pos.le, Real.rpow_neg hc_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos α) this
    have hmul : (α - 1) * ((m + 1 : ℕ) : ℝ) ^ (-α) ≤ (m : ℝ) ^ (1 - α) - ((m + 1 : ℕ) : ℝ) ^ (1 - α) := by
      have h1 : (m : ℝ) ^ (1 - α) - ((m + 1 : ℕ) : ℝ) ^ (1 - α) = (α - 1) * c ^ (-α) := by linarith
      rw [h1]; exact mul_le_mul_of_nonneg_left hmono hα1.le
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hα1]; linarith
  have hmain : ∀ n : ℕ,
      (∑ k ∈ Finset.Icc M (M + n), (k : ℝ) ^ (-α)) ≤
        (M : ℝ) ^ (-α) + (1 / (α - 1)) * ((M : ℝ) ^ (1 - α) - ((M + n : ℕ) : ℝ) ^ (1 - α)) := by
    intro n
    induction n with
    | zero => simp
    | succ r ihr =>
      have hIcc : Finset.Icc M (M + (r + 1)) = insert (M + r + 1) (Finset.Icc M (M + r)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : M + r + 1 ∉ Finset.Icc M (M + r) := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hs := hstep (M + r) (by omega)
      have hcast : ((M + (r + 1) : ℕ) : ℝ) = ((M + r + 1 : ℕ) : ℝ) := by norm_cast
      rw [hcast]; linarith
  by_cases hMN : M ≤ N
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hMN
    have h1 := hmain n
    have hnn : 0 ≤ ((M + n : ℕ) : ℝ) ^ (1 - α) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hMpow : (M : ℝ) ^ (-α) ≤ (M : ℝ) ^ (1 - α) := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    have hcomb : (M : ℝ) ^ (1 - α) + (1 / (α - 1)) * (M : ℝ) ^ (1 - α) =
        (α / (α - 1)) * (M : ℝ) ^ (1 - α) := by
      have hne : α - 1 ≠ 0 := hα1.ne'; field_simp [hne]; ring
    have h2 : (1 / (α - 1)) * ((M : ℝ) ^ (1 - α) - ((M + n : ℕ) : ℝ) ^ (1 - α)) ≤
        (1 / (α - 1)) * (M : ℝ) ^ (1 - α) := by
      have hpos : 0 ≤ (1 / (α - 1) : ℝ) := by positivity
      nlinarith
    linarith
  · rw [Finset.Icc_eq_empty hMN, Finset.sum_empty]; positivity

private lemma card_int_in_interval_le (L U : ℝ) (hLU : L ≤ U) (S : Finset ℤ)
    (hS : ∀ d ∈ S, L ≤ (d : ℝ) ∧ (d : ℝ) ≤ U) :
    (S.card : ℝ) ≤ (U - L) + 1 := by
  have hsub : S ⊆ Finset.Icc ⌈L⌉ ⌊U⌋ := fun d hd =>
    Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (hS d hd).1, Int.le_floor.mpr (hS d hd).2⟩
  have hR : (S.card : ℝ) ≤ ((Finset.Icc ⌈L⌉ ⌊U⌋).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  by_cases hle : ⌈L⌉ ≤ ⌊U⌋
  · have hIcc : ((Finset.Icc ⌈L⌉ ⌊U⌋).card : ℝ) = ((⌊U⌋ : ℤ) : ℝ) - ((⌈L⌉ : ℤ) : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hnn : 0 ≤ ⌊U⌋ + 1 - ⌈L⌉ := by omega
      have hcast : (((⌊U⌋ + 1 - ⌈L⌉).toNat : ℕ) : ℝ) = ((⌊U⌋ + 1 - ⌈L⌉ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hcast]; push_cast; ring
    linarith [Int.le_ceil L, Int.floor_le U]
  · rw [Finset.Icc_eq_empty hle, Finset.card_empty, Nat.cast_zero] at hR; linarith

private lemma card_int_linear_le (base step L U : ℝ) (hstep : 0 < step) (hLU : L ≤ U) (S : Finset ℤ)
    (hS : ∀ d ∈ S, L ≤ base + step * (d : ℝ) ∧ base + step * (d : ℝ) ≤ U) :
    (S.card : ℝ) ≤ (U - L) / step + 1 := by
  have h1 := card_int_in_interval_le ((L - base) / step) ((U - base) / step)
    (div_le_div_of_nonneg_right (by linarith) hstep.le) S fun d hd => by
      obtain ⟨hl, hu⟩ := hS d hd
      exact ⟨(div_le_iff₀ hstep).mpr (by linarith), (le_div_iff₀ hstep).mpr (by linarith)⟩
  have hsub : (U - base) / step - (L - base) / step = (U - L) / step := by ring
  linarith

private lemma sum_a_lt1_le (Y : ℕ) (hY : 1 ≤ Y) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    (∑ a ∈ Finset.Icc 1 (Nat.floor ((Y : ℝ) ^ (1 / 4 : ℝ))), (a : ℝ) ^ (-α)) ≤
      (1 / (1 - α)) * (Y : ℝ) ^ ((1 - α) / 4) := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have h := sum_rpow_neg_le_of_lt_one α h0 h1 (Nat.floor ((Y : ℝ) ^ (1 / 4 : ℝ)))
  have hAfl : (Nat.floor ((Y : ℝ) ^ (1 / 4 : ℝ)) : ℝ) ≤ (Y : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hAfl (by linarith : (0 : ℝ) ≤ 1 - α)
  rw [← Real.rpow_mul hY_pos.le, show (1 / 4 : ℝ) * (1 - α) = (1 - α) / 4 by ring] at hpow
  exact h.trans (mul_le_mul_of_nonneg_left hpow (by positivity))

private lemma sum_c_pos_case1 (Y : ℕ) (hY : 1 ≤ Y) (a : ℕ) (ha : 1 ≤ a) (b : ℤ)
    (S : Finset ℤ) (hS : ∀ c ∈ S, 1 ≤ b ^ 2 - 3 * (a : ℤ) * c) :
    (∑ c ∈ S, min (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) / (a : ℝ))
      ((Y : ℝ) / (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤
      16 + 2 * (Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) +
        3 * (Y : ℝ) ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) := by
  classical
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  set M : ℝ := ((a : ℝ) * (Y : ℝ)) ^ (2 / 5 : ℝ)
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (mul_pos ha_pos hY_pos) _
  let S1 := S.filter fun c => (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ)) ≤ M
  let S2 := S.filter fun c => ¬ (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ)) ≤ M
  rw [← Finset.sum_filter_add_sum_filter_not S (fun c => (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ)) ≤ M)]
  have hS1_card : (S1.card : ℝ) ≤ M / (3 * (a : ℝ)) + 1 := by
    have h1 := card_int_linear_le (-(b ^ 2 : ℝ)) (3 * (a : ℝ)) (-M) 0 (by linarith) (by linarith) S1
      fun c hc => by
        obtain ⟨hcS, hcM⟩ := Finset.mem_filter.mp hc
        have hP1 : (1 : ℝ) ≤ ((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) := by exact_mod_cast hS c hcS
        have hcast : ((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) = (b ^ 2 : ℝ) - 3 * (a : ℝ) * (c : ℝ) := by push_cast; ring
        rw [hcast] at hP1 hcM; constructor <;> linarith
    simpa [sub_neg_eq_add, zero_add] using h1
  have hM_div_a : M / (a : ℝ) = (Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) := by
    dsimp only [M]
    rw [Real.mul_rpow ha_pos.le hY_pos.le, div_eq_mul_inv, ← Real.rpow_neg_one (a : ℝ)]
    have h1 : (a : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-1 : ℝ) = (a : ℝ) ^ (-(3 / 5 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; congr 1; norm_num
    calc (a : ℝ) ^ (2 / 5 : ℝ) * (Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-1 : ℝ)
        = (Y : ℝ) ^ (2 / 5 : ℝ) * ((a : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-1 : ℝ)) := by ring
      _ = (Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) := by rw [h1]
  have hM2_div_a2 : (M / (3 * (a : ℝ))) * (M / (a : ℝ)) =
      (1 / 3 : ℝ) * (Y : ℝ) ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) := by
    have h1 : (M / (3 * (a : ℝ))) * (M / (a : ℝ)) = (1 / 3 : ℝ) * (M / (a : ℝ)) * (M / (a : ℝ)) := by ring
    rw [h1, hM_div_a]
    have hY2 : (Y : ℝ) ^ (2 / 5 : ℝ) * (Y : ℝ) ^ (2 / 5 : ℝ) = (Y : ℝ) ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_add hY_pos]; congr 1; norm_num
    have ha2 : (a : ℝ) ^ (-(3 / 5 : ℝ)) * (a : ℝ) ^ (-(3 / 5 : ℝ)) = (a : ℝ) ^ (-(6 / 5 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; congr 1; norm_num
    calc (1 / 3 : ℝ) * ((Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ))) *
            ((Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)))
        = (1 / 3 : ℝ) * ((Y : ℝ) ^ (2 / 5 : ℝ) * (Y : ℝ) ^ (2 / 5 : ℝ)) *
            ((a : ℝ) ^ (-(3 / 5 : ℝ)) * (a : ℝ) ^ (-(3 / 5 : ℝ))) := by ring
      _ = (1 / 3 : ℝ) * (Y : ℝ) ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) := by rw [hY2, ha2]
  have hS1_bound :
      (∑ c ∈ S1, min (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) / (a : ℝ))
        ((Y : ℝ) / (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤
        (Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) +
          (1 / 3 : ℝ) * (Y : ℝ) ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) := by
    have hpt : ∀ c ∈ S1, min (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) / (a : ℝ))
        ((Y : ℝ) / (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) ^ (3 / 2 : ℝ))) ≤ M / (a : ℝ) := fun c hc =>
      (min_le_left _ _).trans (div_le_div_of_nonneg_right (Finset.mem_filter.mp hc).2 ha_pos.le)
    calc (∑ c ∈ S1, min _ _)
        ≤ ∑ _c ∈ S1, (M / (a : ℝ)) := Finset.sum_le_sum hpt
      _ = (S1.card : ℝ) * (M / (a : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M / (3 * (a : ℝ)) + 1) * (M / (a : ℝ)) := mul_le_mul_of_nonneg_right hS1_card (div_nonneg hM_pos.le ha_pos.le)
      _ = (M / (a : ℝ)) + (M / (3 * (a : ℝ))) * (M / (a : ℝ)) := by ring
      _ = _ := by rw [hM2_div_a2, hM_div_a]
  have hS2_bound :
      (∑ c ∈ S2, min (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) / (a : ℝ))
        ((Y : ℝ) / (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤
        16 + (Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) +
          (8 / 3 : ℝ) * (Y : ℝ) ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) := by
    by_cases hne : S2.Nonempty
    · set c_max : ℤ := S2.max' hne
      have hcmax_mem : c_max ∈ S2 := Finset.max'_mem S2 hne
      have hcmax_gt : M < ((b ^ 2 - 3 * (a : ℤ) * c_max : ℤ) : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hcmax_mem).2
      have hY_div_M32 : (Y : ℝ) / M ^ (3 / 2 : ℝ) = (Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) := by
        dsimp only [M]
        rw [← Real.rpow_mul (mul_nonneg ha_pos.le hY_pos.le),
          show (2 / 5 : ℝ) * (3 / 2 : ℝ) = 3 / 5 by norm_num,
          Real.mul_rpow ha_pos.le hY_pos.le, div_eq_mul_inv, mul_inv,
          ← Real.rpow_neg ha_pos.le, ← Real.rpow_neg hY_pos.le]
        have hY1 : (Y : ℝ) * (Y : ℝ) ^ (-(3 / 5 : ℝ)) = (Y : ℝ) ^ (2 / 5 : ℝ) := by
          nth_rw 1 [← Real.rpow_one (Y : ℝ)]; rw [← Real.rpow_add hY_pos]; congr 1; norm_num
        calc (Y : ℝ) * ((a : ℝ) ^ (-(3 / 5 : ℝ)) * (Y : ℝ) ^ (-(3 / 5 : ℝ)))
            = ((Y : ℝ) * (Y : ℝ) ^ (-(3 / 5 : ℝ))) * (a : ℝ) ^ (-(3 / 5 : ℝ)) := by ring
          _ = (Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) := by rw [hY1]
      have hS2_ins : S2 = insert c_max (S2.erase c_max) := (Finset.insert_erase hcmax_mem).symm
      rw [hS2_ins, Finset.sum_insert (Finset.notMem_erase c_max S2)]
      have hhead : min (((b ^ 2 - 3 * (a : ℤ) * c_max : ℤ) : ℝ) / (a : ℝ))
          ((Y : ℝ) / (((b ^ 2 - 3 * (a : ℤ) * c_max : ℤ) : ℝ) ^ (3 / 2 : ℝ))) ≤
          (Y : ℝ) ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) := by
        refine (min_le_right _ _).trans ?_
        rw [← hY_div_M32]
        exact div_le_div_of_nonneg_left hY_pos.le (Real.rpow_pos_of_pos hM_pos _)
          (Real.rpow_le_rpow hM_pos.le hcmax_gt.le (by norm_num))
      let m : ℕ := Nat.floor (M / (3 * (a : ℝ)))
      set Kmax : ℕ := (S2.erase c_max).sup (fun c => (c_max - c).toNat)
      have htail :
          (∑ c ∈ S2.erase c_max, min (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) / (a : ℝ))
            ((Y : ℝ) / (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤
          (Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ) *
            ∑ j ∈ Finset.Icc (m + 1) (m + Kmax), (j : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hinj : Set.InjOn (fun c : ℤ => m + (c_max - c).toNat) (S2.erase c_max : Set ℤ) := by
          intro c1 hc1 c2 hc2 heq
          have h1 : c1 < c_max := lt_of_le_of_ne (Finset.le_max' S2 c1 (Finset.mem_of_mem_erase hc1)) (Finset.ne_of_mem_erase hc1)
          have h2 : c2 < c_max := lt_of_le_of_ne (Finset.le_max' S2 c2 (Finset.mem_of_mem_erase hc2)) (Finset.ne_of_mem_erase hc2)
          dsimp only at heq
          omega
        have hsub : (S2.erase c_max).image (fun c : ℤ => m + (c_max - c).toNat) ⊆
            Finset.Icc (m + 1) (m + Kmax) := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨c, hc, rfl⟩
          have hlt : c < c_max := lt_of_le_of_ne (Finset.le_max' S2 c (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc)
          have h2 : (c_max - c).toNat ≤ Kmax := Finset.le_sup (f := fun c => (c_max - c).toNat) hc
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hpt : ∀ c ∈ S2.erase c_max,
            min (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) / (a : ℝ))
              ((Y : ℝ) / (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) ^ (3 / 2 : ℝ))) ≤
            ((Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ)) * ((m + (c_max - c).toNat : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          intro c hc
          refine (min_le_right _ _).trans ?_
          have hlt : c < c_max := lt_of_le_of_ne (Finset.le_max' S2 c (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc)
          set k : ℕ := (c_max - c).toNat
          have hk_eq : (k : ℤ) = c_max - c := Int.toNat_of_nonneg (by omega)
          have hP_ge : (3 * (a : ℝ)) * ((m + k : ℕ) : ℝ) ≤ ((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) := by
            have hm_le : (m : ℝ) ≤ M / (3 * (a : ℝ)) := Nat.floor_le (by positivity)
            have h3am : 3 * (a : ℝ) * (m : ℝ) ≤ M := (le_div_iff₀' (by linarith : (0 : ℝ) < 3 * (a : ℝ))).mp hm_le
            have hdiff : ((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) =
                ((b ^ 2 - 3 * (a : ℤ) * c_max : ℤ) : ℝ) + 3 * (a : ℝ) * (k : ℝ) := by
              have hkR : (k : ℝ) = (c_max : ℝ) - (c : ℝ) := by exact_mod_cast hk_eq
              rw [hkR]; push_cast; ring
            rw [hdiff, Nat.cast_add]; linarith
          have hpos_lhs : 0 < (3 * (a : ℝ)) * ((m + k : ℕ) : ℝ) := by
            have : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + k)
            positivity
          have hrpow := Real.rpow_le_rpow hpos_lhs.le hP_ge (by norm_num : (0 : ℝ) ≤ 3 / 2)
          have hdiv := div_le_div_of_nonneg_left hY_pos.le (Real.rpow_pos_of_pos hpos_lhs _) hrpow
          rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)] at hdiv
          have hrew : (Y : ℝ) / ((3 * (a : ℝ)) ^ (3 / 2 : ℝ) * ((m + k : ℕ) : ℝ) ^ (3 / 2 : ℝ)) =
              ((Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ)) * ((m + k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [Real.rpow_neg (Nat.cast_nonneg _), div_mul_eq_div_div, div_eq_mul_inv]
          linarith
        calc (∑ c ∈ S2.erase c_max, min _ _)
            ≤ ∑ c ∈ S2.erase c_max,
                ((Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ)) * ((m + (c_max - c).toNat : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
              Finset.sum_le_sum hpt
          _ = ((Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ)) *
                ∑ c ∈ S2.erase c_max, ((m + (c_max - c).toNat : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [Finset.mul_sum]
          _ = ((Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ)) *
                ∑ j ∈ (S2.erase c_max).image (fun c : ℤ => m + (c_max - c).toNat), (j : ℝ) ^ (-(3 / 2 : ℝ)) := by
              rw [Finset.sum_image hinj]
          _ ≤ ((Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ)) *
                ∑ j ∈ Finset.Icc (m + 1) (m + Kmax), (j : ℝ) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      have hsum_j := sum_rpow_neg_tail_le (3 / 2 : ℝ) (by norm_num) (m + 1) (m + Kmax) (by omega)
      have hsum_j' : (∑ j ∈ Finset.Icc (m + 1) (m + Kmax), (j : ℝ) ^ (-(3 / 2 : ℝ))) ≤
          3 * ((m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        simpa [show (3 / 2 : ℝ) / (3 / 2 - 1) = 3 by norm_num, show (1 : ℝ) - 3 / 2 = -(1 / 2 : ℝ) by norm_num] using hsum_j
      have htail2 : (Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ) * (3 * ((m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤
          16 + (8 / 3 : ℝ) * (Y : ℝ) ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) := by
        have hm1_gt : M / (3 * (a : ℝ)) < ((m + 1 : ℕ) : ℝ) := by
          dsimp only [m]; exact_mod_cast Nat.lt_floor_add_one (M / (3 * (a : ℝ)))
        have hpow_le : ((m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (M / (3 * (a : ℝ))) ^ (-(1 / 2 : ℝ)) := by
          have hpos1 : 0 < M / (3 * (a : ℝ)) := by positivity
          have hpos2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          rw [Real.rpow_neg hpos2.le, Real.rpow_neg hpos1.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hpos1 _) (Real.rpow_le_rpow hpos1.le hm1_gt.le (by norm_num))
        have hbound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by norm_num : (0 : ℝ) ≤ 3))
          (by positivity : (0 : ℝ) ≤ (Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ))
        have hsimp : (Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ) * (3 * (M / (3 * (a : ℝ))) ^ (-(1 / 2 : ℝ))) =
            (Y : ℝ) ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) := by
          rw [Real.div_rpow hM_pos.le (by positivity), Real.rpow_neg hM_pos.le,
            Real.rpow_neg (by positivity : (0 : ℝ) ≤ 3 * (a : ℝ)),
            div_eq_mul_inv ((M ^ (1 / 2 : ℝ))⁻¹), inv_inv]
          have h3a : (3 * (a : ℝ)) ^ (3 / 2 : ℝ) = (3 * (a : ℝ)) * (3 * (a : ℝ)) ^ (1 / 2 : ℝ) := by
            conv_rhs => lhs; rw [← Real.rpow_one (3 * (a : ℝ))]
            rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
          have hM12 : M ^ (1 / 2 : ℝ) = (a : ℝ) ^ (1 / 5 : ℝ) * (Y : ℝ) ^ (1 / 5 : ℝ) := by
            dsimp only [M]
            rw [← Real.rpow_mul (by positivity), show (2 / 5 : ℝ) * (1 / 2 : ℝ) = 1 / 5 by norm_num,
              Real.mul_rpow ha_pos.le hY_pos.le]
          rw [h3a, hM12]
          have h3a_pos : (3 * (a : ℝ)) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
          have ha_ne : (a : ℝ) ≠ 0 := ha_pos.ne'
          have ha15_ne : (a : ℝ) ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
          have hY15_ne : (Y : ℝ) ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hY_pos _).ne'
          have hY45 : (Y : ℝ) * ((Y : ℝ) ^ (1 / 5 : ℝ))⁻¹ = (Y : ℝ) ^ (4 / 5 : ℝ) := by
            rw [← Real.rpow_neg hY_pos.le]; conv_lhs => lhs; rw [← Real.rpow_one (Y : ℝ)]
            rw [← Real.rpow_add hY_pos]; congr 1; norm_num
          have ha65 : ((a : ℝ) * (a : ℝ) ^ (1 / 5 : ℝ))⁻¹ = (a : ℝ) ^ (-(6 / 5 : ℝ)) := by
            conv_lhs => arg 1; lhs; rw [← Real.rpow_one (a : ℝ)]
            rw [← Real.rpow_add ha_pos, ← Real.rpow_neg ha_pos.le]; congr 1; norm_num
          rw [← hY45, ← ha65]
          field_simp [h3a_pos, ha_ne, ha15_ne, hY15_ne]
        have hpos_term : 0 ≤ (Y : ℝ) ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) := by positivity
        linarith
      have htail3 := mul_le_mul_of_nonneg_left hsum_j' (by positivity : (0 : ℝ) ≤ (Y : ℝ) / (3 * (a : ℝ)) ^ (3 / 2 : ℝ))
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
  linarith

private lemma card_d_pos_le (Y : ℕ) (hY : 1 ≤ Y) (a : ℕ) (ha : 1 ≤ a) (b c : ℤ)
    (hP : 1 ≤ b ^ 2 - 3 * (a : ℤ) * c) (S : Finset ℤ)
    (hS : ∀ d ∈ S, 0 < cubicDisc (a, b, c, d) ∧ cubicDisc (a, b, c, d) ≤ (Y : ℤ) ∧
      |hessQ (a, b, c, d)| ≤ hessP (a, b, c, d)) :
    (S.card : ℝ) ≤ 2 + min (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) / (a : ℝ))
      ((Y : ℝ) / (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) ^ (3 / 2 : ℝ))) := by
  classical
  set P : ℝ := ((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ)
  have hP_pos : 0 < P := by dsimp only [P]; exact_mod_cast (by omega : (0 : ℤ) < b ^ 2 - 3 * (a : ℤ) * c)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hbound1 : (S.card : ℝ) ≤ 2 + P / (a : ℝ) := by
    have h1 := card_int_linear_le (-(b * c : ℝ)) (9 * (a : ℝ)) (-P) P (by linarith) (by linarith) S
      fun d hd => by
        have hQ := (hS d hd).2.2
        have hQR : |(b : ℝ) * (c : ℝ) - 9 * (a : ℝ) * (d : ℝ)| ≤ P := by
          have : (|hessQ (a, b, c, d)| : ℝ) ≤ (hessP (a, b, c, d) : ℝ) := by exact_mod_cast hQ
          simp only [hessQ, hessP] at this; simpa [P] using this
        obtain ⟨hl, hu⟩ := abs_le.mp hQR; constructor <;> linarith
    have h2 : (P - -P) / (9 * (a : ℝ)) = (2 / 9 : ℝ) * (P / (a : ℝ)) := by ring
    have h3 : 0 ≤ P / (a : ℝ) := by positivity
    linarith
  have hbound2 : (S.card : ℝ) ≤ 2 + (Y : ℝ) / P ^ (3 / 2 : ℝ) := by
    let u : ℤ → ℝ := fun d =>
      (2 * (b : ℝ) ^ 3 - 9 * (a : ℝ) * (b : ℝ) * (c : ℝ)) + (27 * (a : ℝ) ^ 2) * (d : ℝ)
    let Spos := S.filter fun d => 0 ≤ u d
    let Sneg := S.filter fun d => ¬ 0 ≤ u d
    have hcard_split : (S.card : ℝ) = (Spos.card : ℝ) + (Sneg.card : ℝ) := by
      exact_mod_cast (card_filter_add_not S (fun d => 0 ≤ u d)).symm
    set U : ℝ := 2 * P ^ (3 / 2 : ℝ)
    set L : ℝ := Real.sqrt (max 0 (4 * P ^ 3 - 27 * (a : ℝ) ^ 2 * (Y : ℝ)))
    have hU_sq : U ^ 2 = 4 * P ^ 3 := by
      dsimp only [U]; rw [mul_pow, ← Real.rpow_natCast (P ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hP_pos.le]; norm_num
    have hU_pos : 0 < U := mul_pos two_pos (Real.rpow_pos_of_pos hP_pos _)
    have hL_le_U : L ≤ U := by
      have hmax : max 0 (4 * P ^ 3 - 27 * (a : ℝ) ^ 2 * (Y : ℝ)) ≤ U ^ 2 := by
        rw [hU_sq]; exact max_le (by positivity) (by nlinarith [sq_nonneg (a : ℝ)])
      have := Real.sqrt_le_sqrt hmax; rwa [Real.sqrt_sq hU_pos.le] at this
    have hdiff : U - L ≤ 27 * (a : ℝ) ^ 2 * (Y : ℝ) / (2 * P ^ (3 / 2 : ℝ)) := by
      by_cases h4 : 4 * P ^ 3 ≤ 27 * (a : ℝ) ^ 2 * (Y : ℝ)
      · have hL0 : L = 0 := by dsimp only [L]; rw [max_eq_left (by linarith), Real.sqrt_zero]
        rw [hL0, sub_zero, le_div_iff₀ (by linarith : (0 : ℝ) < 2 * P ^ (3 / 2 : ℝ))]
        have hsq : U * (2 * P ^ (3 / 2 : ℝ)) = 4 * P ^ 3 := by dsimp only [U]; nlinarith [hU_sq]
        linarith
      · push Not at h4
        have hL_sq : L ^ 2 = 4 * P ^ 3 - 27 * (a : ℝ) ^ 2 * (Y : ℝ) := by
          dsimp only [L]; rw [max_eq_right (by linarith), Real.sq_sqrt (by linarith)]
        have hprod : (U - L) * (U + L) = 27 * (a : ℝ) ^ 2 * (Y : ℝ) := by linarith [hU_sq, hL_sq]
        have hUL : 2 * P ^ (3 / 2 : ℝ) ≤ U + L := by dsimp only [U]; linarith [Real.sqrt_nonneg (max 0 (4 * P ^ 3 - 27 * (a : ℝ) ^ 2 * (Y : ℝ)))]
        rw [le_div_iff₀ (by positivity)]; nlinarith [hL_le_U]
    have hu_bounds : ∀ d ∈ S, L ≤ |u d| ∧ |u d| ≤ U := by
      intro d hd
      obtain ⟨hdpos, hdle, _⟩ := hS d hd
      have hsyz := syzygy_raw (a : ℤ) b c d
      have huR : 27 * (a : ℝ) ^ 2 * (cubicDisc (a, b, c, d) : ℝ) + (u d) ^ 2 = 4 * P ^ 3 := by
        have h1 : ((27 * (a : ℤ) ^ 2 * cubicDisc (a, b, c, d) +
            (2 * b ^ 3 - 9 * (a : ℤ) * b * c + 27 * (a : ℤ) ^ 2 * d) ^ 2 : ℤ) : ℝ) =
            ((4 * (b ^ 2 - 3 * (a : ℤ) * c) ^ 3 : ℤ) : ℝ) := by exact_mod_cast hsyz
        push_cast at h1; dsimp only [u, P]; push_cast; linarith
      have hD_pos : (0 : ℝ) < (cubicDisc (a, b, c, d) : ℝ) := by exact_mod_cast hdpos
      have hD_le : (cubicDisc (a, b, c, d) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hdle
      have hu_sq_le : |u d| ^ 2 ≤ U ^ 2 := by rw [sq_abs, hU_sq]; nlinarith [sq_nonneg (a : ℝ)]
      have hu_sq_ge : max 0 (4 * P ^ 3 - 27 * (a : ℝ) ^ 2 * (Y : ℝ)) ≤ (u d) ^ 2 :=
        max_le (sq_nonneg _) (by nlinarith [sq_nonneg (a : ℝ)])
      exact ⟨by simpa [L, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hu_sq_ge,
        by nlinarith [abs_nonneg (u d), hU_pos]⟩
    have hSpos : (Spos.card : ℝ) ≤ (U - L) / (27 * (a : ℝ) ^ 2) + 1 :=
      card_int_linear_le (2 * (b : ℝ) ^ 3 - 9 * (a : ℝ) * (b : ℝ) * (c : ℝ)) (27 * (a : ℝ) ^ 2)
        L U (by positivity) hL_le_U Spos fun d hd => by
          obtain ⟨hdS, hnn⟩ := Finset.mem_filter.mp hd
          have hb := hu_bounds d hdS; rwa [abs_of_nonneg hnn] at hb
    have hSneg : (Sneg.card : ℝ) ≤ (U - L) / (27 * (a : ℝ) ^ 2) + 1 := by
      have h := card_int_linear_le (2 * (b : ℝ) ^ 3 - 9 * (a : ℝ) * (b : ℝ) * (c : ℝ)) (27 * (a : ℝ) ^ 2)
        (-U) (-L) (by positivity) (by linarith) Sneg fun d hd => by
          obtain ⟨hdS, hlt⟩ := Finset.mem_filter.mp hd
          have hb := hu_bounds d hdS; rw [abs_of_neg (not_le.mp hlt)] at hb; constructor <;> linarith
      simpa [show -L - -U = U - L by ring] using h
    have hdiv_le : 2 * ((U - L) / (27 * (a : ℝ) ^ 2)) ≤ (Y : ℝ) / P ^ (3 / 2 : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hdiff (by positivity : (0 : ℝ) ≤ 27 * (a : ℝ) ^ 2)
      have ha2_ne : (27 * (a : ℝ) ^ 2 : ℝ) ≠ 0 := by positivity
      have hP32_ne : P ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hP_pos _).ne'
      have h2 : 2 * ((27 * (a : ℝ) ^ 2 * (Y : ℝ) / (2 * P ^ (3 / 2 : ℝ))) / (27 * (a : ℝ) ^ 2)) =
          (Y : ℝ) / P ^ (3 / 2 : ℝ) := by field_simp [ha2_ne, hP32_ne]
      linarith
    linarith
  exact (le_min hbound1 hbound2).trans_eq (by rw [min_add_add_left])

private lemma pos_bound_PartA (Y : ℕ) (hY : 1 ≤ Y) (ABC : Finset (ℕ × ℤ × ℤ))
    (hABC : ∀ t ∈ ABC, 1 ≤ t.1 ∧ t.1 ≤ Nat.floor ((Y : ℝ) ^ (1 / 4 : ℝ)) ∧
      t.2.1.natAbs ≤ Nat.floor (3 * (Y : ℝ) ^ (1 / 4 : ℝ)) ∧
      1 ≤ t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 ∧
      ((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ)) :
    2 * (ABC.card : ℝ) ≤ 60 * (Y : ℝ) := by
  classical
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  set YR : ℝ := (Y : ℝ)
  set Amax : ℕ := Nat.floor (YR ^ (1 / 4 : ℝ))
  set Bmax : ℕ := Nat.floor (3 * YR ^ (1 / 4 : ℝ))
  let AB : Finset (ℕ × ℤ) := Finset.Icc 1 Amax ×ˢ Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)
  have hmaps_ab : ∀ t ∈ ABC, (t.1, t.2.1) ∈ AB := fun t ht => by
    obtain ⟨h1, h2, h3, _, _⟩ := hABC t ht
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hABC_card : (ABC.card : ℝ) = ∑ ab ∈ AB, ((ABC.filter fun t => (t.1, t.2.1) = ab).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := fun t : ℕ × ℤ × ℤ => (t.1, t.2.1)) hmaps_ab
  have hfib_c : ∀ ab ∈ AB, ((ABC.filter fun t => (t.1, t.2.1) = ab).card : ℝ) ≤
      YR ^ (1 / 2 : ℝ) / (3 * (ab.1 : ℝ)) + 1 := by
    rintro ⟨a, b⟩ hab; dsimp only
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_product.mp hab).1).1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    let Fib := ABC.filter fun t => (t.1, t.2.1) = (a, b)
    let Sc := Fib.image fun t => t.2.2
    have hceq : Fib.card = Sc.card := by
      refine (Finset.card_image_of_injOn ?_).symm
      intro t1 ht1 t2 ht2 hcc
      have h1 := (Finset.mem_filter.mp ht1).2; have h2 := (Finset.mem_filter.mp ht2).2
      rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩
      simp only [Prod.mk.injEq] at h1 h2 hcc
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rw [hcc]
    change (Fib.card : ℝ) ≤ _; rw [hceq]
    have hlin := card_int_linear_le (-(b ^ 2 : ℝ)) (3 * (a : ℝ)) (-(YR ^ (1 / 2 : ℝ))) 0
      (by linarith) (by linarith [Real.rpow_nonneg hY_pos.le (1 / 2 : ℝ)]) Sc fun c hc => by
        rcases Finset.mem_image.mp hc with ⟨⟨a1, b1, c1⟩, ht, rfl⟩
        obtain ⟨htA, hEq⟩ := Finset.mem_filter.mp ht
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        obtain ⟨_, _, _, hP1, hPsq⟩ := hABC (a1, b1, c1) htA
        dsimp only at hP1 hPsq ⊢
        have hP1R : (1 : ℝ) ≤ (b1 : ℝ) ^ 2 - 3 * (a1 : ℝ) * (c1 : ℝ) := by exact_mod_cast hP1
        have hPsqR : (b1 : ℝ) ^ 2 - 3 * (a1 : ℝ) * (c1 : ℝ) ≤ YR ^ (1 / 2 : ℝ) := by
          simpa [Int.cast_sub, Int.cast_mul, Int.cast_pow] using hPsq
        constructor <;> linarith
    simpa [sub_neg_eq_add, zero_add] using hlin
  have hAB_sum : (∑ ab ∈ AB, ((ABC.filter fun t => (t.1, t.2.1) = ab).card : ℝ)) ≤
      ((Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)).card : ℝ) *
        ∑ a ∈ Finset.Icc 1 Amax, (YR ^ (1 / 2 : ℝ) / (3 * (a : ℝ)) + 1) := by
    calc (∑ ab ∈ AB, ((ABC.filter fun t => (t.1, t.2.1) = ab).card : ℝ))
        ≤ ∑ ab ∈ AB, (YR ^ (1 / 2 : ℝ) / (3 * (ab.1 : ℝ)) + 1) := Finset.sum_le_sum hfib_c
      _ = ∑ a ∈ Finset.Icc 1 Amax, ∑ _b ∈ Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ),
            (YR ^ (1 / 2 : ℝ) / (3 * (a : ℝ)) + 1) := Finset.sum_product _ _ _
      _ = ∑ a ∈ Finset.Icc 1 Amax, ((Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)).card : ℝ) *
            (YR ^ (1 / 2 : ℝ) / (3 * (a : ℝ)) + 1) := Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hBcard : ((Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)).card : ℝ) ≤ 7 * YR ^ (1 / 4 : ℝ) := by
    have hnat : (Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)).card = 2 * Bmax + 1 := by simp only [Int.card_Icc]; omega
    rw [hnat]; push_cast
    linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 * YR ^ (1 / 4 : ℝ)), Real.one_le_rpow hY1 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hAsum : (∑ a ∈ Finset.Icc 1 Amax, (YR ^ (1 / 2 : ℝ) / (3 * (a : ℝ)) + 1)) ≤ 2 * YR ^ (3 / 4 : ℝ) := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ _a ∈ Finset.Icc 1 Amax, (1 : ℝ)) ≤ YR ^ (1 / 4 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
      have hAeq : Amax + 1 - 1 = Amax := by omega
      rw [hAeq]; exact Nat.floor_le (by positivity)
    have h2 : (∑ a ∈ Finset.Icc 1 Amax, YR ^ (1 / 2 : ℝ) / (3 * (a : ℝ))) ≤ (2 / 3 : ℝ) * YR ^ (5 / 8 : ℝ) := by
      have hpt : ∀ a ∈ Finset.Icc 1 Amax, YR ^ (1 / 2 : ℝ) / (3 * (a : ℝ)) ≤
          (YR ^ (1 / 2 : ℝ) / 3) * (a : ℝ) ^ (-(1 / 2 : ℝ)) := by
        intro a ha
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
        have hinv : (a : ℝ)⁻¹ ≤ (a : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_neg_one (a : ℝ)]; exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
        rw [show YR ^ (1 / 2 : ℝ) / (3 * (a : ℝ)) = (YR ^ (1 / 2 : ℝ) / 3) * (a : ℝ)⁻¹ by ring]
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      have hsum_a := sum_a_lt1_le Y hY (1 / 2 : ℝ) (by norm_num) (by norm_num)
      have hcomb : YR ^ (1 / 2 : ℝ) * YR ^ ((1 - 1 / 2 : ℝ) / 4) = YR ^ (5 / 8 : ℝ) := by
        rw [← Real.rpow_add hY_pos]; congr 1; norm_num
      calc (∑ a ∈ Finset.Icc 1 Amax, YR ^ (1 / 2 : ℝ) / (3 * (a : ℝ)))
          ≤ ∑ a ∈ Finset.Icc 1 Amax, (YR ^ (1 / 2 : ℝ) / 3) * (a : ℝ) ^ (-(1 / 2 : ℝ)) := Finset.sum_le_sum hpt
        _ = (YR ^ (1 / 2 : ℝ) / 3) * ∑ a ∈ Finset.Icc 1 Amax, (a : ℝ) ^ (-(1 / 2 : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ (YR ^ (1 / 2 : ℝ) / 3) * ((1 / (1 - 1 / 2 : ℝ)) * YR ^ ((1 - 1 / 2 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hsum_a (by positivity)
        _ = (2 / 3 : ℝ) * (YR ^ (1 / 2 : ℝ) * YR ^ ((1 - 1 / 2 : ℝ) / 4)) := by ring
        _ = (2 / 3 : ℝ) * YR ^ (5 / 8 : ℝ) := by rw [hcomb]
    have hp1 : YR ^ (1 / 4 : ℝ) ≤ YR ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have hp2 : YR ^ (5 / 8 : ℝ) ≤ YR ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    linarith
  have hprod : (7 * YR ^ (1 / 4 : ℝ)) * (2 * YR ^ (3 / 4 : ℝ)) = 14 * YR := by
    calc (7 * YR ^ (1 / 4 : ℝ)) * (2 * YR ^ (3 / 4 : ℝ)) = 14 * (YR ^ (1 / 4 : ℝ) * YR ^ (3 / 4 : ℝ)) := by ring
      _ = 14 * YR := by rw [← Real.rpow_add hY_pos]; norm_num
  have hAB_le : (ABC.card : ℝ) ≤ 14 * YR := by
    rw [hABC_card]
    exact hAB_sum.trans ((mul_le_mul hBcard hAsum (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq hprod)
  linarith

private lemma pos_bound_PartB1 (Y : ℕ) (hY : 1 ≤ Y) (T1 : Finset (ℕ × ℤ × ℤ))
    (hT1 : ∀ t ∈ T1, 1 ≤ t.1 ∧ t.1 ≤ Nat.floor ((Y : ℝ) ^ (1 / 4 : ℝ)) ∧
      t.2.1.natAbs ≤ Nat.floor (3 * (Y : ℝ) ^ (1 / 4 : ℝ)) ∧
      1 ≤ t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 ∧
      (t.2.1.natAbs : ℝ) ≤ 6 * (t.1 : ℝ) + 2 * (t.1 : ℝ) ^ (1 / 3 : ℝ) * (Y : ℝ) ^ (1 / 6 : ℝ)) :
    (∑ t ∈ T1, min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
      ((Y : ℝ) / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤ 1000 * (Y : ℝ) := by
  classical
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  set YR : ℝ := (Y : ℝ)
  set Amax : ℕ := Nat.floor (YR ^ (1 / 4 : ℝ))
  set Bmax : ℕ := Nat.floor (3 * YR ^ (1 / 4 : ℝ))
  have hAfl : (Amax : ℝ) ≤ YR ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  let AB1 : Finset (ℕ × ℤ) := (Finset.Icc 1 Amax ×ˢ Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)).filter
    fun ab => (ab.2.natAbs : ℝ) ≤ 6 * (ab.1 : ℝ) + 2 * (ab.1 : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)
  have hmaps1 : ∀ t ∈ T1, (t.1, t.2.1) ∈ AB1 := fun t ht => by
    obtain ⟨h1, h2, h3, _, h5⟩ := hT1 t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, h5⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : ℕ × ℤ × ℤ => (t.1, t.2.1)) hmaps1]
  have hfib1 : ∀ ab ∈ AB1,
      (∑ t ∈ T1.filter (fun t => (t.1, t.2.1) = ab),
        min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
          (YR / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤
      16 + 2 * YR ^ (2 / 5 : ℝ) * (ab.1 : ℝ) ^ (-(3 / 5 : ℝ)) +
        3 * YR ^ (4 / 5 : ℝ) * (ab.1 : ℝ) ^ (-(6 / 5 : ℝ)) := by
    rintro ⟨a, b⟩ hab; dsimp only
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1).1
    let Fib := T1.filter fun t => (t.1, t.2.1) = (a, b)
    let Sc := Fib.image fun t => t.2.2
    have hinj : Set.InjOn (fun t : ℕ × ℤ × ℤ => t.2.2) (Fib : Set _) := by
      intro t1 ht1 t2 ht2 hcc
      have h1 := (Finset.mem_filter.mp ht1).2; have h2 := (Finset.mem_filter.mp ht2).2
      rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩
      simp only [Prod.mk.injEq] at h1 h2 hcc
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rw [hcc]
    have heq_sum :
        (∑ t ∈ Fib, min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
          (YR / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) =
        ∑ c ∈ Sc, min (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) / (a : ℝ))
          (YR / (((b ^ 2 - 3 * (a : ℤ) * c : ℤ) : ℝ) ^ (3 / 2 : ℝ))) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun t ht => ?_
      rcases t with ⟨a1, b1, c1⟩
      rcases Prod.mk.inj (Finset.mem_filter.mp ht).2 with ⟨rfl, rfl⟩; rfl
    change (∑ t ∈ Fib, _) ≤ _; rw [heq_sum]
    refine sum_c_pos_case1 Y hY a ha1 b Sc fun c hc => ?_
    rcases Finset.mem_image.mp hc with ⟨⟨a1, b1, c1⟩, ht, rfl⟩
    obtain ⟨htT1, hEq⟩ := Finset.mem_filter.mp ht
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact (hT1 (a1, b1, c1) htT1).2.2.2.1
  refine (Finset.sum_le_sum hfib1).trans ?_
  have hmaps_a : ∀ ab ∈ AB1, ab.1 ∈ Finset.Icc 1 Amax := fun ab hab =>
    (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) hmaps_a]
  have hfib_b : ∀ a ∈ Finset.Icc 1 Amax,
      (∑ ab ∈ AB1.filter (fun ab => ab.1 = a),
        (16 + 2 * YR ^ (2 / 5 : ℝ) * (ab.1 : ℝ) ^ (-(3 / 5 : ℝ)) +
          3 * YR ^ (4 / 5 : ℝ) * (ab.1 : ℝ) ^ (-(6 / 5 : ℝ)))) ≤
      306 * YR ^ (3 / 4 : ℝ) + 39 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) +
        12 * YR ^ (29 / 30 : ℝ) * (a : ℝ) ^ (-(13 / 15 : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haA : a ≤ Amax := (Finset.mem_Icc.mp ha).2
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have ha_le : (a : ℝ) ≤ YR ^ (1 / 4 : ℝ) := (by exact_mod_cast haA : (a : ℝ) ≤ (Amax : ℝ)).trans hAfl
    have hconst : (∑ ab ∈ AB1.filter (fun ab => ab.1 = a),
        (16 + 2 * YR ^ (2 / 5 : ℝ) * (ab.1 : ℝ) ^ (-(3 / 5 : ℝ)) +
          3 * YR ^ (4 / 5 : ℝ) * (ab.1 : ℝ) ^ (-(6 / 5 : ℝ)))) =
        ((AB1.filter (fun ab => ab.1 = a)).card : ℝ) *
          (16 + 2 * YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) +
            3 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ))) := by
      calc (∑ ab ∈ AB1.filter (fun ab => ab.1 = a), _)
          = ∑ _ab ∈ AB1.filter (fun ab => ab.1 = a), _ :=
            Finset.sum_congr rfl fun ab hab => by rw [(Finset.mem_filter.mp hab).2]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcard_b : ((AB1.filter (fun ab => ab.1 = a)).card : ℝ) ≤
        13 * (a : ℝ) + 4 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ) := by
      set L : ℝ := 6 * (a : ℝ) + 2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)
      let Sb := (AB1.filter fun ab => ab.1 = a).image Prod.snd
      have hceq : (AB1.filter fun ab => ab.1 = a).card = Sb.card := by
        refine (Finset.card_image_of_injOn ?_).symm
        intro x hx y hy heq
        exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) heq
      rw [hceq]
      have h1 := card_int_in_interval_le (-L) L (neg_le_self (by positivity : (0 : ℝ) ≤ L)) Sb fun b hb => by
        rcases Finset.mem_image.mp hb with ⟨⟨a1, b1⟩, hmem, rfl⟩
        obtain ⟨hAB1, haeq⟩ := Finset.mem_filter.mp hmem; dsimp only at haeq; subst haeq
        have hL := (Finset.mem_filter.mp hAB1).2
        have habs : |(b1 : ℝ)| ≤ L := by rw [← natAbs_cast_real]; exact hL
        exact abs_le.mp habs
      dsimp only [L] at h1; linarith
    have ha13 : (a : ℝ) ^ (1 / 3 : ℝ) ≤ YR ^ (1 / 12 : ℝ) := by
      have := Real.rpow_le_rpow ha_pos.le ha_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_mul hY_pos.le] at this; norm_num at this; exact this
    have ht1 : (a : ℝ) ≤ YR ^ (3 / 4 : ℝ) := ha_le.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
    have ht2 : (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ) ≤ YR ^ (3 / 4 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right ha13 (by positivity : (0 : ℝ) ≤ YR ^ (1 / 6 : ℝ))
      rw [← Real.rpow_add hY_pos] at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
    have ht3 : (a : ℝ) * (YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ))) ≤ YR ^ (3 / 4 : ℝ) := by
      have h1 : (a : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) = (a : ℝ) ^ (2 / 5 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (a : ℝ)]; rw [← Real.rpow_add ha_pos]; congr 1; norm_num
      have h2 : (a : ℝ) ^ (2 / 5 : ℝ) ≤ YR ^ (1 / 10 : ℝ) := by
        have := Real.rpow_le_rpow ha_pos.le ha_le (by norm_num : (0 : ℝ) ≤ 2 / 5)
        rw [← Real.rpow_mul hY_pos.le] at this; norm_num at this; exact this
      calc (a : ℝ) * (YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)))
          = YR ^ (2 / 5 : ℝ) * ((a : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ))) := by ring
        _ = YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (2 / 5 : ℝ) := by rw [h1]
        _ ≤ YR ^ (2 / 5 : ℝ) * YR ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = YR ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hY_pos]; congr 1; norm_num
        _ ≤ YR ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have ht4 : ((a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) *
        (YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ))) ≤ YR ^ (3 / 4 : ℝ) := by
      have h1 : (a : ℝ) ^ (1 / 3 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) ≤ 1 := by
        rw [← Real.rpow_add ha_pos]
        exact (Real.rpow_le_rpow_of_nonpos zero_lt_one ha1R (by norm_num)).trans_eq (Real.one_rpow _)
      calc ((a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) * (YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)))
          = (YR ^ (1 / 6 : ℝ) * YR ^ (2 / 5 : ℝ)) * ((a : ℝ) ^ (1 / 3 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ))) := by ring
        _ ≤ (YR ^ (1 / 6 : ℝ) * YR ^ (2 / 5 : ℝ)) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = YR ^ (17 / 30 : ℝ) := by rw [mul_one, ← Real.rpow_add hY_pos]; congr 1; norm_num
        _ ≤ YR ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have ht5 : (a : ℝ) * (YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ))) =
        YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have h1 : (a : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) = (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
        nth_rw 1 [← Real.rpow_one (a : ℝ)]; rw [← Real.rpow_add ha_pos]; congr 1; norm_num
      calc (a : ℝ) * (YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)))
          = YR ^ (4 / 5 : ℝ) * ((a : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ))) := by ring
        _ = YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [h1]
    have ht6 : ((a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) *
        (YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ))) =
        YR ^ (29 / 30 : ℝ) * (a : ℝ) ^ (-(13 / 15 : ℝ)) := by
      have h1 : (a : ℝ) ^ (1 / 3 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) = (a : ℝ) ^ (-(13 / 15 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; congr 1; norm_num
      have h2 : YR ^ (1 / 6 : ℝ) * YR ^ (4 / 5 : ℝ) = YR ^ (29 / 30 : ℝ) := by
        rw [← Real.rpow_add hY_pos]; congr 1; norm_num
      calc ((a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) * (YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)))
          = (YR ^ (1 / 6 : ℝ) * YR ^ (4 / 5 : ℝ)) * ((a : ℝ) ^ (1 / 3 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ))) := by ring
        _ = YR ^ (29 / 30 : ℝ) * (a : ℝ) ^ (-(13 / 15 : ℝ)) := by rw [h1, h2]
    have hmul := mul_le_mul_of_nonneg_right hcard_b (by positivity : (0 : ℝ) ≤ 16 + 2 * YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) +
      3 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)))
    have hexp :
        (13 * (a : ℝ) + 4 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) *
          (16 + 2 * YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)) +
            3 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ))) =
        208 * (a : ℝ) + 64 * ((a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) +
          26 * ((a : ℝ) * (YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)))) +
          8 * (((a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) * (YR ^ (2 / 5 : ℝ) * (a : ℝ) ^ (-(3 / 5 : ℝ)))) +
          39 * ((a : ℝ) * (YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)))) +
          12 * (((a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) * (YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)))) := by ring
    rw [hexp, ht5, ht6] at hmul; linarith
  have hS1 : (∑ _a ∈ Finset.Icc 1 Amax, 306 * YR ^ (3 / 4 : ℝ)) ≤ 306 * YR := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    have hAeq : Amax + 1 - 1 = Amax := by omega
    rw [hAeq]
    have h1 := mul_le_mul_of_nonneg_right hAfl (by positivity : (0 : ℝ) ≤ 306 * YR ^ (3 / 4 : ℝ))
    have h2 : YR ^ (1 / 4 : ℝ) * (306 * YR ^ (3 / 4 : ℝ)) = 306 * YR := by
      calc YR ^ (1 / 4 : ℝ) * (306 * YR ^ (3 / 4 : ℝ)) = 306 * (YR ^ (1 / 4 : ℝ) * YR ^ (3 / 4 : ℝ)) := by ring
        _ = 306 * YR := by rw [← Real.rpow_add hY_pos]; norm_num
    linarith
  have hS2 : (∑ a ∈ Finset.Icc 1 Amax, 39 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ))) ≤ 60 * YR := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (sum_a_lt1_le Y hY (1 / 5 : ℝ) (by norm_num) (by norm_num))
      (by positivity : (0 : ℝ) ≤ 39 * YR ^ (4 / 5 : ℝ))
    have h2 : 39 * YR ^ (4 / 5 : ℝ) * ((1 / (1 - 1 / 5 : ℝ)) * YR ^ ((1 - 1 / 5 : ℝ) / 4)) = (195 / 4 : ℝ) * YR := by
      have hY1' : YR ^ (4 / 5 : ℝ) * YR ^ ((1 - 1 / 5 : ℝ) / 4) = YR := by rw [← Real.rpow_add hY_pos]; norm_num
      calc 39 * YR ^ (4 / 5 : ℝ) * ((1 / (1 - 1 / 5 : ℝ)) * YR ^ ((1 - 1 / 5 : ℝ) / 4))
          = (39 * (1 / (1 - 1 / 5 : ℝ))) * (YR ^ (4 / 5 : ℝ) * YR ^ ((1 - 1 / 5 : ℝ) / 4)) := by ring
        _ = (195 / 4 : ℝ) * YR := by rw [hY1']; norm_num
    linarith
  have hS3 : (∑ a ∈ Finset.Icc 1 Amax, 12 * YR ^ (29 / 30 : ℝ) * (a : ℝ) ^ (-(13 / 15 : ℝ))) ≤ 100 * YR := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (sum_a_lt1_le Y hY (13 / 15 : ℝ) (by norm_num) (by norm_num))
      (by positivity : (0 : ℝ) ≤ 12 * YR ^ (29 / 30 : ℝ))
    have h2 : 12 * YR ^ (29 / 30 : ℝ) * ((1 / (1 - 13 / 15 : ℝ)) * YR ^ ((1 - 13 / 15 : ℝ) / 4)) = 90 * YR := by
      have hY1' : YR ^ (29 / 30 : ℝ) * YR ^ ((1 - 13 / 15 : ℝ) / 4) = YR := by rw [← Real.rpow_add hY_pos]; norm_num
      calc 12 * YR ^ (29 / 30 : ℝ) * ((1 / (1 - 13 / 15 : ℝ)) * YR ^ ((1 - 13 / 15 : ℝ) / 4))
          = (12 * (1 / (1 - 13 / 15 : ℝ))) * (YR ^ (29 / 30 : ℝ) * YR ^ ((1 - 13 / 15 : ℝ) / 4)) := by ring
        _ = 90 * YR := by rw [hY1']; norm_num
    linarith
  calc (∑ a ∈ Finset.Icc 1 Amax, ∑ ab ∈ AB1.filter (fun ab => ab.1 = a), _)
      ≤ ∑ a ∈ Finset.Icc 1 Amax, (306 * YR ^ (3 / 4 : ℝ) +
          39 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) +
          12 * YR ^ (29 / 30 : ℝ) * (a : ℝ) ^ (-(13 / 15 : ℝ))) := Finset.sum_le_sum hfib_b
    _ = (∑ _a ∈ Finset.Icc 1 Amax, 306 * YR ^ (3 / 4 : ℝ)) +
        (∑ a ∈ Finset.Icc 1 Amax, 39 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ))) +
        (∑ a ∈ Finset.Icc 1 Amax, 12 * YR ^ (29 / 30 : ℝ) * (a : ℝ) ^ (-(13 / 15 : ℝ))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 1000 * YR := by linarith

private lemma pos_bound_PartB2_fib (Y : ℕ) (hY : 1 ≤ Y) (a : ℕ) (ha1 : 1 ≤ a) (b : ℤ)
    (hk_gt : 6 * (a : ℝ) + 2 * (a : ℝ) ^ (1 / 3 : ℝ) * (Y : ℝ) ^ (1 / 6 : ℝ) < (b.natAbs : ℝ))
    (Fib : Finset (ℕ × ℤ × ℤ))
    (hFib : ∀ t ∈ Fib, (t.1, t.2.1) = (a, b) ∧ 1 ≤ t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 ∧
      ∃ d : ℤ, 0 < cubicDisc (t.1, t.2.1, t.2.2, d) ∧ cubicDisc (t.1, t.2.1, t.2.2, d) ≤ (Y : ℤ) ∧
        |hessQ (t.1, t.2.1, t.2.2, d)| ≤ hessP (t.1, t.2.1, t.2.2, d)) :
    (∑ t ∈ Fib,
      min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
        ((Y : ℝ) / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤
    (if (b.natAbs : ℝ) ≤ ((a : ℝ) * (Y : ℝ)) ^ (1 / 5 : ℝ) then
        168 * (Y : ℝ) * (b.natAbs : ℝ) ^ (-2 : ℝ)
      else
        24 * (Y : ℝ) * (b.natAbs : ℝ) ^ (-2 : ℝ) +
          288 * (a : ℝ) * (Y : ℝ) ^ 2 * (b.natAbs : ℝ) ^ (-7 : ℝ)) := by
  classical
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  set YR : ℝ := (Y : ℝ)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  set k : ℕ := b.natAbs
  have hk_gt_6a : 6 * (a : ℝ) < (k : ℝ) := by linarith [show 0 ≤ 2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ) by positivity]
  have hk_gt_2 : 2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ) < (k : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    linarith
  have hk6_gt : 64 * (a : ℝ) ^ 2 * YR ≤ (k : ℝ) ^ 6 := by
    have h1 := pow_le_pow_left₀ (by positivity) hk_gt_2.le 6
    have h2 : (2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) ^ 6 = 64 * (a : ℝ) ^ 2 * YR := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((a : ℝ) ^ (1 / 3 : ℝ)) 6,
        ← Real.rpow_mul ha_pos.le, ← Real.rpow_natCast (YR ^ (1 / 6 : ℝ)) 6,
        ← Real.rpow_mul hY_pos.le]; norm_num
    linarith
  set B : ℝ := (k : ℝ) + (3 / 2 : ℝ) * (a : ℝ)
  have hP_bounds : ∀ t ∈ Fib,
      ((k : ℝ) - (3 / 2 : ℝ) * (a : ℝ)) ^ 2 ≤ ((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ∧
      ((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ≤ B ^ 2 + 108 * (a : ℝ) ^ 2 * YR / (k : ℝ) ^ 4 ∧
      (k : ℝ) ^ 2 / 4 ≤ ((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ∧
      ((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
    rintro ⟨a1, b1, c1⟩ ht
    obtain ⟨htEq, hP1, df, hdpos, hdle, hQP⟩ := hFib (a1, b1, c1) ht
    rcases Prod.mk.inj htEq with ⟨rfl, rfl⟩
    dsimp only at hP1 hdpos hdle hQP ⊢
    set P : ℝ := ((b1 ^ 2 - 3 * (a1 : ℤ) * c1 : ℤ) : ℝ)
    have hP_pos : 0 < P := by dsimp only [P]; exact_mod_cast (by omega : (0 : ℤ) < b1 ^ 2 - 3 * (a1 : ℤ) * c1)
    have hsyz : 27 * (a1 : ℝ) ^ 2 * (cubicDisc (a1, b1, c1, df) : ℝ) +
        (2 * (b1 : ℝ) * P - 3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ)) ^ 2 = 4 * P ^ 3 := by
      have h := syzygy_identity (a1, b1, c1, df)
      have hR : ((27 * (a1 : ℤ) ^ 2 * cubicDisc (a1, b1, c1, df) +
          (2 * b1 * hessP (a1, b1, c1, df) - 3 * (a1 : ℤ) * hessQ (a1, b1, c1, df)) ^ 2 : ℤ) : ℝ) =
          ((4 * hessP (a1, b1, c1, df) ^ 3 : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at hR; exact hR
    have hQ_le : |(hessQ (a1, b1, c1, df) : ℝ)| ≤ P := by
      dsimp only [P]; rw [← Int.cast_abs]; exact_mod_cast hQP
    have hb_abs : |(b1 : ℝ)| = (k : ℝ) := (natAbs_cast_real b1).symm
    have hP_lo : ((k : ℝ) - (3 / 2 : ℝ) * (a1 : ℝ)) ^ 2 ≤ P := by
      have hdR : (0 : ℝ) < (cubicDisc (a1, b1, c1, df) : ℝ) := by exact_mod_cast hdpos
      have hu2 : |2 * (b1 : ℝ) * P - 3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ)| ^ 2 ≤ (2 * P ^ (3 / 2 : ℝ)) ^ 2 := by
        have hsq : (2 * P ^ (3 / 2 : ℝ)) ^ 2 = 4 * P ^ 3 := by
          rw [mul_pow, ← Real.rpow_natCast (P ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hP_pos.le]; norm_num
        rw [sq_abs, hsq]; nlinarith [sq_nonneg (a1 : ℝ)]
      have hu_le : |2 * (b1 : ℝ) * P - 3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ)| ≤ 2 * P ^ (3 / 2 : ℝ) := by
        nlinarith [abs_nonneg (2 * (b1 : ℝ) * P - 3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ)),
          Real.rpow_nonneg hP_pos.le (3 / 2 : ℝ)]
      have htri : 2 * (k : ℝ) * P ≤ 2 * P ^ (3 / 2 : ℝ) + 3 * (a1 : ℝ) * P := by
        have h1 := abs_add_le (2 * (b1 : ℝ) * P - 3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ))
          (3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ))
        rw [sub_add_cancel, abs_mul, abs_mul, abs_of_pos two_pos, hb_abs, abs_of_pos hP_pos] at h1
        have h2 : |3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ)| ≤ 3 * (a1 : ℝ) * P := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos ha_pos]
          exact mul_le_mul_of_nonneg_left hQ_le (by positivity)
        linarith
      have hP32 : P ^ (3 / 2 : ℝ) = P ^ (1 / 2 : ℝ) * P := by
        conv_rhs => rhs; rw [← Real.rpow_one P]
        rw [← Real.rpow_add hP_pos]; congr 1; norm_num
      rw [hP32] at htri
      have hsqP : (k : ℝ) - (3 / 2 : ℝ) * (a1 : ℝ) ≤ P ^ (1 / 2 : ℝ) := by nlinarith only [htri, hP_pos]
      have h1 := pow_le_pow_left₀ (by linarith only [hk_gt_6a]) hsqP 2
      have h2 : (P ^ (1 / 2 : ℝ)) ^ 2 = P := by
        rw [← Real.rpow_natCast (P ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hP_pos.le]; norm_num
      linarith only [h1, h2]
    have hP_k4 : (k : ℝ) ^ 2 / 4 ≤ P := by nlinarith only [hP_lo, hk_gt_6a, ha_pos]
    have hP_hi : P ≤ B ^ 2 + 108 * (a1 : ℝ) ^ 2 * YR / (k : ℝ) ^ 4 := by
      have hdR : (cubicDisc (a1, b1, c1, df) : ℝ) ≤ YR := by dsimp only [YR]; exact_mod_cast hdle
      have hu_abs : |2 * (b1 : ℝ) * P - 3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ)| ≤ 2 * B * P := by
        have h1 := abs_sub (2 * (b1 : ℝ) * P) (3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ))
        have h1a : |2 * (b1 : ℝ) * P| = 2 * (k : ℝ) * P := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos, hb_abs, abs_of_pos hP_pos]
        have h1b : |3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ)| ≤ 3 * (a1 : ℝ) * P := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos ha_pos]
          exact mul_le_mul_of_nonneg_left hQ_le (by positivity)
        dsimp only [B]; linarith only [h1, h1a, h1b]
      have hu_sq : (2 * (b1 : ℝ) * P - 3 * (a1 : ℝ) * (hessQ (a1, b1, c1, df) : ℝ)) ^ 2 ≤ (2 * B * P) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
      have h4P2 : 4 * P ^ 2 * (P - B ^ 2) ≤ 27 * (a1 : ℝ) ^ 2 * YR := by
        nlinarith only [hsyz, hu_sq, hdR, sq_nonneg (a1 : ℝ)]
      have hP2_ge : (k : ℝ) ^ 4 / 16 ≤ P ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hP_k4 2; linarith only [this]
      by_cases hPB : P ≤ B ^ 2
      · linarith only [hPB, show 0 ≤ 108 * (a1 : ℝ) ^ 2 * YR / (k : ℝ) ^ 4 by positivity]
      · push Not at hPB
        have hmul : ((k : ℝ) ^ 4 / 4) * (P - B ^ 2) ≤ 27 * (a1 : ℝ) ^ 2 * YR := by
          nlinarith only [h4P2, hP2_ge, hPB]
        have hdiv : P - B ^ 2 ≤ 108 * (a1 : ℝ) ^ 2 * YR / (k : ℝ) ^ 4 := by
          rw [le_div_iff₀ (by positivity)]; linarith only [hmul]
        linarith only [hdiv]
    have hP_4k2 : P ≤ 4 * (k : ℝ) ^ 2 := by
      have hB_le : B ≤ (5 / 4 : ℝ) * (k : ℝ) := by dsimp only [B]; linarith only [hk_gt_6a]
      have hB2 : B ^ 2 ≤ (25 / 16 : ℝ) * (k : ℝ) ^ 2 := by
        have hBnn : 0 ≤ B := by dsimp only [B]; positivity
        nlinarith only [hB_le, hBnn, hk_pos]
      have htail : 108 * (a1 : ℝ) ^ 2 * YR / (k : ℝ) ^ 4 ≤ 2 * (k : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hk6_gt, show (0 : ℝ) ≤ (a1 : ℝ) ^ 2 * YR by positivity]
      linarith only [hP_hi, hB2, htail, sq_nonneg (k : ℝ)]
    exact ⟨hP_lo, hP_hi, hP_k4, hP_4k2⟩
  have hFib_card : (Fib.card : ℝ) ≤ 3 * (k : ℝ) + 36 * (a : ℝ) * YR / (k : ℝ) ^ 4 := by
    let Sc := Fib.image fun t => t.2.2
    have hceq : Fib.card = Sc.card := by
      refine (Finset.card_image_of_injOn ?_).symm
      intro t1 ht1 t2 ht2 hcc
      have h1 := (hFib t1 ht1).1; have h2 := (hFib t2 ht2).1
      rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩
      simp only [Prod.mk.injEq] at h1 h2 hcc
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rw [hcc]
    rw [hceq]
    set LoP : ℝ := ((k : ℝ) - (3 / 2 : ℝ) * (a : ℝ)) ^ 2
    set HiP : ℝ := B ^ 2 + 108 * (a : ℝ) ^ 2 * YR / (k : ℝ) ^ 4
    have hLoHi : LoP ≤ HiP := by
      have h1 : LoP ≤ B ^ 2 := by dsimp only [LoP, B]; nlinarith
      linarith [show 0 ≤ 108 * (a : ℝ) ^ 2 * YR / (k : ℝ) ^ 4 by positivity]
    have hlin := card_int_linear_le (-(b ^ 2 : ℝ)) (3 * (a : ℝ)) (-HiP) (-LoP)
      (by linarith) (by linarith) Sc fun c hc => by
        rcases Finset.mem_image.mp hc with ⟨⟨a1, b1, c1⟩, ht, rfl⟩
        rcases Prod.mk.inj (hFib (a1, b1, c1) ht).1 with ⟨rfl, rfl⟩
        obtain ⟨hlo, hhi, _, _⟩ := hP_bounds (a1, b1, c1) ht
        dsimp only at hlo hhi ⊢
        have hcast : ((b1 ^ 2 - 3 * (a1 : ℤ) * c1 : ℤ) : ℝ) = (b1 ^ 2 : ℝ) - 3 * (a1 : ℝ) * (c1 : ℝ) := by push_cast; ring
        rw [hcast] at hlo hhi; constructor <;> linarith
    have hdiff : (-LoP - -HiP) / (3 * (a : ℝ)) = 2 * (k : ℝ) + 36 * (a : ℝ) * YR / (k : ℝ) ^ 4 := by
      dsimp only [LoP, HiP, B]
      have ha_ne : (a : ℝ) ≠ 0 := ha_pos.ne'; have hk4_ne : (k : ℝ) ^ 4 ≠ 0 := (pow_pos hk_pos 4).ne'
      field_simp [ha_ne, hk4_ne]; ring
    linarith
  have hpt2 : ∀ t ∈ Fib,
      min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
        (YR / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ))) ≤
      min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3) := by
    rintro ⟨a1, b1, c1⟩ ht
    rcases Prod.mk.inj (hFib (a1, b1, c1) ht).1 with ⟨rfl, rfl⟩
    obtain ⟨_, _, hk4, h4k2⟩ := hP_bounds (a1, b1, c1) ht
    dsimp only at hk4 h4k2 ⊢
    refine min_le_min (div_le_div_of_nonneg_right h4k2 ha_pos.le) ?_
    have h1 := Real.rpow_le_rpow (by positivity) hk4 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have h2 : ((k : ℝ) ^ 2 / 4) ^ (3 / 2 : ℝ) = (k : ℝ) ^ 3 / 8 := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hk_pos.le]
      have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
          ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h4]; norm_num
    rw [h2] at h1
    have hdiv := div_le_div_of_nonneg_left hY_pos.le (by positivity : (0 : ℝ) < (k : ℝ) ^ 3 / 8) h1
    have hrew : YR / ((k : ℝ) ^ 3 / 8) = 8 * YR / (k : ℝ) ^ 3 := by ring
    linarith
  have hsum_fib : (∑ t ∈ Fib, min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
        (YR / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤
      (3 * (k : ℝ) + 36 * (a : ℝ) * YR / (k : ℝ) ^ 4) *
        min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3) := by
    calc (∑ t ∈ Fib, min _ _)
        ≤ ∑ _t ∈ Fib, min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3) := Finset.sum_le_sum hpt2
      _ = (Fib.card : ℝ) * min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hFib_card (le_min (by positivity) (by positivity))
  have hk_neg2 : (k : ℝ) ^ (-2 : ℝ) = ((k : ℝ) ^ 2)⁻¹ := by rw [Real.rpow_neg hk_pos.le]; norm_num
  have hk_neg7 : (k : ℝ) ^ (-7 : ℝ) = ((k : ℝ) ^ 7)⁻¹ := by rw [Real.rpow_neg hk_pos.le]; norm_num
  have hne_k : (k : ℝ) ≠ 0 := hk_pos.ne'; have hne_a : (a : ℝ) ≠ 0 := ha_pos.ne'
  change (∑ t ∈ Fib, _) ≤ _
  split_ifs
  · have hpart1 : (3 * (k : ℝ)) * min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3) ≤ 24 * YR * (k : ℝ) ^ (-2 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_right (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3)) (by positivity : (0 : ℝ) ≤ 3 * (k : ℝ))
      have h2 : 3 * (k : ℝ) * (8 * YR / (k : ℝ) ^ 3) = 24 * YR * (k : ℝ) ^ (-2 : ℝ) := by rw [hk_neg2]; field_simp [hne_k]; ring
      linarith
    have hpart2 : (36 * (a : ℝ) * YR / (k : ℝ) ^ 4) * min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3) ≤ 144 * YR * (k : ℝ) ^ (-2 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_left (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3)) (by positivity : (0 : ℝ) ≤ 36 * (a : ℝ) * YR / (k : ℝ) ^ 4)
      have h2 : (36 * (a : ℝ) * YR / (k : ℝ) ^ 4) * (4 * (k : ℝ) ^ 2 / (a : ℝ)) = 144 * YR * (k : ℝ) ^ (-2 : ℝ) := by
        rw [hk_neg2]; field_simp [hne_k, hne_a]; ring
      linarith
    linarith
  · have hpart1 : (3 * (k : ℝ)) * min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3) ≤ 24 * YR * (k : ℝ) ^ (-2 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_right (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3)) (by positivity : (0 : ℝ) ≤ 3 * (k : ℝ))
      have h2 : 3 * (k : ℝ) * (8 * YR / (k : ℝ) ^ 3) = 24 * YR * (k : ℝ) ^ (-2 : ℝ) := by rw [hk_neg2]; field_simp [hne_k]; ring
      linarith
    have hpart2 : (36 * (a : ℝ) * YR / (k : ℝ) ^ 4) * min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3) ≤ 288 * (a : ℝ) * YR ^ 2 * (k : ℝ) ^ (-7 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_right (4 * (k : ℝ) ^ 2 / (a : ℝ)) (8 * YR / (k : ℝ) ^ 3)) (by positivity : (0 : ℝ) ≤ 36 * (a : ℝ) * YR / (k : ℝ) ^ 4)
      have h2 : (36 * (a : ℝ) * YR / (k : ℝ) ^ 4) * (8 * YR / (k : ℝ) ^ 3) = 288 * (a : ℝ) * YR ^ 2 * (k : ℝ) ^ (-7 : ℝ) := by
        rw [hk_neg7]; field_simp [hne_k]; ring
      linarith
    linarith

private lemma pos_bound_PartB2 (Y : ℕ) (hY : 1 ≤ Y) (T2 : Finset (ℕ × ℤ × ℤ))
    (hT2 : ∀ t ∈ T2, 1 ≤ t.1 ∧ t.1 ≤ Nat.floor ((Y : ℝ) ^ (1 / 4 : ℝ)) ∧
      t.2.1.natAbs ≤ Nat.floor (3 * (Y : ℝ) ^ (1 / 4 : ℝ)) ∧
      1 ≤ t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 ∧
      ¬ ((t.2.1.natAbs : ℝ) ≤ 6 * (t.1 : ℝ) + 2 * (t.1 : ℝ) ^ (1 / 3 : ℝ) * (Y : ℝ) ^ (1 / 6 : ℝ)) ∧
      ∃ d : ℤ, 0 < cubicDisc (t.1, t.2.1, t.2.2, d) ∧ cubicDisc (t.1, t.2.1, t.2.2, d) ≤ (Y : ℤ) ∧
        |hessQ (t.1, t.2.1, t.2.2, d)| ≤ hessP (t.1, t.2.1, t.2.2, d)) :
    (∑ t ∈ T2, min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
      ((Y : ℝ) / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤ 1800 * (Y : ℝ) := by
  classical
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  set YR : ℝ := (Y : ℝ)
  set Amax : ℕ := Nat.floor (YR ^ (1 / 4 : ℝ))
  set Bmax : ℕ := Nat.floor (3 * YR ^ (1 / 4 : ℝ))
  let AB2 : Finset (ℕ × ℤ) := (Finset.Icc 1 Amax ×ˢ Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)).filter
    fun ab => ¬ ((ab.2.natAbs : ℝ) ≤ 6 * (ab.1 : ℝ) + 2 * (ab.1 : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ))
  have hmaps2 : ∀ t ∈ T2, (t.1, t.2.1) ∈ AB2 := fun t ht => by
    obtain ⟨h1, h2, h3, _, h5, _⟩ := hT2 t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, h5⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : ℕ × ℤ × ℤ => (t.1, t.2.1)) hmaps2]
  have hfib2 : ∀ ab ∈ AB2,
      (∑ t ∈ T2.filter (fun t => (t.1, t.2.1) = ab),
        min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
          (YR / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ)))) ≤
      (if (ab.2.natAbs : ℝ) ≤ ((ab.1 : ℝ) * YR) ^ (1 / 5 : ℝ) then
          168 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ)
        else
          24 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ) +
            288 * (ab.1 : ℝ) * YR ^ 2 * (ab.2.natAbs : ℝ) ^ (-7 : ℝ)) := by
    rintro ⟨a, b⟩ hab; dsimp only
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1).1
    have hk_gt : 6 * (a : ℝ) + 2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ) < (b.natAbs : ℝ) :=
      lt_of_not_ge (Finset.mem_filter.mp hab).2
    exact pos_bound_PartB2_fib Y hY a ha1 b hk_gt (T2.filter fun t => (t.1, t.2.1) = (a, b)) fun t ht => by
      obtain ⟨htT2, htEq⟩ := Finset.mem_filter.mp ht
      obtain ⟨_, _, _, hP1, _, hd⟩ := hT2 t htT2
      exact ⟨htEq, hP1, hd⟩
  refine (Finset.sum_le_sum hfib2).trans ?_
  have hmaps_a : ∀ ab ∈ AB2, ab.1 ∈ Finset.Icc 1 Amax := fun ab hab =>
    (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) hmaps_a]
  have hfib_a : ∀ a ∈ Finset.Icc 1 Amax,
      (∑ ab ∈ AB2.filter (fun ab => ab.1 = a),
        (if (ab.2.natAbs : ℝ) ≤ ((ab.1 : ℝ) * YR) ^ (1 / 5 : ℝ) then
            168 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ)
          else
            24 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ) +
              288 * (ab.1 : ℝ) * YR ^ 2 * (ab.2.natAbs : ℝ) ^ (-7 : ℝ))) ≤
      336 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) +
        672 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    set K0 : ℕ := max 1 (Nat.ceil (2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)))
    set K1 : ℕ := max 1 (Nat.ceil (((a : ℝ) * YR) ^ (1 / 5 : ℝ)))
    let Fa := AB2.filter fun ab => ab.1 = a
    have hsplit_pt : ∀ ab ∈ Fa,
        (if (ab.2.natAbs : ℝ) ≤ ((ab.1 : ℝ) * YR) ^ (1 / 5 : ℝ) then
            168 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ)
          else
            24 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ) +
              288 * (ab.1 : ℝ) * YR ^ 2 * (ab.2.natAbs : ℝ) ^ (-7 : ℝ)) ≤
        168 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ) +
          (if ¬ ((ab.2.natAbs : ℝ) ≤ ((a : ℝ) * YR) ^ (1 / 5 : ℝ)) then
            288 * (a : ℝ) * YR ^ 2 * (ab.2.natAbs : ℝ) ^ (-7 : ℝ) else 0) := by
      intro ab hab; rw [(Finset.mem_filter.mp hab).2]
      split_ifs; · linarith
      · linarith [show 0 ≤ YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ) by positivity]
    have hfold : ∀ (M : ℕ) (Ssub : Finset (ℕ × ℤ)) (g : ℕ → ℝ),
        (∀ k, 0 ≤ g k) → (∀ ab ∈ Ssub, ab ∈ Fa ∧ M ≤ ab.2.natAbs) →
        (∑ ab ∈ Ssub, g ab.2.natAbs) ≤ 2 * ∑ k ∈ Finset.Icc M Bmax, g k := by
      intro M Ssub g hg hSsub
      have hmaps_k : ∀ ab ∈ Ssub, ab.2.natAbs ∈ Finset.Icc M Bmax := by
        intro ab hab; obtain ⟨hFa, hM⟩ := hSsub ab hab
        have hbI := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hFa).1).1).2
        have := Finset.mem_Icc.mp hbI; exact Finset.mem_Icc.mpr ⟨hM, by omega⟩
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun ab : ℕ × ℤ => ab.2.natAbs) hmaps_k, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hconst : (∑ ab ∈ Ssub.filter (fun ab => ab.2.natAbs = k), g ab.2.natAbs) =
          ((Ssub.filter (fun ab => ab.2.natAbs = k)).card : ℝ) * g k := by
        calc (∑ ab ∈ Ssub.filter (fun ab => ab.2.natAbs = k), g ab.2.natAbs)
            = ∑ _ab ∈ Ssub.filter (fun ab => ab.2.natAbs = k), g k :=
              Finset.sum_congr rfl fun ab hab => by rw [(Finset.mem_filter.mp hab).2]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]; refine mul_le_mul_of_nonneg_right ?_ (hg k)
      have hsub2 : Ssub.filter (fun ab => ab.2.natAbs = k) ⊆ {(a, (k : ℤ)), (a, -(k : ℤ))} := by
        rintro ⟨a1, b1⟩ hmem; obtain ⟨hS, hkEq⟩ := Finset.mem_filter.mp hmem
        have haEq : a1 = a := (Finset.mem_filter.mp (hSsub (a1, b1) hS).1).2; subst haEq
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
        rcases Int.natAbs_eq b1 with hpos | hneg
        · left; omega
        · right; omega
      have hcard2 : (Ssub.filter (fun ab => ab.2.natAbs = k)).card ≤ 2 :=
        (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by simp))
      exact_mod_cast hcard2
    have hPart1 : (∑ ab ∈ Fa, 168 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ)) ≤
        336 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have hK0_mem : ∀ ab ∈ Fa, ab ∈ Fa ∧ K0 ≤ ab.2.natAbs := by
        intro ab hab; refine ⟨hab, ?_⟩
        have hgt := lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).2
        rw [(Finset.mem_filter.mp hab).2] at hgt
        have h1 : 2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ) ≤ (ab.2.natAbs : ℝ) := by linarith
        have h3 : 1 ≤ ab.2.natAbs := by
          have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
          have : (0 : ℝ) < (ab.2.natAbs : ℝ) := by linarith [show 0 ≤ 2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ) by positivity]
          exact_mod_cast this
        exact max_le h3 (Nat.ceil_le.mpr h1)
      have h1 := hfold K0 Fa (fun k => 168 * YR * (k : ℝ) ^ (-2 : ℝ)) (fun _ => by positivity) hK0_mem
      have h2 := sum_rpow_neg_tail_le 2 (by norm_num) K0 Bmax (le_max_left _ _)
      have hK0_ge : 2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ) ≤ (K0 : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have hK0_inv : (K0 : ℝ) ^ (1 - 2 : ℝ) ≤ (2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) ^ (-1 : ℝ) := by
        norm_num; rw [Real.rpow_neg_one, Real.rpow_neg_one]; exact inv_anti₀ (by positivity) hK0_ge
      have hcomb : 2 * (168 * YR * (2 * (2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) ^ (-1 : ℝ))) =
          336 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg_one, mul_inv, mul_inv, ← Real.rpow_neg ha_pos.le, ← Real.rpow_neg hY_pos.le]
        have hY56 : YR * YR ^ (-(1 / 6 : ℝ)) = YR ^ (5 / 6 : ℝ) := by
          nth_rw 1 [← Real.rpow_one YR]; rw [← Real.rpow_add hY_pos]; congr 1; norm_num
        calc 2 * (168 * YR * (2 * ((2 : ℝ)⁻¹ * (a : ℝ) ^ (-(1 / 3 : ℝ)) * YR ^ (-(1 / 6 : ℝ)))))
            = 336 * (YR * YR ^ (-(1 / 6 : ℝ))) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
          _ = 336 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [hY56]
      have h21 : (2 / (2 - 1 : ℝ)) = 2 := by norm_num
      rw [h21] at h2
      calc (∑ ab ∈ Fa, 168 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ))
          ≤ 2 * ∑ k ∈ Finset.Icc K0 Bmax, 168 * YR * (k : ℝ) ^ (-2 : ℝ) := h1
        _ = 2 * (168 * YR * ∑ k ∈ Finset.Icc K0 Bmax, (k : ℝ) ^ (-2 : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ 2 * (168 * YR * (2 * (K0 : ℝ) ^ (1 - 2 : ℝ))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by norm_num)
        _ ≤ 2 * (168 * YR * (2 * (2 * (a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)) ^ (-1 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK0_inv (by norm_num)) (by positivity)) (by norm_num)
        _ = 336 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := hcomb
    have hPart2 : (∑ ab ∈ Fa,
        (if ¬ ((ab.2.natAbs : ℝ) ≤ ((a : ℝ) * YR) ^ (1 / 5 : ℝ)) then
          288 * (a : ℝ) * YR ^ 2 * (ab.2.natAbs : ℝ) ^ (-7 : ℝ) else 0)) ≤
        672 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
      rw [← Finset.sum_filter]
      let Fa2 := Fa.filter fun ab => ¬ ((ab.2.natAbs : ℝ) ≤ ((a : ℝ) * YR) ^ (1 / 5 : ℝ))
      have hK1_mem : ∀ ab ∈ Fa2, ab ∈ Fa ∧ K1 ≤ ab.2.natAbs := by
        intro ab hab; obtain ⟨hFa, hgt⟩ := Finset.mem_filter.mp hab
        have hgt' := lt_of_not_ge hgt
        refine ⟨hFa, max_le ?_ (Nat.ceil_le.mpr hgt'.le)⟩
        have h1 : (1 : ℝ) ≤ ((a : ℝ) * YR) ^ (1 / 5 : ℝ) := by
          have : (1 : ℝ) ≤ (a : ℝ) * YR := by
            have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
            have hY1R : (1 : ℝ) ≤ YR := by dsimp only [YR]; exact_mod_cast hY
            nlinarith
          exact Real.one_le_rpow this (by norm_num)
        exact_mod_cast (by linarith : (0 : ℝ) < (ab.2.natAbs : ℝ))
      have h1 := hfold K1 Fa2 (fun k => 288 * (a : ℝ) * YR ^ 2 * (k : ℝ) ^ (-7 : ℝ)) (fun _ => by positivity) hK1_mem
      have h2 := sum_rpow_neg_tail_le 7 (by norm_num) K1 Bmax (le_max_left _ _)
      have hK1_ge : ((a : ℝ) * YR) ^ (1 / 5 : ℝ) ≤ (K1 : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have hK1_pow : (K1 : ℝ) ^ (1 - 7 : ℝ) ≤ ((a : ℝ) * YR) ^ (-(6 / 5 : ℝ)) := by
        have h3 := Real.rpow_le_rpow_of_nonpos (by positivity) hK1_ge (by norm_num : (-6 : ℝ) ≤ 0)
        rw [← Real.rpow_mul (by positivity)] at h3
        have h17 : (1 : ℝ) - 7 = -6 := by norm_num
        have h56 : (1 / 5 : ℝ) * -6 = -(6 / 5 : ℝ) := by norm_num
        rw [h17]; rwa [h56] at h3
      have hcomb : 2 * (288 * (a : ℝ) * YR ^ 2 * ((7 / (7 - 1 : ℝ)) * ((a : ℝ) * YR) ^ (-(6 / 5 : ℝ)))) =
          672 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
        rw [Real.mul_rpow ha_pos.le hY_pos.le]
        have ha15 : (a : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) = (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
          nth_rw 1 [← Real.rpow_one (a : ℝ)]; rw [← Real.rpow_add ha_pos]; congr 1; norm_num
        have hY45 : YR ^ 2 * YR ^ (-(6 / 5 : ℝ)) = YR ^ (4 / 5 : ℝ) := by
          rw [← Real.rpow_natCast YR 2, ← Real.rpow_add hY_pos]; congr 1; norm_num
        calc 2 * (288 * (a : ℝ) * YR ^ 2 * ((7 / (7 - 1 : ℝ)) * ((a : ℝ) ^ (-(6 / 5 : ℝ)) * YR ^ (-(6 / 5 : ℝ)))))
            = (2 * 288 * (7 / (7 - 1 : ℝ))) * (YR ^ 2 * YR ^ (-(6 / 5 : ℝ))) * ((a : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ))) := by ring
          _ = 672 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [hY45, ha15]; norm_num
      calc (∑ ab ∈ Fa2, 288 * (a : ℝ) * YR ^ 2 * (ab.2.natAbs : ℝ) ^ (-7 : ℝ))
          ≤ 2 * ∑ k ∈ Finset.Icc K1 Bmax, 288 * (a : ℝ) * YR ^ 2 * (k : ℝ) ^ (-7 : ℝ) := h1
        _ = 2 * (288 * (a : ℝ) * YR ^ 2 * ∑ k ∈ Finset.Icc K1 Bmax, (k : ℝ) ^ (-7 : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ 2 * (288 * (a : ℝ) * YR ^ 2 * ((7 / (7 - 1 : ℝ)) * (K1 : ℝ) ^ (1 - 7 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by norm_num)
        _ ≤ 2 * (288 * (a : ℝ) * YR ^ 2 * ((7 / (7 - 1 : ℝ)) * ((a : ℝ) * YR) ^ (-(6 / 5 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK1_pow (by norm_num)) (by positivity)) (by norm_num)
        _ = 672 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := hcomb
    calc (∑ ab ∈ Fa, _)
        ≤ ∑ ab ∈ Fa, (168 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ) +
            (if ¬ ((ab.2.natAbs : ℝ) ≤ ((a : ℝ) * YR) ^ (1 / 5 : ℝ)) then
              288 * (a : ℝ) * YR ^ 2 * (ab.2.natAbs : ℝ) ^ (-7 : ℝ) else 0)) := Finset.sum_le_sum hsplit_pt
      _ = (∑ ab ∈ Fa, 168 * YR * (ab.2.natAbs : ℝ) ^ (-2 : ℝ)) +
          (∑ ab ∈ Fa, if ¬ ((ab.2.natAbs : ℝ) ≤ ((a : ℝ) * YR) ^ (1 / 5 : ℝ)) then
            288 * (a : ℝ) * YR ^ 2 * (ab.2.natAbs : ℝ) ^ (-7 : ℝ) else 0) := Finset.sum_add_distrib
      _ ≤ _ := by linarith
  have hS1 : (∑ a ∈ Finset.Icc 1 Amax, 336 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ))) ≤ 600 * YR := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (sum_a_lt1_le Y hY (1 / 3 : ℝ) (by norm_num) (by norm_num))
      (by positivity : (0 : ℝ) ≤ 336 * YR ^ (5 / 6 : ℝ))
    have h2 : 336 * YR ^ (5 / 6 : ℝ) * ((1 / (1 - 1 / 3 : ℝ)) * YR ^ ((1 - 1 / 3 : ℝ) / 4)) = 504 * YR := by
      have hY1' : YR ^ (5 / 6 : ℝ) * YR ^ ((1 - 1 / 3 : ℝ) / 4) = YR := by rw [← Real.rpow_add hY_pos]; norm_num
      calc 336 * YR ^ (5 / 6 : ℝ) * ((1 / (1 - 1 / 3 : ℝ)) * YR ^ ((1 - 1 / 3 : ℝ) / 4))
          = (336 * (1 / (1 - 1 / 3 : ℝ))) * (YR ^ (5 / 6 : ℝ) * YR ^ ((1 - 1 / 3 : ℝ) / 4)) := by ring
        _ = 504 * YR := by rw [hY1']; norm_num
    linarith
  have hS2 : (∑ a ∈ Finset.Icc 1 Amax, 672 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ))) ≤ 900 * YR := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (sum_a_lt1_le Y hY (1 / 5 : ℝ) (by norm_num) (by norm_num))
      (by positivity : (0 : ℝ) ≤ 672 * YR ^ (4 / 5 : ℝ))
    have h2 : 672 * YR ^ (4 / 5 : ℝ) * ((1 / (1 - 1 / 5 : ℝ)) * YR ^ ((1 - 1 / 5 : ℝ) / 4)) = 840 * YR := by
      have hY1' : YR ^ (4 / 5 : ℝ) * YR ^ ((1 - 1 / 5 : ℝ) / 4) = YR := by rw [← Real.rpow_add hY_pos]; norm_num
      calc 672 * YR ^ (4 / 5 : ℝ) * ((1 / (1 - 1 / 5 : ℝ)) * YR ^ ((1 - 1 / 5 : ℝ) / 4))
          = (672 * (1 / (1 - 1 / 5 : ℝ))) * (YR ^ (4 / 5 : ℝ) * YR ^ ((1 - 1 / 5 : ℝ) / 4)) := by ring
        _ = 840 * YR := by rw [hY1']; norm_num
    linarith
  calc (∑ a ∈ Finset.Icc 1 Amax, ∑ ab ∈ AB2.filter (fun ab => ab.1 = a), _)
      ≤ ∑ a ∈ Finset.Icc 1 Amax, (336 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) +
          672 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ))) := Finset.sum_le_sum hfib_a
    _ = (∑ a ∈ Finset.Icc 1 Amax, 336 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ))) +
        (∑ a ∈ Finset.Icc 1 Amax, 672 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ))) := Finset.sum_add_distrib
    _ ≤ 1800 * YR := by linarith

theorem main_H2 : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2.H2 := by
  classical
  refine ⟨3000, fun Y hY => ?_⟩
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  set YR : ℝ := (Y : ℝ)
  set Amax : ℕ := Nat.floor (YR ^ (1 / 4 : ℝ))
  set Bmax : ℕ := Nat.floor (3 * YR ^ (1 / 4 : ℝ))
  set Cbound : ℤ := (Y : ℤ) + (Bmax : ℤ) ^ 2 + 1
  set Dbound : ℤ := (Bmax : ℤ) * Cbound + (Y : ℤ) + 1
  let box : Finset (ℤ × ℤ × ℤ × ℤ) :=
    ((Finset.Icc (1 : ℤ) (Amax : ℤ) ×ˢ Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)) ×ˢ
      (Finset.Icc (-Cbound) Cbound ×ˢ Finset.Icc (-Dbound) Dbound)).map
      ⟨fun x => (x.1.1, x.1.2, x.2.1, x.2.2), fun x y h => by
        rcases x with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩; rcases y with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl⟩
  let Red : Finset (ℤ × ℤ × ℤ × ℤ) := box.filter fun f =>
    1 ≤ f.1 ∧ 0 < cubicDisc f ∧ cubicDisc f ≤ (Y : ℤ) ∧ |hessQ f| ≤ hessP f ∧ hessP f ≤ hessR f
  have hred_mem : ∀ f : ℤ × ℤ × ℤ × ℤ, 1 ≤ f.1 → 0 < cubicDisc f → cubicDisc f ≤ (Y : ℤ) →
      |hessQ f| ≤ hessP f → hessP f ≤ hessR f → f ∈ Red := by
    rintro ⟨a, b, c, d⟩ ha hdpos hdle hQP hPR
    dsimp only at ha
    set P : ℤ := hessP (a, b, c, d); set Q : ℤ := hessQ (a, b, c, d)
    set R : ℤ := hessR (a, b, c, d); set D : ℤ := cubicDisc (a, b, c, d)
    have h4PR : 4 * P * R - Q ^ 2 = 3 * D := hess_disc_identity (a, b, c, d)
    have hP_nn : 0 ≤ P := (abs_nonneg Q).trans hQP
    have hQ2 : Q ^ 2 ≤ P ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hP_nn] using hQP)
    have h3P2 : 3 * P ^ 2 ≤ 3 * D := by nlinarith
    have hP_pos : 1 ≤ P := by
      by_contra h0; have hP0 : P = 0 := by omega
      have hQ0 : Q = 0 := abs_nonpos_iff.mp (by simpa [hP0] using hQP)
      rw [hP0, hQ0] at h4PR; omega
    have hP2_le : P ^ 2 ≤ (Y : ℤ) := by nlinarith
    have hP_le_sqrt : (P : ℝ) ≤ YR ^ (1 / 2 : ℝ) := by
      have h1 : (P : ℝ) ^ (2 : ℕ) ≤ (Y : ℝ) := by exact_mod_cast hP2_le
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
    have hsyz : 27 * a ^ 2 * D + (2 * b * P - 3 * a * Q) ^ 2 = 4 * P ^ 3 := syzygy_identity (a, b, c, d)
    have h27a2 : 27 * a ^ 2 ≤ 4 * P := by
      have h1 : 27 * a ^ 2 * P ^ 2 ≤ 27 * a ^ 2 * D := by nlinarith
      have h2 : 27 * a ^ 2 * P ^ 2 ≤ 4 * P ^ 3 := by nlinarith [sq_nonneg (2 * b * P - 3 * a * Q)]
      nlinarith
    have ha4 : a ^ 4 ≤ (Y : ℤ) := by nlinarith
    have ha_le : a ≤ (Amax : ℤ) := by
      have ha_r : (a : ℝ) ≤ YR ^ (1 / 4 : ℝ) := by
        have h1 : (a : ℝ) ^ (4 : ℕ) ≤ (Y : ℝ) := by exact_mod_cast ha4
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
      have ha_nat : a.toNat ≤ Amax := Nat.le_floor (by rw [toNat_cast_real (by omega)]; exact ha_r)
      omega
    have hb_le : |(b : ℝ)| ≤ 3 * YR ^ (1 / 4 : ℝ) := by
      have hP_posR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
      have hu2 : |2 * (b : ℝ) * (P : ℝ) - 3 * (a : ℝ) * (Q : ℝ)| ^ 2 ≤ (2 * (P : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
        have h1 : ((2 * b * P - 3 * a * Q : ℤ) : ℝ) ^ 2 ≤ 4 * (P : ℝ) ^ 3 := by
          have : (2 * b * P - 3 * a * Q) ^ 2 ≤ 4 * P ^ 3 := by nlinarith
          exact_mod_cast this
        have h2 : (2 * (P : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 4 * (P : ℝ) ^ 3 := by
          rw [mul_pow, ← Real.rpow_natCast ((P : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hP_posR.le]; norm_num
        rw [sq_abs]; push_cast at h1; linarith
      have hu_abs : |2 * (b : ℝ) * (P : ℝ) - 3 * (a : ℝ) * (Q : ℝ)| ≤ 2 * (P : ℝ) ^ (3 / 2 : ℝ) := by
        nlinarith [abs_nonneg (2 * (b : ℝ) * (P : ℝ) - 3 * (a : ℝ) * (Q : ℝ)), Real.rpow_nonneg hP_posR.le (3 / 2 : ℝ)]
      have htri : 2 * |(b : ℝ)| * (P : ℝ) ≤ 2 * (P : ℝ) ^ (3 / 2 : ℝ) + 3 * (a : ℝ) * (P : ℝ) := by
        have h1 := abs_add_le (2 * (b : ℝ) * (P : ℝ) - 3 * (a : ℝ) * (Q : ℝ)) (3 * (a : ℝ) * (Q : ℝ))
        rw [sub_add_cancel, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hP_posR] at h1
        have hQR : |(Q : ℝ)| ≤ (P : ℝ) := by exact_mod_cast hQP
        have h2 : |3 * (a : ℝ) * (Q : ℝ)| ≤ 3 * (a : ℝ) * (P : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by exact_mod_cast (by omega : 0 < a))]
          exact mul_le_mul_of_nonneg_left hQR (by positivity)
        linarith
      have hP32 : (P : ℝ) ^ (3 / 2 : ℝ) = (P : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) := by
        conv_rhs => rhs; rw [← Real.rpow_one (P : ℝ)]
        rw [← Real.rpow_add hP_posR]; congr 1; norm_num
      rw [hP32] at htri
      have hb_P : |(b : ℝ)| ≤ (P : ℝ) ^ (1 / 2 : ℝ) + (3 / 2 : ℝ) * (a : ℝ) := by nlinarith only [htri, hP_posR]
      have hP12 : (P : ℝ) ^ (1 / 2 : ℝ) ≤ YR ^ (1 / 4 : ℝ) := by
        have h1 := Real.rpow_le_rpow hP_posR.le hP_le_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_mul hY_pos.le] at h1; norm_num at h1; exact h1
      have ha_r : (a : ℝ) ≤ YR ^ (1 / 4 : ℝ) := (by exact_mod_cast ha_le : (a : ℝ) ≤ (Amax : ℝ)).trans (Nat.floor_le (by positivity))
      linarith only [hb_P, hP12, ha_r, Real.rpow_nonneg hY_pos.le (1 / 4 : ℝ)]
    have hb_nat : b.natAbs ≤ Bmax := Nat.le_floor (by rw [natAbs_cast_real]; exact hb_le)
    have hb_abs_int : |b| ≤ (Bmax : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hb_nat
    have hb_Icc : -(Bmax : ℤ) ≤ b ∧ b ≤ (Bmax : ℤ) := abs_le.mp hb_abs_int
    have hc_bound : -Cbound ≤ c ∧ c ≤ Cbound := by
      have h3ac : 3 * a * c = b ^ 2 - P := by dsimp only [P, hessP]; ring
      have hb2 : b ^ 2 ≤ (Bmax : ℤ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg b) hb_abs_int 2
      have hP_leY : P ≤ (Y : ℤ) := by nlinarith only [hP_pos, hP2_le]
      have hlow : -((Y : ℤ)) ≤ 3 * a * c := by nlinarith only [h3ac, hP_leY, sq_nonneg b]
      have hhi : 3 * a * c ≤ (Bmax : ℤ) ^ 2 := by linarith only [h3ac, hb2, hP_pos]
      have hY0 : (0 : ℤ) ≤ (Y : ℤ) := by omega
      have hB0 : (0 : ℤ) ≤ (Bmax : ℤ) ^ 2 := sq_nonneg _
      constructor
      · dsimp only [Cbound]; nlinarith only [ha, hlow, hY0, hB0]
      · dsimp only [Cbound]; nlinarith only [ha, hhi, hY0, hB0]
    have hd_bound : -Dbound ≤ d ∧ d ≤ Dbound := by
      have h9ad : 9 * a * d = b * c - Q := by dsimp only [Q, hessQ]; ring
      have hP_leY : P ≤ (Y : ℤ) := by nlinarith only [hP_pos, hP2_le]
      have hQ_leY : |Q| ≤ (Y : ℤ) := hQP.trans hP_leY
      have hbc : |b * c| ≤ (Bmax : ℤ) * Cbound := by
        rw [abs_mul]; exact mul_le_mul hb_abs_int (abs_le.mpr hc_bound) (abs_nonneg c) (Nat.cast_nonneg Bmax)
      have h9abs : 9 * a * |d| ≤ (Bmax : ℤ) * Cbound + (Y : ℤ) := by
        have h1 : |9 * a * d| ≤ (Bmax : ℤ) * Cbound + (Y : ℤ) := by
          rw [h9ad]; linarith only [abs_sub (b * c) Q, hbc, hQ_leY]
        rwa [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 9), abs_of_pos (by omega : 0 < a)] at h1
      have hd1 : |d| ≤ Dbound := by dsimp only [Dbound]; nlinarith only [ha, h9abs, abs_nonneg d]
      exact abs_le.mp hd1
    refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨((a, b), (c, d)), ?_, rfl⟩, ha, hdpos, hdle, hQP, hPR⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, ha_le⟩,
      Finset.mem_Icc.mpr hb_Icc⟩, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hc_bound, Finset.mem_Icc.mpr hd_bound⟩⟩
  let Tpos : Set (Set (ℤ × ℤ × ℤ × ℤ)) :=
    {O : Set (ℤ × ℤ × ℤ × ℤ) |
      ∃ f : ℤ × ℤ × ℤ × ℤ, O = cubicOrbit f ∧
        cubicIrred f ∧ 0 < cubicDisc f ∧ cubicDisc f ≤ (Y : ℤ)}
  have hTsub : Tpos ⊆ cubicOrbit '' (Red : Set (ℤ × ℤ × ℤ × ℤ)) := by
    rintro O ⟨f, rfl, hirr, hdpos, hdle⟩
    obtain ⟨g, heq, ha, hgp, hgl, hQP, hPR⟩ := exists_reduced_pos Y f hirr hdpos hdle
    exact ⟨g, hred_mem g ha hgp hgl hQP hPR, (cubicOrbit_eq_of_equiv heq).symm⟩
  have hTfin : Tpos.Finite := (Red.finite_toSet.image _).subset hTsub
  refine ⟨hTfin, ?_⟩
  have hTcard_le : (Tpos.ncard : ℝ) ≤ (Red.card : ℝ) := by
    have h1 : Tpos.ncard ≤ (cubicOrbit '' (Red : Set (ℤ × ℤ × ℤ × ℤ))).ncard :=
      Set.ncard_le_ncard hTsub (Red.finite_toSet.image _)
    have h2 : (cubicOrbit '' (Red : Set (ℤ × ℤ × ℤ × ℤ))).ncard ≤ (Red : Set (ℤ × ℤ × ℤ × ℤ)).ncard :=
      Set.ncard_image_le Red.finite_toSet
    have h3 : (Red : Set (ℤ × ℤ × ℤ × ℤ)).ncard = Red.card := Set.ncard_coe_finset Red
    exact_mod_cast (h1.trans (h2.trans_eq h3))
  suffices hRed : (Red.card : ℝ) ≤ 3000 * YR from hTcard_le.trans hRed
  let ABC : Finset (ℕ × ℤ × ℤ) :=
    (Finset.Icc 1 Amax ×ˢ (Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ) ×ˢ Finset.Icc (-Cbound) Cbound)).filter
      fun t => 1 ≤ t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 ∧
        ((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ≤ YR ^ (1 / 2 : ℝ)
  have hmaps_abc : ∀ f ∈ Red, (f.1.toNat, f.2.1, f.2.2.1) ∈ ABC := by
    rintro ⟨a, b, c, d⟩ hf
    obtain ⟨hmem, ha, hdpos, hdle, hQP, hPR⟩ := Finset.mem_filter.mp hf
    rcases Finset.mem_map.mp hmem with ⟨⟨⟨a', b'⟩, ⟨c', d'⟩⟩, hbox, hEq⟩
    obtain ⟨habI, hcdI⟩ := Finset.mem_product.mp hbox
    obtain ⟨haI, hbI⟩ := Finset.mem_product.mp habI
    obtain ⟨hcI, _⟩ := Finset.mem_product.mp hcdI
    change (a', b', c', d') = (a, b, c, d) at hEq
    simp only [Prod.mk.injEq] at hEq
    rw [hEq.1] at haI
    rw [hEq.2.1] at hbI
    rw [hEq.2.2.1] at hcI
    have haI' : 1 ≤ a ∧ a ≤ (Amax : ℤ) := Finset.mem_Icc.mp haI
    dsimp only at ha
    set P : ℤ := b ^ 2 - 3 * a * c
    change |hessQ (a, b, c, d)| ≤ P at hQP
    change P ≤ hessR (a, b, c, d) at hPR
    have h4PR : 4 * P * hessR (a, b, c, d) - hessQ (a, b, c, d) ^ 2 = 3 * cubicDisc (a, b, c, d) := hess_disc_identity (a, b, c, d)
    have hP_nn : 0 ≤ P := (abs_nonneg _).trans hQP
    have hQ2 : hessQ (a, b, c, d) ^ 2 ≤ P ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hP_nn] using hQP)
    have hP_pos : 1 ≤ P := by
      by_contra h0; have hP0 : P = 0 := by omega
      have hQ0 : hessQ (a, b, c, d) = 0 := abs_nonpos_iff.mp (by simpa [hP0] using hQP)
      rw [hP0, hQ0] at h4PR; omega
    have hP2_le : P ^ 2 ≤ (Y : ℤ) := by nlinarith
    have hP_sqrt : (P : ℝ) ≤ YR ^ (1 / 2 : ℝ) := by
      have h1 : (P : ℝ) ^ (2 : ℕ) ≤ (Y : ℝ) := by exact_mod_cast hP2_le
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
    have ha_toNat : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (by omega)
    have ha_nat_ge : 1 ≤ a.toNat := by omega
    have ha_nat_le : a.toNat ≤ Amax := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha_nat_ge, ha_nat_le⟩,
      Finset.mem_product.mpr ⟨hbI, hcI⟩⟩, by dsimp only; rw [ha_toNat]; exact hP_pos,
      by dsimp only; rw [ha_toNat]; exact hP_sqrt⟩
  have hRed_eq : (Red.card : ℝ) = ∑ t ∈ ABC, ((Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := fun f : ℤ × ℤ × ℤ × ℤ => (f.1.toNat, f.2.1, f.2.2.1)) hmaps_abc
  rw [hRed_eq]
  let ABC_ne : Finset (ℕ × ℤ × ℤ) := ABC.filter fun t => (Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).Nonempty
  have hdrop_empty : (∑ t ∈ ABC, ((Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).card : ℝ)) =
      ∑ t ∈ ABC_ne, ((Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not ABC (fun t => (Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).Nonempty)]
    have hzero : (∑ t ∈ ABC.filter (fun t => ¬ (Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).Nonempty),
        ((Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).card : ℝ)) = 0 :=
      Finset.sum_eq_zero fun t ht => by simp [Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp ht).2]
    linarith
  rw [hdrop_empty]
  have hfib_le : ∀ t ∈ ABC_ne, ((Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).card : ℝ) ≤
      2 + min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
        (YR / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ))) := by
    rintro ⟨a, b, c⟩ ht
    obtain ⟨htbox, hP1, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_product.mp htbox).1).1
    let Fib := Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = (a, b, c)
    let Sd : Finset ℤ := Fib.image fun f => f.2.2.2
    have hcard_eq : Fib.card = Sd.card := by
      refine (Finset.card_image_of_injOn ?_).symm
      intro f1 hf1 f2 hf2 hd_eq
      have h1 := (Finset.mem_filter.mp hf1).2; have h2 := (Finset.mem_filter.mp hf2).2
      have ha1_pos : 1 ≤ f1.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf1).1).2.1
      have ha2_pos : 1 ≤ f2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf2).1).2.1
      rcases f1 with ⟨a1, b1, c1, d1⟩; rcases f2 with ⟨a2, b2, c2, d2⟩
      simp only [Prod.mk.injEq] at h1 h2 hd_eq
      have ha_eq : a1 = a2 := by omega
      rcases h1 with ⟨_, rfl, rfl⟩; rcases h2 with ⟨_, hbb, hcc⟩; rw [ha_eq, hbb, hcc, hd_eq]
    change (Fib.card : ℝ) ≤ _; rw [hcard_eq]
    refine card_d_pos_le Y hY a ha1 b c hP1 Sd fun d hd => ?_
    rcases Finset.mem_image.mp hd with ⟨⟨a1, b1, c1, d1⟩, hf, rfl⟩
    obtain ⟨hfRed, hfEq⟩ := Finset.mem_filter.mp hf
    obtain ⟨_, ha1p, hdpos, hdle, hQP, _⟩ := Finset.mem_filter.mp hfRed
    simp only [Prod.mk.injEq] at hfEq
    have ha_eq : a1 = (a : ℤ) := by omega
    rcases hfEq with ⟨_, rfl, rfl⟩; subst ha_eq; exact ⟨hdpos, hdle, hQP⟩
  have hsum_le : (∑ t ∈ ABC_ne, ((Red.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).card : ℝ)) ≤
      (∑ _t ∈ ABC_ne, (2 : ℝ)) +
      ∑ t ∈ ABC_ne, min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
        (YR / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ))) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hfib_le
  have hPartA : (∑ _t ∈ ABC_ne, (2 : ℝ)) ≤ 60 * YR := by
    have h1 : (∑ _t ∈ ABC_ne, (2 : ℝ)) ≤ 2 * (ABC.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have : (ABC_ne.card : ℝ) ≤ (ABC.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      linarith
    have h2 := pos_bound_PartA Y hY ABC fun t ht => by
      obtain ⟨htb, hP1, hPsq⟩ := Finset.mem_filter.mp ht
      have haI := Finset.mem_Icc.mp (Finset.mem_product.mp htb).1
      have hbI := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp htb).2).1
      exact ⟨haI.1, haI.2, by change t.2.1.natAbs ≤ Bmax; omega, hP1, hPsq⟩
    linarith
  let isCase1 : ℕ × ℤ × ℤ → Prop := fun t =>
    (t.2.1.natAbs : ℝ) ≤ 6 * (t.1 : ℝ) + 2 * (t.1 : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ)
  have hsplit_min := (Finset.sum_filter_add_sum_filter_not ABC_ne isCase1
    (fun t => min (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) / (t.1 : ℝ))
      (YR / (((t.2.1 ^ 2 - 3 * (t.1 : ℤ) * t.2.2 : ℤ) : ℝ) ^ (3 / 2 : ℝ))))).symm
  have hPartB1 := pos_bound_PartB1 Y hY (ABC_ne.filter isCase1) fun t ht => by
    obtain ⟨htne, hc1⟩ := Finset.mem_filter.mp ht
    obtain ⟨htb, hP1, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp htne).1
    have haI := Finset.mem_Icc.mp (Finset.mem_product.mp htb).1
    have hbI := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp htb).2).1
    exact ⟨haI.1, haI.2, by change t.2.1.natAbs ≤ Bmax; omega, hP1, hc1⟩
  have hPartB2 := pos_bound_PartB2 Y hY (ABC_ne.filter fun t => ¬ isCase1 t) fun t ht => by
    obtain ⟨htne, hc2⟩ := Finset.mem_filter.mp ht
    obtain ⟨htA, hne⟩ := Finset.mem_filter.mp htne
    obtain ⟨htb, hP1, _⟩ := Finset.mem_filter.mp htA
    have haI := Finset.mem_Icc.mp (Finset.mem_product.mp htb).1
    have hbI := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp htb).2).1
    obtain ⟨⟨af, bf, cf, df⟩, hf⟩ := hne
    obtain ⟨hfRed, hft⟩ := Finset.mem_filter.mp hf
    obtain ⟨_, haf, hdpos, hdle, hQP, _⟩ := Finset.mem_filter.mp hfRed
    rcases t with ⟨a1, b1, c1⟩
    simp only [Prod.mk.injEq] at hft
    have haf_eq : af = (a1 : ℤ) := by omega
    rcases hft with ⟨_, rfl, rfl⟩; subst haf_eq
    dsimp only at hbI
    exact ⟨haI.1, haI.2, by change bf.natAbs ≤ Bmax; omega, hP1, hc2, df, hdpos, hdle, hQP⟩
  dsimp only [YR] at hsum_le hPartA hsplit_min ⊢
  linarith

end OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2_H2

theorem omaChildProof1 : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2.H2 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2_H2.main_H2

end

section

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2_H3

open Finset

private def cubicEval (f : ℤ × ℤ × ℤ × ℤ) (x y : ℤ) : ℤ :=
  f.1 * x ^ 3 + f.2.1 * x ^ 2 * y + f.2.2.1 * x * y ^ 2 + f.2.2.2 * y ^ 3

private def cubicDisc (f : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  f.2.1 ^ 2 * f.2.2.1 ^ 2 - 4 * f.1 * f.2.2.1 ^ 3 - 4 * f.2.1 ^ 3 * f.2.2.2 -
    27 * f.1 ^ 2 * f.2.2.2 ^ 2 + 18 * f.1 * f.2.1 * f.2.2.1 * f.2.2.2

private def cubicAct (p q r s : ℤ) (f : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  ( f.1 * p ^ 3 + f.2.1 * p ^ 2 * r + f.2.2.1 * p * r ^ 2 + f.2.2.2 * r ^ 3,
    3 * f.1 * p ^ 2 * q + f.2.1 * (2 * p * q * r + p ^ 2 * s) +
      f.2.2.1 * (q * r ^ 2 + 2 * p * r * s) + 3 * f.2.2.2 * r ^ 2 * s,
    3 * f.1 * p * q ^ 2 + f.2.1 * (q ^ 2 * r + 2 * p * q * s) +
      f.2.2.1 * (2 * q * r * s + p * s ^ 2) + 3 * f.2.2.2 * r * s ^ 2,
    f.1 * q ^ 3 + f.2.1 * q ^ 2 * s + f.2.2.1 * q * s ^ 2 + f.2.2.2 * s ^ 3 )

private def cubicEquiv (f₁ f₂ : ℤ × ℤ × ℤ × ℤ) : Prop :=
  ∃ p q r s : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧ cubicAct p q r s f₁ = f₂

private def cubicOrbit (f : ℤ × ℤ × ℤ × ℤ) : Set (ℤ × ℤ × ℤ × ℤ) :=
  {g : ℤ × ℤ × ℤ × ℤ | cubicEquiv f g}

private def cubicIrred (f : ℤ × ℤ × ℤ × ℤ) : Prop :=
  ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → cubicEval f x y ≠ 0

private lemma natAbs_cast_real (b : ℤ) : (b.natAbs : ℝ) = |(b : ℝ)| := by
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]

private lemma toNat_cast_real {a : ℤ} (ha : 0 ≤ a) : (a.toNat : ℝ) = (a : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg ha

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma cubicAct_comp (p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : ℤ) (f : ℤ × ℤ × ℤ × ℤ) :
    cubicAct p₂ q₂ r₂ s₂ (cubicAct p₁ q₁ r₁ s₁ f) =
      cubicAct (p₁ * p₂ + q₁ * r₂) (p₁ * q₂ + q₁ * s₂)
               (r₁ * p₂ + s₁ * r₂) (r₁ * q₂ + s₁ * s₂) f := by
  rcases f with ⟨a, b, c, d⟩; simp only [cubicAct]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma cubicAct_id (f : ℤ × ℤ × ℤ × ℤ) : cubicAct 1 0 0 1 f = f := by
  rcases f with ⟨a, b, c, d⟩; simp only [cubicAct]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma cubicDisc_act (p q r s : ℤ) (f : ℤ × ℤ × ℤ × ℤ) :
    cubicDisc (cubicAct p q r s f) = (p * s - q * r) ^ 6 * cubicDisc f := by
  rcases f with ⟨a, b, c, d⟩; simp only [cubicDisc, cubicAct]; ring

private lemma cubicEval_act (p q r s : ℤ) (f : ℤ × ℤ × ℤ × ℤ) (x y : ℤ) :
    cubicEval (cubicAct p q r s f) x y = cubicEval f (p * x + q * y) (r * x + s * y) := by
  rcases f with ⟨a, b, c, d⟩; simp only [cubicEval, cubicAct]; ring

private lemma cubicEquiv_equivalence : Equivalence cubicEquiv where
  refl f := ⟨1, 0, 0, 1, Or.inl (by ring), cubicAct_id f⟩
  symm := by
    rintro f₁ f₂ ⟨p, q, r, s, hdet, rfl⟩
    rcases hdet with h1 | h1
    · refine ⟨s, -q, -r, p, Or.inl (by linarith), ?_⟩
      rw [cubicAct_comp]
      have e1 : p * s + q * -r = 1 := by linarith
      have e2 : p * -q + q * p = 0 := by ring
      have e3 : r * s + s * -r = 0 := by ring
      have e4 : r * -q + s * p = 1 := by linarith
      rw [e1, e2, e3, e4, cubicAct_id]
    · refine ⟨-s, q, r, -p, Or.inr (by linarith), ?_⟩
      rw [cubicAct_comp]
      have e1 : p * -s + q * r = 1 := by linarith
      have e2 : p * q + q * -p = 0 := by ring
      have e3 : r * -s + s * r = 0 := by ring
      have e4 : r * q + s * -p = 1 := by linarith
      rw [e1, e2, e3, e4, cubicAct_id]
  trans := by
    rintro f₁ f₂ f₃ ⟨p₁, q₁, r₁, s₁, hd₁, rfl⟩ ⟨p₂, q₂, r₂, s₂, hd₂, rfl⟩
    refine ⟨p₁ * p₂ + q₁ * r₂, p₁ * q₂ + q₁ * s₂, r₁ * p₂ + s₁ * r₂, r₁ * q₂ + s₁ * s₂, ?_,
      (cubicAct_comp p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ f₁).symm⟩
    have hmul : (p₁ * p₂ + q₁ * r₂) * (r₁ * q₂ + s₁ * s₂) -
        (p₁ * q₂ + q₁ * s₂) * (r₁ * p₂ + s₁ * r₂) =
        (p₁ * s₁ - q₁ * r₁) * (p₂ * s₂ - q₂ * r₂) := by ring
    rw [hmul]
    rcases hd₁ with h1 | h1 <;> rcases hd₂ with h2 | h2 <;> simp [h1, h2]

private lemma cubicOrbit_eq_of_equiv {f₁ f₂ : ℤ × ℤ × ℤ × ℤ} (h : cubicEquiv f₁ f₂) :
    cubicOrbit f₁ = cubicOrbit f₂ := by
  ext g
  exact ⟨fun h1 => cubicEquiv_equivalence.trans (cubicEquiv_equivalence.symm h) h1,
    fun h2 => cubicEquiv_equivalence.trans h h2⟩

private lemma syzygy_identity_raw (a b c d : ℤ) :
    27 * a ^ 2 * cubicDisc (a, b, c, d) + (2 * b ^ 3 - 9 * a * b * c + 27 * a ^ 2 * d) ^ 2 =
      4 * (b ^ 2 - 3 * a * c) ^ 3 := by
  simp only [cubicDisc]; ring

private lemma gauss_reduce_real_qf (A B C : ℝ) (hA : 0 < A) (hΔ : 0 < 4 * A * C - B ^ 2) :
    ∃ p q r s : ℤ, p * s - q * r = 1 ∧
      let A' := A * (p : ℝ) ^ 2 + B * (p : ℝ) * (r : ℝ) + C * (r : ℝ) ^ 2
      let B' := 2 * A * (p : ℝ) * (q : ℝ) + B * ((p : ℝ) * (s : ℝ) + (q : ℝ) * (r : ℝ)) +
        2 * C * (r : ℝ) * (s : ℝ)
      let C' := A * (q : ℝ) ^ 2 + B * (q : ℝ) * (s : ℝ) + C * (s : ℝ) ^ 2
      0 < A' ∧ |B'| ≤ A' ∧ A' ≤ C' := by
  set Q : ℤ × ℤ → ℝ := fun v => A * (v.1 : ℝ) ^ 2 + B * (v.1 : ℝ) * (v.2 : ℝ) + C * (v.2 : ℝ) ^ 2
  have hQ_pos : ∀ v : ℤ × ℤ, v ≠ (0, 0) → 0 < Q v := by
    rintro ⟨x, y⟩ hxy
    have h4 : 4 * A * Q (x, y) = (2 * A * (x : ℝ) + B * (y : ℝ)) ^ 2 + (4 * A * C - B ^ 2) * (y : ℝ) ^ 2 := by
      dsimp only [Q]; ring
    have hpos : 0 < 4 * A * Q (x, y) := by
      rw [h4]
      by_cases hy : y = 0
      · have hx : x ≠ 0 := fun h => hxy (Prod.ext h hy)
        have hxr : (x : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx
        have hsq : 0 < (2 * A * (x : ℝ)) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA.ne') hxr)
        simp only [hy, Int.cast_zero, mul_zero, add_zero, zero_pow two_ne_zero]
        exact hsq
      · have hyr : (y : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy
        have h2 : 0 < (4 * A * C - B ^ 2) * (y : ℝ) ^ 2 := mul_pos hΔ (sq_pos_of_ne_zero hyr)
        nlinarith [sq_nonneg (2 * A * (x : ℝ) + B * (y : ℝ))]
    nlinarith
  set Rmax : ℕ := Nat.ceil (2 * A / Real.sqrt (4 * A * C - B ^ 2)) + 1
  set Pmax : ℕ := Nat.ceil (1 + |B| * (Rmax : ℝ) / (2 * A)) + 1
  let box : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(Pmax : ℤ)) (Pmax : ℤ) ×ˢ Finset.Icc (-(Rmax : ℤ)) (Rmax : ℤ)).filter (fun v => v ≠ (0, 0))
  have h10 : ((1 : ℤ), (0 : ℤ)) ∈ box := by
    simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ne_eq, Prod.mk.injEq,
      one_ne_zero, and_true, not_false_eq_true]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  obtain ⟨⟨p, r⟩, hpr_mem, hpr_min⟩ := box.exists_min_image Q ⟨(1, 0), h10⟩
  have hpr_ne : (p, r) ≠ (0, 0) := (Finset.mem_filter.mp hpr_mem).2
  have hQ_le_A : Q (p, r) ≤ A := by
    have h1 := hpr_min (1, 0) h10
    have hQ10 : Q (1, 0) = A := by dsimp only [Q]; ring
    linarith
  have hglob : ∀ v : ℤ × ℤ, v ≠ (0, 0) → Q (p, r) ≤ Q v := by
    rintro ⟨x, y⟩ hxy
    by_cases hQxy : Q (x, y) ≤ A
    · have h4 : (2 * A * (x : ℝ) + B * (y : ℝ)) ^ 2 + (4 * A * C - B ^ 2) * (y : ℝ) ^ 2 ≤ 4 * A ^ 2 := by
        have hid : 4 * A * Q (x, y) = (2 * A * (x : ℝ) + B * (y : ℝ)) ^ 2 + (4 * A * C - B ^ 2) * (y : ℝ) ^ 2 := by
          dsimp only [Q]; ring
        nlinarith
      have hy_bound : |(y : ℝ)| ≤ (Rmax : ℝ) := by
        have hsq : (4 * A * C - B ^ 2) * (y : ℝ) ^ 2 ≤ (2 * A) ^ 2 := by
          nlinarith [sq_nonneg (2 * A * (x : ℝ) + B * (y : ℝ))]
        have hsq2 : (Real.sqrt (4 * A * C - B ^ 2) * |(y : ℝ)|) ^ 2 ≤ (2 * A) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hΔ.le, sq_abs]; exact hsq
        have hsqrt_pos : 0 < Real.sqrt (4 * A * C - B ^ 2) := Real.sqrt_pos.mpr hΔ
        have hle : Real.sqrt (4 * A * C - B ^ 2) * |(y : ℝ)| ≤ 2 * A := by
          nlinarith [mul_nonneg hsqrt_pos.le (abs_nonneg (y : ℝ))]
        have hdiv : |(y : ℝ)| ≤ 2 * A / Real.sqrt (4 * A * C - B ^ 2) := (le_div_iff₀' hsqrt_pos).mpr hle
        have hceil := Nat.le_ceil (2 * A / Real.sqrt (4 * A * C - B ^ 2))
        have hr : (Nat.ceil (2 * A / Real.sqrt (4 * A * C - B ^ 2)) : ℝ) ≤ (Rmax : ℝ) := by
          dsimp only [Rmax]; push_cast; linarith
        linarith
      have hx_bound : |(x : ℝ)| ≤ (Pmax : ℝ) := by
        have hsq : (2 * A * (x : ℝ) + B * (y : ℝ)) ^ 2 ≤ (2 * A) ^ 2 := by
          nlinarith [mul_nonneg hΔ.le (sq_nonneg (y : ℝ))]
        have habs : |2 * A * (x : ℝ) + B * (y : ℝ)| ≤ 2 * A := by
          rw [← sq_abs] at hsq; nlinarith [abs_nonneg (2 * A * (x : ℝ) + B * (y : ℝ))]
        have htri : (2 * A) * |(x : ℝ)| ≤ 2 * A + |B| * |(y : ℝ)| := by
          have h1 : |2 * A * (x : ℝ)| ≤ |2 * A * (x : ℝ) + B * (y : ℝ)| + |-(B * (y : ℝ))| := by
            have := abs_add_le (2 * A * (x : ℝ) + B * (y : ℝ)) (-(B * (y : ℝ)))
            simpa [add_neg_cancel_right] using this
          rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hA] at h1
          linarith
        have hBy : |B| * |(y : ℝ)| ≤ |B| * (Rmax : ℝ) := mul_le_mul_of_nonneg_left hy_bound (abs_nonneg B)
        have h2Ax : (2 * A) * |(x : ℝ)| ≤ (2 * A) * (1 + |B| * (Rmax : ℝ) / (2 * A)) := by
          have h2A_ne : (2 * A : ℝ) ≠ 0 := by linarith
          field_simp [h2A_ne]; linarith
        have hx1 : |(x : ℝ)| ≤ 1 + |B| * (Rmax : ℝ) / (2 * A) := by nlinarith
        have hceil := Nat.le_ceil (1 + |B| * (Rmax : ℝ) / (2 * A))
        have hp : (Nat.ceil (1 + |B| * (Rmax : ℝ) / (2 * A)) : ℝ) ≤ (Pmax : ℝ) := by
          dsimp only [Pmax]; push_cast; linarith
        linarith
      have hx_int : -(Pmax : ℤ) ≤ x ∧ x ≤ (Pmax : ℤ) := by
        obtain ⟨h1, h2⟩ := abs_le.mp hx_bound
        exact ⟨Int.cast_le (R := ℝ).mp (by push_cast; exact h1), Int.cast_le (R := ℝ).mp (by push_cast; exact h2)⟩
      have hy_int : -(Rmax : ℤ) ≤ y ∧ y ≤ (Rmax : ℤ) := by
        obtain ⟨h1, h2⟩ := abs_le.mp hy_bound
        exact ⟨Int.cast_le (R := ℝ).mp (by push_cast; exact h1), Int.cast_le (R := ℝ).mp (by push_cast; exact h2)⟩
      exact hpr_min (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hx_int, Finset.mem_Icc.mpr hy_int⟩, hxy⟩)
    · linarith
  have hgcd : Int.gcd p r = 1 := by
    set g : ℕ := Int.gcd p r
    have hg_pos : 0 < g := by
      rcases Nat.eq_zero_or_pos g with hg0 | hpos
      · exfalso; exact hpr_ne (Prod.ext (Int.gcd_eq_zero_iff.mp hg0).1 (Int.gcd_eq_zero_iff.mp hg0).2)
      · exact hpos
    by_contra hne1
    have hg2 : 2 ≤ g := by omega
    obtain ⟨p', hp'⟩ := Int.gcd_dvd_left p r
    obtain ⟨r', hr'⟩ := Int.gcd_dvd_right p r
    have hpr'_ne : (p', r') ≠ (0, 0) := by
      intro h0
      have hp'0 : p' = 0 := congrArg Prod.fst h0
      have hr'0 : r' = 0 := congrArg Prod.snd h0
      rw [hp'0, mul_zero] at hp'; rw [hr'0, mul_zero] at hr'
      exact hpr_ne (Prod.ext hp' hr')
    have hQscale : Q (p, r) = (g : ℝ) ^ 2 * Q (p', r') := by
      dsimp only [Q]
      have hpR : (p : ℝ) = (g : ℝ) * (p' : ℝ) := by exact_mod_cast hp'
      have hrR : (r : ℝ) = (g : ℝ) * (r' : ℝ) := by exact_mod_cast hr'
      rw [hpR, hrR]; ring
    have hQ'_pos : 0 < Q (p', r') := hQ_pos (p', r') hpr'_ne
    have hQ_le : Q (p, r) ≤ Q (p', r') := hglob (p', r') hpr'_ne
    have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
    have hg2R : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hbez := Int.gcd_eq_gcd_ab p r
  rw [hgcd] at hbez; push_cast at hbez
  set s₀ : ℤ := Int.gcdA p r
  set q₀ : ℤ := -(Int.gcdB p r)
  have hdet₀ : p * s₀ - q₀ * r = 1 := by dsimp only [s₀, q₀]; linarith
  set A₁ : ℝ := Q (p, r)
  set B₁ : ℝ := 2 * A * (p : ℝ) * (q₀ : ℝ) + B * ((p : ℝ) * (s₀ : ℝ) + (q₀ : ℝ) * (r : ℝ)) +
    2 * C * (r : ℝ) * (s₀ : ℝ)
  have hA₁_pos : 0 < A₁ := hQ_pos (p, r) hpr_ne
  set k : ℤ := round (-B₁ / (2 * A₁))
  set q : ℤ := q₀ + k * p
  set s : ℤ := s₀ + k * r
  have hdet : p * s - q * r = 1 := by dsimp only [q, s]; linarith
  refine ⟨p, q, r, s, hdet, ?_⟩
  dsimp only
  have hA_eq : A * (p : ℝ) ^ 2 + B * (p : ℝ) * (r : ℝ) + C * (r : ℝ) ^ 2 = A₁ := rfl
  have hB_eq : 2 * A * (p : ℝ) * (q : ℝ) + B * ((p : ℝ) * (s : ℝ) + (q : ℝ) * (r : ℝ)) +
      2 * C * (r : ℝ) * (s : ℝ) = B₁ + 2 * (k : ℝ) * A₁ := by
    have hqR : (q : ℝ) = (q₀ : ℝ) + (k : ℝ) * (p : ℝ) := by dsimp only [q]; push_cast; ring
    have hsR : (s : ℝ) = (s₀ : ℝ) + (k : ℝ) * (r : ℝ) := by dsimp only [s]; push_cast; ring
    rw [hqR, hsR]; dsimp only [A₁, B₁, Q]; ring
  have hqs_ne : (q, s) ≠ (0, 0) := by
    intro h0; have hq0 : q = 0 := congrArg Prod.fst h0; have hs0 : s = 0 := congrArg Prod.snd h0
    rw [hq0, hs0] at hdet; omega
  refine ⟨hA₁_pos, ?_, ?_⟩
  · rw [hA_eq, hB_eq]
    have hround : |(k : ℝ) - (-B₁ / (2 * A₁))| ≤ 1 / 2 := by
      simpa [abs_sub_comm] using abs_sub_round (-B₁ / (2 * A₁))
    have hmul : |2 * A₁| * |(k : ℝ) - (-B₁ / (2 * A₁))| ≤ |2 * A₁| * (1 / 2) :=
      mul_le_mul_of_nonneg_left hround (abs_nonneg _)
    rw [← abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * A₁)] at hmul
    have heq : 2 * A₁ * ((k : ℝ) - (-B₁ / (2 * A₁))) = B₁ + 2 * (k : ℝ) * A₁ := by
      have h2A : (2 * A₁ : ℝ) ≠ 0 := by linarith
      field_simp [h2A]; ring
    rw [heq] at hmul; linarith
  · rw [hA_eq]; exact hglob (q, s) hqs_ne

private lemma disc_of_factor (a b c d θ B C : ℝ)
    (hb : b = B - a * θ) (hc : c = C - B * θ) (hd : d = -C * θ) :
    -(b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d) =
      (4 * a * C - B ^ 2) * (a * θ ^ 2 + B * θ + C) ^ 2 := by
  rw [hb, hc, hd]; ring

private lemma cubicDisc_cast (f : ℤ × ℤ × ℤ × ℤ) : (cubicDisc f : ℝ) =
    (f.2.1 : ℝ) ^ 2 * (f.2.2.1 : ℝ) ^ 2 - 4 * (f.1 : ℝ) * (f.2.2.1 : ℝ) ^ 3 -
    4 * (f.2.1 : ℝ) ^ 3 * (f.2.2.2 : ℝ) - 27 * (f.1 : ℝ) ^ 2 * (f.2.2.2 : ℝ) ^ 2 +
    18 * (f.1 : ℝ) * (f.2.1 : ℝ) * (f.2.2.1 : ℝ) * (f.2.2.2 : ℝ) := by
  rcases f with ⟨a, b, c, d⟩; simp only [cubicDisc]; push_cast; ring

private lemma exists_reduced_neg (Y : ℕ) (f : ℤ × ℤ × ℤ × ℤ)
    (hirr : cubicIrred f) (hge : -((Y : ℤ)) ≤ cubicDisc f) (hneg : cubicDisc f < 0) :
    ∃ (g : ℤ × ℤ × ℤ × ℤ) (θ B C : ℝ), cubicEquiv f g ∧ 1 ≤ g.1 ∧
      -((Y : ℤ)) ≤ cubicDisc g ∧ cubicDisc g < 0 ∧
      |B| ≤ (g.1 : ℝ) ∧ (g.1 : ℝ) ≤ C ∧
      (g.2.1 : ℝ) = B - (g.1 : ℝ) * θ ∧
      (g.2.2.1 : ℝ) = C - B * θ ∧
      (g.2.2.2 : ℝ) = -C * θ ∧
      -((cubicDisc g : ℝ)) = (4 * (g.1 : ℝ) * C - B ^ 2) * ((g.1 : ℝ) * θ ^ 2 + B * θ + C) ^ 2 := by
  have ha_ne : f.1 ≠ 0 := by
    have h := hirr 1 0 (Or.inl one_ne_zero); simpa [cubicEval] using h
  obtain ⟨f₀, heq₀, ha₀, hirr₀, hge₀, hneg₀⟩ :
      ∃ f₀ : ℤ × ℤ × ℤ × ℤ, cubicEquiv f f₀ ∧ 1 ≤ f₀.1 ∧ cubicIrred f₀ ∧
        -((Y : ℤ)) ≤ cubicDisc f₀ ∧ cubicDisc f₀ < 0 := by
    by_cases ha : 0 < f.1
    · exact ⟨f, cubicEquiv_equivalence.refl f, by omega, hirr, hge, hneg⟩
    · refine ⟨cubicAct (-1) 0 0 (-1) f, ⟨-1, 0, 0, -1, Or.inl (by ring), rfl⟩, ?_, ?_, ?_, ?_⟩
      · rcases f with ⟨a, b, c, d⟩; simp only [cubicAct]; omega
      · intro x y hxy hev; rw [cubicEval_act] at hev
        exact hirr (-x) (-y) (by omega) (by simpa using hev)
      · rw [cubicDisc_act]; simpa using hge
      · rw [cubicDisc_act]; simpa using hneg
  rcases f₀ with ⟨a₀, b₀, c₀, d₀⟩
  let poly : ℝ → ℝ := fun t => (a₀ : ℝ) * t ^ 3 + (b₀ : ℝ) * t ^ 2 + (c₀ : ℝ) * t + (d₀ : ℝ)
  set M : ℝ := |(b₀ : ℝ)| + |(c₀ : ℝ)| + |(d₀ : ℝ)| + 2
  have hM2 : 2 ≤ M := by
    have h1 := abs_nonneg (b₀ : ℝ); have h2 := abs_nonneg (c₀ : ℝ); have h3 := abs_nonneg (d₀ : ℝ)
    dsimp only [M]; linarith
  have ha₀R : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀
  have hM3_le : M ^ 3 ≤ (a₀ : ℝ) * M ^ 3 := le_mul_of_one_le_left (pow_nonneg (by linarith) 3) ha₀R
  have hdom : |(b₀ : ℝ)| * M ^ 2 + |(c₀ : ℝ)| * M + |(d₀ : ℝ)| ≤ M ^ 3 := by
    have hsub : M - |(b₀ : ℝ)| = |(c₀ : ℝ)| + |(d₀ : ℝ)| + 2 := by dsimp only [M]; ring
    have h1 : M ^ 3 - |(b₀ : ℝ)| * M ^ 2 = M ^ 2 * (|(c₀ : ℝ)| + |(d₀ : ℝ)| + 2) := by
      calc M ^ 3 - |(b₀ : ℝ)| * M ^ 2 = M ^ 2 * (M - |(b₀ : ℝ)|) := by ring
        _ = M ^ 2 * (|(c₀ : ℝ)| + |(d₀ : ℝ)| + 2) := by rw [hsub]
    have hMsq_ge_M : M ≤ M ^ 2 := by nlinarith
    have hMsq_ge_1 : 1 ≤ M ^ 2 := by nlinarith
    have hc_nn := abs_nonneg (c₀ : ℝ); have hd_nn := abs_nonneg (d₀ : ℝ)
    nlinarith
  have hpoly_pos : 0 ≤ poly M := by
    dsimp only [poly]
    have h1 := neg_abs_le (b₀ : ℝ); have h2 := neg_abs_le (c₀ : ℝ); have h3 := neg_abs_le (d₀ : ℝ)
    have hMsq : 0 ≤ M ^ 2 := sq_nonneg M
    nlinarith
  have hpoly_neg : poly (-M) ≤ 0 := by
    dsimp only [poly]
    have h1 := le_abs_self (b₀ : ℝ); have h2 := neg_abs_le (c₀ : ℝ); have h3 := le_abs_self (d₀ : ℝ)
    have hMsq : 0 ≤ M ^ 2 := sq_nonneg M
    nlinarith
  have hcont : ContinuousOn poly (Set.Icc (-M) M) := by dsimp only [poly]; fun_prop
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont ⟨hpoly_neg, hpoly_pos⟩
  set A : ℝ := (a₀ : ℝ)
  set B : ℝ := (b₀ : ℝ) + A * θ
  set C : ℝ := (c₀ : ℝ) + B * θ
  have hb₀_eq : (b₀ : ℝ) = B - A * θ := by dsimp only [B]; ring
  have hc₀_eq : (c₀ : ℝ) = C - B * θ := by dsimp only [C]; ring
  have hd₀_eq : (d₀ : ℝ) = -C * θ := by dsimp only [poly, A, B, C] at hθ ⊢; linarith
  have hdisc₀_eq : (cubicDisc (a₀, b₀, c₀, d₀) : ℝ) =
      (B ^ 2 - 4 * A * C) * (A * θ ^ 2 + B * θ + C) ^ 2 := by
    simp only [cubicDisc]; push_cast
    change (b₀ : ℝ) ^ 2 * (c₀ : ℝ) ^ 2 - 4 * A * (c₀ : ℝ) ^ 3 - 4 * (b₀ : ℝ) ^ 3 * (d₀ : ℝ) -
      27 * A ^ 2 * (d₀ : ℝ) ^ 2 + 18 * A * (b₀ : ℝ) * (c₀ : ℝ) * (d₀ : ℝ) = _
    rw [hb₀_eq, hc₀_eq, hd₀_eq]; ring
  have hΔ : 0 < 4 * A * C - B ^ 2 := by
    have hd_neg : (cubicDisc (a₀, b₀, c₀, d₀) : ℝ) < 0 := by exact_mod_cast hneg₀
    rw [hdisc₀_eq] at hd_neg
    nlinarith [sq_nonneg (A * θ ^ 2 + B * θ + C)]
  obtain ⟨p₀, q₀, r₀, s₀, hdet₀, hA', hB', hC'⟩ := gauss_reduce_real_qf A B C (by linarith) hΔ
  have hpr_ne0 : (p₀ : ℝ) - θ * (r₀ : ℝ) ≠ 0 := by
    intro hzero
    have hpr_nz : p₀ ≠ 0 ∨ r₀ ≠ 0 := by
      by_contra h; push Not at h; rw [h.1, h.2] at hdet₀; omega
    have hev_nz : (cubicEval (a₀, b₀, c₀, d₀) p₀ r₀ : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr (hirr₀ p₀ r₀ hpr_nz)
    have hfac : (cubicEval (a₀, b₀, c₀, d₀) p₀ r₀ : ℝ) =
        ((p₀ : ℝ) - θ * (r₀ : ℝ)) * (A * (p₀ : ℝ) ^ 2 + B * (p₀ : ℝ) * (r₀ : ℝ) + C * (r₀ : ℝ) ^ 2) := by
      simp only [cubicEval]; push_cast
      change A * (p₀ : ℝ) ^ 3 + (b₀ : ℝ) * (p₀ : ℝ) ^ 2 * (r₀ : ℝ) + (c₀ : ℝ) * (p₀ : ℝ) * (r₀ : ℝ) ^ 2 +
        (d₀ : ℝ) * (r₀ : ℝ) ^ 3 = _
      rw [hb₀_eq, hc₀_eq, hd₀_eq]; ring
    rw [hfac, hzero, zero_mul] at hev_nz; exact hev_nz rfl
  obtain ⟨p, q, r, s, hdet, hlam, hA1, hB1, hC1⟩ :
      ∃ p q r s : ℤ, p * s - q * r = 1 ∧ 0 < (p : ℝ) - θ * (r : ℝ) ∧
        let A' := A * (p : ℝ) ^ 2 + B * (p : ℝ) * (r : ℝ) + C * (r : ℝ) ^ 2
        let B' := 2 * A * (p : ℝ) * (q : ℝ) + B * ((p : ℝ) * (s : ℝ) + (q : ℝ) * (r : ℝ)) +
          2 * C * (r : ℝ) * (s : ℝ)
        let C' := A * (q : ℝ) ^ 2 + B * (q : ℝ) * (s : ℝ) + C * (s : ℝ) ^ 2
        0 < A' ∧ |B'| ≤ A' ∧ A' ≤ C' := by
    rcases lt_or_gt_of_ne hpr_ne0 with hlt | hgt
    · refine ⟨-p₀, -q₀, -r₀, -s₀, by linarith, by push_cast; linarith, ?_⟩
      dsimp only; push_cast
      have e1 : A * (-(p₀ : ℝ)) ^ 2 + B * -(p₀ : ℝ) * -(r₀ : ℝ) + C * (-(r₀ : ℝ)) ^ 2 =
          A * (p₀ : ℝ) ^ 2 + B * (p₀ : ℝ) * (r₀ : ℝ) + C * (r₀ : ℝ) ^ 2 := by ring
      have e2 : 2 * A * -(p₀ : ℝ) * -(q₀ : ℝ) + B * (-(p₀ : ℝ) * -(s₀ : ℝ) + -(q₀ : ℝ) * -(r₀ : ℝ)) +
          2 * C * -(r₀ : ℝ) * -(s₀ : ℝ) =
          2 * A * (p₀ : ℝ) * (q₀ : ℝ) + B * ((p₀ : ℝ) * (s₀ : ℝ) + (q₀ : ℝ) * (r₀ : ℝ)) +
          2 * C * (r₀ : ℝ) * (s₀ : ℝ) := by ring
      have e3 : A * (-(q₀ : ℝ)) ^ 2 + B * -(q₀ : ℝ) * -(s₀ : ℝ) + C * (-(s₀ : ℝ)) ^ 2 =
          A * (q₀ : ℝ) ^ 2 + B * (q₀ : ℝ) * (s₀ : ℝ) + C * (s₀ : ℝ) ^ 2 := by ring
      rw [e1, e2, e3]; exact ⟨hA', hB', hC'⟩
    · exact ⟨p₀, q₀, r₀, s₀, hdet₀, hgt, hA', hB', hC'⟩
  set lam : ℝ := (p : ℝ) - θ * (r : ℝ)
  set A' : ℝ := A * (p : ℝ) ^ 2 + B * (p : ℝ) * (r : ℝ) + C * (r : ℝ) ^ 2
  set B' : ℝ := 2 * A * (p : ℝ) * (q : ℝ) + B * ((p : ℝ) * (s : ℝ) + (q : ℝ) * (r : ℝ)) +
    2 * C * (r : ℝ) * (s : ℝ)
  set C' : ℝ := A * (q : ℝ) ^ 2 + B * (q : ℝ) * (s : ℝ) + C * (s : ℝ) ^ 2
  obtain ⟨g, hg_eq⟩ : ∃ g : ℤ × ℤ × ℤ × ℤ, g = cubicAct p q r s (a₀, b₀, c₀, d₀) := ⟨_, rfl⟩
  set θ₁ : ℝ := -((q : ℝ) - θ * (s : ℝ)) / lam
  set B₁ : ℝ := lam * B'
  set C₁ : ℝ := lam * C'
  have hg1 : (g.1 : ℝ) = lam * A' := by
    rw [hg_eq]; dsimp only [cubicAct, lam, A']; push_cast
    change A * (p : ℝ) ^ 3 + (b₀ : ℝ) * (p : ℝ) ^ 2 * (r : ℝ) + (c₀ : ℝ) * (p : ℝ) * (r : ℝ) ^ 2 +
      (d₀ : ℝ) * (r : ℝ) ^ 3 = _
    rw [hb₀_eq, hc₀_eq, hd₀_eq]; ring
  have hg2 : (g.2.1 : ℝ) = B₁ - (g.1 : ℝ) * θ₁ := by
    rw [hg1, hg_eq]; dsimp only [cubicAct, B₁, θ₁, B', A', lam]; push_cast
    have hne : (p : ℝ) - θ * (r : ℝ) ≠ 0 := hlam.ne'
    change 3 * A * (p : ℝ) ^ 2 * (q : ℝ) + (b₀ : ℝ) * (2 * (p : ℝ) * (q : ℝ) * (r : ℝ) + (p : ℝ) ^ 2 * (s : ℝ)) +
      (c₀ : ℝ) * ((q : ℝ) * (r : ℝ) ^ 2 + 2 * (p : ℝ) * (r : ℝ) * (s : ℝ)) + 3 * (d₀ : ℝ) * (r : ℝ) ^ 2 * (s : ℝ) = _
    rw [hb₀_eq, hc₀_eq, hd₀_eq]; field_simp [hne]; ring
  have hg3 : (g.2.2.1 : ℝ) = C₁ - B₁ * θ₁ := by
    rw [hg_eq]; dsimp only [cubicAct, C₁, B₁, θ₁, C', B', lam]; push_cast
    have hne : (p : ℝ) - θ * (r : ℝ) ≠ 0 := hlam.ne'
    change 3 * A * (p : ℝ) * (q : ℝ) ^ 2 + (b₀ : ℝ) * ((q : ℝ) ^ 2 * (r : ℝ) + 2 * (p : ℝ) * (q : ℝ) * (s : ℝ)) +
      (c₀ : ℝ) * (2 * (q : ℝ) * (r : ℝ) * (s : ℝ) + (p : ℝ) * (s : ℝ) ^ 2) + 3 * (d₀ : ℝ) * (r : ℝ) * (s : ℝ) ^ 2 = _
    rw [hb₀_eq, hc₀_eq, hd₀_eq]; field_simp [hne]; ring
  have hg4 : (g.2.2.2 : ℝ) = -C₁ * θ₁ := by
    rw [hg_eq]; dsimp only [cubicAct, C₁, θ₁, C', lam]; push_cast
    have hne : (p : ℝ) - θ * (r : ℝ) ≠ 0 := hlam.ne'
    change A * (q : ℝ) ^ 3 + (b₀ : ℝ) * (q : ℝ) ^ 2 * (s : ℝ) + (c₀ : ℝ) * (q : ℝ) * (s : ℝ) ^ 2 +
      (d₀ : ℝ) * (s : ℝ) ^ 3 = _
    rw [hb₀_eq, hc₀_eq, hd₀_eq]; field_simp [hne]; ring
  have hdisc_g : cubicDisc g = cubicDisc (a₀, b₀, c₀, d₀) := by
    rw [hg_eq, cubicDisc_act, hdet]; ring
  have hdisc_fac : -((cubicDisc g : ℝ)) =
      (4 * (g.1 : ℝ) * C₁ - B₁ ^ 2) * ((g.1 : ℝ) * θ₁ ^ 2 + B₁ * θ₁ + C₁) ^ 2 := by
    rw [cubicDisc_cast g]
    exact disc_of_factor (g.1 : ℝ) (g.2.1 : ℝ) (g.2.2.1 : ℝ) (g.2.2.2 : ℝ) θ₁ B₁ C₁ hg2 hg3 hg4
  have hg1_pos : (0 : ℝ) < (g.1 : ℝ) := by rw [hg1]; exact mul_pos hlam hA1
  have hg1_int : 1 ≤ g.1 := by have : (0 : ℤ) < g.1 := Int.cast_pos (R := ℝ).mp hg1_pos; omega
  refine ⟨g, θ₁, B₁, C₁,
    cubicEquiv_equivalence.trans heq₀ ⟨p, q, r, s, Or.inl hdet, hg_eq.symm⟩,
    hg1_int, by rw [hdisc_g]; exact hge₀, by rw [hdisc_g]; exact hneg₀, ?_, ?_, hg2, hg3, hg4, hdisc_fac⟩
  · rw [hg1]; dsimp only [B₁]; rw [abs_mul, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left hB1 hlam.le
  · rw [hg1]; dsimp only [C₁]; exact mul_le_mul_of_nonneg_left hC1 hlam.le

private lemma sum_rpow_neg_le_of_lt_one (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-α)) ≤ (1 / (1 - α)) * (N : ℝ) ^ (1 - α) := by
  have h1α : 0 < 1 - α := by linarith
  induction N with
  | zero => simp [Real.zero_rpow h1α.ne']
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [zero_add, Nat.cast_one, Real.one_rpow,
        Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero]
      rw [one_div, mul_one]; exact (one_le_inv₀ h1α).mpr (by linarith)
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos m)
      have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hdiff : ((m + 1 : ℕ) : ℝ) ^ (-α) ≤
          (1 / (1 - α)) * (((m + 1 : ℕ) : ℝ) ^ (1 - α) - (m : ℝ) ^ (1 - α)) := by
        have hcont : ContinuousOn (fun x : ℝ => x ^ (1 - α)) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
          intro x hx
          exact (Real.continuousAt_rpow_const x (1 - α) (Or.inl (lt_of_lt_of_le hm_pos hx.1).ne')).continuousWithinAt
        have hderiv : ∀ x ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
            HasDerivAt (fun t : ℝ => t ^ (1 - α)) ((1 - α) * x ^ (-α)) x := by
          intro x hx
          have hxp : (0 : ℝ) < x := lt_trans hm_pos hx.1
          simpa [show (1 - α) - 1 = -α by ring] using Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hxp.ne')
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - α))
          (fun t => (1 - α) * t ^ (-α)) hlt hcont hderiv
        have hsub1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
        rw [hsub1, div_one] at hslope
        have hc_pos : 0 < c := lt_trans hm_pos hc.1
        have hmono : ((m + 1 : ℕ) : ℝ) ^ (-α) ≤ c ^ (-α) := by
          have := Real.rpow_le_rpow hc_pos.le hc.2.le hα0.le
          rw [Real.rpow_neg hm1_pos.le, Real.rpow_neg hc_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos α) this
        have hmul : (1 - α) * ((m + 1 : ℕ) : ℝ) ^ (-α) ≤ ((m + 1 : ℕ) : ℝ) ^ (1 - α) - (m : ℝ) ^ (1 - α) := by
          rw [← hslope]; exact mul_le_mul_of_nonneg_left hmono h1α.le
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ h1α]; linarith
      linarith

private lemma sum_rpow_neg_tail_le (α : ℝ) (hα : 1 < α) (M N : ℕ) (hM : 1 ≤ M) :
    (∑ k ∈ Finset.Icc M N, (k : ℝ) ^ (-α)) ≤ (α / (α - 1)) * (M : ℝ) ^ (1 - α) := by
  have hα1 : 0 < α - 1 := by linarith
  have hα0 : 0 < α := by linarith
  have hstep : ∀ m : ℕ, 1 ≤ m →
      ((m + 1 : ℕ) : ℝ) ^ (-α) ≤
        (1 / (α - 1)) * ((m : ℝ) ^ (1 - α) - ((m + 1 : ℕ) : ℝ) ^ (1 - α)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos m)
    have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn (fun x : ℝ => x ^ (1 - α)) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
      intro x hx
      exact (Real.continuousAt_rpow_const x (1 - α) (Or.inl (lt_of_lt_of_le hm_pos hx.1).ne')).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => t ^ (1 - α)) ((1 - α) * x ^ (-α)) x := by
      intro x hx
      have hxp : (0 : ℝ) < x := lt_trans hm_pos hx.1
      simpa [show (1 - α) - 1 = -α by ring] using Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hxp.ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - α))
      (fun t => (1 - α) * t ^ (-α)) hlt hcont hderiv
    have hsub1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hslope
    have hc_pos : 0 < c := lt_trans hm_pos hc.1
    have hmono : ((m + 1 : ℕ) : ℝ) ^ (-α) ≤ c ^ (-α) := by
      have := Real.rpow_le_rpow hc_pos.le hc.2.le hα0.le
      rw [Real.rpow_neg hm1_pos.le, Real.rpow_neg hc_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos α) this
    have hmul : (α - 1) * ((m + 1 : ℕ) : ℝ) ^ (-α) ≤ (m : ℝ) ^ (1 - α) - ((m + 1 : ℕ) : ℝ) ^ (1 - α) := by
      have h1 : (m : ℝ) ^ (1 - α) - ((m + 1 : ℕ) : ℝ) ^ (1 - α) = (α - 1) * c ^ (-α) := by linarith
      rw [h1]; exact mul_le_mul_of_nonneg_left hmono hα1.le
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hα1]; linarith
  have hmain : ∀ n : ℕ,
      (∑ k ∈ Finset.Icc M (M + n), (k : ℝ) ^ (-α)) ≤
        (M : ℝ) ^ (-α) + (1 / (α - 1)) * ((M : ℝ) ^ (1 - α) - ((M + n : ℕ) : ℝ) ^ (1 - α)) := by
    intro n
    induction n with
    | zero => simp
    | succ r ihr =>
      have hIcc : Finset.Icc M (M + (r + 1)) = insert (M + r + 1) (Finset.Icc M (M + r)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : M + r + 1 ∉ Finset.Icc M (M + r) := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hs := hstep (M + r) (by omega)
      have hcast : ((M + (r + 1) : ℕ) : ℝ) = ((M + r + 1 : ℕ) : ℝ) := by norm_cast
      rw [hcast]; linarith
  by_cases hMN : M ≤ N
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hMN
    have h1 := hmain n
    have hnn : 0 ≤ ((M + n : ℕ) : ℝ) ^ (1 - α) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hMpow : (M : ℝ) ^ (-α) ≤ (M : ℝ) ^ (1 - α) := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    have hcomb : (M : ℝ) ^ (1 - α) + (1 / (α - 1)) * (M : ℝ) ^ (1 - α) =
        (α / (α - 1)) * (M : ℝ) ^ (1 - α) := by
      have hne : α - 1 ≠ 0 := hα1.ne'; field_simp [hne]; ring
    have h2 : (1 / (α - 1)) * ((M : ℝ) ^ (1 - α) - ((M + n : ℕ) : ℝ) ^ (1 - α)) ≤
        (1 / (α - 1)) * (M : ℝ) ^ (1 - α) := by
      have hpos : 0 ≤ (1 / (α - 1) : ℝ) := by positivity
      nlinarith
    linarith
  · rw [Finset.Icc_eq_empty hMN, Finset.sum_empty]; positivity

private lemma card_int_in_interval_le (L U : ℝ) (hLU : L ≤ U) (S : Finset ℤ)
    (hS : ∀ d ∈ S, L ≤ (d : ℝ) ∧ (d : ℝ) ≤ U) :
    (S.card : ℝ) ≤ (U - L) + 1 := by
  have hsub : S ⊆ Finset.Icc ⌈L⌉ ⌊U⌋ := fun d hd =>
    Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (hS d hd).1, Int.le_floor.mpr (hS d hd).2⟩
  have hR : (S.card : ℝ) ≤ ((Finset.Icc ⌈L⌉ ⌊U⌋).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  by_cases hle : ⌈L⌉ ≤ ⌊U⌋
  · have hIcc : ((Finset.Icc ⌈L⌉ ⌊U⌋).card : ℝ) = ((⌊U⌋ : ℤ) : ℝ) - ((⌈L⌉ : ℤ) : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hnn : 0 ≤ ⌊U⌋ + 1 - ⌈L⌉ := by omega
      have hcast : (((⌊U⌋ + 1 - ⌈L⌉).toNat : ℕ) : ℝ) = ((⌊U⌋ + 1 - ⌈L⌉ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hcast]; push_cast; ring
    linarith [Int.le_ceil L, Int.floor_le U]
  · rw [Finset.Icc_eq_empty hle, Finset.card_empty, Nat.cast_zero] at hR; linarith

private lemma card_int_linear_le (base step L U : ℝ) (hstep : 0 < step) (hLU : L ≤ U) (S : Finset ℤ)
    (hS : ∀ d ∈ S, L ≤ base + step * (d : ℝ) ∧ base + step * (d : ℝ) ≤ U) :
    (S.card : ℝ) ≤ (U - L) / step + 1 := by
  have h1 := card_int_in_interval_le ((L - base) / step) ((U - base) / step)
    (div_le_div_of_nonneg_right (by linarith) hstep.le) S fun d hd => by
      obtain ⟨hl, hu⟩ := hS d hd
      exact ⟨(div_le_iff₀ hstep).mpr (by linarith), (le_div_iff₀ hstep).mpr (by linarith)⟩
  have hsub : (U - base) / step - (L - base) / step = (U - L) / step := by ring
  linarith

private def isRedNeg (Y : ℕ) (g : ℤ × ℤ × ℤ × ℤ) : Prop :=
  1 ≤ g.1 ∧ -((Y : ℤ)) ≤ cubicDisc g ∧ cubicDisc g < 0 ∧
  ∃ θ B C : ℝ, |B| ≤ (g.1 : ℝ) ∧ (g.1 : ℝ) ≤ C ∧
    (g.2.1 : ℝ) = B - (g.1 : ℝ) * θ ∧
    (g.2.2.1 : ℝ) = C - B * θ ∧
    (g.2.2.2 : ℝ) = -C * θ ∧
    -((cubicDisc g : ℝ)) = (4 * (g.1 : ℝ) * C - B ^ 2) * ((g.1 : ℝ) * θ ^ 2 + B * θ + C) ^ 2

private lemma isRedNeg_d_bounds (a b c d : ℤ) (ha : 1 ≤ a) (θ B C : ℝ)
    (hBa : |B| ≤ (a : ℝ)) (haC : (a : ℝ) ≤ C)
    (hb_eq : (b : ℝ) = B - (a : ℝ) * θ) (hc_eq : (c : ℝ) = C - B * θ) (hd_eq : (d : ℝ) = -C * θ) :
    ((b : ℝ) - (a : ℝ)) * ((c : ℝ) - (b : ℝ) + (a : ℝ)) / (a : ℝ) ≤ (d : ℝ) ∧
    (d : ℝ) ≤ ((b : ℝ) + (a : ℝ)) * ((c : ℝ) + (b : ℝ) + (a : ℝ)) / (a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hB2 : B ^ 2 ≤ (a : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg B) hBa 2
  have hΔ : 0 < 4 * (a : ℝ) * C - B ^ 2 := by nlinarith
  have hq_pos : ∀ t : ℝ, 0 < (a : ℝ) * t ^ 2 + B * t + C := by
    intro t
    have h4 : 4 * (a : ℝ) * ((a : ℝ) * t ^ 2 + B * t + C) =
        (2 * (a : ℝ) * t + B) ^ 2 + (4 * (a : ℝ) * C - B ^ 2) := by ring
    have : 0 < 4 * (a : ℝ) * ((a : ℝ) * t ^ 2 + B * t + C) := by
      rw [h4]; nlinarith [sq_nonneg (2 * (a : ℝ) * t + B)]
    nlinarith
  have hfac : ∀ t : ℝ, (a : ℝ) * t ^ 3 + (b : ℝ) * t ^ 2 + (c : ℝ) * t + (d : ℝ) =
      (t - θ) * ((a : ℝ) * t ^ 2 + B * t + C) := by
    intro t; rw [hb_eq, hc_eq, hd_eq]; ring
  have hθ_lo : -((b : ℝ) / (a : ℝ)) - 1 ≤ θ := by
    have hB1 := (abs_le.mp hBa).1
    have hdiv : -(a : ℝ) - (b : ℝ) ≤ (a : ℝ) * θ := by linarith
    have := (div_le_iff₀' ha_pos).mpr hdiv
    have heq : (-(a : ℝ) - (b : ℝ)) / (a : ℝ) = -((b : ℝ) / (a : ℝ)) - 1 := by field_simp [ha_pos.ne']; ring
    linarith
  have hθ_hi : θ ≤ -((b : ℝ) / (a : ℝ)) + 1 := by
    have hB2' := (abs_le.mp hBa).2
    have hdiv : (a : ℝ) * θ ≤ (a : ℝ) - (b : ℝ) := by linarith
    have := (le_div_iff₀' ha_pos).mpr hdiv
    have heq : ((a : ℝ) - (b : ℝ)) / (a : ℝ) = -((b : ℝ) / (a : ℝ)) + 1 := by field_simp [ha_pos.ne']; ring
    linarith
  have hf_hi : 0 ≤ (a : ℝ) * (-((b : ℝ) / (a : ℝ)) + 1) ^ 3 + (b : ℝ) * (-((b : ℝ) / (a : ℝ)) + 1) ^ 2 +
      (c : ℝ) * (-((b : ℝ) / (a : ℝ)) + 1) + (d : ℝ) := by
    rw [hfac]; exact mul_nonneg (by linarith) (hq_pos _).le
  have hf_lo : (a : ℝ) * (-((b : ℝ) / (a : ℝ)) - 1) ^ 3 + (b : ℝ) * (-((b : ℝ) / (a : ℝ)) - 1) ^ 2 +
      (c : ℝ) * (-((b : ℝ) / (a : ℝ)) - 1) + (d : ℝ) ≤ 0 := by
    rw [hfac]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hq_pos _).le
  have hiden1 : (a : ℝ) * (-((b : ℝ) / (a : ℝ)) + 1) ^ 3 + (b : ℝ) * (-((b : ℝ) / (a : ℝ)) + 1) ^ 2 +
      (c : ℝ) * (-((b : ℝ) / (a : ℝ)) + 1) =
      -(((b : ℝ) - (a : ℝ)) * ((c : ℝ) - (b : ℝ) + (a : ℝ)) / (a : ℝ)) := by
    field_simp [ha_pos.ne']; ring
  have hiden2 : (a : ℝ) * (-((b : ℝ) / (a : ℝ)) - 1) ^ 3 + (b : ℝ) * (-((b : ℝ) / (a : ℝ)) - 1) ^ 2 +
      (c : ℝ) * (-((b : ℝ) / (a : ℝ)) - 1) =
      -(((b : ℝ) + (a : ℝ)) * ((c : ℝ) + (b : ℝ) + (a : ℝ)) / (a : ℝ)) := by
    field_simp [ha_pos.ne']; ring
  rw [hiden1] at hf_hi; rw [hiden2] at hf_lo
  constructor <;> linarith

private lemma isRedNeg_bounds (Y : ℕ) (hY : 1 ≤ Y) (a b c d : ℤ)
    (h : isRedNeg Y (a, b, c, d)) :
    (a : ℝ) ≤ (Y : ℝ) ^ (1 / 4 : ℝ) ∧
    |(b : ℝ)| ≤ 2 * (Y : ℝ) ^ (1 / 4 : ℝ) ∧
    (∃ C : ℝ, (a : ℝ) ≤ C ∧ C ≤ ((Y : ℝ) / (a : ℝ)) ^ (1 / 3 : ℝ) ∧
      (2 * (a : ℝ) ≤ |(b : ℝ)| → C ≤ 16 * (a : ℝ) * (Y : ℝ) / (b : ℝ) ^ 4) ∧
      -|(b : ℝ)| ≤ (c : ℝ) ∧ (c : ℝ) ≤ C + |(b : ℝ)| + (a : ℝ)) ∧
    ((b : ℝ) - (a : ℝ)) * ((c : ℝ) - (b : ℝ) + (a : ℝ)) / (a : ℝ) ≤ (d : ℝ) ∧
    (d : ℝ) ≤ ((b : ℝ) + (a : ℝ)) * ((c : ℝ) + (b : ℝ) + (a : ℝ)) / (a : ℝ) := by
  rcases h with ⟨ha, hge, hneg, θ, B, C, hBa, haC, hb_eq, hc_eq, hd_eq, hdisc_eq⟩
  dsimp only at ha hBa haC hb_eq hc_eq hd_eq hdisc_eq
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hC_pos : 0 < C := lt_of_lt_of_le ha_pos haC
  have hB2 : B ^ 2 ≤ (a : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg B) hBa 2
  have h3aC : 3 * (a : ℝ) * C ≤ 4 * (a : ℝ) * C - B ^ 2 := by nlinarith
  set W : ℝ := (a : ℝ) * θ ^ 2 + B * θ + C
  have hW_C : (3 / 4 : ℝ) * C ≤ W := by
    have hsq : 0 ≤ (a : ℝ) * (θ + B / (2 * (a : ℝ))) ^ 2 := mul_nonneg ha_pos.le (sq_nonneg _)
    have hid : W = (a : ℝ) * (θ + B / (2 * (a : ℝ))) ^ 2 + (C - B ^ 2 / (4 * (a : ℝ))) := by
      dsimp only [W]; field_simp [ha_pos.ne']; ring
    have hB4 : B ^ 2 / (4 * (a : ℝ)) ≤ (a : ℝ) / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hW_θ : (3 / 4 : ℝ) * (a : ℝ) * θ ^ 2 ≤ W := by
    have hsq : 0 ≤ ((a : ℝ) / 4) * (θ + 2 * B / (a : ℝ)) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    have hid : W = (3 / 4 : ℝ) * (a : ℝ) * θ ^ 2 + ((a : ℝ) / 4) * (θ + 2 * B / (a : ℝ)) ^ 2 +
        (C - B ^ 2 / (a : ℝ)) := by
      dsimp only [W]; field_simp [ha_pos.ne']; ring
    have hBa' : B ^ 2 / (a : ℝ) ≤ (a : ℝ) := (div_le_iff₀ ha_pos).mpr (by nlinarith)
    linarith
  have hD_le : -((cubicDisc (a, b, c, d) : ℝ)) ≤ (Y : ℝ) := by
    have hR : -((Y : ℝ)) ≤ (cubicDisc (a, b, c, d) : ℝ) := by exact_mod_cast hge
    linarith
  have hprod : (3 * (a : ℝ) * C) * W ^ 2 ≤ (Y : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right h3aC (sq_nonneg W)
    linarith
  have haC3 : (a : ℝ) * C ^ 3 ≤ (Y : ℝ) := by
    have hW2 : ((3 / 4 : ℝ) * C) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by positivity) hW_C 2
    have h1 : (3 * (a : ℝ) * C) * ((3 / 4 : ℝ) * C) ^ 2 ≤ (Y : ℝ) := by nlinarith
    nlinarith [pow_pos hC_pos 3]
  have ha4 : (a : ℝ) ^ 4 ≤ (Y : ℝ) := by
    have : (a : ℝ) ^ 3 ≤ C ^ 3 := pow_le_pow_left₀ ha_pos.le haC 3; nlinarith
  have ha_le : (a : ℝ) ≤ (Y : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) ha4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le] at h; norm_num at h; exact h
  have hC_le : C ≤ ((Y : ℝ) / (a : ℝ)) ^ (1 / 3 : ℝ) := by
    have hC3 : C ^ 3 ≤ (Y : ℝ) / (a : ℝ) := (le_div_iff₀ ha_pos).mpr (by linarith)
    have h := Real.rpow_le_rpow (by positivity) hC3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC_pos.le] at h; norm_num at h; exact h
  have ha3Cθ4 : (a : ℝ) ^ 3 * C * θ ^ 4 ≤ (Y : ℝ) := by
    have hW2 : ((3 / 4 : ℝ) * (a : ℝ) * θ ^ 2) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by positivity) hW_θ 2
    have h1 : (3 * (a : ℝ) * C) * ((3 / 4 : ℝ) * (a : ℝ) * θ ^ 2) ^ 2 ≤ (Y : ℝ) := by nlinarith
    have hpos : 0 ≤ (a : ℝ) ^ 3 * C * θ ^ 4 := by positivity
    nlinarith
  have haθ_le : (a : ℝ) * |θ| ≤ (Y : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : ((a : ℝ) * |θ|) ^ 4 ≤ (Y : ℝ) := by
      have hsq : ((a : ℝ) * |θ|) ^ 4 = (a : ℝ) ^ 4 * θ ^ 4 := by
        rw [mul_pow, show |θ| ^ 4 = (|θ| ^ 2) ^ 2 by ring, sq_abs]; ring
      rw [hsq]
      have h2 : (a : ℝ) ^ 4 ≤ (a : ℝ) ^ 3 * C := by
        have := mul_le_mul_of_nonneg_left haC (pow_nonneg ha_pos.le 3); linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg (sq_nonneg θ) 2)
      have h4 : (a : ℝ) ^ 4 * (θ ^ 2) ^ 2 = (a : ℝ) ^ 4 * θ ^ 4 := by ring
      have h5 : (a : ℝ) ^ 3 * C * (θ ^ 2) ^ 2 = (a : ℝ) ^ 3 * C * θ ^ 4 := by ring
      linarith
    have h := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h; norm_num at h; exact h
  have hb_le : |(b : ℝ)| ≤ 2 * (Y : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hb_eq]; have h1 := abs_sub B ((a : ℝ) * θ); rw [abs_mul, abs_of_pos ha_pos] at h1; linarith
  have hC_b4 : 2 * (a : ℝ) ≤ |(b : ℝ)| → C ≤ 16 * (a : ℝ) * (Y : ℝ) / (b : ℝ) ^ 4 := by
    intro hb2a
    have haθ_ge : |(b : ℝ)| / 2 ≤ (a : ℝ) * |θ| := by
      have h1 : |(b : ℝ)| ≤ |B| + (a : ℝ) * |θ| := by
        rw [hb_eq]; have := abs_sub B ((a : ℝ) * θ); rwa [abs_mul, abs_of_pos ha_pos] at this
      linarith
    have hpow4 := pow_le_pow_left₀ (by positivity) haθ_ge 4
    have hrew1 : (|(b : ℝ)| / 2) ^ 4 = (b : ℝ) ^ 4 / 16 := by
      rw [div_pow, show |(b : ℝ)| ^ 4 = (|(b : ℝ)| ^ 2) ^ 2 by ring, sq_abs]; ring
    have hrew2 : ((a : ℝ) * |θ|) ^ 4 = (a : ℝ) ^ 4 * θ ^ 4 := by
      rw [mul_pow, show |θ| ^ 4 = (|θ| ^ 2) ^ 2 by ring, sq_abs]; ring
    rw [hrew1, hrew2] at hpow4
    have hmul := mul_le_mul_of_nonneg_left hpow4 hC_pos.le
    have hCa4 : C * ((a : ℝ) ^ 4 * θ ^ 4) ≤ (a : ℝ) * (Y : ℝ) := by
      have : C * ((a : ℝ) ^ 4 * θ ^ 4) = (a : ℝ) * ((a : ℝ) ^ 3 * C * θ ^ 4) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left ha3Cθ4 ha_pos.le
    have hb_ne : (b : ℝ) ≠ 0 := abs_pos.mp (by linarith)
    have hb4_pos : 0 < (b : ℝ) ^ 4 := pow_pos (sq_pos_of_ne_zero hb_ne) 2 |> fun h => by linarith
    rw [le_div_iff₀ hb4_pos]; linarith
  have hc_lo_hi : -|(b : ℝ)| ≤ (c : ℝ) ∧ (c : ℝ) ≤ C + |(b : ℝ)| + (a : ℝ) := by
    have hBθ : |B * θ| ≤ |(b : ℝ)| + (a : ℝ) := by
      have h1 : (a : ℝ) * |θ| ≤ |(b : ℝ)| + (a : ℝ) := by
        have : (a : ℝ) * θ = B - (b : ℝ) := by linarith [hb_eq]
        have h2 := abs_sub B (b : ℝ); rw [← this, abs_mul, abs_of_pos ha_pos] at h2; linarith
      rw [abs_mul]; have h2 := mul_le_mul_of_nonneg_right hBa (abs_nonneg θ); linarith
    obtain ⟨h1, h2⟩ := abs_le.mp hBθ
    exact ⟨by linarith [hc_eq, haC], by linarith [hc_eq]⟩
  have hd_b := isRedNeg_d_bounds a b c d ha θ B C hBa haC hb_eq hc_eq hd_eq
  exact ⟨ha_le, hb_le, ⟨C, haC, hC_le, hC_b4, hc_lo_hi.1, hc_lo_hi.2⟩, hd_b.1, hd_b.2⟩

private lemma card_d_neg_bound1 (Y : ℕ) (hY : 1 ≤ Y) (a : ℕ) (ha : 1 ≤ a) (b c : ℤ)
    (S : Finset ℤ) (hS : ∀ d ∈ S, isRedNeg Y (a, b, c, d)) :
    (S.card : ℝ) ≤ 2 + 2 * ((b : ℝ) ^ 2 / (a : ℝ) + max 0 (c : ℝ) + (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  set L : ℝ := ((b : ℝ) - (a : ℝ)) * ((c : ℝ) - (b : ℝ) + (a : ℝ)) / (a : ℝ)
  set U : ℝ := ((b : ℝ) + (a : ℝ)) * ((c : ℝ) + (b : ℝ) + (a : ℝ)) / (a : ℝ)
  by_cases hne : S.Nonempty
  · obtain ⟨d0, hd0⟩ := hne
    have hLU : L ≤ U := by
      have hb := isRedNeg_bounds Y hY a b c d0 (hS d0 hd0)
      push_cast at hb; linarith [hb.2.2.2.1, hb.2.2.2.2]
    have h1 := card_int_in_interval_le L U hLU S fun d hd => by
      have hb := isRedNeg_bounds Y hY a b c d (hS d hd)
      push_cast at hb; exact ⟨hb.2.2.2.1, hb.2.2.2.2⟩
    have hdiff : U - L = 2 * ((b : ℝ) ^ 2 / (a : ℝ) + (c : ℝ) + (a : ℝ)) := by
      dsimp only [L, U]; field_simp [ha_pos.ne']; ring
    linarith [le_max_right 0 (c : ℝ)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity

private lemma card_d_neg_bound2 (Y : ℕ) (hY : 1 ≤ Y) (a : ℕ) (ha : 1 ≤ a) (b c : ℤ)
    (hP : 0 < ((b : ℝ) ^ 2 - 3 * (a : ℝ) * (c : ℝ)))
    (S : Finset ℤ) (hS : ∀ d ∈ S, -((Y : ℤ)) ≤ cubicDisc (a, b, c, d) ∧ cubicDisc (a, b, c, d) < 0) :
    (S.card : ℝ) ≤ 2 + (Y : ℝ) / (2 * ((b : ℝ) ^ 2 - 3 * (a : ℝ) * (c : ℝ)) ^ (3 / 2 : ℝ)) := by
  classical
  set P : ℝ := (b : ℝ) ^ 2 - 3 * (a : ℝ) * (c : ℝ)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  let u : ℤ → ℝ := fun d =>
    (2 * (b : ℝ) ^ 3 - 9 * (a : ℝ) * (b : ℝ) * (c : ℝ)) + (27 * (a : ℝ) ^ 2) * (d : ℝ)
  let Spos := S.filter fun d => 0 ≤ u d
  let Sneg := S.filter fun d => ¬ 0 ≤ u d
  have hcard_split : (S.card : ℝ) = (Spos.card : ℝ) + (Sneg.card : ℝ) := by
    exact_mod_cast (card_filter_add_not S (fun d => 0 ≤ u d)).symm
  set L : ℝ := 2 * P ^ (3 / 2 : ℝ)
  set U : ℝ := Real.sqrt (4 * P ^ 3 + 27 * (a : ℝ) ^ 2 * (Y : ℝ))
  have hL_sq : L ^ 2 = 4 * P ^ 3 := by
    dsimp only [L]; rw [mul_pow, ← Real.rpow_natCast (P ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hP.le]; norm_num
  have hL_pos : 0 < L := mul_pos two_pos (Real.rpow_pos_of_pos hP _)
  have hU_sq : U ^ 2 = 4 * P ^ 3 + 27 * (a : ℝ) ^ 2 * (Y : ℝ) := Real.sq_sqrt (by positivity)
  have hL_le_U : L ≤ U := by
    have h1 : L ^ 2 ≤ 4 * P ^ 3 + 27 * (a : ℝ) ^ 2 * (Y : ℝ) := by
      rw [hL_sq]; linarith [show 0 ≤ 27 * (a : ℝ) ^ 2 * (Y : ℝ) by positivity]
    have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq hL_pos.le] at h2
  have hdiff : U - L ≤ 27 * (a : ℝ) ^ 2 * (Y : ℝ) / (4 * P ^ (3 / 2 : ℝ)) := by
    have hprod : (U - L) * (U + L) = 27 * (a : ℝ) ^ 2 * (Y : ℝ) := by linarith [hU_sq, hL_sq]
    have hUL : 4 * P ^ (3 / 2 : ℝ) ≤ U + L := by dsimp only [L]; linarith
    rw [le_div_iff₀ (by positivity)]; nlinarith [hL_le_U]
  have hu_bounds : ∀ d ∈ S, L ≤ |u d| ∧ |u d| ≤ U := by
    intro d hd
    obtain ⟨hdge, hdneg⟩ := hS d hd
    have hsyz := syzygy_identity_raw a b c d
    have huR : 27 * (a : ℝ) ^ 2 * (cubicDisc (a, b, c, d) : ℝ) + (u d) ^ 2 = 4 * P ^ 3 := by
      have h1 : ((27 * (a : ℤ) ^ 2 * cubicDisc (a, b, c, d) +
          (2 * b ^ 3 - 9 * (a : ℤ) * b * c + 27 * (a : ℤ) ^ 2 * d) ^ 2 : ℤ) : ℝ) =
          ((4 * (b ^ 2 - 3 * (a : ℤ) * c) ^ 3 : ℤ) : ℝ) := by exact_mod_cast hsyz
      push_cast at h1; dsimp only [u, P]; linarith
    have hD_neg : (cubicDisc (a, b, c, d) : ℝ) < 0 := by exact_mod_cast hdneg
    have hD_ge : -((Y : ℝ)) ≤ (cubicDisc (a, b, c, d) : ℝ) := by exact_mod_cast hdge
    have hu_sq_ge : L ^ 2 ≤ |u d| ^ 2 := by rw [sq_abs, hL_sq]; nlinarith [sq_nonneg (a : ℝ)]
    have hu_sq_le : |u d| ^ 2 ≤ U ^ 2 := by rw [sq_abs, hU_sq]; nlinarith [sq_nonneg (a : ℝ)]
    constructor
    · nlinarith [abs_nonneg (u d), hL_pos]
    · nlinarith [abs_nonneg (u d), Real.sqrt_nonneg (4 * P ^ 3 + 27 * (a : ℝ) ^ 2 * (Y : ℝ))]
  have hSpos : (Spos.card : ℝ) ≤ (U - L) / (27 * (a : ℝ) ^ 2) + 1 :=
    card_int_linear_le (2 * (b : ℝ) ^ 3 - 9 * (a : ℝ) * (b : ℝ) * (c : ℝ)) (27 * (a : ℝ) ^ 2)
      L U (by positivity) hL_le_U Spos fun d hd => by
        obtain ⟨hdS, hnn⟩ := Finset.mem_filter.mp hd
        have hb := hu_bounds d hdS; rwa [abs_of_nonneg hnn] at hb
  have hSneg : (Sneg.card : ℝ) ≤ (U - L) / (27 * (a : ℝ) ^ 2) + 1 := by
    have h := card_int_linear_le (2 * (b : ℝ) ^ 3 - 9 * (a : ℝ) * (b : ℝ) * (c : ℝ)) (27 * (a : ℝ) ^ 2)
      (-U) (-L) (by positivity) (by linarith) Sneg fun d hd => by
        obtain ⟨hdS, hlt⟩ := Finset.mem_filter.mp hd
        have hb := hu_bounds d hdS; rw [abs_of_neg (not_le.mp hlt)] at hb; constructor <;> linarith
    simpa [show -L - -U = U - L by ring] using h
  have hdiv_le : 2 * ((U - L) / (27 * (a : ℝ) ^ 2)) ≤ (Y : ℝ) / (2 * P ^ (3 / 2 : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right hdiff (by positivity : (0 : ℝ) ≤ 27 * (a : ℝ) ^ 2)
    have ha2_ne : (27 * (a : ℝ) ^ 2 : ℝ) ≠ 0 := by positivity
    have hP32_ne : P ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hP _).ne'
    have h2 : 2 * ((27 * (a : ℝ) ^ 2 * (Y : ℝ) / (4 * P ^ (3 / 2 : ℝ))) / (27 * (a : ℝ) ^ 2)) =
        (Y : ℝ) / (2 * P ^ (3 / 2 : ℝ)) := by field_simp [ha2_ne, hP32_ne]; ring
    linarith
  linarith

private lemma sum_a_lt1_le (Y : ℕ) (hY : 1 ≤ Y) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    (∑ a ∈ Finset.Icc 1 (Nat.floor ((Y : ℝ) ^ (1 / 4 : ℝ))), (a : ℝ) ^ (-α)) ≤
      (1 / (1 - α)) * (Y : ℝ) ^ ((1 - α) / 4) := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have h := sum_rpow_neg_le_of_lt_one α h0 h1 (Nat.floor ((Y : ℝ) ^ (1 / 4 : ℝ)))
  have hAfl : (Nat.floor ((Y : ℝ) ^ (1 / 4 : ℝ)) : ℝ) ≤ (Y : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hAfl (by linarith : (0 : ℝ) ≤ 1 - α)
  rw [← Real.rpow_mul hY_pos.le, show (1 / 4 : ℝ) * (1 - α) = (1 - α) / 4 by ring] at hpow
  exact h.trans (mul_le_mul_of_nonneg_left hpow (by positivity))

private lemma fold_b_sum (M Bmax : ℕ) (Ssub : Finset ℤ) (g : ℕ → ℝ)
    (hg : ∀ k, 0 ≤ g k) (hSsub : ∀ b ∈ Ssub, M ≤ b.natAbs ∧ b.natAbs ≤ Bmax) :
    (∑ b ∈ Ssub, g b.natAbs) ≤ 2 * ∑ k ∈ Finset.Icc M Bmax, g k := by
  classical
  have hmaps_k : ∀ b ∈ Ssub, b.natAbs ∈ Finset.Icc M Bmax := fun b hb => Finset.mem_Icc.mpr (hSsub b hb)
  rw [← Finset.sum_fiberwise_of_maps_to (g := Int.natAbs) hmaps_k, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hconst : (∑ b ∈ Ssub.filter (fun b => b.natAbs = k), g b.natAbs) =
      ((Ssub.filter (fun b => b.natAbs = k)).card : ℝ) * g k := by
    calc (∑ b ∈ Ssub.filter (fun b => b.natAbs = k), g b.natAbs)
        = ∑ _b ∈ Ssub.filter (fun b => b.natAbs = k), g k :=
          Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.mp hb).2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  refine mul_le_mul_of_nonneg_right ?_ (hg k)
  have hsub2 : Ssub.filter (fun b => b.natAbs = k) ⊆ {(k : ℤ), -(k : ℤ)} := by
    intro b hb
    have hk : b.natAbs = k := (Finset.mem_filter.mp hb).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases Int.natAbs_eq b with hpos | hneg
    · left; omega
    · right; omega
  have hcard2 : (Ssub.filter (fun b => b.natAbs = k)).card ≤ 2 :=
    (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by simp))
  exact_mod_cast hcard2

private lemma neg_bound_R1 (Y : ℕ) (hY : 1 ≤ Y) (R1 : Finset (ℤ × ℤ × ℤ × ℤ))
    (hR1 : ∀ f ∈ R1, isRedNeg Y f ∧ f.2.1.natAbs ≤ 12 * f.1.toNat) :
    (R1.card : ℝ) ≤ 250000 * (Y : ℝ) := by
  classical
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  set YR : ℝ := (Y : ℝ)
  set Amax : ℕ := Nat.floor (YR ^ (1 / 4 : ℝ))
  set Bmax : ℕ := Nat.floor (2 * YR ^ (1 / 4 : ℝ))
  set Cbound : ℤ := (Y : ℤ) + (Bmax : ℤ) + (Amax : ℤ) + 2
  have hAfl : (Amax : ℝ) ≤ YR ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  let T1 : Finset (ℕ × ℤ × ℤ) :=
    (Finset.Icc 1 Amax ×ˢ (Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ) ×ˢ Finset.Icc (-Cbound) Cbound)).filter
      fun t => t.2.1.natAbs ≤ 12 * t.1 ∧ -(12 * (t.1 : ℝ)) ≤ (t.2.2 : ℝ) ∧
        (t.2.2 : ℝ) ≤ (YR / (t.1 : ℝ)) ^ (1 / 3 : ℝ) + 13 * (t.1 : ℝ)
  have hmaps1 : ∀ f ∈ R1, (f.1.toNat, f.2.1, f.2.2.1) ∈ T1 := by
    rintro ⟨a, b, c, d⟩ hf
    obtain ⟨hred, hb12⟩ := hR1 (a, b, c, d) hf
    have ha : 1 ≤ a := hred.1
    obtain ⟨ha_le, hb_le, ⟨C, _, hC_le, _, hc_lo, hc_hi⟩, _, _⟩ := isRedNeg_bounds Y hY a b c d hred
    have ha_eq : (a.toNat : ℝ) = (a : ℝ) := toNat_cast_real (by omega)
    have ha_nat : a.toNat ≤ Amax := Nat.le_floor (by rw [ha_eq]; exact ha_le)
    have hb_nat : b.natAbs ≤ Bmax := Nat.le_floor (by rw [natAbs_cast_real]; exact hb_le)
    have hC_leY : C ≤ YR := by
      have h1 : (YR / (a : ℝ)) ^ (1 / 3 : ℝ) ≤ YR ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (div_le_self hY_pos.le (show (1 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha)) (by norm_num)
      exact hC_le.trans (h1.trans ((Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one YR)))
    have hb_abs : |(b : ℝ)| ≤ 12 * (a.toNat : ℝ) := by
      rw [← natAbs_cast_real]; exact_mod_cast hb12
    have hb_absB : |(b : ℝ)| ≤ (Bmax : ℝ) := by rw [← natAbs_cast_real]; exact_mod_cast hb_nat
    have hb_leB : -(Bmax : ℤ) ≤ b ∧ b ≤ (Bmax : ℤ) :=
      abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hb_nat)
    have haR : (a : ℝ) ≤ (Amax : ℝ) := by rw [← ha_eq]; exact_mod_cast ha_nat
    have hc_int : -Cbound ≤ c ∧ c ≤ Cbound := by
      constructor
      · exact Int.cast_le (R := ℝ).mp (by dsimp only [Cbound]; push_cast; linarith)
      · exact Int.cast_le (R := ℝ).mp (by dsimp only [Cbound]; push_cast; linarith)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ha_nat⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hb_leB, Finset.mem_Icc.mpr hc_int⟩⟩,
      hb12, by dsimp only; linarith, by dsimp only; rw [ha_eq]; linarith⟩
  have hR1_eq : (R1.card : ℝ) = ∑ t ∈ T1, ((R1.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := fun f : ℤ × ℤ × ℤ × ℤ => (f.1.toNat, f.2.1, f.2.2.1)) hmaps1
  rw [hR1_eq]
  have hpt1 : ∀ t ∈ T1, ((R1.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = t).card : ℝ) ≤
      320 * (YR / (t.1 : ℝ)) ^ (1 / 3 : ℝ) := by
    rintro ⟨a, b, c⟩ ht
    obtain ⟨htbox, hb12, hclo, hchi⟩ := Finset.mem_filter.mp ht
    dsimp only at hb12 hclo hchi ⊢
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_product.mp htbox).1).1
    have haA : a ≤ Amax := (Finset.mem_Icc.mp (Finset.mem_product.mp htbox).1).2
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have ha_le : (a : ℝ) ≤ YR ^ (1 / 4 : ℝ) := (by exact_mod_cast haA : (a : ℝ) ≤ (Amax : ℝ)).trans hAfl
    have ha_le_Y3 : (a : ℝ) ≤ (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := by
      have h1 : (a : ℝ) ^ 4 ≤ YR := by
        have := pow_le_pow_left₀ ha_pos.le ha_le 4
        rw [← Real.rpow_natCast (YR ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hY_pos.le] at this; norm_num at this; exact this
      have h2 : (a : ℝ) ^ 3 ≤ YR / (a : ℝ) := (le_div_iff₀ ha_pos).mpr (by linarith)
      have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le] at h3; norm_num at h3; exact h3
    let Fib := R1.filter fun f => (f.1.toNat, f.2.1, f.2.2.1) = (a, b, c)
    let Sd := Fib.image fun f => f.2.2.2
    have hceq : Fib.card = Sd.card := by
      refine (Finset.card_image_of_injOn ?_).symm
      intro f1 hf1 f2 hf2 hd
      have h1 := (Finset.mem_filter.mp hf1).2; have h2 := (Finset.mem_filter.mp hf2).2
      have ha1p : 1 ≤ f1.1 := (hR1 f1 (Finset.mem_filter.mp hf1).1).1.1
      have ha2p : 1 ≤ f2.1 := (hR1 f2 (Finset.mem_filter.mp hf2).1).1.1
      rcases f1 with ⟨a1, b1, c1, d1⟩; rcases f2 with ⟨a2, b2, c2, d2⟩
      simp only [Prod.mk.injEq] at h1 h2 hd
      have hae : a1 = a2 := by omega
      rcases h1 with ⟨_, rfl, rfl⟩; rcases h2 with ⟨_, hb2, hc2⟩; rw [hae, hb2, hc2, hd]
    change (Fib.card : ℝ) ≤ _
    rw [hceq]
    have hbd := card_d_neg_bound1 Y hY a ha1 b c Sd fun d hd => by
      rcases Finset.mem_image.mp hd with ⟨⟨a1, b1, c1, d1⟩, hf, rfl⟩
      obtain ⟨hfR1, hEq⟩ := Finset.mem_filter.mp hf
      have hred := (hR1 (a1, b1, c1, d1) hfR1).1
      have ha1p : 1 ≤ a1 := hred.1
      simp only [Prod.mk.injEq] at hEq
      have hae : a1 = (a : ℤ) := by omega
      rcases hEq with ⟨_, rfl, rfl⟩; subst hae; exact hred
    have hb2_le : (b : ℝ) ^ 2 / (a : ℝ) ≤ 144 * (a : ℝ) := by
      have hbR : |(b : ℝ)| ≤ 12 * (a : ℝ) := by rw [← natAbs_cast_real]; exact_mod_cast hb12
      have hb2 : (b : ℝ) ^ 2 ≤ 144 * (a : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (b : ℝ)]
      exact (div_le_iff₀ ha_pos).mpr (by linarith)
    have hc_max : max 0 (c : ℝ) ≤ (YR / (a : ℝ)) ^ (1 / 3 : ℝ) + 13 * (a : ℝ) := max_le (by positivity) hchi
    linarith
  have hmaps_a : ∀ t ∈ T1, t.1 ∈ Finset.Icc 1 Amax := fun t ht => (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  refine (Finset.sum_le_sum hpt1).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : ℕ × ℤ × ℤ => t.1) hmaps_a]
  have hfib_a : ∀ a ∈ Finset.Icc 1 Amax,
      (∑ t ∈ T1.filter (fun t => t.1 = a), 320 * (YR / (t.1 : ℝ)) ^ (1 / 3 : ℝ)) ≤ 216000 * YR ^ (3 / 4 : ℝ) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haA : a ≤ Amax := (Finset.mem_Icc.mp ha).2
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have ha_le : (a : ℝ) ≤ YR ^ (1 / 4 : ℝ) := (by exact_mod_cast haA : (a : ℝ) ≤ (Amax : ℝ)).trans hAfl
    have ha_le_Y3 : (a : ℝ) ≤ (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := by
      have h1 : (a : ℝ) ^ 4 ≤ YR := by
        have := pow_le_pow_left₀ ha_pos.le ha_le 4
        rw [← Real.rpow_natCast (YR ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hY_pos.le] at this; norm_num at this; exact this
      have h2 : (a : ℝ) ^ 3 ≤ YR / (a : ℝ) := (le_div_iff₀ ha_pos).mpr (by linarith)
      have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le] at h3; norm_num at h3; exact h3
    have hconst : (∑ t ∈ T1.filter (fun t => t.1 = a), 320 * (YR / (t.1 : ℝ)) ^ (1 / 3 : ℝ)) =
        ((T1.filter (fun t => t.1 = a)).card : ℝ) * (320 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) := by
      calc (∑ t ∈ T1.filter (fun t => t.1 = a), _)
          = ∑ _t ∈ T1.filter (fun t => t.1 = a), 320 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) :=
            Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    set Lc : ℝ := -(12 * (a : ℝ))
    set Uc : ℝ := (YR / (a : ℝ)) ^ (1 / 3 : ℝ) + 13 * (a : ℝ)
    have hcard_bc : ((T1.filter (fun t => t.1 = a)).card : ℝ) ≤
        (25 * (a : ℝ)) * (27 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) := by
      let Sbc := (T1.filter fun t => t.1 = a).image fun t => (t.2.1, t.2.2)
      have hceq : (T1.filter fun t => t.1 = a).card = Sbc.card := by
        refine (Finset.card_image_of_injOn ?_).symm
        intro t1 ht1 t2 ht2 hEq
        have h1 := (Finset.mem_filter.mp ht1).2; have h2 := (Finset.mem_filter.mp ht2).2
        rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩
        simp only [Prod.mk.injEq] at h1 h2 hEq; rw [h1, h2, hEq.1, hEq.2]
      rw [hceq]
      have hsub : Sbc ⊆ Finset.Icc (-(12 * (a : ℤ))) (12 * (a : ℤ)) ×ˢ Finset.Icc ⌈Lc⌉ ⌊Uc⌋ := by
        intro bc hbc
        rcases Finset.mem_image.mp hbc with ⟨⟨a1, b1, c1⟩, ht, hEq⟩
        obtain ⟨ht1, haeq⟩ := Finset.mem_filter.mp ht
        dsimp only at haeq; subst haeq
        obtain ⟨_, hb12, hclo, hchi⟩ := Finset.mem_filter.mp ht1
        dsimp only at hb12 hclo hchi
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hclo, Int.le_floor.mpr hchi⟩⟩
      have hcard1 : (Sbc.card : ℝ) ≤
          ((Finset.Icc (-(12 * (a : ℤ))) (12 * (a : ℤ))).card : ℝ) *
          ((Finset.Icc ⌈Lc⌉ ⌊Uc⌋).card : ℝ) := by
        have := Finset.card_le_card hsub; rw [Finset.card_product] at this; exact_mod_cast this
      have hB_c : ((Finset.Icc (-(12 * (a : ℤ))) (12 * (a : ℤ))).card : ℝ) ≤ 25 * (a : ℝ) := by
        have hnat : (Finset.Icc (-(12 * (a : ℤ))) (12 * (a : ℤ))).card = 24 * a + 1 := by
          simp only [Int.card_Icc]; omega
        rw [hnat]; push_cast; linarith
      have hC_c : ((Finset.Icc ⌈Lc⌉ ⌊Uc⌋).card : ℝ) ≤ 27 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := by
        have h1 := card_int_in_interval_le Lc Uc (by dsimp only [Lc, Uc]; linarith)
          (Finset.Icc ⌈Lc⌉ ⌊Uc⌋) fun x hx => by
            have := Finset.mem_Icc.mp hx
            exact ⟨(Int.le_ceil Lc).trans (by exact_mod_cast this.1),
              (by exact_mod_cast this.2 : (x : ℝ) ≤ (⌊Uc⌋ : ℝ)).trans (Int.floor_le Uc)⟩
        dsimp only [Lc, Uc] at h1; linarith
      exact hcard1.trans (mul_le_mul hB_c hC_c (Nat.cast_nonneg _) (by positivity))
    have hmul : ((25 * (a : ℝ)) * (27 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ))) *
        (320 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) ≤ 216000 * YR ^ (3 / 4 : ℝ) := by
      have h23 : (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) =
          YR ^ (2 / 3 : ℝ) * (a : ℝ) ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_add (by positivity), show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num,
          Real.div_rpow hY_pos.le ha_pos.le, div_eq_mul_inv, ← Real.rpow_neg ha_pos.le]
      have ha13 : (a : ℝ) * (a : ℝ) ^ (-(2 / 3 : ℝ)) = (a : ℝ) ^ (1 / 3 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (a : ℝ)]; rw [← Real.rpow_add ha_pos]; congr 1; norm_num
      have ha13_le : (a : ℝ) ^ (1 / 3 : ℝ) ≤ YR ^ (1 / 12 : ℝ) := by
        have := Real.rpow_le_rpow ha_pos.le ha_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_mul hY_pos.le] at this; norm_num at this; exact this
      have hY34 : YR ^ (2 / 3 : ℝ) * YR ^ (1 / 12 : ℝ) = YR ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hY_pos]; congr 1; norm_num
      calc ((25 * (a : ℝ)) * (27 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ))) * (320 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ))
          = 216000 * ((a : ℝ) * ((YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (YR / (a : ℝ)) ^ (1 / 3 : ℝ))) := by ring
        _ = 216000 * (YR ^ (2 / 3 : ℝ) * ((a : ℝ) * (a : ℝ) ^ (-(2 / 3 : ℝ)))) := by rw [h23]; ring
        _ = 216000 * (YR ^ (2 / 3 : ℝ) * (a : ℝ) ^ (1 / 3 : ℝ)) := by rw [ha13]
        _ ≤ 216000 * (YR ^ (2 / 3 : ℝ) * YR ^ (1 / 12 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha13_le (by positivity)) (by norm_num)
        _ = 216000 * YR ^ (3 / 4 : ℝ) := by rw [hY34]
    exact (mul_le_mul_of_nonneg_right hcard_bc (by positivity)).trans hmul
  calc (∑ a ∈ Finset.Icc 1 Amax, ∑ t ∈ T1.filter (fun t => t.1 = a), 320 * (YR / (t.1 : ℝ)) ^ (1 / 3 : ℝ))
      ≤ ∑ _a ∈ Finset.Icc 1 Amax, 216000 * YR ^ (3 / 4 : ℝ) := Finset.sum_le_sum hfib_a
    _ = ((Finset.Icc 1 Amax).card : ℝ) * (216000 * YR ^ (3 / 4 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ YR ^ (1 / 4 : ℝ) * (216000 * YR ^ (3 / 4 : ℝ)) := by
        rw [Nat.card_Icc]; have : Amax + 1 - 1 = Amax := by omega
        rw [this]; exact mul_le_mul_of_nonneg_right hAfl (by positivity)
    _ = 216000 * (YR ^ (1 / 4 : ℝ) * YR ^ (3 / 4 : ℝ)) := by ring
    _ = 216000 * YR := by rw [← Real.rpow_add hY_pos]; norm_num
    _ ≤ 250000 * YR := by linarith

private lemma neg_bound_R2_inner (Y : ℕ) (hY : 1 ≤ Y) (a : ℕ) (ha : 1 ≤ a) :
    let YR : ℝ := (Y : ℝ)
    let Bmax : ℕ := Nat.floor (2 * YR ^ (1 / 4 : ℝ))
    (∑ k ∈ Finset.Icc 1 Bmax,
      let Chi := min ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4)
      (4 * (k : ℝ) + Chi) * (2 + min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3))) ≤
      40 * YR ^ (3 / 4 : ℝ) + 132 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) +
        72 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
  classical
  dsimp only
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  set YR : ℝ := (Y : ℝ)
  set Bmax : ℕ := Nat.floor (2 * YR ^ (1 / 4 : ℝ))
  have hBfl : (Bmax : ℝ) ≤ 2 * YR ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  set T6 : ℝ := ((a : ℝ) ^ 2 * YR) ^ (1 / 6 : ℝ)
  set T5 : ℝ := ((a : ℝ) * YR) ^ (1 / 5 : ℝ)
  have hT6_pos : 0 < T6 := Real.rpow_pos_of_pos (by positivity) _
  have hT5_pos : 0 < T5 := Real.rpow_pos_of_pos (by positivity) _
  let g : ℕ → ℝ := fun k =>
    let Chi := min ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4)
    (4 * (k : ℝ) + Chi) * (2 + min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3))
  have hpt_g : ∀ k ∈ Finset.Icc 1 Bmax, g k ≤
      (8 * (k : ℝ) + 2 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) +
      (if (k : ℝ) ≤ T5 then 16 * (k : ℝ) ^ 3 / (a : ℝ) else 8 * YR * (k : ℝ) ^ (-2 : ℝ)) +
      (if (k : ℝ) ≤ T6 then 4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (k : ℝ) ^ 2 / (a : ℝ) else 0) +
      (if ¬ ((k : ℝ) ≤ T6) then 64 * YR * (k : ℝ) ^ (-2 : ℝ) else 0) +
      (if ¬ ((k : ℝ) ≤ T5) then 32 * (a : ℝ) * YR ^ 2 * (k : ℝ) ^ (-7 : ℝ) else 0) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hne_k : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hne_a : (a : ℝ) ≠ 0 := ha_pos.ne'
    have hk_neg2 : (k : ℝ) ^ (-2 : ℝ) = ((k : ℝ) ^ 2)⁻¹ := by rw [Real.rpow_neg hk_pos.le]; norm_num
    have hk_neg7 : (k : ℝ) ^ (-7 : ℝ) = ((k : ℝ) ^ 7)⁻¹ := by rw [Real.rpow_neg hk_pos.le]; norm_num
    dsimp only [g]
    set Chi := min ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4)
    set m := min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3)
    have h1 : (4 * (k : ℝ) + Chi) * 2 ≤ 8 * (k : ℝ) + 2 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := by
      have : Chi ≤ (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := min_le_left _ _; linarith
    have h2 : (4 * (k : ℝ)) * m ≤
        if (k : ℝ) ≤ T5 then 16 * (k : ℝ) ^ 3 / (a : ℝ) else 8 * YR * (k : ℝ) ^ (-2 : ℝ) := by
      split_ifs
      · have := mul_le_mul_of_nonneg_left (min_le_left (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3))
          (by positivity : (0 : ℝ) ≤ 4 * (k : ℝ))
        have hrew : 4 * (k : ℝ) * (4 * (k : ℝ) ^ 2 / (a : ℝ)) = 16 * (k : ℝ) ^ 3 / (a : ℝ) := by ring
        linarith
      · have := mul_le_mul_of_nonneg_left (min_le_right (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3))
          (by positivity : (0 : ℝ) ≤ 4 * (k : ℝ))
        have hrew : 4 * (k : ℝ) * (2 * YR / (k : ℝ) ^ 3) = 8 * YR * (k : ℝ) ^ (-2 : ℝ) := by
          rw [hk_neg2]; field_simp [hne_k]; ring
        linarith
    have h3 : Chi * m ≤
        (if (k : ℝ) ≤ T6 then 4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (k : ℝ) ^ 2 / (a : ℝ) else 0) +
        (if ¬ ((k : ℝ) ≤ T6) then 64 * YR * (k : ℝ) ^ (-2 : ℝ) else 0) +
        (if ¬ ((k : ℝ) ≤ T5) then 32 * (a : ℝ) * YR ^ 2 * (k : ℝ) ^ (-7 : ℝ) else 0) := by
      have hm_nn : 0 ≤ m := le_min (by positivity) (by positivity)
      by_cases h6 : (k : ℝ) ≤ T6
      · rw [if_pos h6, if_neg (not_not.mpr h6)]
        have ha1' := mul_le_mul (min_le_left ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4))
          (min_le_left (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3)) hm_nn (by positivity)
        have hrew : (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (4 * (k : ℝ) ^ 2 / (a : ℝ)) =
            4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (k : ℝ) ^ 2 / (a : ℝ) := by ring
        have hnn3 : 0 ≤ if ¬ ((k : ℝ) ≤ T5) then 32 * (a : ℝ) * YR ^ 2 * (k : ℝ) ^ (-7 : ℝ) else 0 := by
          split_ifs <;> positivity
        linarith
      · rw [if_neg h6, if_pos h6]
        by_cases h5 : (k : ℝ) ≤ T5
        · rw [if_neg (not_not.mpr h5)]
          have ha2' := mul_le_mul (min_le_right ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4))
            (min_le_left (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3)) hm_nn (by positivity)
          have hrew : (16 * (a : ℝ) * YR / (k : ℝ) ^ 4) * (4 * (k : ℝ) ^ 2 / (a : ℝ)) =
              64 * YR * (k : ℝ) ^ (-2 : ℝ) := by rw [hk_neg2]; field_simp [hne_k, hne_a]; ring
          linarith
        · rw [if_pos h5]
          have ha3' := mul_le_mul (min_le_right ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4))
            (min_le_right (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3)) hm_nn (by positivity)
          have hrew : (16 * (a : ℝ) * YR / (k : ℝ) ^ 4) * (2 * YR / (k : ℝ) ^ 3) =
              32 * (a : ℝ) * YR ^ 2 * (k : ℝ) ^ (-7 : ℝ) := by rw [hk_neg7]; field_simp [hne_k]; ring
          have hnn2 : 0 ≤ 64 * YR * (k : ℝ) ^ (-2 : ℝ) := by positivity
          linarith
    have hexp : (4 * (k : ℝ) + Chi) * (2 + m) = (4 * (k : ℝ) + Chi) * 2 + (4 * (k : ℝ)) * m + Chi * m := by ring
    linarith
  have hI0 : (∑ k ∈ Finset.Icc 1 Bmax, (8 * (k : ℝ) + 2 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ))) ≤ 40 * YR ^ (3 / 4 : ℝ) := by
    have hpt : ∀ k ∈ Finset.Icc 1 Bmax, 8 * (k : ℝ) + 2 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) ≤ 18 * YR ^ (1 / 2 : ℝ) := by
      intro k hk
      have hk_le : (k : ℝ) ≤ 2 * YR ^ (1 / 4 : ℝ) :=
        (by exact_mod_cast (Finset.mem_Icc.mp hk).2 : (k : ℝ) ≤ (Bmax : ℝ)).trans hBfl
      have h1 : YR ^ (1 / 4 : ℝ) ≤ YR ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      have h2 : (YR / (a : ℝ)) ^ (1 / 3 : ℝ) ≤ YR ^ (1 / 2 : ℝ) := by
        have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
        exact (Real.rpow_le_rpow (by positivity) (div_le_self hY_pos.le ha1R) (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans
          (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
      linarith
    calc (∑ k ∈ Finset.Icc 1 Bmax, _)
        ≤ ∑ _k ∈ Finset.Icc 1 Bmax, 18 * YR ^ (1 / 2 : ℝ) := Finset.sum_le_sum hpt
      _ = ((Finset.Icc 1 Bmax).card : ℝ) * (18 * YR ^ (1 / 2 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * YR ^ (1 / 4 : ℝ)) * (18 * YR ^ (1 / 2 : ℝ)) := by
          rw [Nat.card_Icc]; have : Bmax + 1 - 1 = Bmax := by omega
          rw [this]; exact mul_le_mul_of_nonneg_right hBfl (by positivity)
      _ = 36 * (YR ^ (1 / 4 : ℝ) * YR ^ (1 / 2 : ℝ)) := by ring
      _ = 36 * YR ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hY_pos]; congr 1; norm_num
      _ ≤ 40 * YR ^ (3 / 4 : ℝ) := by linarith [Real.rpow_nonneg hY_pos.le (3 / 4 : ℝ)]
  have hI1 : (∑ k ∈ Finset.Icc 1 Bmax,
      if (k : ℝ) ≤ T5 then 16 * (k : ℝ) ^ 3 / (a : ℝ) else 8 * YR * (k : ℝ) ^ (-2 : ℝ)) ≤
      32 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 Bmax) (fun k : ℕ => (k : ℝ) ≤ T5)]
    set K5 : ℕ := Nat.floor T5
    have hleft : (∑ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T5),
        if (k : ℝ) ≤ T5 then 16 * (k : ℝ) ^ 3 / (a : ℝ) else 8 * YR * (k : ℝ) ^ (-2 : ℝ)) ≤
        16 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have hpt : ∀ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T5),
          (if (k : ℝ) ≤ T5 then 16 * (k : ℝ) ^ 3 / (a : ℝ) else 8 * YR * (k : ℝ) ^ (-2 : ℝ)) ≤
          16 * T5 ^ 3 / (a : ℝ) := by
        intro k hk; have hle := (Finset.mem_filter.mp hk).2; rw [if_pos hle]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg k) hle 3) (by norm_num)) ha_pos.le
      have hsub : (Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T5) ⊆ Finset.Icc 1 K5 := fun k hk =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1, Nat.le_floor (Finset.mem_filter.mp hk).2⟩
      have hcard : (((Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T5)).card : ℝ) ≤ T5 := by
        have h1 := Finset.card_le_card hsub; rw [Nat.card_Icc] at h1
        have h2 : K5 + 1 - 1 = K5 := by omega
        rw [h2] at h1
        exact (by exact_mod_cast h1 : _ ≤ (K5 : ℝ)).trans (Nat.floor_le hT5_pos.le)
      have hT54 : T5 * (16 * T5 ^ 3 / (a : ℝ)) = 16 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
        have h1 : T5 ^ 4 = (a : ℝ) ^ (4 / 5 : ℝ) * YR ^ (4 / 5 : ℝ) := by
          dsimp only [T5]
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
            show (1 / 5 : ℝ) * (4 : ℕ) = 4 / 5 by norm_num, Real.mul_rpow ha_pos.le hY_pos.le]
        have h2 : (a : ℝ) ^ (4 / 5 : ℝ) / (a : ℝ) = (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one (a : ℝ), ← Real.rpow_add ha_pos]; congr 1; norm_num
        calc T5 * (16 * T5 ^ 3 / (a : ℝ)) = 16 * (T5 ^ 4 / (a : ℝ)) := by ring
          _ = 16 * YR ^ (4 / 5 : ℝ) * ((a : ℝ) ^ (4 / 5 : ℝ) / (a : ℝ)) := by rw [h1]; ring
          _ = 16 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [h2]
      calc (∑ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T5), _)
          ≤ ∑ _k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T5), (16 * T5 ^ 3 / (a : ℝ)) := Finset.sum_le_sum hpt
        _ = (((Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T5)).card : ℝ) * (16 * T5 ^ 3 / (a : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ T5 * (16 * T5 ^ 3 / (a : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 16 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := hT54
    have hright : (∑ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => ¬ ((k : ℝ) ≤ T5)),
        if (k : ℝ) ≤ T5 then 16 * (k : ℝ) ^ 3 / (a : ℝ) else 8 * YR * (k : ℝ) ^ (-2 : ℝ)) ≤
        16 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
      set M5 : ℕ := max 1 (Nat.ceil T5)
      have hsub : (Finset.Icc 1 Bmax).filter (fun k : ℕ => ¬ ((k : ℝ) ≤ T5)) ⊆ Finset.Icc M5 Bmax := fun k hk =>
        Finset.mem_Icc.mpr ⟨max_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
          (Nat.ceil_le.mpr (lt_of_not_ge (Finset.mem_filter.mp hk).2).le),
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2⟩
      have heq : (∑ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => ¬ ((k : ℝ) ≤ T5)),
          if (k : ℝ) ≤ T5 then 16 * (k : ℝ) ^ 3 / (a : ℝ) else 8 * YR * (k : ℝ) ^ (-2 : ℝ)) =
          8 * YR * ∑ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => ¬ ((k : ℝ) ≤ T5)), (k : ℝ) ^ (-2 : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.mem_filter.mp hk).2]
      rw [heq]
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (k : ℝ) ^ (-2 : ℝ)) hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      have h2 := sum_rpow_neg_tail_le 2 (by norm_num) M5 Bmax (le_max_left _ _)
      have hM5_ge : T5 ≤ (M5 : ℝ) := (Nat.le_ceil T5).trans (by exact_mod_cast le_max_right 1 _)
      have hM5_inv : (M5 : ℝ) ^ (1 - 2 : ℝ) ≤ T5 ^ (-1 : ℝ) := by
        norm_num; rw [Real.rpow_neg_one, Real.rpow_neg_one]; exact inv_anti₀ hT5_pos hM5_ge
      have hcomb : 8 * YR * (2 * T5 ^ (-1 : ℝ)) = 16 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
        dsimp only [T5]
        rw [← Real.rpow_mul (by positivity), show (1 / 5 : ℝ) * -1 = -(1 / 5 : ℝ) by norm_num,
          Real.mul_rpow ha_pos.le hY_pos.le]
        have hY45 : YR * YR ^ (-(1 / 5 : ℝ)) = YR ^ (4 / 5 : ℝ) := by
          nth_rw 1 [← Real.rpow_one YR]; rw [← Real.rpow_add hY_pos]; congr 1; norm_num
        calc 8 * YR * (2 * ((a : ℝ) ^ (-(1 / 5 : ℝ)) * YR ^ (-(1 / 5 : ℝ))))
            = 16 * (YR * YR ^ (-(1 / 5 : ℝ))) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by ring
          _ = 16 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [hY45]
      have h21 : (2 / (2 - 1 : ℝ)) = 2 := by norm_num
      rw [h21] at h2
      calc 8 * YR * ∑ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => ¬ ((k : ℝ) ≤ T5)), (k : ℝ) ^ (-2 : ℝ)
          ≤ 8 * YR * ∑ k ∈ Finset.Icc M5 Bmax, (k : ℝ) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 8 * YR * (2 * (M5 : ℝ) ^ (1 - 2 : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ 8 * YR * (2 * T5 ^ (-1 : ℝ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM5_inv (by norm_num)) (by positivity)
        _ = 16 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := hcomb
    linarith
  have hI2 : (∑ k ∈ Finset.Icc 1 Bmax,
      if (k : ℝ) ≤ T6 then 4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (k : ℝ) ^ 2 / (a : ℝ) else 0) ≤
      4 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [← Finset.sum_filter]; set K6 : ℕ := Nat.floor T6
    have hsub : (Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T6) ⊆ Finset.Icc 1 K6 := fun k hk =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1, Nat.le_floor (Finset.mem_filter.mp hk).2⟩
    have hcard : (((Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T6)).card : ℝ) ≤ T6 := by
      have h1 := Finset.card_le_card hsub; rw [Nat.card_Icc] at h1
      have h2 : K6 + 1 - 1 = K6 := by omega
      rw [h2] at h1
      exact (by exact_mod_cast h1 : _ ≤ (K6 : ℝ)).trans (Nat.floor_le hT6_pos.le)
    have hpt : ∀ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T6),
        4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (k : ℝ) ^ 2 / (a : ℝ) ≤
        4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * T6 ^ 2 / (a : ℝ) := fun k hk =>
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg k) (Finset.mem_filter.mp hk).2 2) (by positivity)) ha_pos.le
    have hT63 : T6 * (4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * T6 ^ 2 / (a : ℝ)) =
        4 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have h1 : T6 ^ 3 = (a : ℝ) * YR ^ (1 / 2 : ℝ) := by
        dsimp only [T6]
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
          show (1 / 6 : ℝ) * (3 : ℕ) = 1 / 2 by norm_num, Real.mul_rpow (by positivity) hY_pos.le,
          ← Real.rpow_natCast (a : ℝ) 2, ← Real.rpow_mul ha_pos.le]; norm_num
      rw [Real.div_rpow hY_pos.le ha_pos.le]
      have hY56 : YR ^ (1 / 3 : ℝ) * YR ^ (1 / 2 : ℝ) = YR ^ (5 / 6 : ℝ) := by
        rw [← Real.rpow_add hY_pos]; congr 1; norm_num
      have ha_ne : (a : ℝ) ≠ 0 := ha_pos.ne'
      calc T6 * (4 * (YR ^ (1 / 3 : ℝ) / (a : ℝ) ^ (1 / 3 : ℝ)) * T6 ^ 2 / (a : ℝ))
          = 4 * (YR ^ (1 / 3 : ℝ) / (a : ℝ) ^ (1 / 3 : ℝ)) * (T6 ^ 3 / (a : ℝ)) := by ring
        _ = 4 * (YR ^ (1 / 3 : ℝ) * YR ^ (1 / 2 : ℝ)) * ((a : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by rw [h1]; field_simp [ha_ne]
        _ = 4 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [hY56, ← Real.rpow_neg ha_pos.le]
    calc (∑ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T6), _)
        ≤ ∑ _k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T6),
            (4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * T6 ^ 2 / (a : ℝ)) := Finset.sum_le_sum hpt
      _ = (((Finset.Icc 1 Bmax).filter (fun k : ℕ => (k : ℝ) ≤ T6)).card : ℝ) *
            (4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * T6 ^ 2 / (a : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T6 * (4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * T6 ^ 2 / (a : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := hT63
  have hI3 : (∑ k ∈ Finset.Icc 1 Bmax,
      if ¬ ((k : ℝ) ≤ T6) then 64 * YR * (k : ℝ) ^ (-2 : ℝ) else 0) ≤
      128 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]; set M6 : ℕ := max 1 (Nat.ceil T6)
    have hsub : (Finset.Icc 1 Bmax).filter (fun k : ℕ => ¬ ((k : ℝ) ≤ T6)) ⊆ Finset.Icc M6 Bmax := fun k hk =>
      Finset.mem_Icc.mpr ⟨max_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        (Nat.ceil_le.mpr (lt_of_not_ge (Finset.mem_filter.mp hk).2).le),
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (k : ℝ) ^ (-2 : ℝ)) hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h2 := sum_rpow_neg_tail_le 2 (by norm_num) M6 Bmax (le_max_left _ _)
    have hM6_ge : T6 ≤ (M6 : ℝ) := (Nat.le_ceil T6).trans (by exact_mod_cast le_max_right 1 _)
    have hM6_inv : (M6 : ℝ) ^ (1 - 2 : ℝ) ≤ T6 ^ (-1 : ℝ) := by
      norm_num; rw [Real.rpow_neg_one, Real.rpow_neg_one]; exact inv_anti₀ hT6_pos hM6_ge
    have hcomb : 64 * YR * (2 * T6 ^ (-1 : ℝ)) = 128 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by
      dsimp only [T6]
      rw [← Real.rpow_mul (by positivity), show (1 / 6 : ℝ) * -1 = -(1 / 6 : ℝ) by norm_num,
        Real.mul_rpow (by positivity) hY_pos.le, ← Real.rpow_natCast (a : ℝ) 2, ← Real.rpow_mul ha_pos.le]
      have h26 : ((2 : ℕ) : ℝ) * -(1 / 6 : ℝ) = -(1 / 3 : ℝ) := by norm_num
      have hY56 : YR * YR ^ (-(1 / 6 : ℝ)) = YR ^ (5 / 6 : ℝ) := by
        nth_rw 1 [← Real.rpow_one YR]; rw [← Real.rpow_add hY_pos]; congr 1; norm_num
      rw [h26]
      calc 64 * YR * (2 * ((a : ℝ) ^ (-(1 / 3 : ℝ)) * YR ^ (-(1 / 6 : ℝ))))
          = 128 * (YR * YR ^ (-(1 / 6 : ℝ))) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
        _ = 128 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [hY56]
    have h21 : (2 / (2 - 1 : ℝ)) = 2 := by norm_num
    rw [h21] at h2
    calc 64 * YR * ∑ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => ¬ ((k : ℝ) ≤ T6)), (k : ℝ) ^ (-2 : ℝ)
        ≤ 64 * YR * ∑ k ∈ Finset.Icc M6 Bmax, (k : ℝ) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 64 * YR * (2 * (M6 : ℝ) ^ (1 - 2 : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 64 * YR * (2 * T6 ^ (-1 : ℝ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM6_inv (by norm_num)) (by positivity)
      _ = 128 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := hcomb
  have hI4 : (∑ k ∈ Finset.Icc 1 Bmax,
      if ¬ ((k : ℝ) ≤ T5) then 32 * (a : ℝ) * YR ^ 2 * (k : ℝ) ^ (-7 : ℝ) else 0) ≤
      40 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]; set M5 : ℕ := max 1 (Nat.ceil T5)
    have hsub : (Finset.Icc 1 Bmax).filter (fun k : ℕ => ¬ ((k : ℝ) ≤ T5)) ⊆ Finset.Icc M5 Bmax := fun k hk =>
      Finset.mem_Icc.mpr ⟨max_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        (Nat.ceil_le.mpr (lt_of_not_ge (Finset.mem_filter.mp hk).2).le),
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (k : ℝ) ^ (-7 : ℝ)) hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h2 := sum_rpow_neg_tail_le 7 (by norm_num) M5 Bmax (le_max_left _ _)
    have hM5_ge : T5 ≤ (M5 : ℝ) := (Nat.le_ceil T5).trans (by exact_mod_cast le_max_right 1 _)
    have hM5_pow : (M5 : ℝ) ^ (1 - 7 : ℝ) ≤ T5 ^ (-6 : ℝ) := by
      have h17 : (1 : ℝ) - 7 = -6 := by norm_num
      rw [h17]
      exact Real.rpow_le_rpow_of_nonpos hT5_pos hM5_ge (by norm_num)
    have hcomb : 32 * (a : ℝ) * YR ^ 2 * ((7 / (7 - 1 : ℝ)) * T5 ^ (-6 : ℝ)) =
        (112 / 3 : ℝ) * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
      dsimp only [T5]
      rw [← Real.rpow_mul (by positivity), show (1 / 5 : ℝ) * -6 = -(6 / 5 : ℝ) by norm_num,
        Real.mul_rpow ha_pos.le hY_pos.le]
      have ha15 : (a : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ)) = (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
        nth_rw 1 [← Real.rpow_one (a : ℝ)]; rw [← Real.rpow_add ha_pos]; congr 1; norm_num
      have hY45 : YR ^ 2 * YR ^ (-(6 / 5 : ℝ)) = YR ^ (4 / 5 : ℝ) := by
        rw [← Real.rpow_natCast YR 2, ← Real.rpow_add hY_pos]; congr 1; norm_num
      calc 32 * (a : ℝ) * YR ^ 2 * ((7 / (7 - 1 : ℝ)) * ((a : ℝ) ^ (-(6 / 5 : ℝ)) * YR ^ (-(6 / 5 : ℝ))))
          = (32 * (7 / (7 - 1 : ℝ))) * (YR ^ 2 * YR ^ (-(6 / 5 : ℝ))) * ((a : ℝ) * (a : ℝ) ^ (-(6 / 5 : ℝ))) := by ring
        _ = (112 / 3 : ℝ) * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [hY45, ha15]; norm_num
    have hnn : 0 ≤ YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
    calc 32 * (a : ℝ) * YR ^ 2 * ∑ k ∈ (Finset.Icc 1 Bmax).filter (fun k : ℕ => ¬ ((k : ℝ) ≤ T5)), (k : ℝ) ^ (-7 : ℝ)
        ≤ 32 * (a : ℝ) * YR ^ 2 * ∑ k ∈ Finset.Icc M5 Bmax, (k : ℝ) ^ (-7 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 32 * (a : ℝ) * YR ^ 2 * ((7 / (7 - 1 : ℝ)) * (M5 : ℝ) ^ (1 - 7 : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 32 * (a : ℝ) * YR ^ 2 * ((7 / (7 - 1 : ℝ)) * T5 ^ (-6 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM5_pow (by norm_num)) (by positivity)
      _ = (112 / 3 : ℝ) * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := hcomb
      _ ≤ 40 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by linarith
  have hsum_k := Finset.sum_le_sum hpt_g
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_k
  linarith

private lemma neg_bound_R2 (Y : ℕ) (hY : 1 ≤ Y) (R2 : Finset (ℤ × ℤ × ℤ × ℤ))
    (hR2 : ∀ f ∈ R2, isRedNeg Y f ∧ ¬ (f.2.1.natAbs ≤ 12 * f.1.toNat) ∧
      (f.2.2.1 : ℝ) ≤ (f.2.1 : ℝ) ^ 2 / (6 * (f.1 : ℝ))) :
    (R2.card : ℝ) ≤ 20000 * (Y : ℝ) := by
  classical
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  set YR : ℝ := (Y : ℝ)
  set Amax : ℕ := Nat.floor (YR ^ (1 / 4 : ℝ))
  set Bmax : ℕ := Nat.floor (2 * YR ^ (1 / 4 : ℝ))
  have hAfl : (Amax : ℝ) ≤ YR ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  let AB2 := (Finset.Icc 1 Amax ×ˢ Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)).filter fun ab => ¬ (ab.2.natAbs ≤ 12 * ab.1)
  have hmaps2 : ∀ f ∈ R2, (f.1.toNat, f.2.1) ∈ AB2 := by
    rintro ⟨a, b, c, d⟩ hf
    obtain ⟨hred, hb12, _⟩ := hR2 (a, b, c, d) hf
    have ha : 1 ≤ a := hred.1
    obtain ⟨ha_le, hb_le, _, _, _⟩ := isRedNeg_bounds Y hY a b c d hred
    have ha_nat : a.toNat ≤ Amax := Nat.le_floor (by rw [toNat_cast_real (by omega)]; exact ha_le)
    have hb_nat : b.natAbs ≤ Bmax := Nat.le_floor (by rw [natAbs_cast_real]; exact hb_le)
    have hb_leB : -(Bmax : ℤ) ≤ b ∧ b ≤ (Bmax : ℤ) :=
      abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hb_nat)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ha_nat⟩,
      Finset.mem_Icc.mpr hb_leB⟩, hb12⟩
  have hR2_eq : (R2.card : ℝ) = ∑ ab ∈ AB2, ((R2.filter fun f => (f.1.toNat, f.2.1) = ab).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := fun f : ℤ × ℤ × ℤ × ℤ => (f.1.toNat, f.2.1)) hmaps2
  rw [hR2_eq]
  have hfib2 : ∀ ab ∈ AB2, ((R2.filter fun f => (f.1.toNat, f.2.1) = ab).card : ℝ) ≤
      let a := ab.1; let k := ab.2.natAbs
      let Chi := min ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4)
      (4 * (k : ℝ) + Chi) * (2 + min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3)) := by
    rintro ⟨a, b⟩ hab; dsimp only
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1).1
    have hb12 : 12 * a < b.natAbs := lt_of_not_ge (Finset.mem_filter.mp hab).2
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    set k : ℕ := b.natAbs
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk12 : 12 * (a : ℝ) < (k : ℝ) := by exact_mod_cast hb12
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hb_abs : |(b : ℝ)| = (k : ℝ) := (natAbs_cast_real b).symm
    set Chi : ℝ := min ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4)
    let F := R2.filter fun f => (f.1.toNat, f.2.1) = (a, b)
    let Sc := F.image fun f => f.2.2.1
    have hF_eq : (F.card : ℝ) = ∑ c ∈ Sc, ((F.filter fun f => f.2.2.1 = c).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := fun f : ℤ × ℤ × ℤ × ℤ => f.2.2.1)
        (fun f hf => Finset.mem_image_of_mem (fun f : ℤ × ℤ × ℤ × ℤ => f.2.2.1) hf)
    change (F.card : ℝ) ≤ _; rw [hF_eq]
    have hSc_card : (Sc.card : ℝ) ≤ 4 * (k : ℝ) + Chi := by
      have hlin := card_int_in_interval_le (-(k : ℝ)) (Chi + (k : ℝ) + (a : ℝ))
        (by have : 0 ≤ Chi := le_min (by positivity) (by positivity); linarith) Sc fun c hc => by
          rcases Finset.mem_image.mp hc with ⟨⟨a1, b1, c1, d1⟩, hf, rfl⟩
          obtain ⟨hfR2, hEq⟩ := Finset.mem_filter.mp hf
          have hred := (hR2 (a1, b1, c1, d1) hfR2).1
          have ha1p : 1 ≤ a1 := hred.1
          simp only [Prod.mk.injEq] at hEq
          have hae : a1 = (a : ℤ) := by omega
          have hbe : b1 = b := hEq.2
          subst a1; subst b1
          obtain ⟨_, _, ⟨C, _, hC1, hC2, hclo, hchi⟩, _, _⟩ := isRedNeg_bounds Y hY a b c1 d1 hred
          push_cast at hC1 hC2 hclo hchi
          have hC_Chi : C ≤ Chi := by
            refine le_min hC1 ?_
            have h2a : 2 * (a : ℝ) ≤ |(b : ℝ)| := by rw [hb_abs]; linarith
            have hb4 : (b : ℝ) ^ 4 = (k : ℝ) ^ 4 := by
              rw [show (b : ℝ) ^ 4 = ((b : ℝ) ^ 2) ^ 2 by ring, ← sq_abs (b : ℝ), hb_abs]; ring
            simpa [hb4] using hC2 h2a
          rw [hb_abs] at hclo hchi; exact ⟨hclo, by linarith⟩
      linarith
    have hpt_c : ∀ c ∈ Sc, ((F.filter fun f => f.2.2.1 = c).card : ℝ) ≤
        2 + min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3) := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨⟨a0, b0, c0, d0⟩, hf0, rfl⟩
      obtain ⟨hf0R2, hEq0⟩ := Finset.mem_filter.mp hf0
      obtain ⟨hred0, _, hc_le_b2⟩ := hR2 (a0, b0, c0, d0) hf0R2
      have ha0p : 1 ≤ a0 := hred0.1
      simp only [Prod.mk.injEq] at hEq0
      have ha0e : a0 = (a : ℤ) := by omega
      have hb0e : b0 = b := hEq0.2
      subst a0; subst b0
      have hb2_eq : (b : ℝ) ^ 2 = (k : ℝ) ^ 2 := by rw [← sq_abs, hb_abs]
      have hc_le : (c0 : ℝ) ≤ (k : ℝ) ^ 2 / (6 * (a : ℝ)) := by push_cast at hc_le_b2; rwa [hb2_eq] at hc_le_b2
      let Sd := (F.filter fun f => f.2.2.1 = c0).image fun f => f.2.2.2
      have hceq : (F.filter fun f => f.2.2.1 = c0).card = Sd.card := by
        refine (Finset.card_image_of_injOn ?_).symm
        intro f1 hf1 f2 hf2 hd
        obtain ⟨hf1F, hc1⟩ := Finset.mem_filter.mp hf1; obtain ⟨hf2F, hc2⟩ := Finset.mem_filter.mp hf2
        have h1 := (Finset.mem_filter.mp hf1F).2; have h2 := (Finset.mem_filter.mp hf2F).2
        have ha1' : 1 ≤ f1.1 := (hR2 f1 (Finset.mem_filter.mp hf1F).1).1.1
        have ha2' : 1 ≤ f2.1 := (hR2 f2 (Finset.mem_filter.mp hf2F).1).1.1
        rcases f1 with ⟨a1, b1, c1, d1⟩; rcases f2 with ⟨a2, b2, c2, d2⟩
        simp only [Prod.mk.injEq] at h1 h2 hc1 hc2 hd
        have hae : a1 = a2 := by omega
        rw [hae, h1.2, h2.2, hc1, hc2, hd]
      rw [hceq]
      have hSd_red : ∀ d ∈ Sd, isRedNeg Y (a, b, c0, d) := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨⟨a1, b1, c1, d1⟩, hmem, rfl⟩
        obtain ⟨hfF, hc1⟩ := Finset.mem_filter.mp hmem
        obtain ⟨hfR2, hab1⟩ := Finset.mem_filter.mp hfF
        have hred := (hR2 (a1, b1, c1, d1) hfR2).1
        have ha1p : 1 ≤ a1 := hred.1
        simp only [Prod.mk.injEq] at hab1 hc1
        have hae : a1 = (a : ℤ) := by omega
        have hbe : b1 = b := hab1.2
        subst a1; subst b1; subst c1; exact hred
      have hb1 : (Sd.card : ℝ) ≤ 2 + 4 * (k : ℝ) ^ 2 / (a : ℝ) := by
        have h := card_d_neg_bound1 Y hY a ha1 b c0 Sd hSd_red; rw [hb2_eq] at h
        have hmax : max 0 (c0 : ℝ) ≤ (k : ℝ) ^ 2 / (6 * (a : ℝ)) := max_le (by positivity) hc_le
        have ha_le_k2 : (a : ℝ) ≤ (k : ℝ) ^ 2 / (6 * (a : ℝ)) := by rw [le_div_iff₀ (by positivity)]; nlinarith
        have : (k : ℝ) ^ 2 / (6 * (a : ℝ)) = (1 / 6 : ℝ) * ((k : ℝ) ^ 2 / (a : ℝ)) := by ring
        have : 4 * (k : ℝ) ^ 2 / (a : ℝ) = 4 * ((k : ℝ) ^ 2 / (a : ℝ)) := by ring
        linarith
      have hb2 : (Sd.card : ℝ) ≤ 2 + 2 * YR / (k : ℝ) ^ 3 := by
        have hP_ge : (k : ℝ) ^ 2 / 2 ≤ (b : ℝ) ^ 2 - 3 * (a : ℝ) * (c0 : ℝ) := by
          rw [hb2_eq]
          have := mul_le_mul_of_nonneg_left hc_le (by positivity : (0 : ℝ) ≤ 3 * (a : ℝ))
          have hrew : 3 * (a : ℝ) * ((k : ℝ) ^ 2 / (6 * (a : ℝ))) = (k : ℝ) ^ 2 / 2 := by field_simp [ha_pos.ne']; ring
          linarith
        have hP_pos : 0 < (b : ℝ) ^ 2 - 3 * (a : ℝ) * (c0 : ℝ) := lt_of_lt_of_le (by positivity) hP_ge
        have h := card_d_neg_bound2 Y hY a ha1 b c0 hP_pos Sd fun d hd => by
          have hr := hSd_red d hd; exact ⟨hr.2.1, hr.2.2.1⟩
        have hrpow := Real.rpow_le_rpow (by positivity) hP_ge (by norm_num : (0 : ℝ) ≤ 3 / 2)
        have h2le4 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
          calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 4 := by norm_num
        have h2_32' : (k : ℝ) ^ 3 / 2 ≤ 2 * ((k : ℝ) ^ 2 / 2) ^ (3 / 2 : ℝ) := by
          have h1 : ((k : ℝ) ^ 2 / 2) ^ (3 / 2 : ℝ) = (k : ℝ) ^ 3 / (2 : ℝ) ^ (3 / 2 : ℝ) := by
            rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast (k : ℝ) 2,
              ← Real.rpow_mul hk_pos.le]; norm_num
          rw [h1]
          have := div_le_div_of_nonneg_left (pow_nonneg hk_pos.le 3) (by positivity : (0 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ)) h2le4
          linarith
        have hdiv' := div_le_div_of_nonneg_left hY_pos.le (by positivity : (0 : ℝ) < (k : ℝ) ^ 3 / 2)
          (h2_32'.trans (mul_le_mul_of_nonneg_left hrpow (by norm_num)))
        have hrew' : YR / ((k : ℝ) ^ 3 / 2) = 2 * YR / (k : ℝ) ^ 3 := by ring
        linarith
      exact (le_min hb1 hb2).trans_eq (by rw [min_add_add_left])
    calc (∑ c ∈ Sc, ((F.filter fun f => f.2.2.1 = c).card : ℝ))
        ≤ ∑ _c ∈ Sc, (2 + min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3)) := Finset.sum_le_sum hpt_c
      _ = (Sc.card : ℝ) * (2 + min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (k : ℝ) + Chi) * (2 + min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_right hSc_card (by positivity)
  refine (Finset.sum_le_sum hfib2).trans ?_
  have hmaps_a : ∀ ab ∈ AB2, ab.1 ∈ Finset.Icc 1 Amax := fun ab hab =>
    (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) hmaps_a]
  have hfib_a : ∀ a ∈ Finset.Icc 1 Amax,
      (∑ ab ∈ AB2.filter (fun ab => ab.1 = a),
        let a' := ab.1; let k := ab.2.natAbs
        let Chi := min ((YR / (a' : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a' : ℝ) * YR / (k : ℝ) ^ 4)
        (4 * (k : ℝ) + Chi) * (2 + min (4 * (k : ℝ) ^ 2 / (a' : ℝ)) (2 * YR / (k : ℝ) ^ 3))) ≤
      100 * YR ^ (3 / 4 : ℝ) + 400 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) +
        300 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    let Fa := AB2.filter fun ab => ab.1 = a
    let Sb := Fa.image Prod.snd
    have hinj_b : Set.InjOn Prod.snd (Fa : Set (ℕ × ℤ)) := by
      intro x hx y hy hEq
      exact Prod.ext (Eq.trans (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2.symm) hEq
    have heq_Sb : (∑ ab ∈ Fa,
        let a' := ab.1; let k := ab.2.natAbs
        let Chi := min ((YR / (a' : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a' : ℝ) * YR / (k : ℝ) ^ 4)
        (4 * (k : ℝ) + Chi) * (2 + min (4 * (k : ℝ) ^ 2 / (a' : ℝ)) (2 * YR / (k : ℝ) ^ 3))) =
        ∑ b ∈ Sb,
          let k := b.natAbs
          let Chi := min ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4)
          (4 * (k : ℝ) + Chi) * (2 + min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3)) := by
      rw [Finset.sum_image hinj_b]
      exact Finset.sum_congr rfl fun ab hab => by rw [(Finset.mem_filter.mp hab).2]
    rw [heq_Sb]
    have hSb_bounds : ∀ b ∈ Sb, 1 ≤ b.natAbs ∧ b.natAbs ≤ Bmax := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨⟨a1, b1⟩, hmem, rfl⟩
      obtain ⟨hAB2, haeq⟩ := Finset.mem_filter.mp hmem; dsimp only at haeq; subst haeq
      obtain ⟨hprod, hgt⟩ := Finset.mem_filter.mp hAB2
      have hbI := Finset.mem_Icc.mp (Finset.mem_product.mp hprod).2
      dsimp only at hgt; omega
    let g : ℕ → ℝ := fun k =>
      let Chi := min ((YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (16 * (a : ℝ) * YR / (k : ℝ) ^ 4)
      (4 * (k : ℝ) + Chi) * (2 + min (4 * (k : ℝ) ^ 2 / (a : ℝ)) (2 * YR / (k : ℝ) ^ 3))
    have hfold := fold_b_sum 1 Bmax Sb g (fun _ => by dsimp only [g]; positivity) hSb_bounds
    have hinner := neg_bound_R2_inner Y hY a ha1
    have hnn1 : 0 ≤ YR ^ (3 / 4 : ℝ) := by positivity
    have hnn2 : 0 ≤ YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
    have hnn3 : 0 ≤ YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
    linarith
  have hS0 : (∑ _a ∈ Finset.Icc 1 Amax, 100 * YR ^ (3 / 4 : ℝ)) ≤ 100 * YR := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    have hAeq : Amax + 1 - 1 = Amax := by omega
    rw [hAeq]
    have h1 := mul_le_mul_of_nonneg_right hAfl (by positivity : (0 : ℝ) ≤ 100 * YR ^ (3 / 4 : ℝ))
    have h2 : YR ^ (1 / 4 : ℝ) * (100 * YR ^ (3 / 4 : ℝ)) = 100 * YR := by
      calc YR ^ (1 / 4 : ℝ) * (100 * YR ^ (3 / 4 : ℝ)) = 100 * (YR ^ (1 / 4 : ℝ) * YR ^ (3 / 4 : ℝ)) := by ring
        _ = 100 * YR := by rw [← Real.rpow_add hY_pos]; norm_num
    linarith
  have hS1 : (∑ a ∈ Finset.Icc 1 Amax, 400 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ))) ≤ 700 * YR := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (sum_a_lt1_le Y hY (1 / 3 : ℝ) (by norm_num) (by norm_num))
      (by positivity : (0 : ℝ) ≤ 400 * YR ^ (5 / 6 : ℝ))
    have h2 : 400 * YR ^ (5 / 6 : ℝ) * ((1 / (1 - 1 / 3 : ℝ)) * YR ^ ((1 - 1 / 3 : ℝ) / 4)) = 600 * YR := by
      have hY1 : YR ^ (5 / 6 : ℝ) * YR ^ ((1 - 1 / 3 : ℝ) / 4) = YR := by rw [← Real.rpow_add hY_pos]; norm_num
      calc 400 * YR ^ (5 / 6 : ℝ) * ((1 / (1 - 1 / 3 : ℝ)) * YR ^ ((1 - 1 / 3 : ℝ) / 4))
          = (400 * (1 / (1 - 1 / 3 : ℝ))) * (YR ^ (5 / 6 : ℝ) * YR ^ ((1 - 1 / 3 : ℝ) / 4)) := by ring
        _ = 600 * YR := by rw [hY1]; norm_num
    linarith
  have hS2 : (∑ a ∈ Finset.Icc 1 Amax, 300 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ))) ≤ 400 * YR := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (sum_a_lt1_le Y hY (1 / 5 : ℝ) (by norm_num) (by norm_num))
      (by positivity : (0 : ℝ) ≤ 300 * YR ^ (4 / 5 : ℝ))
    have h2 : 300 * YR ^ (4 / 5 : ℝ) * ((1 / (1 - 1 / 5 : ℝ)) * YR ^ ((1 - 1 / 5 : ℝ) / 4)) = 375 * YR := by
      have hY1 : YR ^ (4 / 5 : ℝ) * YR ^ ((1 - 1 / 5 : ℝ) / 4) = YR := by rw [← Real.rpow_add hY_pos]; norm_num
      calc 300 * YR ^ (4 / 5 : ℝ) * ((1 / (1 - 1 / 5 : ℝ)) * YR ^ ((1 - 1 / 5 : ℝ) / 4))
          = (300 * (1 / (1 - 1 / 5 : ℝ))) * (YR ^ (4 / 5 : ℝ) * YR ^ ((1 - 1 / 5 : ℝ) / 4)) := by ring
        _ = 375 * YR := by rw [hY1]; norm_num
    linarith
  calc (∑ a ∈ Finset.Icc 1 Amax, ∑ ab ∈ AB2.filter (fun ab => ab.1 = a), _)
      ≤ ∑ a ∈ Finset.Icc 1 Amax, (100 * YR ^ (3 / 4 : ℝ) +
          400 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) +
          300 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ))) := Finset.sum_le_sum hfib_a
    _ = (∑ _a ∈ Finset.Icc 1 Amax, 100 * YR ^ (3 / 4 : ℝ)) +
        (∑ a ∈ Finset.Icc 1 Amax, 400 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ))) +
        (∑ a ∈ Finset.Icc 1 Amax, 300 * YR ^ (4 / 5 : ℝ) * (a : ℝ) ^ (-(1 / 5 : ℝ))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 20000 * YR := by linarith

private lemma neg_bound_R3 (Y : ℕ) (hY : 1 ≤ Y) (R3 : Finset (ℤ × ℤ × ℤ × ℤ))
    (hR3 : ∀ f ∈ R3, isRedNeg Y f ∧ ¬ (f.2.1.natAbs ≤ 12 * f.1.toNat) ∧
      ¬ ((f.2.2.1 : ℝ) ≤ (f.2.1 : ℝ) ^ 2 / (6 * (f.1 : ℝ)))) :
    (R3.card : ℝ) ≤ 20000 * (Y : ℝ) := by
  classical
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  set YR : ℝ := (Y : ℝ)
  set Amax : ℕ := Nat.floor (YR ^ (1 / 4 : ℝ))
  set Bmax : ℕ := Nat.floor (2 * YR ^ (1 / 4 : ℝ))
  have hAfl : (Amax : ℝ) ≤ YR ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  let AB3 := (Finset.Icc 1 Amax ×ˢ Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)).filter
    fun ab => ¬ (ab.2.natAbs ≤ 12 * ab.1) ∧ (ab.2.natAbs : ℝ) ≤ 3 * ((ab.1 : ℝ) ^ 2 * YR) ^ (1 / 6 : ℝ)
  have hmaps3 : ∀ f ∈ R3, (f.1.toNat, f.2.1) ∈ AB3 := by
    rintro ⟨a, b, c, d⟩ hf
    obtain ⟨hred, hb12, hc_gt⟩ := hR3 (a, b, c, d) hf
    have ha : 1 ≤ a := hred.1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have ha_eq : (a.toNat : ℝ) = (a : ℝ) := toNat_cast_real (by omega)
    obtain ⟨ha_le, hb_le, ⟨C, _, _, hC2, _, hchi⟩, _, _⟩ := isRedNeg_bounds Y hY a b c d hred
    have ha_nat : a.toNat ≤ Amax := Nat.le_floor (by rw [ha_eq]; exact ha_le)
    have hb_nat : b.natAbs ≤ Bmax := Nat.le_floor (by rw [natAbs_cast_real]; exact hb_le)
    have hk12 : 12 * (a : ℝ) < (b.natAbs : ℝ) := by rw [← ha_eq]; exact_mod_cast lt_of_not_ge hb12
    have hb_abs : |(b : ℝ)| = (b.natAbs : ℝ) := (natAbs_cast_real b).symm
    have hb2_eq : (b : ℝ) ^ 2 = (b.natAbs : ℝ) ^ 2 := by rw [← sq_abs, hb_abs]
    have hC_b4 : C ≤ 16 * (a : ℝ) * YR / (b.natAbs : ℝ) ^ 4 := by
      have h2a : 2 * (a : ℝ) ≤ |(b : ℝ)| := by rw [hb_abs]; linarith
      have hb4 : (b : ℝ) ^ 4 = (b.natAbs : ℝ) ^ 4 := by
        rw [show (b : ℝ) ^ 4 = ((b : ℝ) ^ 2) ^ 2 by ring, hb2_eq]; ring
      simpa [hb4] using hC2 h2a
    have hc_gt' : (b.natAbs : ℝ) ^ 2 / (6 * (a : ℝ)) < (c : ℝ) := by
      rw [← hb2_eq]; exact lt_of_not_ge hc_gt
    have hk6 : (b.natAbs : ℝ) ^ 6 ≤ 729 * (a : ℝ) ^ 2 * YR := by
      have hka : (b.natAbs : ℝ) + (a : ℝ) ≤ (b.natAbs : ℝ) ^ 2 / (8 * (a : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have hC_gt : (b.natAbs : ℝ) ^ 2 / (24 * (a : ℝ)) < C := by
        rw [hb_abs] at hchi
        have : (b.natAbs : ℝ) ^ 2 / (6 * (a : ℝ)) - (b.natAbs : ℝ) ^ 2 / (8 * (a : ℝ)) =
            (b.natAbs : ℝ) ^ 2 / (24 * (a : ℝ)) := by field_simp [ha_pos.ne']; ring
        linarith
      have hmul := hC_gt.le.trans hC_b4
      have hk4_pos : 0 < (b.natAbs : ℝ) ^ 4 := pow_pos (by linarith) 4
      have h1 : (b.natAbs : ℝ) ^ 6 ≤ 384 * (a : ℝ) ^ 2 * YR := by
        have := (div_le_div_iff₀ (by positivity : (0 : ℝ) < 24 * (a : ℝ)) hk4_pos).mp hmul; nlinarith
      nlinarith [sq_nonneg (a : ℝ)]
    have hk_le : (b.natAbs : ℝ) ≤ 3 * ((a.toNat : ℝ) ^ 2 * YR) ^ (1 / 6 : ℝ) := by
      rw [ha_eq]
      have h1 := Real.rpow_le_rpow (by positivity) hk6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_natCast (b.natAbs : ℝ) 6, ← Real.rpow_mul (Nat.cast_nonneg _),
        show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      have h2 : (729 * (a : ℝ) ^ 2 * YR) ^ (1 / 6 : ℝ) = 3 * ((a : ℝ) ^ 2 * YR) ^ (1 / 6 : ℝ) := by
        rw [mul_assoc, Real.mul_rpow (by norm_num) (by positivity)]
        have h729 : (729 : ℝ) ^ (1 / 6 : ℝ) = 3 := by
          rw [show (729 : ℝ) = (3 : ℝ) ^ (6 : ℕ) by norm_num,
            ← Real.rpow_natCast (3 : ℝ) 6, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [h729]
      linarith
    have hb_leB : -(Bmax : ℤ) ≤ b ∧ b ≤ (Bmax : ℤ) :=
      abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hb_nat)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ha_nat⟩,
      Finset.mem_Icc.mpr hb_leB⟩, hb12, hk_le⟩
  have hR3_eq : (R3.card : ℝ) = ∑ ab ∈ AB3, ((R3.filter fun f => (f.1.toNat, f.2.1) = ab).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := fun f : ℤ × ℤ × ℤ × ℤ => (f.1.toNat, f.2.1)) hmaps3
  rw [hR3_eq]
  have hfib3 : ∀ ab ∈ AB3, ((R3.filter fun f => (f.1.toNat, f.2.1) = ab).card : ℝ) ≤
      200 * (YR / (ab.1 : ℝ)) ^ (2 / 3 : ℝ) := by
    rintro ⟨a, b⟩ hab; dsimp only
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1).1
    have haA : a ≤ Amax := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1).2
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have ha_le : (a : ℝ) ≤ YR ^ (1 / 4 : ℝ) := (by exact_mod_cast haA : (a : ℝ) ≤ (Amax : ℝ)).trans hAfl
    have hk12 : 12 * (a : ℝ) < (b.natAbs : ℝ) := by exact_mod_cast lt_of_not_ge (Finset.mem_filter.mp hab).2.1
    have hb_abs : |(b : ℝ)| = (b.natAbs : ℝ) := (natAbs_cast_real b).symm
    have hb2_eq : (b : ℝ) ^ 2 = (b.natAbs : ℝ) ^ 2 := by rw [← sq_abs, hb_abs]
    let F := R3.filter fun f => (f.1.toNat, f.2.1) = (a, b)
    let Sc := F.image fun f => f.2.2.1
    have hF_eq : (F.card : ℝ) = ∑ c ∈ Sc, ((F.filter fun f => f.2.2.1 = c).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := fun f : ℤ × ℤ × ℤ × ℤ => f.2.2.1)
        (fun f hf => Finset.mem_image_of_mem (fun f : ℤ × ℤ × ℤ × ℤ => f.2.2.1) hf)
    change (F.card : ℝ) ≤ _; rw [hF_eq]
    have hc_bound : ∀ c ∈ Sc, 0 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 3 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨⟨a1, b1, c1, d1⟩, hf, rfl⟩
      obtain ⟨hfR3, hEq⟩ := Finset.mem_filter.mp hf
      obtain ⟨hred, _, hc_gt⟩ := hR3 (a1, b1, c1, d1) hfR3
      have ha1p : 1 ≤ a1 := hred.1
      simp only [Prod.mk.injEq] at hEq
      have hae : a1 = (a : ℤ) := by omega
      have hbe : b1 = b := hEq.2
      subst a1; subst b1
      obtain ⟨_, _, ⟨C, _, hC1, _, _, hchi⟩, _, _⟩ := isRedNeg_bounds Y hY a b c1 d1 hred
      push_cast at hC1 hchi
      have hc_gt' : (b.natAbs : ℝ) ^ 2 / (6 * (a : ℝ)) < (c1 : ℝ) := by
        push_cast at hc_gt; rw [← hb2_eq]; exact lt_of_not_ge hc_gt
      have h1 : (b.natAbs : ℝ) + (a : ℝ) ≤ (13 / 24 : ℝ) * ((b.natAbs : ℝ) ^ 2 / (6 * (a : ℝ))) := by
        rw [show (13 / 24 : ℝ) * ((b.natAbs : ℝ) ^ 2 / (6 * (a : ℝ))) = 13 * (b.natAbs : ℝ) ^ 2 / (144 * (a : ℝ)) by ring,
          le_div_iff₀ (by positivity)]
        nlinarith
      rw [hb_abs] at hchi
      exact ⟨(by positivity : (0 : ℝ) ≤ (b.natAbs : ℝ) ^ 2 / (6 * (a : ℝ))).trans hc_gt'.le,
        by linarith [Real.rpow_nonneg (div_nonneg hY_pos.le ha_pos.le) (1 / 3 : ℝ)]⟩
    have hSc_card : (Sc.card : ℝ) ≤ 4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := by
      have h1 := card_int_in_interval_le 0 (3 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) (by positivity) Sc hc_bound
      have hY3_ge1 : (1 : ℝ) ≤ (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := by
        have h1' : (a : ℝ) ≤ YR := ha_le.trans ((Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one YR))
        exact Real.one_le_rpow ((one_le_div ha_pos).mpr h1') (by norm_num)
      linarith
    have hpt_c : ∀ c ∈ Sc, ((F.filter fun f => f.2.2.1 = c).card : ℝ) ≤ 50 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨⟨a0, b0, c0, d0⟩, hf0, rfl⟩
      obtain ⟨hf0R3, hEq0⟩ := Finset.mem_filter.mp hf0
      obtain ⟨hred0, _, hc_gt⟩ := hR3 (a0, b0, c0, d0) hf0R3
      have ha0p : 1 ≤ a0 := hred0.1
      simp only [Prod.mk.injEq] at hEq0
      have ha0e : a0 = (a : ℤ) := by omega
      have hb0e : b0 = b := hEq0.2
      subst a0; subst b0
      have hc_gt' : (b : ℝ) ^ 2 / (6 * (a : ℝ)) < (c0 : ℝ) := by push_cast at hc_gt; exact lt_of_not_ge hc_gt
      have hc_le : (c0 : ℝ) ≤ 3 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := (hc_bound c0 hc).2
      let Sd := (F.filter fun f => f.2.2.1 = c0).image fun f => f.2.2.2
      have hceq : (F.filter fun f => f.2.2.1 = c0).card = Sd.card := by
        refine (Finset.card_image_of_injOn ?_).symm
        intro f1 hf1 f2 hf2 hd
        obtain ⟨hf1F, hc1⟩ := Finset.mem_filter.mp hf1; obtain ⟨hf2F, hc2⟩ := Finset.mem_filter.mp hf2
        have h1 := (Finset.mem_filter.mp hf1F).2; have h2 := (Finset.mem_filter.mp hf2F).2
        have ha1' : 1 ≤ f1.1 := (hR3 f1 (Finset.mem_filter.mp hf1F).1).1.1
        have ha2' : 1 ≤ f2.1 := (hR3 f2 (Finset.mem_filter.mp hf2F).1).1.1
        rcases f1 with ⟨a1, b1, c1, d1⟩; rcases f2 with ⟨a2, b2, c2, d2⟩
        simp only [Prod.mk.injEq] at h1 h2 hc1 hc2 hd
        have hae : a1 = a2 := by omega
        rw [hae, h1.2, h2.2, hc1, hc2, hd]
      rw [hceq]
      have hbd := card_d_neg_bound1 Y hY a ha1 b c0 Sd fun d hd => by
        rcases Finset.mem_image.mp hd with ⟨⟨a1, b1, c1, d1⟩, hmem, rfl⟩
        obtain ⟨hfF, hc1⟩ := Finset.mem_filter.mp hmem
        obtain ⟨hfR3, hab1⟩ := Finset.mem_filter.mp hfF
        have hred := (hR3 (a1, b1, c1, d1) hfR3).1
        have ha1p : 1 ≤ a1 := hred.1
        simp only [Prod.mk.injEq] at hab1 hc1
        have hae : a1 = (a : ℤ) := by omega
        have hbe : b1 = b := hab1.2
        subst a1; subst b1; subst c1; exact hred
      have hb2a : (b : ℝ) ^ 2 / (a : ℝ) ≤ 6 * (c0 : ℝ) := by
        have : (b : ℝ) ^ 2 / (a : ℝ) = 6 * ((b : ℝ) ^ 2 / (6 * (a : ℝ))) := by field_simp [ha_pos.ne']
        linarith
      have ha_le_c : (a : ℝ) ≤ (c0 : ℝ) := by
        have h1 : (a : ℝ) ≤ (b : ℝ) ^ 2 / (6 * (a : ℝ)) := by rw [hb2_eq, le_div_iff₀ (by positivity)]; nlinarith
        linarith
      have hmax : max 0 (c0 : ℝ) = (c0 : ℝ) := max_eq_right (hc_bound c0 hc).1
      have hY3_ge1 : (1 : ℝ) ≤ (YR / (a : ℝ)) ^ (1 / 3 : ℝ) := by
        have h1' : (a : ℝ) ≤ YR := ha_le.trans ((Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one YR))
        exact Real.one_le_rpow ((one_le_div ha_pos).mpr h1') (by norm_num)
      rw [hmax] at hbd; linarith
    have h23 : (YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (YR / (a : ℝ)) ^ (1 / 3 : ℝ) = (YR / (a : ℝ)) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
    calc (∑ c ∈ Sc, ((F.filter fun f => f.2.2.1 = c).card : ℝ))
        ≤ ∑ _c ∈ Sc, (50 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) := Finset.sum_le_sum hpt_c
      _ = (Sc.card : ℝ) * (50 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) * (50 * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hSc_card (by positivity)
      _ = 200 * ((YR / (a : ℝ)) ^ (1 / 3 : ℝ) * (YR / (a : ℝ)) ^ (1 / 3 : ℝ)) := by ring
      _ = 200 * (YR / (a : ℝ)) ^ (2 / 3 : ℝ) := by rw [h23]
  refine (Finset.sum_le_sum hfib3).trans ?_
  have hmaps_a : ∀ ab ∈ AB3, ab.1 ∈ Finset.Icc 1 Amax := fun ab hab =>
    (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) hmaps_a]
  have hfib_a : ∀ a ∈ Finset.Icc 1 Amax,
      (∑ ab ∈ AB3.filter (fun ab => ab.1 = a), 200 * (YR / (ab.1 : ℝ)) ^ (2 / 3 : ℝ)) ≤
      1400 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hconst : (∑ ab ∈ AB3.filter (fun ab => ab.1 = a), 200 * (YR / (ab.1 : ℝ)) ^ (2 / 3 : ℝ)) =
        ((AB3.filter (fun ab => ab.1 = a)).card : ℝ) * (200 * (YR / (a : ℝ)) ^ (2 / 3 : ℝ)) := by
      calc (∑ ab ∈ AB3.filter (fun ab => ab.1 = a), _)
          = ∑ _ab ∈ AB3.filter (fun ab => ab.1 = a), 200 * (YR / (a : ℝ)) ^ (2 / 3 : ℝ) :=
            Finset.sum_congr rfl fun ab hab => by rw [(Finset.mem_filter.mp hab).2]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    set L : ℝ := 3 * ((a : ℝ) ^ 2 * YR) ^ (1 / 6 : ℝ)
    have hcard_b : ((AB3.filter (fun ab => ab.1 = a)).card : ℝ) ≤ 7 * ((a : ℝ) ^ 2 * YR) ^ (1 / 6 : ℝ) := by
      let Sb := (AB3.filter fun ab => ab.1 = a).image Prod.snd
      have hceq : (AB3.filter fun ab => ab.1 = a).card = Sb.card := by
        refine (Finset.card_image_of_injOn ?_).symm
        intro x hx y hy hEq; exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hEq
      rw [hceq]
      have h1 := card_int_in_interval_le (-L) L (neg_le_self (by positivity : (0 : ℝ) ≤ L)) Sb fun b hb => by
        rcases Finset.mem_image.mp hb with ⟨⟨a1, b1⟩, hmem, rfl⟩
        obtain ⟨hAB3, haeq⟩ := Finset.mem_filter.mp hmem; dsimp only at haeq; subst haeq
        have hle := (Finset.mem_filter.mp hAB3).2.2
        have habs : |(b1 : ℝ)| ≤ L := by rw [← natAbs_cast_real]; exact hle
        exact abs_le.mp habs
      have hge1 : 1 ≤ ((a : ℝ) ^ 2 * YR) ^ (1 / 6 : ℝ) := by
        have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
        have h1Y : (1 : ℝ) ≤ (a : ℝ) ^ 2 * YR := by nlinarith
        exact Real.one_le_rpow h1Y (by norm_num)
      dsimp only [L] at h1; linarith
    have hcomb : (7 * ((a : ℝ) ^ 2 * YR) ^ (1 / 6 : ℝ)) * (200 * (YR / (a : ℝ)) ^ (2 / 3 : ℝ)) =
        1400 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hY_pos.le, ← Real.rpow_natCast (a : ℝ) 2, ← Real.rpow_mul ha_pos.le,
        Real.div_rpow hY_pos.le ha_pos.le, div_eq_mul_inv (YR ^ (2 / 3 : ℝ)), ← Real.rpow_neg ha_pos.le]
      have h26 : ((2 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 / 3 := by norm_num
      have hY56 : YR ^ (1 / 6 : ℝ) * YR ^ (2 / 3 : ℝ) = YR ^ (5 / 6 : ℝ) := by
        rw [← Real.rpow_add hY_pos]; congr 1; norm_num
      have ha3 : (a : ℝ) ^ (1 / 3 : ℝ) * (a : ℝ) ^ (-(2 / 3 : ℝ)) = (a : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; congr 1; norm_num
      rw [h26]
      calc (7 * ((a : ℝ) ^ (1 / 3 : ℝ) * YR ^ (1 / 6 : ℝ))) * (200 * (YR ^ (2 / 3 : ℝ) * (a : ℝ) ^ (-(2 / 3 : ℝ))))
          = 1400 * (YR ^ (1 / 6 : ℝ) * YR ^ (2 / 3 : ℝ)) * ((a : ℝ) ^ (1 / 3 : ℝ) * (a : ℝ) ^ (-(2 / 3 : ℝ))) := by ring
        _ = 1400 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [hY56, ha3]
    exact (mul_le_mul_of_nonneg_right hcard_b (by positivity)).trans_eq hcomb
  calc (∑ a ∈ Finset.Icc 1 Amax, ∑ ab ∈ AB3.filter (fun ab => ab.1 = a), 200 * (YR / (ab.1 : ℝ)) ^ (2 / 3 : ℝ))
      ≤ ∑ a ∈ Finset.Icc 1 Amax, 1400 * YR ^ (5 / 6 : ℝ) * (a : ℝ) ^ (-(1 / 3 : ℝ)) := Finset.sum_le_sum hfib_a
    _ = 1400 * YR ^ (5 / 6 : ℝ) * ∑ a ∈ Finset.Icc 1 Amax, (a : ℝ) ^ (-(1 / 3 : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ 1400 * YR ^ (5 / 6 : ℝ) * ((1 / (1 - 1 / 3 : ℝ)) * YR ^ ((1 - 1 / 3 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left (sum_a_lt1_le Y hY (1 / 3 : ℝ) (by norm_num) (by norm_num)) (by positivity)
    _ = 2100 * YR := by
        have hY1 : YR ^ (5 / 6 : ℝ) * YR ^ ((1 - 1 / 3 : ℝ) / 4) = YR := by rw [← Real.rpow_add hY_pos]; norm_num
        calc 1400 * YR ^ (5 / 6 : ℝ) * ((1 / (1 - 1 / 3 : ℝ)) * YR ^ ((1 - 1 / 3 : ℝ) / 4))
            = (1400 * (1 / (1 - 1 / 3 : ℝ))) * (YR ^ (5 / 6 : ℝ) * YR ^ ((1 - 1 / 3 : ℝ) / 4)) := by ring
          _ = 2100 * YR := by rw [hY1]; norm_num
    _ ≤ 20000 * YR := by linarith

theorem main_H3 : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2.H3 := by
  classical
  refine ⟨300000, fun Y hY => ?_⟩
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  set YR : ℝ := (Y : ℝ)
  set Amax : ℕ := Nat.floor (YR ^ (1 / 4 : ℝ))
  set Bmax : ℕ := Nat.floor (2 * YR ^ (1 / 4 : ℝ))
  set Cbound : ℤ := (Y : ℤ) + (Bmax : ℤ) + (Amax : ℤ) + 2
  set Dbound : ℤ := ((Bmax : ℤ) + (Amax : ℤ) + 1) * (Cbound + (Bmax : ℤ) + (Amax : ℤ) + 1) + 2
  let box : Finset (ℤ × ℤ × ℤ × ℤ) :=
    ((Finset.Icc (1 : ℤ) (Amax : ℤ) ×ˢ Finset.Icc (-(Bmax : ℤ)) (Bmax : ℤ)) ×ˢ
      (Finset.Icc (-Cbound) Cbound ×ˢ Finset.Icc (-Dbound) Dbound)).map
      ⟨fun x => (x.1.1, x.1.2, x.2.1, x.2.2), fun x y h => by
        rcases x with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩; rcases y with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl⟩
  let Red : Finset (ℤ × ℤ × ℤ × ℤ) := box.filter (isRedNeg Y)
  have hred_mem : ∀ g : ℤ × ℤ × ℤ × ℤ, isRedNeg Y g → g ∈ Red := by
    rintro ⟨a, b, c, d⟩ hg
    have ha : 1 ≤ a := hg.1
    obtain ⟨ha_le, hb_le, ⟨C, haC, hC_le, _, hc_lo, hc_hi⟩, hd_lo, hd_hi⟩ := isRedNeg_bounds Y hY a b c d hg
    have ha_nat : a.toNat ≤ Amax := Nat.le_floor (by rw [toNat_cast_real (by omega)]; exact ha_le)
    have hb_nat : b.natAbs ≤ Bmax := Nat.le_floor (by rw [natAbs_cast_real]; exact hb_le)
    have ha_leA : a ≤ (Amax : ℤ) := by omega
    have hb_leB : -(Bmax : ℤ) ≤ b ∧ b ≤ (Bmax : ℤ) := by omega
    have hC_leY : C ≤ YR := by
      have h1 : (YR / (a : ℝ)) ^ (1 / 3 : ℝ) ≤ YR ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (div_le_self hY_pos.le (show (1 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha)) (by norm_num)
      exact hC_le.trans (h1.trans ((Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one YR)))
    have hbR : |(b : ℝ)| ≤ (Bmax : ℝ) := by rw [← natAbs_cast_real]; exact_mod_cast hb_nat
    have haR : (a : ℝ) ≤ (Amax : ℝ) := by exact_mod_cast ha_leA
    have hc_int : -Cbound ≤ c ∧ c ≤ Cbound := by
      constructor
      · exact Int.cast_le (R := ℝ).mp (by dsimp only [Cbound]; push_cast; linarith)
      · exact Int.cast_le (R := ℝ).mp (by dsimp only [Cbound]; push_cast; linarith)
    have hd_int : -Dbound ≤ d ∧ d ≤ Dbound := by
      have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have hcR : |(c : ℝ)| ≤ (Cbound : ℝ) := abs_le.mpr ⟨by exact_mod_cast hc_int.1, by exact_mod_cast hc_int.2⟩
      have hU_abs : |((b : ℝ) + (a : ℝ)) * ((c : ℝ) + (b : ℝ) + (a : ℝ)) / (a : ℝ)| ≤ (Dbound : ℝ) := by
        rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (a : ℝ))]
        have h1 : |(b : ℝ) + (a : ℝ)| ≤ (Bmax : ℝ) + (Amax : ℝ) + 1 := by
          have := abs_add_le (b : ℝ) (a : ℝ); rw [abs_of_pos (by linarith : (0 : ℝ) < (a : ℝ))] at this; linarith
        have h2 : |(c : ℝ) + (b : ℝ) + (a : ℝ)| ≤ (Cbound : ℝ) + (Bmax : ℝ) + (Amax : ℝ) + 1 := by
          have := abs_add_le ((c : ℝ) + (b : ℝ)) (a : ℝ); have := abs_add_le (c : ℝ) (b : ℝ)
          rw [abs_of_pos (by linarith : (0 : ℝ) < (a : ℝ))] at *; linarith
        have hdiv : |(b : ℝ) + (a : ℝ)| * |(c : ℝ) + (b : ℝ) + (a : ℝ)| / (a : ℝ) ≤
            ((Bmax : ℝ) + (Amax : ℝ) + 1) * ((Cbound : ℝ) + (Bmax : ℝ) + (Amax : ℝ) + 1) :=
          (div_le_self (by positivity) ha1R).trans (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
        dsimp only [Dbound]; push_cast; linarith
      have hL_abs : |((b : ℝ) - (a : ℝ)) * ((c : ℝ) - (b : ℝ) + (a : ℝ)) / (a : ℝ)| ≤ (Dbound : ℝ) := by
        rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (a : ℝ))]
        have h1 : |(b : ℝ) - (a : ℝ)| ≤ (Bmax : ℝ) + (Amax : ℝ) + 1 := by
          have := abs_sub (b : ℝ) (a : ℝ); rw [abs_of_pos (by linarith : (0 : ℝ) < (a : ℝ))] at this; linarith
        have h2 : |(c : ℝ) - (b : ℝ) + (a : ℝ)| ≤ (Cbound : ℝ) + (Bmax : ℝ) + (Amax : ℝ) + 1 := by
          have := abs_add_le ((c : ℝ) - (b : ℝ)) (a : ℝ); have := abs_sub (c : ℝ) (b : ℝ)
          rw [abs_of_pos (by linarith : (0 : ℝ) < (a : ℝ))] at *; linarith
        have hdiv : |(b : ℝ) - (a : ℝ)| * |(c : ℝ) - (b : ℝ) + (a : ℝ)| / (a : ℝ) ≤
            ((Bmax : ℝ) + (Amax : ℝ) + 1) * ((Cbound : ℝ) + (Bmax : ℝ) + (Amax : ℝ) + 1) :=
          (div_le_self (by positivity) ha1R).trans (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
        dsimp only [Dbound]; push_cast; linarith
      have h1 := (abs_le.mp hL_abs).1; have h2 := (abs_le.mp hU_abs).2
      exact ⟨Int.cast_le (R := ℝ).mp (by push_cast; linarith), Int.cast_le (R := ℝ).mp (by push_cast; linarith)⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨((a, b), (c, d)), ?_, rfl⟩, hg⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, ha_leA⟩,
      Finset.mem_Icc.mpr hb_leB⟩, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hc_int, Finset.mem_Icc.mpr hd_int⟩⟩
  let Tneg : Set (Set (ℤ × ℤ × ℤ × ℤ)) :=
    {O : Set (ℤ × ℤ × ℤ × ℤ) |
      ∃ f : ℤ × ℤ × ℤ × ℤ, O = cubicOrbit f ∧
        cubicIrred f ∧ -((Y : ℤ)) ≤ cubicDisc f ∧ cubicDisc f < 0}
  have hTsub : Tneg ⊆ cubicOrbit '' (Red : Set (ℤ × ℤ × ℤ × ℤ)) := by
    rintro O ⟨f, rfl, hirr, hge, hneg⟩
    obtain ⟨g, θ, B, C, heq, ha, hge', hneg', hBa, haC, hb, hc, hd, hdisc⟩ := exists_reduced_neg Y f hirr hge hneg
    exact ⟨g, hred_mem g ⟨ha, hge', hneg', θ, B, C, hBa, haC, hb, hc, hd, hdisc⟩, (cubicOrbit_eq_of_equiv heq).symm⟩
  have hTfin : Tneg.Finite := (Red.finite_toSet.image _).subset hTsub
  have hTcard_le : (Tneg.ncard : ℝ) ≤ (Red.card : ℝ) := by
    have h1 : Tneg.ncard ≤ (cubicOrbit '' (Red : Set (ℤ × ℤ × ℤ × ℤ))).ncard :=
      Set.ncard_le_ncard hTsub (Red.finite_toSet.image _)
    have h2 : (cubicOrbit '' (Red : Set (ℤ × ℤ × ℤ × ℤ))).ncard ≤ (Red : Set (ℤ × ℤ × ℤ × ℤ)).ncard :=
      Set.ncard_image_le Red.finite_toSet
    have h3 : (Red : Set (ℤ × ℤ × ℤ × ℤ)).ncard = Red.card := Set.ncard_coe_finset Red
    exact_mod_cast (h1.trans (h2.trans_eq h3))
  refine ⟨hTfin, hTcard_le.trans ?_⟩
  let R1 := Red.filter fun f => f.2.1.natAbs ≤ 12 * f.1.toNat
  let R23 := Red.filter fun f => ¬ (f.2.1.natAbs ≤ 12 * f.1.toNat)
  let R2 := R23.filter fun f => (f.2.2.1 : ℝ) ≤ (f.2.1 : ℝ) ^ 2 / (6 * (f.1 : ℝ))
  let R3 := R23.filter fun f => ¬ ((f.2.2.1 : ℝ) ≤ (f.2.1 : ℝ) ^ 2 / (6 * (f.1 : ℝ)))
  have hRed_split : (Red.card : ℝ) = (R1.card : ℝ) + (R2.card : ℝ) + (R3.card : ℝ) := by
    have h1 := card_filter_add_not Red (fun f => f.2.1.natAbs ≤ 12 * f.1.toNat)
    have h2 := card_filter_add_not R23 (fun f => (f.2.2.1 : ℝ) ≤ (f.2.1 : ℝ) ^ 2 / (6 * (f.1 : ℝ)))
    change R1.card + R23.card = Red.card at h1
    change R2.card + R3.card = R23.card at h2
    exact_mod_cast (by omega : Red.card = R1.card + R2.card + R3.card)
  have hB1 := neg_bound_R1 Y hY R1 fun f hf =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2, (Finset.mem_filter.mp hf).2⟩
  have hB2 := neg_bound_R2 Y hY R2 fun f hf =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1).2,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2, (Finset.mem_filter.mp hf).2⟩
  have hB3 := neg_bound_R3 Y hY R3 fun f hf =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1).2,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2, (Finset.mem_filter.mp hf).2⟩
  linarith

end OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2_H3

theorem omaChildProof2 : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2.H3 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2_H3.main_H3

end

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1.H3 :=
  OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
