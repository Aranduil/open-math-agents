import OMAReductions.R_Erdos138_erdos_138_variants_upper_R3
import Mathlib
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Combinatorics.Additive.FreimanHom
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Set.Operations
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.LinearAlgebra.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Quotient
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.ConditionalProbability
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.MetricSpace.Lipschitz

-- Credit: @kent234535
/-!
Erdős Problem 138: Gowers's quantitative upper bound for van der Waerden numbers W(k).
Adapted from:
- VladimirReshetnikov/ProveIt (Combinatorics/Ramsey/Lean/GowersSzemeredi, MIT-0 license)
- OpenAI, openai/math (commit adc7f1241b42e322a6451854ab7e4b4c146bf78a, Apache-2.0 license)
Distributed under the Apache License 2.0 (see LICENSE).
-/

noncomputable section

section
open scoped BigOperators Pointwise ZMod
open Finset
namespace LeanProofs.GowersSzemeredi
noncomputable def countWhere {X : Type*} [Fintype X] (p : X -> Prop) : Nat := by
  classical
  exact (Finset.univ.filter p).card
structure NatAP where
  start : Nat
  step : Nat
  length : Nat
noncomputable def NatAP.carrier (P : NatAP) : Finset Nat := by
  classical
  exact Finset.univ.image (fun i : Fin P.length => P.start + (i : Nat) * P.step)
def NatAP.IsProper (P : NatAP) : Prop :=
  0 < P.step /\ P.carrier.card = P.length
def IsNatAPPartition {m : Nat} (P : Fin m -> NatAP) (S : Finset Nat) : Prop :=
  IsPartition (fun i => (P i).carrier) S
def modInterval (N : Nat) (a : ZMod N) (length : Nat) : ModAP N :=
  { start := a, step := 1, length := length }
def diameterAtMost {N : Nat} (A : Finset (ZMod N)) (s : Nat) : Prop :=
  exists a : ZMod N, A ⊆ (modInterval N a (s + 1)).carrier
def indicator {N : Nat} (A : Finset (ZMod N)) : ZMod N -> Complex :=
  fun x => if x ∈ A then 1 else 0
def density {N : Nat} (A : Finset (ZMod N)) : Real :=
  A.card / (N : Real)
def balanced {N : Nat} (A : Finset (ZMod N)) : ZMod N -> Complex :=
  fun x => indicator A x - density A
def fourier {N : Nat} [NeZero N] (f : ZMod N -> Complex) : ZMod N -> Complex :=
  ZMod.dft f
def exponential {N : Nat} [NeZero N] (x : ZMod N) : Complex :=
  ZMod.stdAddChar x
def MultilinearOn {N k : Nat} (A : Finset (Point N k))
    (f : Point N k -> ZMod N) : Prop :=
  exists mu : Point N k -> ZMod N, IsMultilinear mu /\ ∀ x, x ∈ A → f x = mu x
structure GeneralizedAP (G : Type*) [AddCommMonoid G] where
  dimension : Nat
  base : G
  step : Fin dimension -> G
  length : Fin dimension -> Nat
def GeneralizedAP.size {G : Type*} [AddCommMonoid G] (P : GeneralizedAP G) : Nat :=
  ∏ i, P.length i
noncomputable def GeneralizedAP.carrier {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (P : GeneralizedAP G) : Finset G := by
  classical
  let I := (i : Fin P.dimension) -> Fin (P.length i)
  exact Finset.univ.image fun a : I => P.base + ∑ i, (a i : Nat) • P.step i
def GeneralizedAP.IsProper {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (P : GeneralizedAP G) : Prop :=
  P.carrier.card = P.size
end LeanProofs.GowersSzemeredi
end
section
namespace LeanProofs.GowersSzemeredi.BaseCase
def coarseChunkStart (m b j : Nat) : Nat :=
  j * m + min j b
def coarseChunkLength (m b j : Nat) : Nat :=
  if j < b then m + 1 else m
lemma coarseChunk_end (m b j : Nat) :
    coarseChunkStart m b j + coarseChunkLength m b j =
      coarseChunkStart m b (j + 1) := by
  by_cases hjb : j < b
  · simp [coarseChunkStart, coarseChunkLength, hjb, min_eq_left hjb.le]
    ring
  · have hbj : b ≤ j := Nat.le_of_not_gt hjb
    have hsucc : b ≤ j + 1 := hbj.trans (Nat.le_succ _)
    simp [coarseChunkStart, coarseChunkLength, hjb, min_eq_right hbj,
      min_eq_right hsucc]
    ring
lemma coarse_remainder_le_quotient {L m : Nat} (hm : 0 < m)
    (hLm : m * m ≤ L) : L % m ≤ L / m := by
  have hmm : m ≤ L / m := (Nat.le_div_iff_mul_le hm).2 hLm
  exact (Nat.mod_lt L hm).le.trans hmm
lemma coarseChunk_total {L m : Nat} (hm : 0 < m)
    (hLm : m * m ≤ L) :
    coarseChunkStart m (L % m) (L / m) = L := by
  have hb := coarse_remainder_le_quotient hm hLm
  rw [coarseChunkStart, min_eq_right hb, Nat.mul_comm (L / m) m]
  exact Nat.div_add_mod L m
lemma coarseChunk_length_bounds {L m : Nat} (hm : 0 < m)
    (j : Fin (L / m)) :
    m ≤ coarseChunkLength m (L % m) j ∧
      coarseChunkLength m (L % m) j ≤ 2 * m := by
  unfold coarseChunkLength
  split_ifs <;> omega
lemma coarseChunkStart_mono {m b j k : Nat} (hjk : j ≤ k) :
    coarseChunkStart m b j ≤ coarseChunkStart m b k := by
  unfold coarseChunkStart
  exact Nat.add_le_add (Nat.mul_le_mul_right m hjk) (min_le_min hjk le_rfl)
lemma coarseChunk_index_lt {L m : Nat} (hm : 0 < m)
    (hLm : m * m ≤ L) (j : Fin (L / m)) {i : Nat}
    (hi : i < coarseChunkLength m (L % m) j) :
    coarseChunkStart m (L % m) j + i < L := by
  calc
    coarseChunkStart m (L % m) j + i <
        coarseChunkStart m (L % m) j +
          coarseChunkLength m (L % m) j := Nat.add_lt_add_left hi _
    _ = coarseChunkStart m (L % m) (j + 1) := coarseChunk_end _ _ _
    _ ≤ coarseChunkStart m (L % m) (L / m) := by
      apply coarseChunkStart_mono
      omega
    _ = L := coarseChunk_total hm hLm
lemma exists_coarseChunk {L m t : Nat} (hm : 0 < m)
    (hLm : m * m ≤ L) (ht : t < L) :
    ∃ j : Fin (L / m), ∃ i : Nat,
      i < coarseChunkLength m (L % m) j ∧
      t = coarseChunkStart m (L % m) j + i := by
  have hm1 : 0 < m + 1 := m.succ_pos
  by_cases hfront : t / (m + 1) < L % m
  ·
    refine ⟨⟨t / (m + 1), hfront.trans_le (coarse_remainder_le_quotient hm hLm)⟩,
      t % (m + 1), by simpa [coarseChunkLength, hfront] using Nat.mod_lt t hm1, ?_⟩
    simp only [coarseChunkStart, min_eq_left hfront.le]
    have := Nat.div_add_mod' t (m + 1)
    rw [Nat.mul_add_one] at this
    omega
  ·
    have hb := (Nat.le_div_iff_mul_le hm1).1 (Nat.not_lt.1 hfront)
    rw [Nat.mul_add_one] at hb
    have hj : L % m ≤ (t - L % m) / m := (Nat.le_div_iff_mul_le hm).2 (by omega)
    have hq : (t - L % m) / m < L / m :=
      (Nat.div_lt_iff_lt_mul hm).2 (by have := Nat.div_add_mod' L m; omega)
    refine ⟨⟨_, hq⟩, (t - L % m) % m,
      by simpa [coarseChunkLength, Nat.not_lt.2 hj] using Nat.mod_lt (t - L % m) hm, ?_⟩
    simp only [coarseChunkStart, min_eq_right hj]
    have := Nat.div_add_mod' (t - L % m) m
    omega
lemma coarseChunk_unique {L m t : Nat}
    (j j' : Fin (L / m)) (i i' : Nat)
    (hi : i < coarseChunkLength m (L % m) j)
    (hi' : i' < coarseChunkLength m (L % m) j')
    (ht : t = coarseChunkStart m (L % m) j + i)
    (ht' : t = coarseChunkStart m (L % m) j' + i') : j = j' := by
  have key : ∀ {a b : Nat}, a < b → coarseChunkStart m (L % m) a +
      coarseChunkLength m (L % m) a ≤ coarseChunkStart m (L % m) b := fun h =>
    (coarseChunk_end _ _ _).trans_le (coarseChunkStart_mono (Nat.succ_le_of_lt h))
  apply Fin.ext
  rcases lt_trichotomy (j : Nat) j' with h | h | h
  · have := key h; omega
  · exact h
  · have := key h; omega
end LeanProofs.GowersSzemeredi.BaseCase
end
section
open scoped BigOperators ZMod
open Finset
namespace LeanProofs.GowersSzemeredi
@[simp] theorem countWhere_true {X : Type*} [Fintype X] :
    countWhere (fun _ : X => True) = Fintype.card X := by
  simp [countWhere]
@[simp] theorem countWhere_false {X : Type*} [Fintype X] :
    countWhere (fun _ : X => False) = 0 := by
  simp [countWhere]
theorem IsPartition.cell_subset {X : Type*} [DecidableEq X] {m : Nat}
    {P : Fin m → Finset X} {S : Finset X} (hP : IsPartition P S) (i : Fin m) :
    P i ⊆ S := by
  intro x hx
  exact (hP.1 x).2 ⟨i, hx⟩
theorem IsPartition.sigma {X : Type*} [DecidableEq X]
    {M : Nat} (L : Fin M -> Nat) (A : Fin M -> Finset X) (S : Finset X)
    (B : (i : Fin M) -> Fin (L i) -> Finset X)
    (hA : IsPartition A S) (hB : forall i, IsPartition (B i) (A i)) :
    (forall x, x ∈ S <->
      exists z : Sigma fun i : Fin M => Fin (L i), x ∈ B z.1 z.2) /\
      forall z w : Sigma fun i : Fin M => Fin (L i), z != w ->
        Disjoint (B z.1 z.2) (B w.1 w.2) := by
  refine ⟨fun x => (hA.1 x).trans ⟨fun ⟨i, hi⟩ => ?_, fun ⟨⟨i, j⟩, hij⟩ =>
    ⟨i, ((hB i).1 x).2 ⟨j, hij⟩⟩⟩, fun ⟨i, j⟩ ⟨i', j'⟩ hzw => ?_⟩
  · obtain ⟨j, hj⟩ := ((hB i).1 x).1 hi
    exact ⟨⟨i, j⟩, hj⟩
  · by_cases hi : i = i'
    · subst hi
      exact (hB i).2 j j' (by simpa using hzw)
    · exact Disjoint.mono ((hB i).cell_subset j) ((hB i').cell_subset j')
        (hA.2 i i' (bne_iff_ne.mpr hi))
@[simp] theorem sum_indicator {N : Nat} [NeZero N] (A : Finset (ZMod N)) :
    ∑ x : ZMod N, indicator A x = (A.card : Complex) := by
  simp [indicator]
@[simp] theorem sum_balanced {N : Nat} [NeZero N] (A : Finset (ZMod N)) :
    ∑ x : ZMod N, balanced A x = 0 := by
  simp only [balanced, sum_sub_distrib, sum_indicator, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul, density]
  apply sub_eq_zero.mpr
  norm_cast
  exact (mul_div_cancel₀ (A.card : Real)
    (by exact_mod_cast NeZero.ne N : (N : Real) ≠ 0)).symm
def singletonNatAP (x : Nat) : NatAP where
  start := x
  step := 1
  length := 1
@[simp] lemma singletonNatAP_carrier (x : Nat) :
    (singletonNatAP x).carrier = {x} := by
  ext y
  simp only [singletonNatAP, NatAP.carrier, Finset.mem_image, Finset.mem_singleton]
  exact ⟨fun ⟨i, _, hi⟩ => by fin_cases i; simpa using hi.symm,
         fun hy => ⟨0, Finset.mem_univ _, by simpa using hy.symm⟩⟩
end LeanProofs.GowersSzemeredi
end
section
namespace LeanProofs.GowersSzemeredi
open scoped BigOperators Pointwise ZMod ComplexConjugate Combinatorics.Additive
open Finset
@[simp] lemma exponential_add {N : Nat} [NeZero N] (x y : ZMod N) :
    exponential (x + y) = exponential x * exponential y := by
  exact AddChar.map_add_eq_mul (ZMod.stdAddChar (N := N)) x y
@[simp] lemma star_exponential {N : Nat} [NeZero N] (x : ZMod N) :
    star (exponential x) = exponential (-x) := by
  simpa only [exponential, starRingEnd_apply] using
    (AddChar.map_neg_eq_conj (ZMod.stdAddChar (N := N)) x).symm
lemma cor24_exponential_eq_exp_valMinAbs {N : Nat} [NeZero N]
    (x : ZMod N) :
    exponential x =
      Complex.exp (Complex.I * (2 * Real.pi * (x.valMinAbs : Real) / N : Real)) := by
  calc
    exponential x = ZMod.stdAddChar ((x.valMinAbs : Int) : ZMod N) := by
      simp [exponential]
    _ = Complex.exp (2 * Real.pi * Complex.I * (x.valMinAbs : Int) / N) :=
      ZMod.stdAddChar_coe x.valMinAbs
    _ = Complex.exp
        (Complex.I * (2 * Real.pi * (x.valMinAbs : Real) / N : Real)) := by push_cast; ring_nf
@[simp] lemma cor57_norm_exponential {N : Nat} [NeZero N]
    (x : ZMod N) : ‖exponential x‖ = 1 := by
  exact AddChar.norm_apply (ZMod.stdAddChar (N := N)) x
@[simp] lemma exponential_zero {N : Nat} [NeZero N] :
    exponential (0 : ZMod N) = 1 := by
  exact AddChar.map_zero_eq_one (ZMod.stdAddChar (N := N))
theorem lemma55_centeredAbs_intCast_le {N : Nat} [NeZero N] (i : Int) :
    centeredAbs (i : ZMod N) ≤ i.natAbs := by
  have hnat (n : Nat) : centeredAbs (n : ZMod N) ≤ n := by
    rw [centeredAbs, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast]
    exact (Nat.min_le_left _ _).trans (Nat.mod_le n N)
  cases i with
  | ofNat n => simpa using hnat n
  | negSucc n =>
      have heq : ((Int.negSucc n : Int) : ZMod N) = -((n + 1 : Nat) : ZMod N) := by norm_num
      rw [heq, centeredAbs, ZMod.natAbs_valMinAbs_neg]
      exact hnat (n + 1)
@[simp] lemma fourier_indicator_zero {N : Nat} [NeZero N]
    (A : Finset (ZMod N)) : fourier (indicator A) 0 = (A.card : Complex) := by
  classical
  simp [fourier, ZMod.dft_apply, indicator]
lemma natCast_centeredAbs_eq_or_neg {N : Nat} [NeZero N]
    (r : ZMod N) : (centeredAbs r : ZMod N) = r ∨
      (centeredAbs r : ZMod N) = -r := by
  have hcast := ZMod.natCast_natAbs_valMinAbs r
  unfold centeredAbs
  split at hcast
  · exact Or.inl hcast
  · exact Or.inr hcast
@[simp] lemma lemma78_indicator_star {N : Nat}
    (A : Finset (ZMod N)) (x : ZMod N) : star (indicator A x) = indicator A x := by
  classical
  by_cases hx : x ∈ A <;> simp [indicator, hx]
lemma modInterval_one_carrier {N : Nat} (t : ZMod N) :
    (modInterval N t 1).carrier = {t} := by
  classical
  ext x
  simp only [modInterval, ModAP.carrier, Finset.mem_image, Finset.mem_singleton]
  exact ⟨fun ⟨i, _, hi⟩ => by fin_cases i; simpa using hi.symm,
         fun hx => ⟨0, Finset.mem_univ _, by simpa using hx.symm⟩⟩
@[simp] theorem centeredAbs_neg {N : Nat} [NeZero N] (x : ZMod N) :
    centeredAbs (-x) = centeredAbs x := ZMod.natAbs_valMinAbs_neg x
end LeanProofs.GowersSzemeredi
end
section
open scoped BigOperators ZMod
open Finset
namespace LeanProofs.GowersSzemeredi
lemma cor57_norm_exponential_sub_one_le {N : Nat} [NeZero N]
    (x : ZMod N) :
    ‖exponential x - 1‖ ≤ 2 * Real.pi * centeredAbs x / N := by
  have hN : (0 : Real) < N := by exact_mod_cast NeZero.pos N
  have habsval : |(x.valMinAbs : Real)| = (centeredAbs x : Real) := by
    rw [centeredAbs, ← Int.cast_abs, Int.abs_eq_natAbs]
    rfl
  rw [cor24_exponential_eq_exp_valMinAbs]
  calc
    ‖Complex.exp
        (Complex.I * (2 * Real.pi * (x.valMinAbs : Real) / N : Real)) - 1‖ ≤
        ‖2 * Real.pi * (x.valMinAbs : Real) / N‖ :=
      Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * Real.pi * centeredAbs x / N := by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : Real) ≤ 2),
        abs_of_pos Real.pi_pos, habsval, abs_of_pos hN]
end LeanProofs.GowersSzemeredi
end
section
open scoped BigOperators Pointwise ZMod
open Finset
namespace LeanProofs.GowersSzemeredi
def diameterAtMostReal {N : Nat} (A : Finset (ZMod N)) (s : Real) : Prop :=
  exists d : Nat, diameterAtMost A d /\ (d : Real) <= s
end LeanProofs.GowersSzemeredi
end
section
namespace LeanProofs.GowersSzemeredi
alias recurrence_centeredAbs_intCast_le := lemma55_centeredAbs_intCast_le
end LeanProofs.GowersSzemeredi
end
section
open scoped BigOperators Pointwise ZMod Combinatorics.Additive
open Finset
namespace LeanProofs.GowersSzemeredi
structure IntAP where
  start : Int
  step : Nat
  length : Nat
noncomputable def IntAP.carrier (P : IntAP) : Finset Int := by
  classical
  exact Finset.univ.image fun i : Fin P.length =>
    P.start + ((i : Nat) * P.step : Nat)
def IntAP.IsProper (P : IntAP) : Prop :=
  0 < P.step /\ P.carrier.card = P.length
end LeanProofs.GowersSzemeredi
end
section
open scoped BigOperators Pointwise ZMod
open Finset
namespace LeanProofs.GowersSzemeredi
@[simp] private lemma fourier_natWeight_zero {N : Nat} [NeZero N]
    (w : ZMod N → Nat) :
    fourier (fun x => (w x : Complex)) 0 = ((∑ x, w x : Nat) : Complex) := by
  simp [fourier, ZMod.dft_apply]
@[simp] lemma lemma55_centeredAbs_neg {N : Nat} [NeZero N]
    (x : ZMod N) : centeredAbs (-x) = centeredAbs x := by
  unfold centeredAbs
  exact ZMod.natAbs_valMinAbs_neg x
lemma lemma55_centeredAbs_natCast_le {N i : Nat} [NeZero N] :
    centeredAbs (i : ZMod N) ≤ i := by
  rw [centeredAbs, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast]
  exact (Nat.min_le_left _ _).trans (Nat.mod_le i N)
alias lemma55_natCast_centeredAbs_eq_or_neg := natCast_centeredAbs_eq_or_neg
end LeanProofs.GowersSzemeredi
end
section
open scoped BigOperators ZMod
open Finset
namespace LeanProofs.GowersSzemeredi
alias cor57_exponential_eq_exp_valMinAbs := cor24_exponential_eq_exp_valMinAbs
lemma cor57_centeredAbs_neg_natCast_le {N i : Nat} [NeZero N] :
    centeredAbs (-(i : ZMod N)) ≤ i := by
  rw [centeredAbs, ZMod.natAbs_valMinAbs_neg]
  exact lemma55_centeredAbs_natCast_le
lemma cor57_phase_close_of_mem_interval {N d : Nat} [NeZero N]
    (a y : ZMod N) (hy : y ∈ (modInterval N a (d + 1)).carrier) :
    ‖exponential (-y) - exponential (-a)‖ ≤
      2 * Real.pi * d / N := by
  unfold ModAP.carrier modInterval at hy
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mul_one] at hy
  obtain ⟨i, rfl⟩ := hy
  rw [neg_add, exponential_add, ← mul_sub_one, norm_mul, cor57_norm_exponential, one_mul]
  refine (cor57_norm_exponential_sub_one_le _).trans ?_
  gcongr
  exact_mod_cast (cor57_centeredAbs_neg_natCast_le (N := N) (i := (i : Nat))).trans (Fin.is_le i)
end LeanProofs.GowersSzemeredi
end
section
open scoped BigOperators Pointwise ZMod
open Finset
namespace LeanProofs.GowersSzemeredi
def section5IndexPoint {N : Nat} (P : ModAP N) (t : Nat) : ZMod N :=
  P.start + (t : ZMod N) * P.step
def section5Transport {N : Nat} (P : ModAP N) (R : NatAP) : ModAP N where
  start := section5IndexPoint P R.start
  step := (R.step : ZMod N) * P.step
  length := R.length
@[simp] theorem section5Transport_length {N : Nat} (P : ModAP N) (R : NatAP) :
    (section5Transport P R).length = R.length :=
  rfl
theorem section5_carrier_eq_image_range {N : Nat} (P : ModAP N) :
    P.carrier = (Finset.range P.length).image (section5IndexPoint P) := by
  ext x
  unfold ModAP.carrier section5IndexPoint
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.isLt, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩
theorem section5Transport_carrier {N : Nat} (P : ModAP N) (R : NatAP) :
    (section5Transport P R).carrier =
      R.carrier.image (section5IndexPoint P) := by
  ext x
  simp only [ModAP.carrier, NatAP.carrier, section5Transport,
    section5IndexPoint, Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    refine ⟨R.start + (i : Nat) * R.step, ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    push_cast
    ring
  · rintro ⟨t, ⟨i, _, rfl⟩, rfl⟩
    refine ⟨i, Finset.mem_univ _, ?_⟩
    push_cast
    ring
theorem section5IndexPoint_injective_on_range {N : Nat} [NeZero N]
    (P : ModAP N) (hP : P.IsProper) :
    Set.InjOn (section5IndexPoint P) (Finset.range P.length : Set Nat) := by
  rw [ModAP.IsProper, section5_carrier_eq_image_range] at hP
  have hinj : Set.InjOn (section5IndexPoint P)
      (Finset.range P.length : Set Nat) := by
    apply Finset.card_image_iff.mp
    simpa only [Finset.card_range] using hP
  exact hinj
theorem section5Transport_isProper {N : Nat} [NeZero N]
    (P : ModAP N) (R : NatAP) (hP : P.IsProper) (hR : R.IsProper)
    (hsub : R.carrier ⊆ Finset.range P.length) :
    (section5Transport P R).IsProper := by
  rw [ModAP.IsProper, section5Transport_carrier,
    Finset.card_image_iff.mpr]
  · exact hR.2
  · intro x hx y hy hxy
    exact section5IndexPoint_injective_on_range P hP (hsub hx) (hsub hy) hxy
theorem section5Transport_partition {N M : Nat} [NeZero N]
    (P : ModAP N) (R : Fin M → NatAP) (hP : P.IsProper)
    (hR : IsNatAPPartition R (Finset.range P.length)) :
    IsPartition (fun j => (section5Transport P (R j)).carrier) P.carrier := by
  have hinj := section5IndexPoint_injective_on_range P hP
  simp only [section5Transport_carrier]
  refine ⟨fun x => ?_, fun i j hij => ?_⟩
  · rw [section5_carrier_eq_image_range]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨j, htj⟩ := (hR.1 t).mp ht
      exact ⟨j, t, htj, rfl⟩
    · rintro ⟨j, t, htj, rfl⟩
      exact ⟨t, IsPartition.cell_subset hR j htj, rfl⟩
  · rw [Finset.disjoint_left]
    rintro _ hxi hxj
    obtain ⟨s, hsi, rfl⟩ := Finset.mem_image.mp hxi
    obtain ⟨t, htj, hts⟩ := Finset.mem_image.mp hxj
    obtain rfl := hinj (IsPartition.cell_subset hR j htj) (IsPartition.cell_subset hR i hsi) hts
    exact Finset.disjoint_left.mp (hR.2 i j hij) hsi htj
alias downstream_norm_exponential_sub_one_le := cor57_norm_exponential_sub_one_le
alias downstream_phase_close_of_mem_interval := cor57_phase_close_of_mem_interval
end LeanProofs.GowersSzemeredi
end
section
open scoped BigOperators Pointwise ZMod
open Finset
namespace LeanProofs.GowersSzemeredi
def section5NatIndexPoint (P : NatAP) (t : Nat) : Nat :=
  P.start + t * P.step
def section5NatTransport (P R : NatAP) : NatAP where
  start := section5NatIndexPoint P R.start
  step := R.step * P.step
  length := R.length
@[simp] theorem section5NatTransport_length (P R : NatAP) :
    (section5NatTransport P R).length = R.length :=
  rfl
theorem section5Nat_carrier_eq_image_range (P : NatAP) :
    P.carrier = (Finset.range P.length).image (section5NatIndexPoint P) := by
  ext x
  unfold NatAP.carrier section5NatIndexPoint
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.isLt, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩
theorem section5NatTransport_carrier (P R : NatAP) :
    (section5NatTransport P R).carrier =
      R.carrier.image (section5NatIndexPoint P) := by
  ext x
  simp only [NatAP.carrier, section5NatTransport, section5NatIndexPoint,
    Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    refine ⟨R.start + (i : Nat) * R.step, ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    ring
  · rintro ⟨t, ⟨i, _, rfl⟩, rfl⟩
    refine ⟨i, Finset.mem_univ _, ?_⟩
    ring
theorem section5NatIndexPoint_injective (P : NatAP) (hstep : 0 < P.step) :
    Function.Injective (section5NatIndexPoint P) := by
  intro x y hxy
  unfold section5NatIndexPoint at hxy
  exact Nat.mul_right_cancel hstep (Nat.add_left_cancel hxy)
theorem section5NatTransport_isProper (P R : NatAP)
    (hP : P.IsProper) (hR : R.IsProper) :
    (section5NatTransport P R).IsProper := by
  constructor
  · exact Nat.mul_pos hR.1 hP.1
  · rw [section5NatTransport_carrier, Finset.card_image_iff.mpr]
    · exact hR.2
    · exact (section5NatIndexPoint_injective P hP.1).injOn
theorem section5NatTransport_partition {M : Nat} (P : NatAP)
    (R : Fin M -> NatAP) (hP : P.IsProper)
    (hR : IsNatAPPartition R (Finset.range P.length)) :
    IsNatAPPartition (fun j => section5NatTransport P (R j)) P.carrier := by
  refine ⟨fun x => ?_, fun i j hij => ?_⟩
  · simp only [section5NatTransport_carrier, section5Nat_carrier_eq_image_range P,
      Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨j, htj⟩ := (hR.1 t).mp ht
      exact ⟨j, t, htj, rfl⟩
    · rintro ⟨j, t, htj, rfl⟩
      exact ⟨t, IsPartition.cell_subset hR j htj, rfl⟩
  · simpa only [section5NatTransport_carrier,
      Finset.disjoint_image (section5NatIndexPoint_injective P hP.1)] using hR.2 i j hij
theorem diameterAtMostReal_mono {N : Nat} {A B : Finset (ZMod N)}
    {s t : Real} (hAB : A ⊆ B) (hB : diameterAtMostReal B s)
    (hst : s <= t) : diameterAtMostReal A t := by
  obtain ⟨d, hd, hdscale⟩ := hB
  obtain ⟨a, ha⟩ := hd
  exact ⟨d, ⟨a, hAB.trans ha⟩, hdscale.trans hst⟩
noncomputable def section5NatFlattenEquiv {M : Nat} (L : Fin M -> Nat) :
    (Sigma fun i : Fin M => Fin (L i)) ≃ Fin (∑ i, L i) :=
  Fintype.equivFinOfCardEq (by simp)
noncomputable def section5NatFlatten {M : Nat} (L : Fin M -> Nat)
    (R : (i : Fin M) -> Fin (L i) -> NatAP) :
    Fin (∑ i, L i) -> NatAP := fun j =>
  let z := (section5NatFlattenEquiv L).symm j
  R z.1 z.2
theorem section5NatFlatten_partition {M : Nat} (P : Fin M -> NatAP)
    (S : Finset Nat) (L : Fin M -> Nat)
    (R : (i : Fin M) -> Fin (L i) -> NatAP)
    (hP : IsNatAPPartition P S)
    (hR : forall i, IsNatAPPartition (R i) (P i).carrier) :
    IsNatAPPartition (section5NatFlatten L R) S := by
  let e := section5NatFlattenEquiv L
  have hsigma := IsPartition.sigma L (fun i => (P i).carrier) S
    (fun i j => (R i j).carrier) hP hR
  exact ⟨fun x => (hsigma.1 x).trans e.exists_congr_left, fun i j hij =>
    hsigma.2 (e.symm i) (e.symm j) (bne_iff_ne.mpr (e.symm.injective.ne (bne_iff_ne.mp hij)))⟩
def section5RangeNatAP (r : Nat) : NatAP where
  start := 0
  step := 1
  length := r
@[simp] theorem section5RangeNatAP_length (r : Nat) :
    (section5RangeNatAP r).length = r :=
  rfl
@[simp] theorem section5RangeNatAP_carrier (r : Nat) :
    (section5RangeNatAP r).carrier = Finset.range r := by
  ext x
  simp only [NatAP.carrier, section5RangeNatAP, Finset.mem_image,
    Finset.mem_range, zero_add, mul_one]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact i.isLt
  · intro hx
    exact ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
end LeanProofs.GowersSzemeredi
end
section
open scoped BigOperators
open Finset
namespace LeanProofs.GowersSzemeredi
open BaseCase
private def chunkNatAP (L m : Nat) (j : Fin (L / m)) : NatAP where
  start := coarseChunkStart m (L % m) j
  step := 1
  length := coarseChunkLength m (L % m) j
private lemma chunkNatAP_mem (L m : Nat) (j : Fin (L / m)) (x : Nat) :
    x ∈ (chunkNatAP L m j).carrier ↔
      ∃ i : Nat, i < coarseChunkLength m (L % m) j ∧
        x = coarseChunkStart m (L % m) j + i := by
  simp only [NatAP.carrier, chunkNatAP, mem_image, mul_one]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ⟨i, i.isLt, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, mem_univ _, rfl⟩
private lemma chunkNatAP_proper (L m : Nat) (j : Fin (L / m)) :
    (chunkNatAP L m j).IsProper := by
  refine ⟨by simp [chunkNatAP], ?_⟩
  unfold NatAP.carrier
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    apply Fin.ext
    simpa [chunkNatAP] using hij
private lemma chunkNatAP_partition (L m : Nat) (hm : 0 < m) (hLm : m * m ≤ L) :
    IsNatAPPartition (chunkNatAP L m) (Finset.range L) := by
  constructor
  · intro x
    simp only [mem_range, chunkNatAP_mem]
    constructor
    · exact exists_coarseChunk hm hLm
    · rintro ⟨j, i, hi, rfl⟩
      exact coarseChunk_index_lt hm hLm j hi
  · intro j j' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, hxi⟩ := (chunkNatAP_mem L m j x).mp hx
    obtain ⟨i', hi', hxi'⟩ := (chunkNatAP_mem L m j' x).mp hx'
    exact (bne_iff_ne.mp hne) (coarseChunk_unique j j' i i' hi hi' hxi hxi')
theorem section5_target_interval_partition_unit_step (L v : Nat)
    (hv : 1 ≤ v) (hL : v ^ 2 ≤ L) :
    ∃ M : Nat, ∃ P : Fin M → NatAP,
      0 < M ∧ IsNatAPPartition P (Finset.range L) ∧
      (∀ j, (P j).IsProper ∧ 0 < (P j).length ∧
        ((P j).length = v - 1 ∨ (P j).length = v)) ∧
      ∀ j, (P j).step = 1 := by
  let m := max (v - 1) 1
  have hm : 0 < m := by omega
  have hLm : m * m ≤ L :=
    (Nat.mul_le_mul (by omega : m ≤ v) (by omega : m ≤ v)).trans (by simpa [pow_two] using hL)
  refine ⟨L / m, chunkNatAP L m, Nat.div_pos ((Nat.le_mul_self m).trans hLm) hm,
    chunkNatAP_partition L m hm hLm, fun j => ⟨chunkNatAP_proper L m j,
      hm.trans_le (coarseChunk_length_bounds hm j).1, ?_⟩, fun _ => rfl⟩
  have := Nat.mod_lt L hm
  dsimp only [chunkNatAP, coarseChunkLength]
  split_ifs <;> omega
end LeanProofs.GowersSzemeredi
end
section
open scoped BigOperators
open Finset
namespace LeanProofs.GowersSzemeredi
def residueNatAP (r p : Nat) (a : Fin p) : NatAP where
  start := a
  step := p
  length := (r - 1 - a) / p + 1
theorem residueNatAP_index_lt {r p : Nat} (hp : 0 < p) (hpr : p ≤ r)
    (a : Fin p) (i : Nat) : i < (residueNatAP r p a).length ↔ a + i * p < r := by
  change i < (r - 1 - a) / p + 1 ↔ _
  rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp]
  omega
theorem residueNatAP_mem (r p : Nat) (a : Fin p) (x : Nat) :
    x ∈ (residueNatAP r p a).carrier ↔
      ∃ i : Nat, i < (residueNatAP r p a).length ∧ a + i * p = x := by
  simp only [NatAP.carrier, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.isLt, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩
theorem residueNatAP_proper {r p : Nat} (hp : 0 < p) (a : Fin p) :
    (residueNatAP r p a).IsProper := by
  refine ⟨hp, ?_⟩
  unfold NatAP.carrier
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    exact Fin.ext (Nat.mul_right_cancel hp (Nat.add_left_cancel hij))
theorem residueNatAP_partition {r p : Nat} (hp : 0 < p) (hpr : p ≤ r) :
    IsNatAPPartition (residueNatAP r p) (Finset.range r) := by
  constructor
  · intro x
    simp only [mem_range, residueNatAP_mem]
    constructor
    · intro hx
      refine ⟨⟨x % p, Nat.mod_lt _ hp⟩, x / p, ?_, ?_⟩
      · apply (residueNatAP_index_lt hp hpr _ _).2
        simpa [Nat.mul_comm, Nat.mod_add_div] using hx
      · simpa [Nat.mul_comm] using Nat.mod_add_div x p
    · rintro ⟨a, i, hi, rfl⟩
      exact (residueNatAP_index_lt hp hpr a i).1 hi
  · intro a b hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, _, hix⟩ := (residueNatAP_mem r p a x).mp hx
    obtain ⟨j, _, hjx⟩ := (residueNatAP_mem r p b x).mp hx'
    have hmod := congrArg (fun x : Nat => x % p) (hix.trans hjx.symm)
    have hab : a = b := by
      apply Fin.ext
      simpa [Nat.add_mod, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hmod
    exact (bne_iff_ne.mp hne) hab
theorem section5_residue_target_partition (r p v : Nat)
    (hp : 0 < p) (hv : 1 ≤ v) (hsize : p * v ^ 2 ≤ r) :
    ∃ M : Nat, ∃ Q : Fin M → NatAP,
      0 < M ∧ IsNatAPPartition Q (Finset.range r) ∧
      (∀ j, (Q j).IsProper ∧ 0 < (Q j).length ∧
        ((Q j).length = v - 1 ∨ (Q j).length = v)) ∧
      ∀ j, (Q j).step = p := by
  have hv2 : 1 ≤ v ^ 2 := one_le_pow₀ hv
  have hpr : p ≤ r := by nlinarith
  obtain ⟨w, hw⟩ : ∃ w, v ^ 2 = w + 1 := ⟨v ^ 2 - 1, by omega⟩
  let P := residueNatAP r p
  have hlong (a : Fin p) : v ^ 2 ≤ (residueNatAP r p a).length := by
    have := (residueNatAP_index_lt hp hpr a w).2 (by rw [hw] at hsize; nlinarith [a.isLt])
    omega
  choose L R hL hRpart hRcells hRstep using
    fun a => section5_target_interval_partition_unit_step (P a).length v hv (hlong a)
  let T (a : Fin p) (i : Fin (L a)) := section5NatTransport (P a) (R a i)
  refine ⟨∑ a, L a, section5NatFlatten L T,
    (hL ⟨0, hp⟩).trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)),
    section5NatFlatten_partition P _ L T (residueNatAP_partition hp hpr) fun a =>
      section5NatTransport_partition (P a) (R a) (residueNatAP_proper hp a) (hRpart a),
    fun j => ?_, fun j => ?_⟩
  · let z := (section5NatFlattenEquiv L).symm j
    exact ⟨section5NatTransport_isProper (P z.1) (R z.1 z.2)
      (residueNatAP_proper hp z.1) (hRcells z.1 z.2).1, (hRcells z.1 z.2).2⟩
  · change (R _ _).step * p = p
    rw [hRstep, one_mul]
end LeanProofs.GowersSzemeredi
end
section
open scoped BigOperators Pointwise ZMod
open Finset
namespace LeanProofs.GowersSzemeredi
abbrev Pair (N : Nat) := ZMod N × ZMod N
abbrev VerticalParallelogram (N : Nat) := Fin 5 → ZMod N
def VerticalParallelogram.x {N : Nat} (P : VerticalParallelogram N) : ZMod N := P 0
def VerticalParallelogram.y {N : Nat} (P : VerticalParallelogram N) : ZMod N := P 1
def VerticalParallelogram.y' {N : Nat} (P : VerticalParallelogram N) : ZMod N := P 2
def VerticalParallelogram.width {N : Nat} (P : VerticalParallelogram N) : ZMod N := P 3
def VerticalParallelogram.height {N : Nat} (P : VerticalParallelogram N) : ZMod N := P 4
noncomputable def VerticalParallelogram.carrier {N : Nat}
    (P : VerticalParallelogram N) : Finset (Pair N) := by
  classical
  exact {(P.x, P.y), (P.x, P.y + P.height),
    (P.x + P.width, P.y'), (P.x + P.width, P.y' + P.height)}
abbrev DArrangement (N d : Nat) :=
  (Fin (2 * d) → ZMod N) × (Fin (2 * d) → ZMod N) × ZMod N
def DArrangement.x {N d : Nat} (R : DArrangement N d) : Fin (2 * d) → ZMod N := R.1
def DArrangement.y {N d : Nat} (R : DArrangement N d) : Fin (2 * d) → ZMod N := R.2.1
def DArrangement.height {N d : Nat} (R : DArrangement N d) : ZMod N := R.2.2
end LeanProofs.GowersSzemeredi
end
section
namespace LeanProofs.GowersSzemeredi
theorem Box.width_le_axis_length {N k : Nat} (P : Box N k) (i : Fin k) :
    P.width ≤ (P.axis i).length := by
  have hk : k ≠ 0 := by have := i.isLt; omega
  simp only [Box.width, dif_neg hk]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
end LeanProofs.GowersSzemeredi
end
section
open scoped BigOperators
open Finset
namespace LeanProofs.GowersSzemeredi
theorem Box.le_width_of_le_axis {N k v : Nat} (P : Box N k) (hk : 0 < k)
    (h : ∀ i, v ≤ (P.axis i).length) : v ≤ P.width := by
  simp only [Box.width, dif_neg (Nat.ne_of_gt hk)]
  apply Finset.le_min'
  intro y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  exact h i
def boxProductCell {N k : Nat} (m : Fin k → Nat)
    (Q : (i : Fin k) → Fin (m i) → ModAP N) (d : ZMod N)
    (hstep : ∀ i j, (Q i j).step = d) (j : ∀ i, Fin (m i)) : Box N k where
  axis i := Q i (j i)
  commonDiff := d
  axis_step i := hstep i (j i)
theorem boxProductCell_partition {N k : Nat} [NeZero N] (P : Box N k)
    (m : Fin k → Nat) (Q : (i : Fin k) → Fin (m i) → ModAP N) (d : ZMod N)
    (hstep : ∀ i j, (Q i j).step = d)
    (hpart : ∀ i, IsPartition (fun j => (Q i j).carrier) (P.axis i).carrier) :
    IsBoxPartition
      (fun j : Fin (Fintype.card (∀ i, Fin (m i))) =>
        boxProductCell m Q d hstep ((Fintype.equivFin _).symm j)) P := by
  refine ⟨fun x => ?_, fun j l hjl => Finset.disjoint_left.mpr fun x hxj hxl => ?_⟩
  · simp only [Box.carrier, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hx => ?_, fun ⟨j, hj⟩ i => ((hpart i).1 _).mpr ⟨_, hj i⟩⟩
    choose j hj using fun i => ((hpart i).1 _).mp (hx i)
    exact ⟨Fintype.equivFin _ j, by simpa [boxProductCell] using hj⟩
  ·
    exact bne_iff_ne.mp hjl ((Fintype.equivFin _).symm.injective (funext fun i =>
      Classical.byContradiction fun hne => Finset.disjoint_left.mp
        ((hpart i).2 _ _ (bne_iff_ne.mpr hne)) ((Finset.mem_filter.mp hxj).2 i)
        ((Finset.mem_filter.mp hxl).2 i)))
theorem section5_box_residue_partition {N k : Nat} [NeZero N]
    (P : Box N k) (hP : P.IsProper) (hk : 0 < k) (p v : Nat)
    (hp : 0 < p) (hv : 1 ≤ v) (hsize : p * v ^ 2 ≤ P.width) :
    ∃ M : Nat, ∃ Q : Fin M → Box N k,
      IsBoxPartition Q P ∧ (∀ j, (Q j).IsProper) ∧
      (∀ j, v - 1 ≤ (Q j).width) ∧
      (∀ j i, 0 < ((Q j).axis i).length ∧
        (((Q j).axis i).length = v - 1 ∨ ((Q j).axis i).length = v)) ∧
      ∀ j, (Q j).commonDiff = (p : ZMod N) * P.commonDiff := by
  choose m R _ hRpart hRprop hRstep using fun i => section5_residue_target_partition
    (P.axis i).length p v hp hv (hsize.trans (P.width_le_axis_length i))
  let T (i : Fin k) (j : Fin (m i)) := section5Transport (P.axis i) (R i j)
  have hTstep (i : Fin k) (j : Fin (m i)) : (T i j).step = (p : ZMod N) * P.commonDiff := by
    simp only [T, section5Transport, hRstep, P.axis_step]
  refine ⟨_, _, boxProductCell_partition P m T _ hTstep fun i =>
      section5Transport_partition (P.axis i) (R i) (hP i) (hRpart i),
    fun j i => section5Transport_isProper (P.axis i) _ (hP i) (hRprop i _).1
      (IsPartition.cell_subset (hRpart i) _),
    fun j => Box.le_width_of_le_axis _ hk fun i =>
      (hRprop i _).2.2.elim Eq.ge fun h => (Nat.sub_le v 1).trans h.ge,
    fun j i => (hRprop i _).2, fun j => rfl⟩
def boxIndexSet {N k : Nat} (P : Box N k) : Finset (Fin k → Nat) :=
  Fintype.piFinset fun i => Finset.range (P.axis i).length
def boxIndexPoint {N k : Nat} (P : Box N k) (t : Fin k → Nat) : Point N k :=
  fun i => (P.axis i).start + P.commonDiff * (t i : ZMod N)
theorem Box.carrier_eq_index_image {N k : Nat} [NeZero N] (P : Box N k) :
    P.carrier = (boxIndexSet P).image (boxIndexPoint P) := by
  ext x
  simp only [Box.carrier, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hx
    have hex : ∀ i, ∃ t : Nat, t < (P.axis i).length ∧
        (P.axis i).start + P.commonDiff * (t : ZMod N) = x i := by
      intro i
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (hx i)
      refine ⟨t, t.isLt, ?_⟩
      simpa only [P.axis_step, mul_comm] using ht
    choose t ht htx using hex
    exact ⟨t, (Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (ht i)), funext htx⟩
  · rintro ⟨t, ht, rfl⟩ i
    have hi := Finset.mem_range.mp (Fintype.mem_piFinset.mp ht i)
    apply Finset.mem_image.mpr
    refine ⟨⟨t i, hi⟩, Finset.mem_univ _, ?_⟩
    simp only [boxIndexPoint, P.axis_step, mul_comm]
end LeanProofs.GowersSzemeredi
end
section
open scoped BigOperators
open Finset
namespace LeanProofs.GowersSzemeredi
theorem modInterval_zero_carrier {N L : Nat} :
    (modInterval N 0 L).carrier = (Finset.range L).image (fun t : Nat => (t : ZMod N)) := by
  rw [section5_carrier_eq_image_range]
  change (Finset.range L).image (fun t : Nat => (0 : ZMod N) + (t : ZMod N) * 1) = _
  simp
theorem modInterval_zero_isProper {N L : Nat} [NeZero N] (hL : L ≤ N) :
    (modInterval N 0 L).IsProper := by
  rw [ModAP.IsProper, modInterval_zero_carrier, Finset.card_image_iff.mpr]
  · simp [modInterval]
  · intro x hx y hy hxy
    have hxN : x < N := (Finset.mem_range.mp hx).trans_le hL
    have hyN : y < N := (Finset.mem_range.mp hy).trans_le hL
    have h := congrArg ZMod.val hxy
    simpa only [ZMod.val_natCast_of_lt hxN, ZMod.val_natCast_of_lt hyN] using h
theorem modAP_affine_injective_on_indices {N : Nat} [NeZero N]
    (P : ModAP N) (hP : P.IsProper) :
    Set.InjOn (fun t : ZMod N => P.start + P.step * t)
      ((modInterval N 0 P.length).carrier : Set (ZMod N)) := by
  intro x hx y hy hxy
  rw [modInterval_zero_carrier] at hx hy
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
  have hst : s = t := section5IndexPoint_injective_on_range P hP hs ht
    (by simpa [section5IndexPoint, mul_comm] using hxy)
  rw [hst]
def modAPAffine {N : Nat} (P R : ModAP N) : ModAP N where
  start := P.start + P.step * R.start
  step := P.step * R.step
  length := R.length
theorem modAPAffine_carrier {N : Nat} (P R : ModAP N) :
    (modAPAffine P R).carrier = R.carrier.image (fun t => P.start + P.step * t) := by
  unfold ModAP.carrier
  rw [Finset.image_image]
  apply Finset.image_congr
  intro i _
  dsimp [modAPAffine, Function.comp_def]
  ring
theorem modAPAffine_isProper {N : Nat} [NeZero N] (P R : ModAP N)
    (hP : P.IsProper) (hR : R.IsProper)
    (hsub : R.carrier ⊆ (modInterval N 0 P.length).carrier) :
    (modAPAffine P R).IsProper := by
  rw [ModAP.IsProper, modAPAffine_carrier,
    Finset.card_image_iff.mpr ((modAP_affine_injective_on_indices P hP).mono hsub)]
  exact hR
def boxIndexModel {N k : Nat} (P : Box N k) : Box N k where
  axis i := modInterval N 0 (P.axis i).length
  commonDiff := 1
  axis_step _i := rfl
theorem boxIndexModel_isProper {N k : Nat} [NeZero N]
    (P : Box N k) (hP : P.IsProper) : (boxIndexModel P).IsProper := by
  intro i
  apply modInterval_zero_isProper
  rw [← hP i]
  simpa using Finset.card_le_univ (P.axis i).carrier
@[simp] theorem boxIndexModel_width {N k : Nat} (P : Box N k) :
    (boxIndexModel P).width = P.width := by
  simp [Box.width, boxIndexModel, modInterval]
def boxAffinePoint {N k : Nat} (P : Box N k) (t : Point N k) : Point N k :=
  fun i => (P.axis i).start + P.commonDiff * t i
def boxAffineTransport {N k : Nat} (P Q : Box N k) : Box N k where
  axis i := modAPAffine (P.axis i) (Q.axis i)
  commonDiff := P.commonDiff * Q.commonDiff
  axis_step i := by simp [modAPAffine, P.axis_step, Q.axis_step]
@[simp] theorem boxAffineTransport_width {N k : Nat} (P Q : Box N k) :
    (boxAffineTransport P Q).width = Q.width := by
  simp [Box.width, boxAffineTransport, modAPAffine]
theorem boxAffineTransport_carrier {N k : Nat} [NeZero N] (P Q : Box N k) :
    (boxAffineTransport P Q).carrier = Q.carrier.image (boxAffinePoint P) := by
  ext x
  simp only [Box.carrier, Finset.mem_filter, Finset.mem_univ, true_and,
    boxAffineTransport, modAPAffine_carrier, Finset.mem_image]
  constructor
  · intro hx
    choose t ht heq using hx
    refine ⟨t, ht, ?_⟩
    funext i
    simpa [boxAffinePoint, P.axis_step] using heq i
  · rintro ⟨t, ht, rfl⟩ i
    exact ⟨t i, ht i, by simp [boxAffinePoint, P.axis_step]⟩
theorem boxAffinePoint_image_indexModel {N k : Nat} [NeZero N] (P : Box N k) :
    (boxIndexModel P).carrier.image (boxAffinePoint P) = P.carrier := by
  rw [← boxAffineTransport_carrier]
  ext x
  simp only [Box.carrier, boxAffineTransport, boxIndexModel, modAPAffine,
    modInterval, ModAP.carrier, P.axis_step, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, zero_add, one_mul, mul_one]
  refine forall_congr' fun i => exists_congr fun a => ?_
  exact ⟨fun h => by simpa [mul_zero, add_zero] using h.2,
         fun h => ⟨Finset.mem_univ _, by simpa [mul_zero, add_zero] using h⟩⟩
theorem boxAffinePoint_injective_on_indexModel {N k : Nat} [NeZero N]
    (P : Box N k) (hP : P.IsProper) :
    Set.InjOn (boxAffinePoint P) ((boxIndexModel P).carrier : Set (Point N k)) := by
  intro x hx y hy hxy
  have hx' : ∀ i, x i ∈ (modInterval N 0 (P.axis i).length).carrier :=
    ((@Finset.mem_filter _ _ _ _ _).mp (Finset.mem_coe.mp hx)).2
  have hy' : ∀ i, y i ∈ (modInterval N 0 (P.axis i).length).carrier :=
    ((@Finset.mem_filter _ _ _ _ _).mp (Finset.mem_coe.mp hy)).2
  funext i
  apply modAP_affine_injective_on_indices (P.axis i) (hP i) (hx' i) (hy' i)
  simpa only [boxAffinePoint, P.axis_step] using congrFun hxy i
theorem Box.axis_carrier_subset_of_carrier_subset {N k : Nat} [NeZero N]
    (Q R : Box N k) (hQ : Q.carrier.Nonempty) (hsub : Q.carrier ⊆ R.carrier)
    (i : Fin k) : (Q.axis i).carrier ⊆ (R.axis i).carrier := by
  obtain ⟨x, hx⟩ := hQ
  have hx' : ∀ j, x j ∈ (Q.axis j).carrier := by
    simpa only [Box.carrier, Finset.mem_filter, Finset.mem_univ, true_and] using hx
  intro y hy
  let z := Function.update x i y
  have hz : z ∈ Q.carrier := by
    simp only [Box.carrier, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    by_cases hji : j = i
    · subst j; simpa [z] using hy
    · simpa [z, hji] using hx' j
  have hz' := hsub hz
  have hzi : z i ∈ (R.axis i).carrier := (Finset.mem_filter.mp hz').2 i
  simpa [z] using hzi
theorem Box.carrier_nonempty_of_axis_pos {N k : Nat} [NeZero N]
    (P : Box N k) (hP : ∀ i, 0 < (P.axis i).length) : P.carrier.Nonempty := by
  refine ⟨fun i => (P.axis i).start, ?_⟩
  simp only [Box.carrier, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun i => Finset.mem_image.mpr (⟨⟨0, hP i⟩, Finset.mem_univ _, by simp⟩)
theorem boxAffineTransport_isProper {N k : Nat} [NeZero N]
    (P Q : Box N k) (hP : P.IsProper) (hQ : Q.IsProper)
    (hne : Q.carrier.Nonempty) (hsub : Q.carrier ⊆ (boxIndexModel P).carrier) :
    (boxAffineTransport P Q).IsProper := by
  intro i
  exact modAPAffine_isProper (P.axis i) (Q.axis i) (hP i) (hQ i)
    (Q.axis_carrier_subset_of_carrier_subset (boxIndexModel P) hne hsub i)
theorem boxAffineTransport_partition {N k M : Nat} [NeZero N]
    (P : Box N k) (hP : P.IsProper) (Q : Fin M → Box N k)
    (hQ : IsBoxPartition Q (boxIndexModel P)) :
    IsBoxPartition (fun j => boxAffineTransport P (Q j)) P := by
  refine ⟨fun x => ?_, fun i j hij => ?_⟩
  · rw [← boxAffinePoint_image_indexModel P]
    simp only [boxAffineTransport_carrier, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨j, hj⟩ := (hQ.1 t).mp ht
      exact ⟨j, t, hj, rfl⟩
    · rintro ⟨j, t, ht, rfl⟩
      exact ⟨t, (hQ.1 t).mpr ⟨j, ht⟩, rfl⟩
  · simp only [boxAffineTransport_carrier, Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hts⟩
    obtain rfl := boxAffinePoint_injective_on_indexModel P hP
      (IsPartition.cell_subset hQ j ht) (IsPartition.cell_subset hQ i hs) hts
    exact Finset.disjoint_left.mp (hQ.2 i j hij) hs ht
def boxFlatten {N k M : Nat} (L : Fin M → Nat)
    (R : (i : Fin M) → Fin (L i) → Box N k) : Fin (∑ i, L i) → Box N k :=
  fun j => let z := (section5NatFlattenEquiv L).symm j; R z.1 z.2
theorem finsetPartition_flatten {X : Type*} [DecidableEq X] {M : Nat}
    (L : Fin M → Nat) (A : Fin M → Finset X) (S : Finset X)
    (B : (i : Fin M) → Fin (L i) → Finset X)
    (hA : IsPartition A S) (hB : ∀ i, IsPartition (B i) (A i)) :
    IsPartition (fun j : Fin (∑ i, L i) =>
      let z := (section5NatFlattenEquiv L).symm j; B z.1 z.2) S := by
  let e := section5NatFlattenEquiv L
  have hsigma := IsPartition.sigma L A S B hA hB
  exact ⟨fun x => (hsigma.1 x).trans e.exists_congr_left, fun i j hij =>
    hsigma.2 (e.symm i) (e.symm j) (bne_iff_ne.mpr (e.symm.injective.ne (bne_iff_ne.mp hij)))⟩
theorem boxFlatten_partition {N k M : Nat} [NeZero N]
    (P : Box N k) (Q : Fin M → Box N k) (L : Fin M → Nat)
    (R : (i : Fin M) → Fin (L i) → Box N k)
    (hQ : IsBoxPartition Q P) (hR : ∀ i, IsBoxPartition (R i) (Q i)) :
    IsBoxPartition (boxFlatten L R) P :=
  finsetPartition_flatten L (fun i => (Q i).carrier) P.carrier
    (fun i j => (R i j).carrier) hQ hR
end LeanProofs.GowersSzemeredi
end
section
namespace OAI
section
namespace Erdos3
theorem symmetricInterval_card (N : ℕ) :
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
  rw [Int.card_Icc]
  omega
theorem symmetricInterval_sum_dilation (f : ℤ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (a : ℤ) (ha : a ≠ 0) (H N : ℕ) (hsize : |(a : ℝ)| * H ≤ N) :
    (∑ n ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), f (a * n)) ≤
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n := by
  classical
  have hsizeZ : |a| * (H : ℤ) ≤ (N : ℤ) := by exact_mod_cast hsize
  have hinj : Function.Injective (fun n : ℤ => a * n) := fun _ _ h => mul_left_cancel₀ ha h
  have hsub : (Finset.Icc (-(H : ℤ)) (H : ℤ)).image (fun n => a * n) ⊆
      Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    have hmabs : |m| ≤ (H : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hm)
    apply Finset.mem_Icc.mpr
    apply abs_le.mp
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hmabs (abs_nonneg a)).trans hsizeZ
  rw [← Finset.sum_image (fun _ _ _ _ h => hinj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open Module RealInnerProductSpace
theorem zspan_covolume_sq_eq_det_gram {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {r : ℕ} (b : Basis (Fin r) ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) ^ 2 = (Matrix.gram ℝ b).det := by
  let b₀ : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  have hrank : Module.finrank ℝ E = r := by simpa using Module.finrank_eq_card_basis b
  let e : Fin (Module.finrank ℝ E) ≃ Fin r := Fin.castOrderIso hrank
  let o : OrthonormalBasis (Fin r) ℝ E := b₀.reindex e
  have hoVolume : MeasureTheory.volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [MeasureTheory.measureReal_def]
    have hfd : MeasureTheory.volume (ZSpan.fundamentalDomain o.toBasis) = 1 := by
      rw [MeasureTheory.measure_congr
        (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis MeasureTheory.volume)]
      exact o.volume_parallelepiped
    rw [hfd]
    simp
  have hcov : ZLattice.covolume (Submodule.span ℤ (Set.range b)) = |o.toBasis.det b| := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain
      (Submodule.span ℤ (Set.range b)) MeasureTheory.volume
      (ZSpan.isAddFundamentalDomain b MeasureTheory.volume),
      ZSpan.measureReal_fundamentalDomain b MeasureTheory.volume o.toBasis, hoVolume, mul_one]
  rw [hcov, sq_abs, o.toBasis.det_apply]
  rw [Matrix.gram_eq_conjTranspose_mul o b, Matrix.det_mul, Matrix.det_conjTranspose]
  have hm : o.toBasis.toMatrix b = Matrix.of fun i j => o.repr (b j) i := by
    ext i j
    rfl
  rw [hm]
  simp [pow_two]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open Module
theorem gram_det_basis_change {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Basis ι ℝ E) (v : ι → E) :
    (Matrix.gram ℝ v).det = (b.det v) ^ 2 * (Matrix.gram ℝ b).det := by
  classical
  let o : OrthonormalBasis ι ℝ E := (stdOrthonormalBasis ℝ E).reindex
    (Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using finrank_eq_card_basis b))
  have hd (w : ι → E) : (Matrix.gram ℝ w).det = (o.toBasis.toMatrix w).det ^ 2 := by
    rw [Matrix.gram_eq_conjTranspose_mul o w, Matrix.det_mul, Matrix.det_conjTranspose]
    have he : o.toBasis.toMatrix w = Matrix.of (fun i j => o.repr (w j) i) := by
      ext i j
      rfl
    rw [he]
    simp [pow_two]
  rw [hd v, hd b, b.det_apply, ← o.toBasis.toMatrix_mul_toMatrix b v, Matrix.det_mul]
  ring
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open Module
theorem basis_inr_repr_zero_of_mem_inl_span
    {α β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Basis (α ⊕ β) ℝ E) {x : E}
    (hx : x ∈ Submodule.span ℝ (Set.range (fun i : α => b (Sum.inl i)))) (j : β) :
    b.repr x (Sum.inr j) = 0 := by
  classical
  have hle : Submodule.span ℝ (Set.range (fun i : α => b (Sum.inl i))) ≤
      LinearMap.ker (b.coord (Sum.inr j)) := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    simp
  exact hle hx
theorem gram_det_orthogonal_block
    {α β E : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Basis (α ⊕ β) ℝ E) :
    let U := Submodule.span ℝ (Set.range (fun i : α => b (Sum.inl i)))
    (Matrix.gram ℝ b).det = (Matrix.gram ℝ (fun i : α => b (Sum.inl i))).det *
      (Matrix.gram ℝ (fun j : β => b (Sum.inr j) - U.starProjection (b (Sum.inr j)))).det := by
  classical
  let U := Submodule.span ℝ (Set.range (fun i : α => b (Sum.inl i)))
  let w : β → E := fun j => b (Sum.inr j) - U.starProjection (b (Sum.inr j))
  let g : (α ⊕ β) → E := Sum.elim (fun i => b (Sum.inl i)) w
  let C : Matrix α β ℝ := fun i j => -b.repr (U.starProjection (b (Sum.inr j))) (Sum.inl i)
  have hz (i j : β) : b.repr (U.starProjection (b (Sum.inr j))) (Sum.inr i) = 0 :=
    basis_inr_repr_zero_of_mem_inl_span b (U.starProjection_apply_mem _) i
  have hM : b.toMatrix g = Matrix.fromBlocks 1 C 0 1 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change b.repr (b (Sum.inl j)) (Sum.inl i) = (1 : Matrix α α ℝ) i j
        simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
      | inr j =>
        change b.repr (w j) (Sum.inl i) = C i j
        simp [w, C]
    | inr i =>
      cases j with
      | inl j =>
        change b.repr (b (Sum.inl j)) (Sum.inr i) = 0
        simp
      | inr j =>
        change b.repr (w j) (Sum.inr i) = (1 : Matrix β β ℝ) i j
        simp [w, hz, Finsupp.single_apply, Matrix.one_apply, eq_comm]
  have hdet : b.det g = 1 := by
    rw [b.det_apply, hM, Matrix.det_fromBlocks_zero₂₁]
    simp
  have hgram : (Matrix.gram ℝ g).det = (Matrix.gram ℝ b).det := by
    rw [gram_det_basis_change b g, hdet, one_pow, one_mul]
  have horth (i : α) (j : β) : inner ℝ (b (Sum.inl i)) (w j) = 0 := by
    have hi : b (Sum.inl i) ∈ U := Submodule.subset_span ⟨i, rfl⟩
    exact Submodule.inner_right_of_mem_orthogonal hi
      (Submodule.sub_starProjection_mem_orthogonal (K := U) (b (Sum.inr j)))
  have hblock : Matrix.gram ℝ g = Matrix.fromBlocks
      (Matrix.gram ℝ (fun i : α => b (Sum.inl i))) 0 0 (Matrix.gram ℝ w) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j => exact horth i j
    | inr i =>
      cases j with
      | inl j =>
        change inner ℝ (w i) (b (Sum.inl j)) = 0
        rw [real_inner_comm]
        exact horth j i
      | inr j => rfl
  rw [← hgram, hblock, Matrix.det_fromBlocks_zero₂₁]
end Erdos3
end
end OAI
end
section
universe u
theorem ite_eq_left {c : Prop} {h : Decidable c} (hc : c) {α : Sort u} {t e : α} :
    (ite c t e) = t :=
  @if_pos c h hc α t e
theorem ite_eq_right {c : Prop} {h : Decidable c} (hnc : ¬c) {α : Sort u} {t e : α} :
    (ite c t e) = e :=
  @if_neg c h hnc α t e
end
section
namespace OAI
section
open scoped BigOperators ComplexConjugate ENNReal Real
open Finset Function MeasureTheory Set
namespace Erdos3.CircleFourier
section
abbrev Circle := UnitAddCircle
def integerDistance (x : Circle) : ℝ := ‖x‖
theorem integerDistance_nonneg (x : Circle) : 0 ≤ integerDistance x := norm_nonneg x
@[simp]
theorem integerDistance_zero : integerDistance (0 : Circle) = 0 := by
  simp [integerDistance]
@[simp]
theorem integerDistance_neg (x : Circle) : integerDistance (-x) = integerDistance x := by
  simp [integerDistance]
@[simp]
theorem integerDistance_coe (x : ℝ) :
    integerDistance (x : Circle) = |x - round x| := by
  simp [integerDistance, UnitAddCircle.norm_eq]
def character (x : Circle) : ℂ := AddCircle.toCircle x
@[simp]
theorem character_zero : character 0 = 1 := by
  simp [character]
@[simp]
theorem character_add (x y : Circle) : character (x + y) = character x * character y := by
  unfold character
  rw [AddCircle.toCircle_add]
  rfl
@[simp]
theorem character_neg (x : Circle) : character (-x) = star (character x) := by
  unfold character
  rw [AddCircle.toCircle_neg, _root_.Circle.coe_inv, Complex.inv_def,
    _root_.Circle.normSq_coe]
  simp
@[simp]
theorem character_nsmul (n : ℕ) (x : Circle) : character (n • x) = character x ^ n := by
  unfold character
  rw [AddCircle.toCircle_nsmul]
  rfl
@[simp]
theorem character_zsmul (n : ℤ) (x : Circle) : character (n • x) = character x ^ n := by
  unfold character
  rw [AddCircle.toCircle_zsmul]
  rfl
@[simp]
theorem character_finset_sum {I : Type*} (s : Finset I) (f : I → Circle) :
    character (∑ i ∈ s, f i) = ∏ i ∈ s, character (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, character_add]
@[simp]
theorem character_fintype_sum {I : Type*} [Fintype I] (f : I → Circle) :
    character (∑ i, f i) = ∏ i, character (f i) := by
  simp
@[simp]
theorem norm_character (x : Circle) : ‖character x‖ = 1 := by
  exact Circle.norm_coe _
def geometricCharacterSum (N : ℕ) (x : Circle) : ℂ :=
  ∑ n ∈ range N, character (n • x)
theorem geometricCharacterSum_mul (N : ℕ) (x : Circle) :
    geometricCharacterSum N x * (character x - 1) = character (N • x) - 1 := by
  simp only [geometricCharacterSum, character_nsmul]
  exact geom_sum_mul (character x) N
theorem norm_character_sub_one_le_two (x : Circle) : ‖character x - 1‖ ≤ 2 := by
  calc
    ‖character x - 1‖ ≤ ‖character x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num
theorem four_mul_integerDistance_le_norm_character_sub_one (x : Circle) :
    4 * integerDistance x ≤ ‖character x - 1‖ := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  let y : ℝ := r - round r
  have hyabs : |y| ≤ 1 / 2 := by
    simpa [y] using abs_sub_round r
  have hypi_abs : |π * y| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hsin : 2 * |y| ≤ |Real.sin (π * y)| := by
    have h := Real.mul_abs_le_abs_sin hypi_abs
    calc
      2 * |y| = (2 / π) * |π * y| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        field_simp [Real.pi_ne_zero]
      _ ≤ |Real.sin (π * y)| := h
  have hry : (r : Circle) = (y : Circle) := by
    simp [y, sub_eq_add_neg]
  have hcharacter :
      character (y : Circle) = Complex.exp (Complex.I * (2 * π * y : ℝ)) := by
    unfold character
    rw [AddCircle.toCircle, Function.Periodic.lift_coe, Circle.coe_exp]
    congr 1
    push_cast
    ring
  rw [integerDistance_coe]
  change 4 * |y| ≤ _
  rw [hry, hcharacter, Complex.norm_exp_I_mul_ofReal_sub_one]
  change 4 * |y| ≤ |2 * Real.sin ((2 * π * y) / 2)|
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    4 * |y| = 2 * (2 * |y|) := by ring
    _ ≤ 2 * |Real.sin (π * y)| :=
      mul_le_mul_of_nonneg_left hsin (by norm_num)
    _ = 2 * |Real.sin ((2 * π * y) / 2)| := by ring_nf
theorem two_mul_integerDistance_mul_norm_geometricCharacterSum_le_one
    (N : ℕ) (x : Circle) :
    2 * integerDistance x * ‖geometricCharacterSum N x‖ ≤ 1 := by
  have hprod :
      ‖geometricCharacterSum N x‖ * ‖character x - 1‖ ≤ 2 := by
    rw [← norm_mul, geometricCharacterSum_mul]
    exact norm_character_sub_one_le_two _
  have hden := four_mul_integerDistance_le_norm_character_sub_one x
  have hnorm : 0 ≤ ‖geometricCharacterSum N x‖ := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hden hnorm]
end
end Erdos3.CircleFourier
end
section
namespace Erdos3.CircleFourier
open scoped Real NNReal
end Erdos3.CircleFourier
end
section
namespace Erdos3
open scoped BigOperators
open CircleFourier
end Erdos3
end
section
namespace Erdos3
open CircleFourier
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
end Erdos3
end
section
namespace Erdos3
open CircleFourier
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open Module
open scoped BigOperators NNReal
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
open CircleFourier
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def latticeHyperplane (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ) : Submodule ℤ f.ker :=
  ZLattice.comap ℝ Λ f.ker.subtype
@[simp]
theorem mem_latticeHyperplane (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ) (x : f.ker) :
    x ∈ latticeHyperplane Λ f ↔ (x : E) ∈ Λ := Iff.rfl
noncomputable def hyperplaneRetraction (f : E →ₗ[ℝ] ℝ) (w : E) (hw : f w = 1) :
    E →ₗ[ℝ] f.ker where
  toFun x := ⟨x - f x • w, by simp only [LinearMap.mem_ker, map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_self]⟩
  map_add' x y := by
    apply Subtype.ext
    change (x + y) - f (x + y) • w = (x - f x • w) + (y - f y • w)
    rw [map_add, add_smul]
    abel
  map_smul' a x := by
    apply Subtype.ext
    change a • x - f (a • x) • w = a • (x - f x • w)
    rw [map_smul, smul_eq_mul, smul_sub, smul_smul]
@[simp]
theorem hyperplaneRetraction_coe (f : E →ₗ[ℝ] ℝ) (w : E) (hw : f w = 1) (x : E) :
    (hyperplaneRetraction f w hw x : E) = x - f x • w := rfl
@[simp]
theorem hyperplaneRetraction_on_kernel (f : E →ₗ[ℝ] ℝ) (w : E) (hw : f w = 1) (x : f.ker) :
    hyperplaneRetraction f w hw (x : E) = x := by
  apply Subtype.ext
  simp only [hyperplaneRetraction_coe, LinearMap.mem_ker.mp x.property, zero_smul, sub_zero]
theorem hyperplaneRetraction_mem (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) (x : E) (hx : x ∈ Λ) :
    hyperplaneRetraction f w hw x ∈ latticeHyperplane Λ f := by
  change x - f x • w ∈ Λ
  obtain ⟨n, hn⟩ := hint x hx
  rw [hn]
  simpa only [Int.cast_smul_eq_zsmul] using Λ.sub_mem hx (Λ.smul_mem n hwΛ)
theorem latticeHyperplane_span_top (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hspan : Submodule.span ℝ (Λ : Set E) = ⊤)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) :
    Submodule.span ℝ (latticeHyperplane Λ f : Set f.ker) = ⊤ := by
  let S := Submodule.span ℝ (latticeHyperplane Λ f : Set f.ker)
  have hall : ∀ x : E, hyperplaneRetraction f w hw x ∈ S := by
    intro x
    have hx : x ∈ Submodule.span ℝ (Λ : Set E) := by rw [hspan]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hyperplaneRetraction_mem Λ f hint w hwΛ hw x hx)
    | zero => simpa only [map_zero] using S.zero_mem
    | add x y hx hy hpx hpy => simpa only [map_add] using S.add_mem hpx hpy
    | smul a x hx hpx => simpa only [map_smul] using S.smul_mem a hpx
  apply top_le_iff.mp
  intro x hx
  simpa only [hyperplaneRetraction_on_kernel] using hall (x : E)
instance latticeHyperplane_discrete (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (f : E →ₗ[ℝ] ℝ) : DiscreteTopology (latticeHyperplane Λ f) :=
  ZLattice.comap_discreteTopology ℝ Λ (by fun_prop) Subtype.val_injective
theorem latticeHyperplane_isZLattice (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) :
    IsZLattice ℝ (latticeHyperplane Λ f) :=
  ⟨latticeHyperplane_span_top Λ f (IsZLattice.span_top (K := ℝ)) hint w hwΛ hw⟩
theorem hyperplane_finrank [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] ℝ)
    (w : E) (hw : f w = 1) : Module.finrank ℝ f.ker + 1 = Module.finrank ℝ E := by
  have hsurj : Function.Surjective f := by
    intro a
    exact ⟨a • w, by simp only [map_smul, hw, smul_eq_mul, mul_one]⟩
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at h
  omega
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def integralLatticeValue (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) (x : Λ) : ℤ :=
  (hint x x.property).choose
theorem integralLatticeValue_cast (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) (x : Λ) :
    (integralLatticeValue Λ f hint x : ℝ) = f (x : E) :=
  (hint x x.property).choose_spec.symm
noncomputable def integralLatticeCoordinate (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) : Λ →ₗ[ℤ] ℤ where
  toFun := integralLatticeValue Λ f hint
  map_add' x y := by
    apply Int.cast_injective (α := ℝ)
    simp only [Int.cast_add, integralLatticeValue_cast, Submodule.coe_add, map_add]
  map_smul' a x := by
    apply Int.cast_injective (α := ℝ)
    simp only [integralLatticeValue_cast, Submodule.coe_smul, map_zsmul, RingHom.id_apply,
      smul_eq_mul, Int.cast_mul, zsmul_eq_mul]
theorem integralLatticeCoordinate_cast (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) (x : Λ) :
    (integralLatticeCoordinate Λ f hint x : ℝ) = f (x : E) :=
  integralLatticeValue_cast Λ f hint x
end Erdos3
end
section
namespace Erdos3
open Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem lattice_gaussian_summable (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {t : ℝ} (ht : 0 < t) (x : E) :
    Summable (fun m : Λ => Real.exp (-Real.pi * t * ‖x - (m : E)‖ ^ 2)) := by
  let r : ℝ := -(Module.finrank ℤ Λ : ℝ) - 1
  have hr : r < -(Module.finrank ℤ Λ : ℝ) := by dsimp [r]; linarith
  have hs := ZLattice.summable_norm_sub_rpow Λ r hr x
  have hc : IsClosed (Λ : Set E) := @AddSubgroup.isClosed_of_discrete E _ _ _ _
    Λ.toAddSubgroup (inferInstanceAs (DiscreteTopology Λ))
  have he : Topology.IsClosedEmbedding (fun m : Λ => (m : E) - x) := by
    exact (Homeomorph.subRight x).isClosedEmbedding.comp (Λ.isClosedEmbedding_subtype hc)
  have hn : Tendsto (fun m : Λ => ‖(m : E) - x‖) cofinite atTop :=
    tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding he
  have hd := (rexp_neg_quadratic_isLittleO_rpow_atTop
    (show -Real.pi * t < 0 by nlinarith [Real.pi_pos]) 0 r).isBigO.comp_tendsto hn
  have hsum := summable_of_isBigO hs hd
  simpa only [Function.comp_def, zero_mul, add_zero, norm_sub_rev] using hsum
noncomputable def latticeGaussianMass (Λ : Submodule ℤ E) (t : ℝ) (x : E) : ℝ :=
  ∑' m : Λ, Real.exp (-Real.pi * t * ‖x - (m : E)‖ ^ 2)
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem latticeGaussianMass_nonneg (Λ : Submodule ℤ E) (t : ℝ) (x : E) :
    0 ≤ latticeGaussianMass Λ t x := tsum_nonneg (fun _ => (Real.exp_pos _).le)
theorem latticeGaussianMass_pos (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {t : ℝ} (ht : 0 < t) (x : E) : 0 < latticeGaussianMass Λ t x := by
  have h := (lattice_gaussian_summable Λ ht x).le_tsum (0 : Λ) (fun _ _ => (Real.exp_pos _).le)
  exact (Real.exp_pos _).trans_le h
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem latticeGaussianMass_add_lattice (Λ : Submodule ℤ E) (t : ℝ) (x : E) (v : Λ) :
    latticeGaussianMass Λ t (x + (v : E)) = latticeGaussianMass Λ t x := by
  have h := (Equiv.addRight v).tsum_eq (fun m : Λ => Real.exp (-Real.pi * t * ‖x + (v : E) - (m : E)‖ ^ 2))
  simpa only [latticeGaussianMass, Equiv.coe_addRight, Submodule.coe_add, add_sub_add_right_eq_sub] using h.symm
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem latticeGaussianMass_eq_of_sub_mem (Λ : Submodule ℤ E) (t : ℝ) {x y : E}
    (hxy : x - y ∈ Λ) : latticeGaussianMass Λ t x = latticeGaussianMass Λ t y := by
  have h := latticeGaussianMass_add_lattice Λ t y ⟨x - y, hxy⟩
  simpa only [add_sub_cancel] using h
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def latticeHyperplaneRetraction (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) : Λ →ₗ[ℤ] latticeHyperplane Λ f where
  toFun x := ⟨hyperplaneRetraction f w hw x, hyperplaneRetraction_mem Λ f hint w hwΛ hw x x.property⟩
  map_add' x y := by
    apply Subtype.ext
    change hyperplaneRetraction f w hw ((x : E) + y) = _
    exact map_add (hyperplaneRetraction f w hw) (x : E) (y : E)
  map_smul' n x := by
    apply Subtype.ext
    change hyperplaneRetraction f w hw (n • (x : E)) = n • hyperplaneRetraction f w hw x
    exact map_zsmul (hyperplaneRetraction f w hw) n (x : E)
@[simp]
theorem latticeHyperplaneRetraction_coe (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) (x : Λ) :
    (((latticeHyperplaneRetraction Λ f hint w hwΛ hw x : latticeHyperplane Λ f) : f.ker) : E) =
      (x : E) - f (x : E) • w := rfl
noncomputable def latticeHyperplaneSplit (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) :
    Λ ≃ₗ[ℤ] (latticeHyperplane Λ f × ℤ) :=
  { (latticeHyperplaneRetraction Λ f hint w hwΛ hw).prod (integralLatticeCoordinate Λ f hint) with
    invFun y := ⟨((y.1 : f.ker) : E) + y.2 • w,
      Λ.add_mem ((mem_latticeHyperplane Λ f (y.1 : f.ker)).mp y.1.property) (Λ.smul_mem y.2 hwΛ)⟩
    left_inv x := by
      apply Subtype.ext
      change (x : E) - f (x : E) • w + integralLatticeCoordinate Λ f hint x • w = (x : E)
      rw [← Int.cast_smul_eq_zsmul ℝ, integralLatticeCoordinate_cast]
      exact sub_add_cancel _ _
    right_inv y := by
      apply Prod.ext
      · apply Subtype.ext
        apply Subtype.ext
        change ((y.1 : f.ker) : E) + y.2 • w -
          f (((y.1 : f.ker) : E) + y.2 • w) • w = ((y.1 : f.ker) : E)
        have hy : f ((y.1 : f.ker) : E) = 0 := (y.1 : f.ker).property
        rw [map_add, map_zsmul, hy, hw, zero_add, zsmul_eq_mul, mul_one,
          Int.cast_smul_eq_zsmul]
        exact add_sub_cancel_right _ _
      · apply Int.cast_injective (α := ℝ)
        change (integralLatticeCoordinate Λ f hint _ : ℝ) = (y.2 : ℝ)
        rw [integralLatticeCoordinate_cast]
        change f (((y.1 : f.ker) : E) + y.2 • w) = (y.2 : ℝ)
        have hy : f ((y.1 : f.ker) : E) = 0 := (y.1 : f.ker).property
        simp only [map_add, map_zsmul, hy, hw, zero_add, zsmul_eq_mul, mul_one] }
theorem latticeHyperplaneSplit_symm_coe (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) (y : latticeHyperplane Λ f × ℤ) :
    ((latticeHyperplaneSplit Λ f hint w hwΛ hw).symm y : E) =
      ((y.1 : f.ker) : E) + y.2 • w := rfl
end Erdos3
end
section
namespace Erdos3
theorem integer_functional_image_generator {M : Type*} [AddCommGroup M] [Module ℤ M]
    (f : M →ₗ[ℤ] ℤ) (hf : f ≠ 0) :
    ∃ (m : ℤ) (w : M), m ≠ 0 ∧ f w = m ∧ ∀ x, ∃ n : ℤ, f x = n * m := by
  let m := Submodule.IsPrincipal.generator f.range
  have hspan : Submodule.span ℤ {m} = f.range := Submodule.IsPrincipal.span_singleton_generator _
  obtain ⟨w, hw⟩ := Submodule.IsPrincipal.generator_mem f.range
  have hm : m ≠ 0 := by
    intro hm
    have hz : f.range = ⊥ := by rw [← hspan, hm]; simp
    exact hf (LinearMap.range_eq_bot.mp hz)
  refine ⟨m, w, hm, hw, ?_⟩
  intro x
  have hx : f x ∈ Submodule.span ℤ {m} := by rw [hspan]; exact ⟨x, rfl⟩
  obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨n, (by simpa only [smul_eq_mul] using hn.symm)⟩
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem integralLatticeCoordinate_ne_zero (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hspan : Submodule.span ℝ (Λ : Set E) = ⊤)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) (hf : f ≠ 0) :
    integralLatticeCoordinate Λ f hint ≠ 0 := by
  intro hz
  apply hf
  apply LinearMap.ext_on hspan
  intro x hx
  have h := integralLatticeCoordinate_cast Λ f hint ⟨x, hx⟩
  rw [hz, LinearMap.zero_apply, Int.cast_zero] at h
  exact h.symm
theorem exists_primitive_lattice_functional (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hspan : Submodule.span ℝ (Λ : Set E) = ⊤)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) (hf : f ≠ 0) :
    ∃ (m : ℤ) (g : E →ₗ[ℝ] ℝ) (w : E), m ≠ 0 ∧
      f = (m : ℝ) • g ∧ (∀ x ∈ Λ, ∃ n : ℤ, g x = (n : ℝ)) ∧
      w ∈ Λ ∧ g w = 1 ∧ g.ker = f.ker := by
  obtain ⟨m, w, hm, hw, hmult⟩ := integer_functional_image_generator
    (integralLatticeCoordinate Λ f hint) (integralLatticeCoordinate_ne_zero Λ f hspan hint hf)
  let g : E →ₗ[ℝ] ℝ := (m : ℝ)⁻¹ • f
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hg (x : E) : g x = f x / m := by simp only [g, LinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hfw : f (w : E) = (m : ℝ) := by
    rw [← integralLatticeCoordinate_cast Λ f hint w, hw]
  refine ⟨m, g, w, hm, ?_, ?_, w.property, ?_, ?_⟩
  · ext x
    simp only [LinearMap.smul_apply, smul_eq_mul, hg]
    field_simp
  · intro x hx
    obtain ⟨n, hn⟩ := hmult ⟨x, hx⟩
    refine ⟨n, ?_⟩
    rw [hg, ← integralLatticeCoordinate_cast Λ f hint ⟨x, hx⟩, hn, Int.cast_mul]
    exact mul_div_cancel_right₀ (n : ℝ) hmR
  · rw [hg, hfw, div_self hmR]
  · ext x
    simp only [LinearMap.mem_ker, hg, div_eq_zero_iff, hmR, or_false]
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedSpace ℝ E] in
theorem gaussian_translate_bound (t R : ℝ) (ht : 0 ≤ t) (hR : 0 ≤ R)
    (x m : E) (hx : ‖x‖ ≤ R) :
    Real.exp (-Real.pi * t * ‖x - m‖ ^ 2) ≤
      Real.exp (Real.pi * t * R ^ 2) * Real.exp (-Real.pi * (t / 2) * ‖m‖ ^ 2) := by
  have htriangle : ‖m‖ ≤ ‖x - m‖ + ‖x‖ := by
    calc
      ‖m‖ = ‖(m - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖m - x‖ + ‖x‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev]
  have hsquare : ‖m‖ ^ 2 ≤ 2 * ‖x - m‖ ^ 2 + 2 * R ^ 2 := by
    have hx0 := norm_nonneg x
    have hm0 := norm_nonneg m
    have hxm0 := norm_nonneg (x - m)
    nlinarith [sq_nonneg (‖x - m‖ - ‖x‖)]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le ht)
    (sub_nonneg.mpr hsquare)]
variable [FiniteDimensional ℝ E]
theorem continuousOn_latticeGaussianMass (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {t : ℝ} (ht : 0 < t) (R : ℝ) (hR : 0 ≤ R) :
    ContinuousOn (latticeGaussianMass Λ t) (Metric.closedBall 0 R) := by
  have hs := (lattice_gaussian_summable Λ (half_pos ht) 0).mul_left
    (Real.exp (Real.pi * t * R ^ 2))
  apply continuousOn_tsum (fun _ => (by fun_prop : Continuous _).continuousOn) hs
  intro m x hx
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), zero_sub, norm_neg]
  exact gaussian_translate_bound t R ht.le hR x m (by simpa using hx)
theorem continuous_latticeGaussianMass (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {t : ℝ} (ht : 0 < t) : Continuous (latticeGaussianMass Λ t) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (continuousOn_latticeGaussianMass Λ ht (‖x‖ + 1) (by positivity)).continuousAt
    (Metric.closedBall_mem_nhds_of_mem (by simp))
end Erdos3
end
section
namespace Erdos3
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def latticeHyperplaneBasis (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1)
    (b : Module.Basis ι ℤ (latticeHyperplane Λ f)) : Module.Basis (ι ⊕ Unit) ℤ Λ :=
  (b.prod (Module.Basis.singleton Unit ℤ)).map
    (latticeHyperplaneSplit Λ f hint w hwΛ hw).symm
@[simp]
theorem latticeHyperplaneBasis_inl (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1)
    (b : Module.Basis ι ℤ (latticeHyperplane Λ f)) (i : ι) :
    (latticeHyperplaneBasis Λ f hint w hwΛ hw b (Sum.inl i) : E) = (b i : f.ker) := by
  simp [latticeHyperplaneBasis, latticeHyperplaneSplit_symm_coe]
@[simp]
theorem latticeHyperplaneBasis_inr (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1)
    (b : Module.Basis ι ℤ (latticeHyperplane Λ f)) (j : Unit) :
    (latticeHyperplaneBasis Λ f hint w hwΛ hw b (Sum.inr j) : E) = w := by
  simp [latticeHyperplaneBasis, latticeHyperplaneSplit_symm_coe]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def normalFunctional (ξ : E) : E →ₗ[ℝ] ℝ := (innerSL ℝ ξ).toLinearMap
@[simp]
theorem normalFunctional_apply (ξ x : E) : normalFunctional ξ x = inner ℝ ξ x := rfl
noncomputable def integralHyperplaneCorrection (ξ x : E) : E :=
  x - ((inner ℝ ξ x - (round (inner ℝ ξ x) : ℝ)) / ‖ξ‖ ^ 2) • ξ
theorem integralHyperplaneCorrection_inner (ξ x : E) (hξ : ξ ≠ 0) :
    inner ℝ ξ (integralHyperplaneCorrection ξ x) = (round (inner ℝ ξ x) : ℝ) := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  simp only [integralHyperplaneCorrection, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  ring
theorem integralHyperplaneCorrection_norm_sub (ξ x : E) (hξ : ξ ≠ 0) :
    ‖integralHyperplaneCorrection ξ x - x‖ =
      CircleFourier.integerDistance ((inner ℝ ξ x : ℝ) : CircleFourier.Circle) / ‖ξ‖ := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  rw [CircleFourier.integerDistance_coe]
  have hid : integralHyperplaneCorrection ξ x - x =
      -(((inner ℝ ξ x - (round (inner ℝ ξ x) : ℝ)) / ‖ξ‖ ^ 2) • ξ) := by
    unfold integralHyperplaneCorrection
    abel
  rw [hid, norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖ξ‖)]
  field_simp
theorem exists_hyperplane_lattice_translate (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) (x : E) (n : ℤ) (hx : f x = (n : ℝ)) :
    ∃ y : f.ker, x - (y : E) ∈ Λ := by
  refine ⟨hyperplaneRetraction f w hw x, ?_⟩
  change x - (x - f x • w) ∈ Λ
  rw [sub_sub_cancel, hx]
  simpa only [Int.cast_smul_eq_zsmul] using Λ.smul_mem n hwΛ
theorem exists_corrected_hyperplane_representative (Λ : Submodule ℤ E) (ξ : E) (hξ : ξ ≠ 0)
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1) (x : E) :
    ∃ (β : E) (y : (normalFunctional ξ).ker),
      β - (y : E) ∈ Λ ∧
      ‖β - x‖ = CircleFourier.integerDistance ((inner ℝ ξ x : ℝ) : CircleFourier.Circle) / ‖ξ‖ := by
  let β := integralHyperplaneCorrection ξ x
  obtain ⟨y, hy⟩ := exists_hyperplane_lattice_translate Λ (normalFunctional ξ) w hwΛ hw β
    (round (inner ℝ ξ x)) (integralHyperplaneCorrection_inner ξ x hξ)
  exact ⟨β, y, hy, integralHyperplaneCorrection_norm_sub ξ x hξ⟩
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
theorem normalHyperplane_starProjection (ξ x : E) (hξ : ξ ≠ 0) :
    (normalFunctional ξ).ker.starProjection x =
      x - (inner ℝ ξ x / ‖ξ‖ ^ 2) • ξ := by
  have hn : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hξ)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change inner ℝ ξ (x - (inner ℝ ξ x / ‖ξ‖ ^ 2) • ξ) = 0
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hn, sub_self]
  · intro y hy
    have hy' : inner ℝ ξ y = 0 := hy
    rw [sub_sub_cancel, real_inner_smul_left, hy', mul_zero]
theorem normalHyperplane_height (ξ w : E) (hξ : ξ ≠ 0)
    (hw : inner ℝ ξ w = 1) :
    ‖w - (normalFunctional ξ).ker.starProjection w‖ = ‖ξ‖⁻¹ := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  rw [normalHyperplane_starProjection ξ w hξ, sub_sub_cancel, hw,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
noncomputable def latticeHyperplaneInclusion (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ) :
    latticeHyperplane Λ f →ₗ[ℤ] Λ where
  toFun x := ⟨((x : f.ker) : E), (mem_latticeHyperplane Λ f (x : f.ker)).mp x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
omit [FiniteDimensional ℝ E] in
theorem latticeHyperplaneInclusion_injective (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ) :
    Function.Injective (latticeHyperplaneInclusion Λ f) := by
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : Λ => (z : E)) hxy
theorem latticeGaussianMass_hyperplane_le (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (f : E →ₗ[ℝ] ℝ) {t : ℝ} (ht : 0 < t) (x : f.ker) :
    latticeGaussianMass (latticeHyperplane Λ f) t x ≤ latticeGaussianMass Λ t (x : E) := by
  have h := tsum_comp_le_tsum_of_inj (lattice_gaussian_summable Λ ht (x : E))
    (fun _ => (Real.exp_pos _).le) (latticeHyperplaneInclusion_injective Λ f)
  exact h
theorem latticeGaussianMass_hyperplane_translate_le (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (f : E →ₗ[ℝ] ℝ) {t : ℝ} (ht : 0 < t) (x : E) (y : f.ker)
    (hxy : x - (y : E) ∈ Λ) :
    latticeGaussianMass (latticeHyperplane Λ f) t y ≤ latticeGaussianMass Λ t x := by
  rw [latticeGaussianMass_eq_of_sub_mem Λ t hxy]
  exact latticeGaussianMass_hyperplane_le Λ f ht y
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem norm_sq_le_four_add_dilated_norm_sq (x y : E) {ε : ℝ}
    (hε : 0 ≤ ε) (hεone : ε ≤ 1) (hxy : ‖x - y‖ ≤ ε) :
    ‖x‖ ^ 2 ≤ 4 + ‖(1 + ε) • y‖ ^ 2 := by
  have hnorm : ‖x‖ ≤ ε + ‖y‖ := by
    calc
      ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ ε + ‖y‖ := add_le_add hxy le_rfl
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 + ε)]
  by_cases hx : ‖x‖ ≤ 2
  · nlinarith [norm_nonneg x, sq_nonneg ((1 + ε) * ‖y‖)]
  · have hlarge : 2 < ‖x‖ := lt_of_not_ge hx
    have hc : 0 ≤ ε * (‖x‖ - 1 - ε) := mul_nonneg hε (by linarith)
    have hm := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 1 + ε by linarith)
    have hbound : ‖x‖ ≤ (1 + ε) * ‖y‖ := by nlinarith only [hc, hm]
    nlinarith only [hbound, sq_nonneg ((1 + ε) * ‖y‖ - ‖x‖), norm_nonneg x]
theorem gaussian_perturbation_lower (x y : E) {ε : ℝ}
    (hε : 0 ≤ ε) (hεone : ε ≤ 1) (hxy : ‖x - y‖ ≤ ε) :
    Real.exp (-4 * Real.pi) * Real.exp (-Real.pi * ‖(1 + ε) • y‖ ^ 2) ≤
      Real.exp (-Real.pi * ‖x‖ ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_left (norm_sq_le_four_add_dilated_norm_sq x y hε hεone hxy)
    Real.pi_pos.le
  nlinarith only [hm]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem gaussian_perturbation_at_temperature (x y : E) {t ε : ℝ}
    (ht : 0 ≤ t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hxy : Real.sqrt t * ‖x - y‖ ≤ ε) :
    Real.exp (-4 * Real.pi) * Real.exp (-Real.pi * (t * (1 + ε) ^ 2) * ‖y‖ ^ 2) ≤
      Real.exp (-Real.pi * t * ‖x‖ ^ 2) := by
  have he : ‖Real.sqrt t • x - Real.sqrt t • y‖ ≤ ε := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t)]
    exact hxy
  have h := gaussian_perturbation_lower (Real.sqrt t • x) (Real.sqrt t • y) hε hεone he
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t),
    abs_of_nonneg (show 0 ≤ 1 + ε by linarith), mul_pow, Real.sq_sqrt ht] at h
  rw [show -Real.pi * (t * (1 + ε) ^ 2) * ‖y‖ ^ 2 =
    -Real.pi * ((1 + ε) ^ 2 * (t * ‖y‖ ^ 2)) by ring,
    show -Real.pi * t * ‖x‖ ^ 2 = -Real.pi * (t * ‖x‖ ^ 2) by ring]
  exact h
variable [FiniteDimensional ℝ E]
theorem latticeGaussianMass_temperature_stability (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (x y : E) {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hxy : Real.sqrt t * ‖x - y‖ ≤ ε) :
    Real.exp (-4 * Real.pi) * latticeGaussianMass Λ (t * (1 + ε) ^ 2) y ≤
      latticeGaussianMass Λ t x := by
  unfold latticeGaussianMass
  rw [← tsum_mul_left]
  apply Summable.tsum_le_tsum _
    ((lattice_gaussian_summable Λ (mul_pos ht (sq_pos_of_pos (by linarith))) y).mul_left _)
    (lattice_gaussian_summable Λ ht x)
  intro m
  apply gaussian_perturbation_at_temperature _ _ ht.le hε hεone
  simpa only [sub_sub_sub_cancel_right] using hxy
theorem latticeGaussianMass_temperature_orbit_stability (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (α β : E) {N k : ℕ} {t ε : ℝ}
    (ht : 0 < t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hclose : Real.sqrt t * ((N : ℝ) ^ k * ‖α - β‖) ≤ ε)
    (n : ℤ) (hn : |n| ≤ (N : ℤ)) :
    Real.exp (-4 * Real.pi) * latticeGaussianMass Λ (t * (1 + ε) ^ 2) ((n : ℝ) ^ k • β) ≤
      latticeGaussianMass Λ t ((n : ℝ) ^ k • α) := by
  apply latticeGaussianMass_temperature_stability Λ _ _ ht hε hεone
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_pow]
  have hnR : |(n : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) hnR k) (norm_nonneg _)) (Real.sqrt_nonneg t)).trans hclose
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem latticeGaussianMass_ge_multiples_at_temperature
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] (ξ : E) (hξΛ : ξ ∈ Λ) (hξ : ξ ≠ 0)
    {t : ℝ} (ht : 0 < t) (M : ℕ) (hM : (M : ℝ) * (Real.sqrt t * ‖ξ‖) ≤ 1) :
    ((M : ℝ) + 1) * Real.exp (-Real.pi) ≤ latticeGaussianMass Λ t 0 := by
  classical
  let v : ℕ → Λ := fun n => n • (⟨ξ, hξΛ⟩ : Λ)
  have hv (n : ℕ) : (v n : E) = (n : ℝ) • ξ := by
    rw [Nat.cast_smul_eq_nsmul]
    exact map_nsmul Λ.subtype n ⟨ξ, hξΛ⟩
  have hinj : Function.Injective v := by
    intro n m h
    have he := congrArg (fun x : Λ => (x : E)) h
    rw [hv, hv] at he
    exact Nat.cast_injective (smul_left_injective ℝ hξ he)
  have hterm (n : ℕ) (hn : n ∈ Finset.range (M + 1)) :
      Real.exp (-Real.pi) ≤ Real.exp (-Real.pi * t * ‖(0 : E) - (v n : E)‖ ^ 2) := by
    have hnM : (n : ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hnorm : Real.sqrt t * ‖(0 : E) - (v n : E)‖ ≤ 1 := by
      rw [zero_sub, norm_neg, hv, norm_smul, Real.norm_natCast]
      calc
        _ = (n : ℝ) * (Real.sqrt t * ‖ξ‖) := by ring
        _ ≤ (M : ℝ) * (Real.sqrt t * ‖ξ‖) :=
          mul_le_mul_of_nonneg_right hnM (by positivity)
        _ ≤ 1 := hM
    have hsq := pow_le_one₀ (by positivity : 0 ≤ Real.sqrt t * ‖(0 : E) - (v n : E)‖) hnorm (n := 2)
    rw [mul_pow, Real.sq_sqrt ht.le] at hsq
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hsq)]
  have hsum := Finset.sum_le_sum hterm
  have hbound := (lattice_gaussian_summable Λ ht 0).sum_le_tsum
    ((Finset.range (M + 1)).image v) (fun _ _ => (Real.exp_pos _).le)
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h)] at hbound
  have hcount : (∑ _n ∈ Finset.range (M + 1), Real.exp (-Real.pi)) =
      ((M : ℝ) + 1) * Real.exp (-Real.pi) := by simp
  rw [hcount] at hsum
  exact hsum.trans hbound
theorem latticeGaussianMass_mul_scaled_norm_ge
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] (ξ : E) (hξΛ : ξ ∈ Λ) (hξ : ξ ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    Real.exp (-Real.pi) ≤ (Real.sqrt t * ‖ξ‖) * latticeGaussianMass Λ t 0 := by
  have hn : 0 < Real.sqrt t * ‖ξ‖ := mul_pos (Real.sqrt_pos.mpr ht) (norm_pos_iff.mpr hξ)
  let M := ⌊(Real.sqrt t * ‖ξ‖)⁻¹⌋₊
  have hM : (M : ℝ) * (Real.sqrt t * ‖ξ‖) ≤ 1 := by
    calc
      _ ≤ (Real.sqrt t * ‖ξ‖)⁻¹ * (Real.sqrt t * ‖ξ‖) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr hn.le)) hn.le
      _ = 1 := inv_mul_cancel₀ hn.ne'
  have hmass := latticeGaussianMass_ge_multiples_at_temperature Λ ξ hξΛ hξ ht M hM
  have hlarge : 1 ≤ (Real.sqrt t * ‖ξ‖) * ((M : ℝ) + 1) := by
    have h := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (Real.sqrt t * ‖ξ‖)⁻¹).le hn.le
    rw [mul_inv_cancel₀ hn.ne'] at h
    exact h
  calc
    _ ≤ ((Real.sqrt t * ‖ξ‖) * ((M : ℝ) + 1)) * Real.exp (-Real.pi) :=
      le_mul_of_one_le_left (Real.exp_pos _).le hlarge
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hmass hn.le]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open Module Submodule
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem exists_primitive_lattice_normal (Λ : Submodule ℤ E)
    (hspan : Submodule.span ℝ (Λ : Set E) = ⊤) (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ)) :
    ∃ (m : ℤ) (ζ w : E), m ≠ 0 ∧ ξ = (m : ℝ) • ζ ∧ ζ ≠ 0 ∧ ‖ζ‖ ≤ ‖ξ‖ ∧
      (∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ζ x = (n : ℝ)) ∧ w ∈ Λ ∧ inner ℝ ζ w = 1 := by
  have hf : normalFunctional ξ ≠ 0 := by
    intro hz
    have he := congrArg (fun f : E →ₗ[ℝ] ℝ => f ξ) hz
    change inner ℝ ξ ξ = 0 at he
    rw [real_inner_self_eq_norm_sq] at he
    have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    nlinarith
  obtain ⟨m, g, w, hm, hfg, hgint, hwΛ, hwg, _⟩ :=
    exists_primitive_lattice_functional Λ (normalFunctional ξ) hspan hint hf
  let ζ := (m : ℝ)⁻¹ • ξ
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hg (x : E) : inner ℝ ζ x = g x := by
    have he := congrArg (fun f : E →ₗ[ℝ] ℝ => f x) hfg
    change inner ℝ ξ x = (m : ℝ) * g x at he
    simp only [ζ, real_inner_smul_left, he]
    field_simp
  have hsplit : ξ = (m : ℝ) • ζ := by
    simp only [ζ, smul_smul, mul_inv_cancel₀ hmR, one_smul]
  refine ⟨m, ζ, w, hm, hsplit, smul_ne_zero (inv_ne_zero hmR) hξ, ?_, ?_, hwΛ, ?_⟩
  · have ha : (1 : ℝ) ≤ |(m : ℝ)| := by
      have hmpos : (0 : ℤ) < |m| := abs_pos.mpr hm
      have hma : (1 : ℤ) ≤ |m| := by omega
      exact_mod_cast hma
    have hnorm : ‖ζ‖ = ‖ξ‖ / |(m : ℝ)| := by
      simp only [ζ, norm_smul, Real.norm_eq_abs, abs_inv, div_eq_mul_inv, mul_comm]
    rw [hnorm]
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one ha)).mpr
    exact le_mul_of_one_le_right (norm_nonneg _) ha
  · intro x hx
    rw [hg]
    exact hgint x hx
  · rw [hg]
    exact hwg
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def euclideanDualLattice (Λ : Submodule ℤ E) : Submodule ℤ E :=
  LinearMap.BilinForm.dualSubmodule (innerₗ E) Λ
theorem mem_euclideanDualLattice (Λ : Submodule ℤ E) (ξ : E) :
    ξ ∈ euclideanDualLattice Λ ↔ ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ) := by
  simp only [euclideanDualLattice, LinearMap.BilinForm.mem_dualSubmodule,
    Submodule.mem_one, innerₗ_apply_apply]
  exact forall_congr' (fun _ => forall_congr' (fun _ => exists_congr (fun _ => eq_comm)))
theorem realInner_nondegenerate : (innerₗ E).Nondegenerate := by
  constructor
  · intro x hx
    exact inner_self_eq_zero.mp (hx x)
  · intro x hx
    exact inner_self_eq_zero.mp (hx x)
variable [FiniteDimensional ℝ E]
theorem euclideanDualLattice_eq_span_dualBasis (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] :
    euclideanDualLattice Λ = Submodule.span ℤ (Set.range
      (LinearMap.BilinForm.dualBasis (innerₗ E) realInner_nondegenerate
        ((Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ Λ))) := by
  have h := LinearMap.BilinForm.dualSubmodule_span_of_basis (R := ℤ) (innerₗ E) realInner_nondegenerate
    ((Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ Λ)
  simpa only [euclideanDualLattice, Module.Basis.ofZLatticeBasis_span] using h
instance euclideanDualLattice_discrete (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] : DiscreteTopology (euclideanDualLattice Λ) := by
  rw [euclideanDualLattice_eq_span_dualBasis Λ]
  infer_instance
instance euclideanDualLattice_isZLattice (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] : IsZLattice ℝ (euclideanDualLattice Λ) := by
  constructor
  rw [euclideanDualLattice_eq_span_dualBasis Λ]
  exact IsZLattice.span_top (K := ℝ)
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end Erdos3
end
section
namespace Erdos3
open Submodule Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
noncomputable def latticeSection (Λ : Submodule ℤ E) (W : Submodule ℝ E) :
    Submodule ℤ W := ZLattice.comap ℝ Λ W.subtype
instance latticeSection_discrete (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (W : Submodule ℝ E) : DiscreteTopology (latticeSection Λ W) :=
  ZLattice.comap_discreteTopology ℝ Λ continuous_subtype_val Subtype.val_injective
end Erdos3
end
section
namespace Erdos3
variable (ι : Type*) [Fintype ι]
noncomputable def standardEuclideanLattice : Submodule ℤ (EuclideanSpace ℝ ι) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)
instance standardEuclideanLattice_discrete : DiscreteTopology (standardEuclideanLattice ι) :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)))
instance standardEuclideanLattice_full : IsZLattice ℝ (standardEuclideanLattice ι) :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)))
theorem mem_standardEuclideanLattice (x : EuclideanSpace ℝ ι) :
    x ∈ standardEuclideanLattice ι ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = x i := by
  change x ∈ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis) ↔ _
  rw [(EuclideanSpace.basisFun ι ℝ).toBasis.mem_span_iff_repr_mem ℤ x]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rfl
noncomputable def standardEuclideanPoint (z : ι → ℤ) : standardEuclideanLattice ι :=
  ⟨WithLp.toLp 2 (fun i => (z i : ℝ)), (mem_standardEuclideanLattice ι _).mpr (fun i => ⟨z i, rfl⟩)⟩
@[simp]
theorem standardEuclideanPoint_apply (z : ι → ℤ) (i : ι) :
    (standardEuclideanPoint ι z : EuclideanSpace ℝ ι) i = (z i : ℝ) := rfl
theorem standardEuclideanPoint_bijective : Function.Bijective (standardEuclideanPoint ι) := by
  constructor
  · intro z w h
    funext i
    have hi := congrArg (fun x : standardEuclideanLattice ι => (x : EuclideanSpace ℝ ι) i) h
    exact Int.cast_injective (α := ℝ) hi
  · intro x
    choose z hz using (mem_standardEuclideanLattice ι (x : EuclideanSpace ℝ ι)).mp x.property
    refine ⟨z, ?_⟩
    apply Subtype.ext
    ext i
    exact hz i
noncomputable def standardEuclideanEquiv : (ι → ℤ) ≃ standardEuclideanLattice ι :=
  Equiv.ofBijective (standardEuclideanPoint ι) (standardEuclideanPoint_bijective ι)
theorem standardEuclideanLattice_self_dual :
    euclideanDualLattice (standardEuclideanLattice ι) = standardEuclideanLattice ι := by
  ext x
  rw [mem_euclideanDualLattice, mem_standardEuclideanLattice]
  constructor
  · intro hx i
    have hi : EuclideanSpace.basisFun ι ℝ i ∈ standardEuclideanLattice ι :=
      Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨n, hn⟩ := hx _ hi
    exact ⟨n, by simpa only [EuclideanSpace.inner_basisFun_real] using hn.symm⟩
  · intro hx y hy
    choose a ha using hx
    choose b hb using (mem_standardEuclideanLattice ι y).mp hy
    refine ⟨∑ i, a i * b i, ?_⟩
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp only [Int.cast_sum, Int.cast_mul, ha, hb]
    apply Finset.sum_congr rfl
    intro i _
    ring
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem monomial_smul_sub_mem_lattice (Λ : Submodule ℤ E) {x y : E}
    (hxy : x - y ∈ Λ) (n : ℤ) (k : ℕ) :
    (n : ℝ) ^ k • x - (n : ℝ) ^ k • y ∈ Λ := by
  rw [← smul_sub, ← Int.cast_pow, Int.cast_smul_eq_zsmul]
  exact Λ.smul_mem (n ^ k) hxy
theorem exists_schmidt_hyperplane_transfer_at_temperature (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (ξ : E) (hξ : ξ ≠ 0) (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1)
    (α : E) {N k : ℕ} {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hsmall : Real.sqrt t * ((N : ℝ) ^ k *
      (CircleFourier.integerDistance ((inner ℝ ξ α : ℝ) : CircleFourier.Circle) / ‖ξ‖)) ≤ ε) :
    ∃ β : (normalFunctional ξ).ker, ∀ n : ℤ, |n| ≤ (N : ℤ) →
      Real.exp (-4 * Real.pi) *
          latticeGaussianMass (latticeHyperplane Λ (normalFunctional ξ)) (t * (1 + ε) ^ 2)
            ((n : ℝ) ^ k • β) ≤
        latticeGaussianMass Λ t ((n : ℝ) ^ k • α) := by
  obtain ⟨γ, β, hγβ, herror⟩ := exists_corrected_hyperplane_representative Λ ξ hξ w hwΛ hw α
  have hclose : Real.sqrt t * ((N : ℝ) ^ k * ‖α - γ‖) ≤ ε := by
    rw [norm_sub_rev, herror]
    exact hsmall
  refine ⟨β, ?_⟩
  intro n hn
  have htransfer := latticeGaussianMass_hyperplane_translate_le Λ (normalFunctional ξ)
    (t := t * (1 + ε) ^ 2)
    (mul_pos ht (sq_pos_of_pos (by linarith))) ((n : ℝ) ^ k • γ) ((n : ℝ) ^ k • β)
    (monomial_smul_sub_mem_lattice Λ hγβ n k)
  exact (mul_le_mul_of_nonneg_left htransfer (Real.exp_pos _).le).trans
    (latticeGaussianMass_temperature_orbit_stability Λ α γ ht hε hεone hclose n hn)
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open Module
theorem zspan_covolume_sq_eq_det_gram_fintype
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (b : Basis ι ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) ^ 2 = (Matrix.gram ℝ b).det := by
  classical
  let e := Fintype.equivFin ι
  let b' := b.reindex e
  have hspan : Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) := by
    congr 1
    simp [b', Basis.coe_reindex]
  have hgram : Matrix.gram ℝ b' = (Matrix.gram ℝ b).submatrix e.symm e.symm := by
    ext i j
    simp [b', Matrix.gram_apply]
  have h := zspan_covolume_sq_eq_det_gram b'
  rw [hspan, hgram, Matrix.det_submatrix_equiv_self] at h
  exact h
theorem lattice_covolume_sq_eq_gram
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (b : Basis ι ℤ Λ) :
    ZLattice.covolume Λ ^ 2 = (Matrix.gram ℝ (b.ofZLatticeBasis ℝ Λ)).det := by
  have h := zspan_covolume_sq_eq_det_gram_fintype (b.ofZLatticeBasis ℝ Λ)
  simpa only [b.ofZLatticeBasis_span ℝ] using h
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem latticeHyperplane_covolume_sq (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1) :
    ZLattice.covolume Λ ^ 2 =
      ZLattice.covolume (latticeHyperplane Λ (normalFunctional ξ)) ^ 2 * (‖ξ‖⁻¹) ^ 2 := by
  classical
  let f := normalFunctional ξ
  let K := latticeHyperplane Λ f
  let : IsZLattice ℝ K := latticeHyperplane_isZLattice Λ f hint w hwΛ hw
  let bK := Module.Free.chooseBasis ℤ K
  let b := latticeHyperplaneBasis Λ f hint w hwΛ hw bK
  let bR := b.ofZLatticeBasis ℝ Λ
  let bKR := bK.ofZLatticeBasis ℝ K
  have hinl (i) : bR (Sum.inl i) = (bKR i : E) := by
    simpa only [bR, bKR, Module.Basis.ofZLatticeBasis_apply, b] using
      latticeHyperplaneBasis_inl Λ f hint w hwΛ hw bK i
  have hinr (j : Unit) : bR (Sum.inr j) = w := by
    simpa only [bR, Module.Basis.ofZLatticeBasis_apply, b] using
      latticeHyperplaneBasis_inr Λ f hint w hwΛ hw bK j
  have hspan : Submodule.span ℝ (Set.range (fun i => bR (Sum.inl i))) = f.ker := by
    rw [show (fun i => bR (Sum.inl i)) = (fun i => (bKR i : E)) from funext hinl]
    change Submodule.span ℝ (Set.range (f.ker.subtype ∘ bKR)) = _
    rw [Set.range_comp, ← Submodule.map_span, bKR.span_eq,
      Submodule.map_top, Submodule.range_subtype]
  have hkernel : (Matrix.gram ℝ (fun i => bR (Sum.inl i))).det = ZLattice.covolume K ^ 2 := by
    have he : Matrix.gram ℝ (fun i => bR (Sum.inl i)) = Matrix.gram ℝ bKR := by
      ext i j
      simp only [Matrix.gram_apply, hinl]
      rfl
    rw [he]
    exact (lattice_covolume_sq_eq_gram K bK).symm
  have hblock := gram_det_orthogonal_block bR
  dsimp only at hblock
  rw [hspan, hkernel, Matrix.det_unique (n := Unit), Matrix.gram_apply, hinr,
    real_inner_self_eq_norm_sq, normalHyperplane_height ξ w hξ hw] at hblock
  rw [lattice_covolume_sq_eq_gram Λ b]
  exact hblock
theorem latticeHyperplane_covolume (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1) :
    ZLattice.covolume (latticeHyperplane Λ (normalFunctional ξ)) =
      ‖ξ‖ * ZLattice.covolume Λ := by
  let := latticeHyperplane_isZLattice Λ (normalFunctional ξ) hint w hwΛ hw
  have h := latticeHyperplane_covolume_sq Λ ξ hξ hint w hwΛ hw
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hc := ZLattice.covolume_pos Λ MeasureTheory.volume
  have hk := ZLattice.covolume_pos (latticeHyperplane Λ (normalFunctional ξ)) MeasureTheory.volume
  have hs : (‖ξ‖ * ZLattice.covolume Λ) ^ 2 =
      ZLattice.covolume (latticeHyperplane Λ (normalFunctional ξ)) ^ 2 := by
    rw [mul_pow, h]
    field_simp
  nlinarith [mul_pos hn hc]
end Erdos3
end
section
namespace Erdos3
open MeasureTheory Module
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [FiniteDimensional ℝ E] in
theorem basis_equivFun_measurePreserving (b : Basis ι ℝ E) :
    MeasurePreserving b.equivFunL b.addHaar volume := by
  classical
  refine ⟨b.equivFunL.continuous.measurable, ?_⟩
  rw [Basis.map_addHaar]
  have hb : b.map b.equivFun = Pi.basisFun ℝ ι := by
    ext i j
    simp [Basis.equivFun_self, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  change (b.map b.equivFun).addHaar = volume
  rw [hb, Basis.addHaar_def, Basis.parallelepiped_basisFun,
    addHaarMeasure_eq_volume_pi]
theorem volume_eq_covolume_smul_basis_addHaar (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (b : Basis ι ℤ Λ) :
    (volume : Measure E) = ENNReal.ofReal (ZLattice.covolume Λ) •
      (b.ofZLatticeBasis ℝ Λ).addHaar := by
  let bR := b.ofZLatticeBasis ℝ Λ
  have hcov : ZLattice.covolume Λ = volume.real (parallelepiped bR) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ volume
      (ZLattice.isAddFundamentalDomain b volume)]
    exact measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped bR volume)
  have h := Measure.addHaarMeasure_unique (volume : Measure E) bR.parallelepiped
  have hfinite : volume (parallelepiped bR) ≠ ⊤ := by
    simpa only [Basis.coe_parallelepiped] using bR.parallelepiped.isCompact.measure_ne_top (μ := volume)
  rw [Basis.addHaar_def]
  rw [hcov, measureReal_def, ENNReal.ofReal_toReal hfinite]
  exact h
theorem latticeBasis_integral_cube (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (b : Basis ι ℤ Λ) (f : E → ℂ) :
    (ZLattice.covolume Λ : ℂ) *
        (∫ x : ι → ℝ in Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1),
          f ((b.ofZLatticeBasis ℝ Λ).equivFun.symm x)) =
      ∫ x in ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ), f x := by
  let bR := b.ofZLatticeBasis ℝ Λ
  have hp := basis_equivFun_measurePreserving bR
  have hpre : bR.equivFunL ⁻¹' Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1) =
      ZSpan.fundamentalDomain bR := by
    ext x
    simp [ZSpan.fundamentalDomain]
  have hi := hp.setIntegral_preimage_emb bR.equivFunL.toHomeomorph.measurableEmbedding
    (f ∘ bR.equivFun.symm) (Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1))
  simp only [hpre, Function.comp_apply] at hi
  have hi' : (∫ x in ZSpan.fundamentalDomain bR, f x ∂bR.addHaar) =
      ∫ x : ι → ℝ in Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1), f (bR.equivFun.symm x) := by
    convert hi using 1
    congr 1
    funext x
    exact congrArg f (bR.equivFun.symm_apply_apply x).symm
  conv_rhs => rw [volume_eq_covolume_smul_basis_addHaar Λ b, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal (ZLattice.covolume_pos Λ volume).le]
  change _ = (ZLattice.covolume Λ : ℂ) * _
  rw [hi']
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
noncomputable def latticeGaussianNormalizer (Λ : Submodule ℤ E) (t : ℝ) : ℝ :=
  (Real.sqrt t) ^ Module.finrank ℝ E * ZLattice.covolume Λ
noncomputable def normalizedLatticeGaussian (Λ : Submodule ℤ E) (t : ℝ) (x : E) : ℝ :=
  latticeGaussianNormalizer Λ t * latticeGaussianMass Λ t x
theorem latticeGaussianNormalizer_nonneg (Λ : Submodule ℤ E) (t : ℝ) :
    0 ≤ latticeGaussianNormalizer Λ t :=
  mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) ENNReal.toReal_nonneg
theorem latticeGaussianNormalizer_pos (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {t : ℝ} (ht : 0 < t) : 0 < latticeGaussianNormalizer Λ t :=
  mul_pos (pow_pos (Real.sqrt_pos.mpr ht) _) (ZLattice.covolume_pos Λ MeasureTheory.volume)
theorem normalizedLatticeGaussian_nonneg (Λ : Submodule ℤ E) (t : ℝ) (x : E) :
    0 ≤ normalizedLatticeGaussian Λ t x :=
  mul_nonneg (latticeGaussianNormalizer_nonneg Λ t) (latticeGaussianMass_nonneg Λ t x)
theorem normalizedLatticeGaussian_pos (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {t : ℝ} (ht : 0 < t) (x : E) :
    0 < normalizedLatticeGaussian Λ t x :=
  mul_pos (latticeGaussianNormalizer_pos Λ ht) (latticeGaussianMass_pos Λ ht x)
theorem latticeGaussianNormalizer_hyperplane (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ 1 + ε) :
    Real.sqrt t * latticeGaussianNormalizer (latticeHyperplane Λ (normalFunctional ξ))
        (t * (1 + ε) ^ 2) =
      ‖ξ‖ * (1 + ε) ^ Module.finrank ℝ (normalFunctional ξ).ker *
        latticeGaussianNormalizer Λ t := by
  unfold latticeGaussianNormalizer
  rw [Real.sqrt_mul ht, Real.sqrt_sq hε,
    latticeHyperplane_covolume Λ ξ hξ hint w hwΛ hw,
    ← hyperplane_finrank (normalFunctional ξ) w hw, pow_succ, mul_pow]
  ring
theorem normalizedLatticeGaussian_transfer (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1)
    {t ε c : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ 1 + ε)
    (x : E) (y : (normalFunctional ξ).ker)
    (htransfer : c * latticeGaussianMass (latticeHyperplane Λ (normalFunctional ξ))
      (t * (1 + ε) ^ 2) y ≤ latticeGaussianMass Λ t x) :
    c * Real.sqrt t * normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ξ))
        (t * (1 + ε) ^ 2) y ≤
      ‖ξ‖ * (1 + ε) ^ Module.finrank ℝ (normalFunctional ξ).ker *
        normalizedLatticeGaussian Λ t x := by
  have h := mul_le_mul_of_nonneg_left htransfer
    (mul_nonneg (mul_nonneg (norm_nonneg ξ)
      (pow_nonneg hε (Module.finrank ℝ (normalFunctional ξ).ker)))
      (latticeGaussianNormalizer_nonneg Λ t))
  have hid := latticeGaussianNormalizer_hyperplane Λ ξ hξ hint w hwΛ hw ht hε
  unfold normalizedLatticeGaussian
  calc
    _ = (Real.sqrt t * latticeGaussianNormalizer (latticeHyperplane Λ (normalFunctional ξ))
          (t * (1 + ε) ^ 2)) *
        (c * latticeGaussianMass (latticeHyperplane Λ (normalFunctional ξ))
          (t * (1 + ε) ^ 2) y) := by ring
    _ = (‖ξ‖ * (1 + ε) ^ Module.finrank ℝ (normalFunctional ξ).ker *
          latticeGaussianNormalizer Λ t) *
        (c * latticeGaussianMass (latticeHyperplane Λ (normalFunctional ξ))
          (t * (1 + ε) ^ 2) y) := by rw [hid]
    _ ≤ _ := by simpa only [mul_assoc] using h
theorem exists_normalized_schmidt_hyperplane_transfer (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1)
    (α : E) {N k : ℕ} {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hsmall : Real.sqrt t * ((N : ℝ) ^ k *
      (CircleFourier.integerDistance ((inner ℝ ξ α : ℝ) : CircleFourier.Circle) / ‖ξ‖)) ≤ ε) :
    ∃ β : (normalFunctional ξ).ker, ∀ n : ℤ, |n| ≤ (N : ℤ) →
      Real.exp (-4 * Real.pi) * Real.sqrt t *
          normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ξ))
            (t * (1 + ε) ^ 2) ((n : ℝ) ^ k • β) ≤
        ‖ξ‖ * (1 + ε) ^ Module.finrank ℝ (normalFunctional ξ).ker *
          normalizedLatticeGaussian Λ t ((n : ℝ) ^ k • α) := by
  obtain ⟨β, hβ⟩ := exists_schmidt_hyperplane_transfer_at_temperature Λ ξ hξ w hwΛ hw
    α ht hε hεone hsmall
  exact ⟨β, fun n hn => normalizedLatticeGaussian_transfer Λ ξ hξ hint w hwΛ hw ht.le
    (by linarith) _ _ (hβ n hn)⟩
end Erdos3
end
section
namespace Erdos3
open MeasureTheory Module
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype I]
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [MeasurableSpace E] [BorelSpace E] in
theorem latticeGaussianMass_antitone (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (x : E) :
    latticeGaussianMass Λ t x ≤ latticeGaussianMass Λ s x := by
  apply (lattice_gaussian_summable Λ (hs.trans_le hst) x).tsum_le_tsum
    _ (lattice_gaussian_summable Λ hs x)
  intro m
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonpos_left hst (neg_nonpos.mpr Real.pi_pos.le)) (sq_nonneg _)
theorem normalizedLatticeGaussian_hyperplane_origin_le (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) :
    Real.sqrt t * normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ξ))
        (t * (1 + ε) ^ 2) 0 ≤
      ‖ξ‖ * (1 + ε) ^ Module.finrank ℝ (normalFunctional ξ).ker *
        normalizedLatticeGaussian Λ t 0 := by
  have htemp : t ≤ t * (1 + ε) ^ 2 := by nlinarith [mul_nonneg ht.le (sq_nonneg ε)]
  have hmass := (latticeGaussianMass_antitone (latticeHyperplane Λ (normalFunctional ξ))
    ht htemp 0).trans (latticeGaussianMass_hyperplane_le Λ (normalFunctional ξ) ht 0)
  simpa only [one_mul] using normalizedLatticeGaussian_transfer Λ ξ hξ hint w hwΛ hw
    ht.le (by linarith) 0 0 (c := 1) (by simpa only [one_mul, Submodule.coe_zero] using hmass)
theorem lattice_covolume_of_finrank_zero (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hd : Module.finrank ℝ E = 0) : ZLattice.covolume Λ = 1 := by
  classical
  let b := Module.Free.chooseBasis ℤ Λ
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) = 0 := by
    rw [← Module.finrank_eq_card_basis b, ZLattice.rank ℝ Λ, hd]
  let : IsEmpty (Module.Free.ChooseBasisIndex ℤ Λ) := Fintype.card_eq_zero_iff.mp hcard
  have h := lattice_covolume_sq_eq_gram Λ b
  rw [Matrix.det_isEmpty] at h
  nlinarith [ZLattice.covolume_pos Λ MeasureTheory.volume]
theorem normalizedLatticeGaussian_of_finrank_zero (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hd : Module.finrank ℝ E = 0) (t : ℝ) (x : E) :
    normalizedLatticeGaussian Λ t x = 1 := by
  let : Subsingleton E := Module.finrank_zero_iff.mp hd
  have hx : x = 0 := Subsingleton.elim _ _
  let : Unique Λ := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  simp [normalizedLatticeGaussian, latticeGaussianNormalizer, hd,
    lattice_covolume_of_finrank_zero Λ hd, latticeGaussianMass, hx]
  exact Or.inr (Subsingleton.elim _ _)
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
theorem one_add_pow_le_exp_one {r : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbudget : (r : ℝ) * ε ≤ 1) : (1 + ε) ^ r ≤ Real.exp 1 := by
  calc
    _ ≤ (Real.exp ε) ^ r := pow_le_pow_left₀ (by linarith)
      (by simpa only [add_comm] using Real.add_one_le_exp ε) _
    _ = Real.exp ((r : ℝ) * ε) := (Real.exp_nat_mul ε r).symm
    _ ≤ _ := Real.exp_le_exp.mpr hbudget
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
noncomputable def latticeGaussianMean (Λ : Submodule ℤ E) (t : ℝ) (k : ℕ) (α : E) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), normalizedLatticeGaussian Λ t ((n : ℝ) ^ k • α)) /
    ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ)
theorem latticeGaussianMean_nonneg (Λ : Submodule ℤ E) (t : ℝ) (k : ℕ) (α : E) (N : ℕ) :
    0 ≤ latticeGaussianMean Λ t k α N := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun _ _ => normalizedLatticeGaussian_nonneg Λ t _
theorem latticeGaussianMean_of_finrank_zero (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hd : Module.finrank ℝ E = 0) (t : ℝ) (k : ℕ) (α : E) (N : ℕ) :
    latticeGaussianMean Λ t k α N = 1 := by
  have hne : (Finset.Icc (-(N : ℤ)) (N : ℤ)).Nonempty := ⟨0, by simp⟩
  have hc : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hne
  simp only [latticeGaussianMean, normalizedLatticeGaussian_of_finrank_zero Λ hd,
    Finset.sum_const, nsmul_eq_mul, mul_one, div_self hc]
theorem latticeGaussianMean_transfer
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (Λ : Submodule ℤ E) (Γ : Submodule ℤ F) (t s c C : ℝ) (k : ℕ) (α : E) (β : F) (N : ℕ)
    (h : ∀ n : ℤ, |n| ≤ (N : ℤ) →
      c * normalizedLatticeGaussian Γ s ((n : ℝ) ^ k • β) ≤
        C * normalizedLatticeGaussian Λ t ((n : ℝ) ^ k • α)) :
    c * latticeGaussianMean Γ s k β N ≤ C * latticeGaussianMean Λ t k α N := by
  unfold latticeGaussianMean
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun n hn => h n (abs_le.mpr (Finset.mem_Icc.mp hn))
theorem exists_schmidt_gaussian_mean_transfer (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0) (hξdual : ξ ∈ euclideanDualLattice Λ)
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1)
    (α : E) {N k : ℕ} {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hbudget : (Module.finrank ℝ (normalFunctional ξ).ker : ℝ) * ε ≤ 1)
    (hsmall : Real.sqrt t * ((N : ℝ) ^ k *
      (CircleFourier.integerDistance ((inner ℝ ξ α : ℝ) : CircleFourier.Circle) / ‖ξ‖)) ≤ ε) :
    ∃ β : (normalFunctional ξ).ker,
      Real.exp (-4 * Real.pi) * Real.sqrt t *
          latticeGaussianMean (latticeHyperplane Λ (normalFunctional ξ))
            (t * (1 + ε) ^ 2) k β N ≤
        Real.exp 1 * ‖ξ‖ * latticeGaussianMean Λ t k α N ∧
      Real.sqrt t * normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ξ))
          (t * (1 + ε) ^ 2) 0 ≤
        Real.exp 1 * ‖ξ‖ * normalizedLatticeGaussian Λ t 0 := by
  have hint := (mem_euclideanDualLattice Λ ξ).mp hξdual
  obtain ⟨β, hβ⟩ := exists_normalized_schmidt_hyperplane_transfer Λ ξ hξ hint w hwΛ hw
    α ht hε hεone hsmall
  have hfactor : ‖ξ‖ * (1 + ε) ^ Module.finrank ℝ (normalFunctional ξ).ker ≤
      Real.exp 1 * ‖ξ‖ := by
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (one_add_pow_le_exp_one hε hbudget) (norm_nonneg ξ)
  refine ⟨β, ?_, ?_⟩
  · exact (latticeGaussianMean_transfer Λ _ _ _ _ _ k α β N hβ).trans
      (mul_le_mul_of_nonneg_right hfactor (latticeGaussianMean_nonneg Λ t k α N))
  · exact (normalizedLatticeGaussian_hyperplane_origin_le Λ ξ hξ hint w hwΛ hw ht hε).trans
      (mul_le_mul_of_nonneg_right hfactor (normalizedLatticeGaussian_nonneg Λ t 0))
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem latticeGaussianMean_dilation (Λ : Submodule ℤ E) (t : ℝ) (k : ℕ) (α : E)
    (a : ℤ) (ha : a ≠ 0) (H N : ℕ) (hsize : |(a : ℝ)| * H ≤ N) :
    (2 * (H : ℝ) + 1) * latticeGaussianMean Λ t k ((a : ℝ) ^ k • α) H ≤
      (2 * (N : ℝ) + 1) * latticeGaussianMean Λ t k α N := by
  have h := symmetricInterval_sum_dilation
    (fun n => normalizedLatticeGaussian Λ t ((n : ℝ) ^ k • α))
    (fun n => normalizedLatticeGaussian_nonneg Λ t _) a ha H N hsize
  have hid (n : ℤ) : ((a * n : ℤ) : ℝ) ^ k • α =
      (n : ℝ) ^ k • ((a : ℝ) ^ k • α) := by
    rw [Int.cast_mul, mul_pow, smul_smul, mul_comm]
  simp only [hid] at h
  unfold latticeGaussianMean
  simp only [symmetricInterval_card, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [mul_div_cancel₀ _ (by positivity : 2 * (H : ℝ) + 1 ≠ 0),
    mul_div_cancel₀ _ (by positivity : 2 * (N : ℝ) + 1 ≠ 0)]
  exact h
theorem latticeGaussianMean_dilation_loss (Λ : Submodule ℤ E) (t : ℝ) (k : ℕ) (α : E)
    (a : ℤ) (ha : a ≠ 0) (H N : ℕ) {K : ℝ}
    (hsize : |(a : ℝ)| * H ≤ N) (hK : 1 ≤ K) (hlength : (N : ℝ) ≤ 2 * K * H) :
    latticeGaussianMean Λ t k ((a : ℝ) ^ k • α) H ≤
      2 * K * latticeGaussianMean Λ t k α N := by
  have h := latticeGaussianMean_dilation Λ t k α a ha H N hsize
  have hratio : 2 * (N : ℝ) + 1 ≤ 2 * K * (2 * H + 1) := by nlinarith
  have hnonneg := latticeGaussianMean_nonneg Λ t k α N
  have hh : 0 < 2 * (H : ℝ) + 1 := by positivity
  have hupper := mul_le_mul_of_nonneg_right hratio hnonneg
  nlinarith
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem latticeGaussianMean_zero_term (Λ : Submodule ℤ E) (t : ℝ) (j N : ℕ) (α : E) :
    normalizedLatticeGaussian Λ t 0 ≤
      (2 * (N : ℝ) + 1) * latticeGaussianMean Λ t (j + 1) α N := by
  have h := Finset.single_le_sum
    (f := fun n : ℤ => normalizedLatticeGaussian Λ t ((n : ℝ) ^ (j + 1) • α))
    (fun n _ => normalizedLatticeGaussian_nonneg Λ t _) (by simp : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ))
  simp only [Int.cast_zero, zero_pow (Nat.succ_ne_zero j), zero_smul] at h
  unfold latticeGaussianMean
  simp only [symmetricInterval_card, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [mul_div_cancel₀ _ (by positivity : 2 * (N : ℝ) + 1 ≠ 0)]
  exact h
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem exists_nonzero_index_of_gaussian_mean (Λ : Submodule ℤ E) (t : ℝ)
    (α : E) (j N : ℕ) {D B : ℝ} (hD : 0 < D) (hB : 0 ≤ B)
    (hmean : 1 ≤ D * latticeGaussianMean Λ t (j + 1) α N)
    (hlength : 2 * D * normalizedLatticeGaussian Λ t 0 < 2 * (N : ℝ) + 1)
    (hsmall : 2 * D * B < 1) :
    ∃ n : ℤ, n ≠ 0 ∧ |n| ≤ (N : ℤ) ∧ B < normalizedLatticeGaussian Λ t ((n : ℝ) ^ (j + 1) • α) := by
  classical
  by_contra! hnone
  let s := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let f := fun n : ℤ => normalizedLatticeGaussian Λ t ((n : ℝ) ^ (j + 1) • α)
  let A := normalizedLatticeGaussian Λ t 0
  have hpoint (n : ℤ) (hn : n ∈ s) : f n ≤ (if n = 0 then A else 0) + B := by
    by_cases hzero : n = 0
    · subst n
      simp only [f, Int.cast_zero, zero_pow (Nat.succ_ne_zero j), zero_smul, ite_true]
      dsimp [A]
      linarith
    · simp only [hzero, ite_false, zero_add]
      exact hnone n hzero (abs_le.mpr (Finset.mem_Icc.mp hn))
  have hsum := Finset.sum_le_sum hpoint
  have h0 : (0 : ℤ) ∈ s := by simp [s]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', h0, ite_true,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hc : (s.card : ℝ) = 2 * (N : ℝ) + 1 := by
    simp only [s, symmetricInterval_card, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hc] at hsum
  have hmean' : (2 * (N : ℝ) + 1) * latticeGaussianMean Λ t (j + 1) α N = ∑ n ∈ s, f n := by
    unfold latticeGaussianMean
    change (2 * (N : ℝ) + 1) * ((∑ n ∈ s, f n) / (s.card : ℝ)) = _
    rw [hc, mul_div_cancel₀ _ (by positivity : 2 * (N : ℝ) + 1 ≠ 0)]
  have hlower := mul_le_mul_of_nonneg_left hmean (show 0 ≤ 2 * (N : ℝ) + 1 by positivity)
  have hupper := mul_le_mul_of_nonneg_left hsum hD.le
  have htail := mul_lt_mul_of_pos_right hsmall (show 0 < 2 * (N : ℝ) + 1 by positivity)
  dsimp [A] at hupper
  nlinarith [hmean']
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
theorem card_integer_set_le_diameter_add_one (A : Finset ℤ) {L : ℝ} (hL : 0 ≤ L)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, |(x : ℝ) - y| ≤ L) :
    (A.card : ℝ) ≤ L + 1 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  have hsub : A ⊆ Finset.Icc (A.min' hA) (A.max' hA) := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨A.min'_le x hx, A.le_max' x hx⟩
  have hcard : (A.card : ℝ) ≤ (A.max' hA : ℝ) + 1 - A.min' hA := by
    have hc := Finset.card_le_card hsub
    have hi := Int.card_Icc_of_le (A.min' hA) (A.max' hA)
      (le_trans (A.min'_le_max' hA) (by omega))
    have hc' : (A.card : ℤ) ≤ A.max' hA + 1 - A.min' hA := by
      exact_mod_cast hi ▸ (show (A.card : ℤ) ≤ (Finset.Icc (A.min' hA) (A.max' hA)).card by
        exact_mod_cast hc)
    exact_mod_cast hc'
  have hd := (abs_le.mp (hdiam _ (A.max'_mem hA) _ (A.min'_mem hA))).2
  linarith
theorem count_integer_phase_fibers (D : Finset ℤ) (m : ℤ → ℤ)
    {H θ η : ℝ} (hH : 0 ≤ H) (hθ : 0 < θ) (hη : 0 ≤ η)
    (hD : ∀ h ∈ D, |(h : ℝ)| ≤ H)
    (hclose : ∀ h ∈ D, |(h : ℝ) * θ - m h| ≤ η) :
    (D.card : ℝ) ≤ (2 * H * θ + 2 * η + 1) * (2 * η / θ + 1) := by
  have hm (h : ℤ) (hh : h ∈ D) : |(m h : ℝ)| ≤ H * θ + η := by
    have ha := abs_le.mp (hD h hh)
    have he := abs_le.mp (hclose h hh)
    have hlo := mul_le_mul_of_nonneg_right ha.1 hθ.le
    have hhi := mul_le_mul_of_nonneg_right ha.2 hθ.le
    rw [abs_le]
    constructor <;> nlinarith only [hlo, hhi, he.1, he.2]
  have himage : ((D.image m).card : ℝ) ≤ 2 * H * θ + 2 * η + 1 := by
    apply card_integer_set_le_diameter_add_one _ (by positivity)
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hx' := abs_le.mp (hm x hx)
    have hy' := abs_le.mp (hm y hy)
    rw [abs_le]
    constructor <;> linarith
  have hfiber (a : ℤ) : ((D.filter (fun h => m h = a)).card : ℝ) ≤ 2 * η / θ + 1 := by
    apply card_integer_set_le_diameter_add_one _ (by positivity)
    intro x hx y hy
    obtain ⟨hx, hmx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hmy⟩ := Finset.mem_filter.mp hy
    have he₁ := abs_le.mp (hclose x hx)
    have he₂ := abs_le.mp (hclose y hy)
    rw [hmx] at he₁
    rw [hmy] at he₂
    apply (le_div_iff₀ hθ).mpr
    rw [← abs_of_pos hθ, ← abs_mul, abs_le]
    constructor <;> nlinarith only [he₁.1, he₁.2, he₂.1, he₂.2]
  calc
    (D.card : ℝ) = ∑ a ∈ D.image m, ((D.filter (fun h => m h = a)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    _ ≤ ∑ _a ∈ D.image m, (2 * η / θ + 1) := Finset.sum_le_sum (fun a _ => hfiber a)
    _ = ((D.image m).card : ℝ) * (2 * η / θ + 1) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * H * θ + 2 * η + 1) * (2 * η / θ + 1) :=
      mul_le_mul_of_nonneg_right himage (by positivity)
theorem count_integer_phase_fibers_abs (D : Finset ℤ) (m : ℤ → ℤ)
    {H θ η : ℝ} (hH : 0 ≤ H) (hθ : θ ≠ 0) (hη : 0 ≤ η)
    (hD : ∀ h ∈ D, |(h : ℝ)| ≤ H)
    (hclose : ∀ h ∈ D, |(h : ℝ) * θ - m h| ≤ η) :
    (D.card : ℝ) ≤ (2 * H * |θ| + 2 * η + 1) * (2 * η / |θ| + 1) := by
  rcases lt_or_gt_of_ne hθ with ht | ht
  · have he : ∀ h ∈ D, |(h : ℝ) * (-θ) - ((-m h : ℤ) : ℝ)| ≤ η := by
      intro h hh
      simpa only [Int.cast_neg, mul_neg, neg_sub_neg, abs_sub_comm] using hclose h hh
    simpa only [abs_of_neg ht] using count_integer_phase_fibers D (fun h => -m h)
      hH (neg_pos.mpr ht) hη hD he
  · simpa only [abs_of_pos ht] using count_integer_phase_fibers D m hH ht hη hD hclose
theorem small_linear_phase_of_many_near_integers (D : Finset ℤ) (m : ℤ → ℤ)
    {H θ η ρ : ℝ} (hH : 0 < H) (hρ : 0 < ρ) (hη : 0 ≤ η) (hηone : η ≤ 1)
    (hsmall : 16 * η ≤ ρ) (hθsmall : |θ| ≤ 2 * η)
    (hsize : ρ * H ≤ (D.card : ℝ))
    (hD : ∀ h ∈ D, |(h : ℝ)| ≤ H)
    (hclose : ∀ h ∈ D, |(h : ℝ) * θ - m h| ≤ η) :
    |θ| ≤ 24 * η / (ρ * H) := by
  by_cases ht : θ = 0
  · rw [ht, abs_zero]
    positivity
  have hθ : 0 < |θ| := abs_pos.mpr ht
  have hc := count_integer_phase_fibers_abs D m hH.le ht hη hD hclose
  have hc' : ρ * H ≤ (2 * H * |θ| + 3) * (2 * η / |θ| + 1) := by
    apply hsize.trans (hc.trans _)
    apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hp := mul_le_mul_of_nonneg_right hc' hθ.le
  have hid : ((2 * H * |θ| + 3) * (2 * η / |θ| + 1)) * |θ| =
      4 * H * |θ| * η + 2 * H * |θ| ^ 2 + 6 * η + 3 * |θ| := by
    field_simp
    ring
  rw [hid] at hp
  have hsquare := mul_le_mul_of_nonneg_left hθsmall
    (show 0 ≤ 2 * H * |θ| by positivity)
  have hcost := mul_le_mul_of_nonneg_right hsmall
    (show 0 ≤ H * |θ| by positivity)
  apply (le_div_iff₀ (mul_pos hρ hH)).mpr
  nlinarith only [hp, hsquare, hcost, hθsmall]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
theorem exists_short_integer_difference (D : Finset ℤ) {H Q : ℕ} (hQ : 0 < Q)
    (hD : ∀ h ∈ D, |h| ≤ (H : ℤ)) (hcard : 2 * H / Q + 1 < D.card) :
    ∃ x ∈ D, ∃ y ∈ D, x < y ∧ y - x < (Q : ℤ) := by
  let f : ℤ → ℤ := fun h => (h + (H : ℤ)) / (Q : ℤ)
  let B := Finset.Icc (0 : ℤ) ((2 * H / Q : ℕ) : ℤ)
  have hQ' : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hmap : ∀ h ∈ D, f h ∈ B := by
    intro h hh
    have hd := abs_le.mp (hD h hh)
    simp only [B, f, Finset.mem_Icc]
    constructor
    · exact Int.ediv_nonneg (by omega) hQ'.le
    · have hl : h + (H : ℤ) ≤ ((2 * H : ℕ) : ℤ) := by omega
      exact_mod_cast Int.ediv_le_ediv hQ' hl
  have hB : B.card = 2 * H / Q + 1 := by
    simp only [B, Int.card_Icc, sub_zero]
    norm_cast
  obtain ⟨x, hx, y, hy, hxy, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rwa [hB] : B.card < D.card) hmap
  have hdif : |x - y| < (Q : ℤ) := by
    have hxrem := Int.emod_nonneg (x + (H : ℤ)) (by omega : (Q : ℤ) ≠ 0)
    have hyrem := Int.emod_nonneg (y + (H : ℤ)) (by omega : (Q : ℤ) ≠ 0)
    have hxlt := Int.emod_lt_of_pos (x + (H : ℤ)) hQ'
    have hylt := Int.emod_lt_of_pos (y + (H : ℤ)) hQ'
    have hxdiv := Int.emod_add_ediv_mul (x + (H : ℤ)) (Q : ℤ)
    have hydiv := Int.emod_add_ediv_mul (y + (H : ℤ)) (Q : ℤ)
    change (x + (H : ℤ)) / Q = (y + (H : ℤ)) / Q at heq
    rw [heq] at hxdiv
    rw [abs_lt]
    constructor <;> omega
  rcases lt_or_gt_of_ne hxy with hxy | hxy
  · exact ⟨x, hx, y, hy, hxy, by have := abs_lt.mp hdif; omega⟩
  · exact ⟨y, hy, x, hx, hxy, by have := abs_lt.mp hdif; omega⟩
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
theorem short_difference_card_of_density {H Q : ℕ} {ρ : ℝ}
    (hQ : 0 < Q) (hρQ : 4 ≤ ρ * Q) (hρH : 4 ≤ ρ * H)
    (D : Finset ℤ) (hsize : ρ * H ≤ (D.card : ℝ)) :
    2 * H / Q + 1 < D.card := by
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hdiv : ((2 * H / Q : ℕ) : ℝ) ≤ (2 * H : ℝ) / Q := by
    apply (le_div_iff₀ hQ').mpr
    exact_mod_cast Nat.div_mul_le_self (2 * H) Q
  have hquot : (2 * H : ℝ) / Q ≤ ρ * H / 2 := by
    apply (div_le_iff₀ hQ').mpr
    have h := mul_le_mul_of_nonneg_right hρQ (Nat.cast_nonneg (α := ℝ) H)
    nlinarith only [h]
  have hreal : ((2 * H / Q + 1 : ℕ) : ℝ) < D.card := by
    push_cast
    linarith
  exact_mod_cast hreal
theorem many_multiples_rational_approximation (D : Finset ℤ) (n : ℤ → ℤ)
    {H Q : ℕ} {α ε ρ : ℝ} (hH : 0 < H) (hQ : 0 < Q)
    (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (hρQ : 4 ≤ ρ * Q) (hρH : 4 ≤ ρ * H)
    (hsmall : 16 * ((Q : ℝ) * ε) ≤ ρ) (hcap : (Q : ℝ) * ε ≤ 1)
    (hsize : ρ * H ≤ (D.card : ℝ))
    (hD : ∀ h ∈ D, |h| ≤ (H : ℤ))
    (hclose : ∀ h ∈ D, |(h : ℝ) * α - n h| ≤ ε) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ p : ℤ,
      |(q : ℝ) * α - p| ≤ 24 * Q * ε / (ρ * H) := by
  obtain ⟨x, hx, y, hy, hxy, hdiff⟩ := exists_short_integer_difference D hQ hD
    (short_difference_card_of_density hQ hρQ hρH D hsize)
  let q := (y - x).toNat
  let p := n y - n x
  have hqcast : (q : ℤ) = y - x := Int.toNat_of_nonneg (by omega)
  have hq : 0 < q := by omega
  have hqQ : q ≤ Q := by omega
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqQ' : (q : ℝ) ≤ Q := Nat.cast_le.mpr hqQ
  have hqε : (q : ℝ) * ε ≤ Q * ε := mul_le_mul_of_nonneg_right hqQ' hε
  have hfirst : |(q : ℝ) * α - p| ≤ 2 * ε := by
    have hxc := abs_le.mp (hclose x hx)
    have hyc := abs_le.mp (hclose y hy)
    have hqr : (q : ℝ) = (y : ℝ) - x := by exact_mod_cast hqcast
    rw [hqr]
    simp only [p, Int.cast_sub]
    rw [abs_le]
    constructor <;> nlinarith only [hxc.1, hxc.2, hyc.1, hyc.2]
  let m : ℤ → ℤ := fun h => (q : ℤ) * n h - h * p
  have hphase : ∀ h ∈ D,
      |(h : ℝ) * ((q : ℝ) * α - p) - m h| ≤ (q : ℝ) * ε := by
    intro h hh
    have hid : (h : ℝ) * ((q : ℝ) * α - p) - m h =
        (q : ℝ) * ((h : ℝ) * α - n h) := by
      simp only [m, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      ring
    rw [hid, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
    exact mul_le_mul_of_nonneg_left (hclose h hh) (Nat.cast_nonneg q)
  have happrox := small_linear_phase_of_many_near_integers D m
    (Nat.cast_pos.mpr hH) hρ (mul_nonneg (Nat.cast_nonneg q) hε)
    (hqε.trans hcap) (by nlinarith only [hsmall, hqε])
    (hfirst.trans (by nlinarith only [mul_le_mul_of_nonneg_right hq' hε]))
    hsize (fun h hh => by exact_mod_cast hD h hh) hphase
  refine ⟨q, hq, hqQ, p, happrox.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (mul_nonneg hρ.le (Nat.cast_nonneg H))
  nlinarith only [hqε]
end Erdos3
end
section
namespace Erdos3
theorem exists_common_denominator_subset (D : Finset ℤ) (q : ℤ → ℕ) {K : ℕ}
    (hK : 0 < K) (hq : ∀ h ∈ D, 0 < q h ∧ q h ≤ K)
    {μ : ℝ} (hsize : (K : ℝ) * μ ≤ D.card) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ q₀ ≤ K ∧ ∃ E : Finset ℤ,
      E ⊆ D ∧ μ ≤ E.card ∧ ∀ h ∈ E, q h = q₀ := by
  have hmap : ∀ h ∈ D, q h ∈ Finset.Icc 1 K := by
    intro h hh
    exact Finset.mem_Icc.mpr ⟨(hq h hh).1, (hq h hh).2⟩
  have hnonempty : (Finset.Icc 1 K).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
  have hcard : (Finset.Icc 1 K).card = K := by simp
  obtain ⟨q₀, hq₀, hlarge⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    hmap hnonempty (by simpa only [hcard, nsmul_eq_mul] using hsize)
  refine ⟨q₀, (Finset.mem_Icc.mp hq₀).1, (Finset.mem_Icc.mp hq₀).2,
    D.filter (fun h => q h = q₀), Finset.filter_subset _ _, hlarge, ?_⟩
  intro h hh
  exact (Finset.mem_filter.mp hh).2
theorem varying_denominator_multiples_approximation (D : Finset ℤ)
    (q : ℤ → ℕ) (p : ℤ → ℤ) {H K Q : ℕ} {α ε ρ : ℝ}
    (hH : 0 < H) (hK : 0 < K) (hQ : 0 < Q) (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (hρQ : 4 ≤ ρ * Q) (hρH : 4 ≤ ρ * H)
    (hsmall : 16 * ((Q : ℝ) * ε) ≤ ρ) (hcap : (Q : ℝ) * ε ≤ 1)
    (hsize : (K : ℝ) * (ρ * H) ≤ D.card)
    (hD : ∀ h ∈ D, |h| ≤ (H : ℤ))
    (hq : ∀ h ∈ D, 0 < q h ∧ q h ≤ K)
    (hclose : ∀ h ∈ D, |(q h : ℝ) * ((h : ℝ) * α) - p h| ≤ ε) :
    ∃ r : ℕ, 0 < r ∧ r ≤ Q * K ∧ ∃ m : ℤ,
      |(r : ℝ) * α - m| ≤ 24 * Q * ε / (ρ * H) := by
  obtain ⟨q₀, hq₀, hq₀K, E, hED, hE, hconstant⟩ :=
    exists_common_denominator_subset D q hK hq hsize
  have hclose' : ∀ h ∈ E, |(h : ℝ) * ((q₀ : ℝ) * α) - p h| ≤ ε := by
    intro h hh
    have he := hclose h (hED hh)
    rw [hconstant h hh] at he
    rw [mul_left_comm]
    exact he
  obtain ⟨r, hr, hrQ, m, hm⟩ := many_multiples_rational_approximation E p
    hH hQ hρ hε hρQ hρH hsmall hcap hE (fun h hh => hD h (hED hh)) hclose'
  refine ⟨r * q₀, Nat.mul_pos hr hq₀, Nat.mul_le_mul hrQ hq₀K, m, ?_⟩
  simpa only [Nat.cast_mul, mul_assoc] using hm
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
theorem summable_weighted_unit_coefficients {ι : Type*} (w : ι → ℝ) (c : ι → ℂ)
    (hw : Summable w) (hwpos : ∀ i, 0 ≤ w i) (hc : ∀ i, ‖c i‖ ≤ 1) :
    Summable (fun i => (w i : ℂ) * c i) := by
  apply hw.of_norm_bounded
  intro i
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwpos i)]
  exact mul_le_of_le_one_right (hwpos i) (hc i)
theorem exists_large_allowed_coefficient {ι : Type*} (w : ι → ℝ) (c : ι → ℂ)
    (allowed : ι → Prop) [DecidablePred allowed] (z : ι) {A δ τ : ℝ}
    (hw : Summable w) (hwpos : ∀ i, 0 ≤ w i) (hwz : w z = 1) (hcz : c z = 1)
    (hc : ∀ i, ‖c i‖ ≤ 1) (hδ : 0 ≤ δ) (hA : ∑' i, w i ≤ A)
    (htail : (∑' i, if allowed i then 0 else w i) ≤ τ)
    (hsmall : (∑' i, (w i : ℂ) * c i).re < 1 - δ * A - τ) :
    ∃ i, i ≠ z ∧ allowed i ∧ δ < ‖c i‖ := by
  classical
  by_contra! hnone
  let tail : ι → ℝ := fun i => if allowed i then 0 else w i
  have ht : Summable tail := by
    convert! hw.indicator {i | ¬ allowed i} using 1
    funext i
    simp only [tail, Set.indicator_apply, Set.mem_ofPred_eq, ite_not]
  have hsum := summable_weighted_unit_coefficients w c hw hwpos hc
  have hr : Summable (fun i => ((w i : ℂ) * c i).re) :=
    (Complex.hasSum_re hsum.hasSum).summable
  let f : ι → ℝ := fun i => ((w i : ℂ) * c i).re + δ * w i + tail i
  have hf : Summable f := (hr.add (hw.mul_left δ)).add ht
  have hnonneg (i : ι) : 0 ≤ f i := by
    have hre : -‖c i‖ ≤ (c i).re := (abs_le.mp (Complex.abs_re_le_norm (c i))).1
    by_cases hi : i = z
    · subst i
      simp only [f, hwz, hcz, Complex.ofReal_one, mul_one, Complex.one_re]
      have htz : 0 ≤ tail z := by simp only [tail]; split_ifs <;> positivity
      linarith
    · by_cases ha : allowed i
      · have hci := hnone i hi ha
        have he : 0 ≤ (c i).re + δ := by linarith
        have hm := mul_nonneg (hwpos i) he
        simpa only [f, tail, ha, ite_true, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero] using (by nlinarith : 0 ≤ w i * (c i).re + δ * w i)
      · have he : 0 ≤ (c i).re + 1 := by linarith [hc i]
        have hm := mul_nonneg (hwpos i) he
        have hd := mul_nonneg hδ (hwpos i)
        simp only [f, tail, ha, ite_false, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        nlinarith
  have hz : 1 ≤ f z := by
    have htz : 0 ≤ tail z := by simp only [tail]; split_ifs <;> positivity
    simp only [f, hwz, hcz, Complex.ofReal_one, mul_one, Complex.one_re]
    linarith
  have hone : 1 ≤ ∑' i, f i := hz.trans (hf.le_tsum z (fun i _ => hnonneg i))
  rw [show (∑' i, f i) = (∑' i, ((w i : ℂ) * c i).re) + δ * (∑' i, w i) + ∑' i, tail i by
    simp only [f, Summable.tsum_add (hr.add (hw.mul_left δ)) ht,
      Summable.tsum_add hr (hw.mul_left δ), tsum_mul_left]] at hone
  rw [← Complex.re_tsum hsum] at hone
  have hweight := mul_le_mul_of_nonneg_left hA hδ
  change (∑' i, tail i) ≤ τ at htail
  linarith
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
variable {ι : Type*}
noncomputable def integerPeriodicTorusLift (F : (ι → ℝ) → ℂ) (x : UnitAddTorus ι) : ℂ :=
  F (fun i => (AddCircle.equivIoc 1 0 (x i)).val)
theorem integerPeriodicTorusLift_coe (F : (ι → ℝ) → ℂ)
    (hF : ∀ (x : ι → ℝ) (n : ι → ℤ), F (fun i => x i + (n i : ℝ)) = F x)
    (x : ι → ℝ) : integerPeriodicTorusLift F (fun i => (x i : UnitAddCircle)) = F x := by
  classical
  let y : ι → ℝ := fun i => (AddCircle.equivIoc 1 0 (x i : UnitAddCircle)).val
  have hzero (i : ι) : (((y i - x i : ℝ) : UnitAddCircle)) = 0 := by
    simp [y]
  choose n hn using fun i => (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp (hzero i)
  have hy : y = fun i => x i + (n i : ℝ) := by
    funext i
    have hi : (n i : ℝ) = y i - x i := by simpa only [zsmul_eq_mul, mul_one] using hn i
    linarith
  change F y = F x
  rw [hy, hF]
theorem continuous_integerPeriodicTorusLift (F : (ι → ℝ) → ℂ) (hc : Continuous F)
    (hF : ∀ (x : ι → ℝ) (n : ι → ℤ), F (fun i => x i + (n i : ℝ)) = F x) :
    Continuous (integerPeriodicTorusLift F) := by
  have hq : IsOpenQuotientMap (fun x : ι → ℝ => fun i => (x i : UnitAddCircle)) :=
    IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)
  apply hq.isQuotientMap.continuous_iff.mpr
  convert hc using 1
  funext x
  exact integerPeriodicTorusLift_coe F hF x
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def euclideanCharacter (ξ x : E) : ℂ :=
  CircleFourier.character ((inner ℝ ξ x : ℝ) : CircleFourier.Circle)
@[simp]
theorem euclideanCharacter_zero (ξ : E) : euclideanCharacter ξ 0 = 1 := by
  simp [euclideanCharacter]
@[simp]
theorem euclideanCharacter_add (ξ x y : E) :
    euclideanCharacter ξ (x + y) = euclideanCharacter ξ x * euclideanCharacter ξ y := by
  simp [euclideanCharacter, inner_add_right]
@[simp]
theorem euclideanCharacter_neg (ξ x : E) :
    euclideanCharacter ξ (-x) = star (euclideanCharacter ξ x) := by
  simp [euclideanCharacter]
@[simp]
theorem norm_euclideanCharacter (ξ x : E) : ‖euclideanCharacter ξ x‖ = 1 := by
  simp [euclideanCharacter]
theorem continuous_euclideanCharacter (ξ : E) : Continuous (euclideanCharacter ξ) := by
  unfold euclideanCharacter CircleFourier.character
  fun_prop
theorem euclideanCharacter_eq_exp (ξ x : E) :
    euclideanCharacter ξ x = Complex.exp (2 * Real.pi * Complex.I * (inner ℝ ξ x : ℝ)) := by
  simpa only [euclideanCharacter, CircleFourier.character, fourier_apply,
    one_zsmul, Int.cast_one, Complex.ofReal_one, mul_one, div_one] using
    (fourier_coe_apply (T := (1 : ℝ)) (n := 1) (x := inner ℝ ξ x))
theorem euclideanCharacter_on_lattice (Λ : Submodule ℤ E) (ξ : E)
    (hξ : ξ ∈ euclideanDualLattice Λ) (m : Λ) : euclideanCharacter ξ m = 1 := by
  obtain ⟨n, hn⟩ := (mem_euclideanDualLattice Λ ξ).mp hξ m m.property
  rw [euclideanCharacter, hn]
  have hnzero : (((n : ℝ) : CircleFourier.Circle)) = 0 := by
    exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨n, by simp⟩
  rw [hnzero, CircleFourier.character_zero]
theorem euclideanCharacter_sub_lattice (Λ : Submodule ℤ E) (ξ : E)
    (hξ : ξ ∈ euclideanDualLattice Λ) (x : E) (m : Λ) :
    euclideanCharacter ξ (x - m) = euclideanCharacter ξ x := by
  rw [sub_eq_add_neg, euclideanCharacter_add, euclideanCharacter_neg,
    euclideanCharacter_on_lattice Λ ξ hξ m, star_one, mul_one]
end Erdos3
end
section
namespace Erdos3
open MeasureTheory Real
open scoped FourierTransform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem gaussian_character_integrable {t : ℝ} (ht : 0 < t) (ξ : E) :
    Integrable (fun x : E => euclideanCharacter ξ x *
      (Real.exp (-Real.pi * t * ‖x‖ ^ 2) : ℂ)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < ((Real.pi * t : ℝ) : ℂ).re by simpa using mul_pos Real.pi_pos ht)
    (2 * Real.pi * Complex.I) ξ
  convert h using 1
  ext x
  rw [euclideanCharacter_eq_exp, Complex.exp_add]
  push_cast
  rw [mul_comm]
  simp only [neg_mul]
theorem gaussian_fourier_prefactor {t : ℝ} (ht : 0 < t) (d : ℕ) :
    ((Real.pi : ℂ) / ((Real.pi * t : ℝ) : ℂ)) ^ ((d : ℂ) / 2) =
      (((Real.sqrt t) ^ d)⁻¹ : ℝ) := by
  have he : (Real.pi : ℂ) / ((Real.pi * t : ℝ) : ℂ) = ((t⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [he, ← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_cpow (inv_nonneg.mpr ht.le), Real.inv_rpow ht.le]
  congr 2
  rw [show (d : ℝ) / 2 = (1 / 2 : ℝ) * d by ring,
    Real.rpow_mul_natCast ht.le, Real.sqrt_eq_rpow]
theorem gaussian_fourier_integral {t : ℝ} (ht : 0 < t) (ξ : E) :
    (∫ x : E, euclideanCharacter (-ξ) x * (Real.exp (-Real.pi * t * ‖x‖ ^ 2) : ℂ)) =
      ((((Real.sqrt t) ^ Module.finrank ℝ E)⁻¹ *
        Real.exp (-Real.pi / t * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have h := fourier_gaussian_innerProductSpace
    (show 0 < ((Real.pi * t : ℝ) : ℂ).re by simpa using mul_pos Real.pi_pos ht) ξ
  rw [gaussian_fourier_prefactor ht] at h
  calc
    _ = 𝓕 (fun v : E => Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ‖v‖ ^ 2)) ξ := by
      simp only [fourier_eq', smul_eq_mul, euclideanCharacter_eq_exp, inner_neg_left]
      congr 1
      ext x
      rw [real_inner_comm x ξ]
      push_cast
      congr 2 <;> ring
    _ = _ := h
    _ = _ := by
      push_cast
      congr 1
      congr 1
      field_simp
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def monomialCharacterMean (k : ℕ) (α : E) (N : ℕ) (ξ : E) : ℂ :=
  (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), euclideanCharacter ξ ((n : ℝ) ^ k • α)) /
    ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℂ)
theorem monomialCharacterMean_norm_le_one (k : ℕ) (α : E) (N : ℕ) (ξ : E) :
    ‖monomialCharacterMean k α N ξ‖ ≤ 1 := by
  have hne : (Finset.Icc (-(N : ℤ)) (N : ℤ)).Nonempty := ⟨0, by simp⟩
  have hc : (0 : ℝ) < (Finset.Icc (-(N : ℤ)) (N : ℤ)).card := by
    exact_mod_cast hne.card_pos
  rw [monomialCharacterMean, norm_div, Complex.norm_natCast]
  apply (div_le_one hc).mpr
  calc
    _ ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖euclideanCharacter ξ ((n : ℝ) ^ k • α)‖ :=
      norm_sum_le _ _
    _ = _ := by simp
@[simp]
theorem monomialCharacterMean_zero (k : ℕ) (α : E) (N : ℕ) :
    monomialCharacterMean k α N 0 = 1 := by
  have hne : (Finset.Icc (-(N : ℤ)) (N : ℤ)).Nonempty := ⟨0, by simp⟩
  have hc : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℂ) ≠ 0 := by
    exact_mod_cast hne.card_ne_zero
  simp only [monomialCharacterMean, euclideanCharacter, inner_zero_left,
    AddCircle.coe_zero, CircleFourier.character_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one, div_self hc]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open Module
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
noncomputable def latticeDualBasis (b : Basis ι ℤ Λ) : Basis ι ℝ E := by
  classical
  exact LinearMap.BilinForm.dualBasis (innerₗ E) realInner_nondegenerate (b.ofZLatticeBasis ℝ Λ)
theorem euclideanDualLattice_eq_span (b : Basis ι ℤ Λ) :
    euclideanDualLattice Λ = Submodule.span ℤ (Set.range (latticeDualBasis Λ b)) := by
  classical
  have h := LinearMap.BilinForm.dualSubmodule_span_of_basis (R := ℤ) (innerₗ E)
    realInner_nondegenerate (b.ofZLatticeBasis ℝ Λ)
  simpa only [euclideanDualLattice, latticeDualBasis, Basis.ofZLatticeBasis_span] using h
noncomputable def latticeDualPoint (b : Basis ι ℤ Λ) (n : ι → ℤ) : E :=
  (latticeDualBasis Λ b).equivFun.symm (fun i => (n i : ℝ))
@[simp]
theorem latticeDualPoint_neg (b : Basis ι ℤ Λ) (n : ι → ℤ) :
    latticeDualPoint Λ b (-n) = -latticeDualPoint Λ b n := by
  simp only [latticeDualPoint, Pi.neg_apply, Int.cast_neg]
  change (latticeDualBasis Λ b).equivFun.symm (-(fun i => (n i : ℝ))) = _
  exact map_neg _ _
theorem latticeDualPoint_inner_basis (b : Basis ι ℤ Λ) (n : ι → ℤ) (i : ι) :
    inner ℝ (latticeDualPoint Λ b n) (b.ofZLatticeBasis ℝ Λ i) = (n i : ℝ) := by
  have h := congrFun ((latticeDualBasis Λ b).equivFun.apply_symm_apply (fun j => (n j : ℝ))) i
  simpa only [Basis.equivFun_apply, latticeDualBasis, latticeDualPoint,
    LinearMap.BilinForm.dualBasis_repr_apply, innerₗ_apply_apply] using h
theorem latticeDualPoint_mem (b : Basis ι ℤ Λ) (n : ι → ℤ) :
    latticeDualPoint Λ b n ∈ euclideanDualLattice Λ := by
  rw [euclideanDualLattice_eq_span Λ b, (latticeDualBasis Λ b).mem_span_iff_repr_mem ℤ]
  intro i
  refine ⟨n i, ?_⟩
  have h := congrFun ((latticeDualBasis Λ b).equivFun.apply_symm_apply (fun j => (n j : ℝ))) i
  exact h.symm
theorem latticeDualPoint_injective (b : Basis ι ℤ Λ) : Function.Injective (latticeDualPoint Λ b) := by
  intro n m h
  have he := congrArg (latticeDualBasis Λ b).equivFun h
  simp only [latticeDualPoint, LinearEquiv.apply_symm_apply] at he
  ext i
  exact Int.cast_injective (congrFun he i)
theorem latticeDualPoint_surjective (b : Basis ι ℤ Λ) (ξ : euclideanDualLattice Λ) :
    ∃ n : ι → ℤ, latticeDualPoint Λ b n = ξ := by
  classical
  have hmem := ((latticeDualBasis Λ b).mem_span_iff_repr_mem ℤ (ξ : E)).mp
    ((euclideanDualLattice_eq_span Λ b).le ξ.property)
  choose n hn using hmem
  refine ⟨n, ?_⟩
  apply (latticeDualBasis Λ b).equivFun.injective
  ext i
  change (latticeDualBasis Λ b).equivFun
    ((latticeDualBasis Λ b).equivFun.symm (fun j => (n j : ℝ))) i = _
  rw [LinearEquiv.apply_symm_apply]
  exact hn i
noncomputable def latticeDualEquiv (b : Basis ι ℤ Λ) : (ι → ℤ) ≃ euclideanDualLattice Λ :=
  Equiv.ofBijective (fun n => ⟨latticeDualPoint Λ b n, latticeDualPoint_mem Λ b n⟩)
    ⟨fun _ _ h => latticeDualPoint_injective Λ b (congrArg Subtype.val h), fun ξ => by
      obtain ⟨n, hn⟩ := latticeDualPoint_surjective Λ b ξ
      exact ⟨n, Subtype.ext hn⟩⟩
@[simp]
theorem latticeDualEquiv_coe (b : Basis ι ℤ Λ) (n : ι → ℤ) :
    ((latticeDualEquiv Λ b n : euclideanDualLattice Λ) : E) = latticeDualPoint Λ b n := rfl
theorem latticeDualPoint_inner_coordinates (b : Basis ι ℤ Λ) (n : ι → ℤ) (x : ι → ℝ) :
    inner ℝ (latticeDualPoint Λ b n) ((b.ofZLatticeBasis ℝ Λ).equivFun.symm x) =
      ∑ i, (n i : ℝ) * x i := by
  rw [Basis.equivFun_symm_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_right, latticeDualPoint_inner_basis, mul_comm]
theorem latticeDualPoint_character (b : Basis ι ℤ Λ) (n : ι → ℤ) (x : ι → ℝ) :
    euclideanCharacter (latticeDualPoint Λ b n) ((b.ofZLatticeBasis ℝ Λ).equivFun.symm x) =
      UnitAddTorus.mFourier n (fun i => (x i : UnitAddCircle)) := by
  rw [euclideanCharacter_eq_exp, latticeDualPoint_inner_coordinates]
  simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum,
    UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  congr 1
  ring
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open MeasureTheory Filter
theorem integral_tsum_of_uniform_domination {ι X V : Type*} [Countable ι]
    [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ : Measure X) [IsFiniteMeasure μ] (f : ι → X → V) (C : ι → ℝ)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hC : Summable C)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ C i) :
    (∫ x, ∑' i, f i x ∂μ) = ∑' i, ∫ x, f i x ∂μ := by
  symm
  apply HasSum.tsum_eq
  apply hasSum_integral_of_dominated_convergence (fun i _ => C i) hf hbound
  · exact Eventually.of_forall (fun _ => hC)
  · exact integrable_const _
  · filter_upwards [ae_all_iff.mpr hbound] with x hx
    exact (hC.of_norm_bounded hx).hasSum
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open MeasureTheory Filter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem lattice_periodization_integral (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (μ : Measure E) [μ.IsAddHaarMeasure]
    (S : Set E) (hS : MeasurableSet S) (hfinite : μ S < ⊤)
    (hfund : IsAddFundamentalDomain Λ S μ) (f : E → ℂ)
    (hf : Continuous f) (hint : Integrable f μ) (C : Λ → ℝ) (hC : Summable C)
    (hbound : ∀ m : Λ, ∀ x ∈ S, ‖f (x - m)‖ ≤ C m) :
    (∫ x in S, ∑' m : Λ, f (x - m) ∂μ) = ∫ x, f x ∂μ := by
  let : VAddInvariantMeasure Λ E μ := inferInstanceAs (VAddInvariantMeasure Λ.toAddSubgroup E μ)
  let : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hfinite⟩
  rw [integral_tsum_of_uniform_domination (μ.restrict S)
    (fun (m : Λ) x => f (x - m)) C
    (fun m => (hf.comp (continuous_id.sub continuous_const)).aestronglyMeasurable) hC
    (fun m => ?_)]
  · have h := hfund.integral_eq_tsum' f hint
    simpa only [Submodule.vadd_def, vadd_eq_add, Submodule.coe_neg, sub_eq_add_neg, add_comm] using h.symm
  · filter_upwards [ae_restrict_mem hS] with x hx
    exact hbound m x hx
end Erdos3
end
section
namespace Erdos3
open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem latticeGaussian_integral_character (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (S : Set E) (hS : MeasurableSet S) (hbounded : Bornology.IsBounded S)
    (hfund : IsAddFundamentalDomain Λ S volume) {t : ℝ} (ht : 0 < t)
    (ξ : E) (hξ : ξ ∈ euclideanDualLattice Λ) :
    (∫ x in S, euclideanCharacter (-ξ) x * (latticeGaussianMass Λ t x : ℂ)) =
      ((((Real.sqrt t) ^ Module.finrank ℝ E)⁻¹ *
        Real.exp (-Real.pi / t * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  obtain ⟨R, hR, hball⟩ := hbounded.exists_pos_norm_le
  let f : E → ℂ := fun x => euclideanCharacter (-ξ) x *
    (Real.exp (-Real.pi * t * ‖x‖ ^ 2) : ℂ)
  let C : Λ → ℝ := fun m => Real.exp (Real.pi * t * R ^ 2) *
    Real.exp (-Real.pi * (t / 2) * ‖(0 : E) - m‖ ^ 2)
  have hC : Summable C := (lattice_gaussian_summable Λ (half_pos ht) 0).mul_left _
  have hf : Continuous f := (continuous_euclideanCharacter (-ξ)).mul (by fun_prop)
  have hbound (m : Λ) (x : E) (hx : x ∈ S) : ‖f (x - m)‖ ≤ C m := by
    simp only [f, C, norm_mul, norm_euclideanCharacter, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), zero_sub, norm_neg]
    exact gaussian_translate_bound t R ht.le hR.le x m (hball x hx)
  have hperiod (x : E) : (∑' m : Λ, f (x - m)) =
      euclideanCharacter (-ξ) x * (latticeGaussianMass Λ t x : ℂ) := by
    simp only [f, euclideanCharacter_sub_lattice Λ (-ξ) ((euclideanDualLattice Λ).neg_mem hξ)]
    rw [tsum_mul_left, ← Complex.ofReal_tsum]
    rfl
  have h := lattice_periodization_integral Λ volume S hS hbounded.measure_lt_top hfund
    f hf (gaussian_character_integrable ht (-ξ)) C hC hbound
  simp only [hperiod] at h
  exact h.trans (gaussian_fourier_integral ht ξ)
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
theorem latticeBasis_integerCoordinates (b : Module.Basis ι ℤ Λ) (n : ι → ℤ) :
    (b.ofZLatticeBasis ℝ Λ).equivFun.symm (fun i => (n i : ℝ)) = (b.equivFun.symm n : E) := by
  apply (b.ofZLatticeBasis ℝ Λ).equivFun.injective
  ext i
  rw [LinearEquiv.apply_symm_apply]
  change (n i : ℝ) = (b.ofZLatticeBasis ℝ Λ).repr (b.equivFun.symm n : E) i
  rw [Module.Basis.ofZLatticeBasis_repr_apply]
  exact (congrArg (fun z : ℤ => (z : ℝ)) (congrFun (b.equivFun.apply_symm_apply n) i)).symm
theorem latticeGaussian_integer_periodic (b : Module.Basis ι ℤ Λ) (t : ℝ)
    (x : ι → ℝ) (n : ι → ℤ) :
    latticeGaussianMass Λ t ((b.ofZLatticeBasis ℝ Λ).equivFun.symm (fun i => x i + (n i : ℝ))) =
      latticeGaussianMass Λ t ((b.ofZLatticeBasis ℝ Λ).equivFun.symm x) := by
  change latticeGaussianMass Λ t ((b.ofZLatticeBasis ℝ Λ).equivFun.symm (x + (fun i => (n i : ℝ)))) = _
  rw [map_add, latticeBasis_integerCoordinates]
  exact latticeGaussianMass_add_lattice Λ t _ _
noncomputable def latticeGaussianTorus (b : Module.Basis ι ℤ Λ) {t : ℝ} (ht : 0 < t) :
    C(UnitAddTorus ι, ℂ) where
  toFun := integerPeriodicTorusLift (fun x =>
    (latticeGaussianMass Λ t ((b.ofZLatticeBasis ℝ Λ).equivFun.symm x) : ℂ))
  continuous_toFun := continuous_integerPeriodicTorusLift _
    (Complex.continuous_ofReal.comp ((continuous_latticeGaussianMass Λ ht).comp
      (b.ofZLatticeBasis ℝ Λ).equivFunL.symm.continuous))
    (fun x n => congrArg (fun z : ℝ => (z : ℂ)) (latticeGaussian_integer_periodic Λ b t x n))
theorem latticeGaussianTorus_coe (b : Module.Basis ι ℤ Λ) {t : ℝ} (ht : 0 < t)
    (x : ι → ℝ) :
    latticeGaussianTorus Λ b ht (fun i => (x i : UnitAddCircle)) =
      (latticeGaussianMass Λ t ((b.ofZLatticeBasis ℝ Λ).equivFun.symm x) : ℂ) :=
  integerPeriodicTorusLift_coe (fun y =>
    (latticeGaussianMass Λ t ((b.ofZLatticeBasis ℝ Λ).equivFun.symm y) : ℂ))
    (fun y n => congrArg (fun z : ℝ => (z : ℂ)) (latticeGaussian_integer_periodic Λ b t y n)) x
end Erdos3
end
section
namespace Erdos3
open MeasureTheory Module
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
theorem latticeGaussianTorus_coefficient (b : Basis ι ℤ Λ) {t : ℝ} (ht : 0 < t) (n : ι → ℤ) :
    (ZLattice.covolume Λ : ℂ) * UnitAddTorus.mFourierCoeff (latticeGaussianTorus Λ b ht) n =
      ((((Real.sqrt t) ^ Module.finrank ℝ E)⁻¹ *
        Real.exp (-Real.pi / t * ‖latticeDualPoint Λ b n‖ ^ 2) : ℝ) : ℂ) := by
  classical
  let bR := b.ofZLatticeBasis ℝ Λ
  let f : E → ℂ := fun x => euclideanCharacter (-latticeDualPoint Λ b n) x *
    (latticeGaussianMass Λ t x : ℂ)
  have hsets : Set.pi Set.univ (fun _ : ι => Set.Ioc (0 : ℝ) 1) =ᵐ[volume]
      Set.pi Set.univ (fun _ : ι => Set.Ico (0 : ℝ) 1) :=
    (Measure.ae_eq_set_pi (μ := fun _ : ι => (volume : Measure ℝ))
      (fun _ _ => Ico_ae_eq_Ioc)).symm
  have hcoeff : UnitAddTorus.mFourierCoeff (latticeGaussianTorus Λ b ht) n =
      ∫ x : ι → ℝ in Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1), f (bR.equivFun.symm x) := by
    rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ (fun _ => 0)]
    simp only [zero_add, smul_eq_mul]
    have he : {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =
        Set.pi Set.univ (fun _ : ι => Set.Ioc (0 : ℝ) 1) := by ext; simp
    rw [he, setIntegral_congr_set hsets]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [latticeGaussianTorus_coe, ← latticeDualPoint_character Λ b (-n) x, latticeDualPoint_neg]
  rw [hcoeff, latticeBasis_integral_cube]
  exact latticeGaussian_integral_character Λ (ZSpan.fundamentalDomain bR)
    (ZSpan.fundamentalDomain_measurableSet bR) (ZSpan.fundamentalDomain_isBounded bR)
    (ZLattice.isAddFundamentalDomain b volume) ht _ (latticeDualPoint_mem Λ b n)
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open Module
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
theorem latticeGaussianTorus_coefficient_eq (b : Basis ι ℤ Λ) {t : ℝ} (ht : 0 < t) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (latticeGaussianTorus Λ b ht) n =
      ((latticeGaussianNormalizer Λ t)⁻¹ *
        Real.exp (-Real.pi / t * ‖latticeDualPoint Λ b n‖ ^ 2) : ℝ) := by
  have hc : (ZLattice.covolume Λ : ℂ) ≠ 0 := by
    exact_mod_cast (ZLattice.covolume_pos Λ MeasureTheory.volume).ne'
  have hs : (((Real.sqrt t) ^ Module.finrank ℝ E : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero (Module.finrank ℝ E) (Real.sqrt_pos.mpr ht).ne'
  apply mul_left_cancel₀ hc
  rw [latticeGaussianTorus_coefficient, latticeGaussianNormalizer]
  push_cast
  field_simp
theorem summable_latticeGaussianTorus_coefficients (b : Basis ι ℤ Λ) {t : ℝ} (ht : 0 < t) :
    Summable (UnitAddTorus.mFourierCoeff (latticeGaussianTorus Λ b ht)) := by
  have hs := (lattice_gaussian_summable (euclideanDualLattice Λ) (inv_pos.mpr ht) 0).comp_injective
    (latticeDualEquiv Λ b).injective
  have hw : Summable (fun n : ι → ℤ => Real.exp (-Real.pi / t * ‖latticeDualPoint Λ b n‖ ^ 2)) := by
    simpa only [Function.comp_def, zero_sub, norm_neg, latticeDualEquiv_coe, div_eq_mul_inv] using hs
  change Summable (fun n : ι → ℤ => UnitAddTorus.mFourierCoeff (latticeGaussianTorus Λ b ht) n)
  simp_rw [latticeGaussianTorus_coefficient_eq Λ b ht]
  exact Complex.summable_ofReal.mpr (hw.mul_left _)
theorem normalizedLatticeGaussian_poisson_basis (b : Basis ι ℤ Λ) {t : ℝ} (ht : 0 < t) (x : E) :
    (normalizedLatticeGaussian Λ t x : ℂ) =
      ∑' ξ : euclideanDualLattice Λ,
        (Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x := by
  let bR := b.ofZLatticeBasis ℝ Λ
  have hseries := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (summable_latticeGaussianTorus_coefficients Λ b ht)
    (fun i => (bR.equivFun x i : UnitAddCircle))
  have hn : (latticeGaussianNormalizer Λ t : ℂ) ≠ 0 := by
    exact_mod_cast (latticeGaussianNormalizer_pos Λ ht).ne'
  have hs : HasSum (fun n : ι → ℤ =>
      (Real.exp (-Real.pi / t * ‖latticeDualPoint Λ b n‖ ^ 2) : ℂ) *
        euclideanCharacter (latticeDualPoint Λ b n) x)
      (normalizedLatticeGaussian Λ t x : ℂ) := by
    convert! hseries.mul_left (latticeGaussianNormalizer Λ t : ℂ) using 1
    · funext n
      simp only [smul_eq_mul]
      rw [latticeGaussianTorus_coefficient_eq Λ b ht,
        ← latticeDualPoint_character Λ b n (bR.equivFun x)]
      change _ = (latticeGaussianNormalizer Λ t : ℂ) *
        (((latticeGaussianNormalizer Λ t)⁻¹ * Real.exp
          (-Real.pi / t * ‖latticeDualPoint Λ b n‖ ^ 2) : ℝ) *
          euclideanCharacter (latticeDualPoint Λ b n) (bR.equivFun.symm (bR.equivFun x)))
      rw [LinearEquiv.symm_apply_apply]
      push_cast
      field_simp
    · rw [latticeGaussianTorus_coe]
      change _ = (latticeGaussianNormalizer Λ t : ℂ) *
        (latticeGaussianMass Λ t (bR.equivFun.symm (bR.equivFun x)) : ℂ)
      rw [LinearEquiv.symm_apply_apply]
      simp only [normalizedLatticeGaussian, Complex.ofReal_mul]
  rw [← hs.tsum_eq]
  simpa only [latticeDualEquiv_coe] using (latticeDualEquiv Λ b).tsum_eq
    (fun ξ : euclideanDualLattice Λ =>
      (Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x)
omit [Fintype ι] in
theorem normalizedLatticeGaussian_poisson {t : ℝ} (ht : 0 < t) (x : E) :
    (normalizedLatticeGaussian Λ t x : ℂ) =
      ∑' ξ : euclideanDualLattice Λ,
        (Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x :=
  normalizedLatticeGaussian_poisson_basis Λ (Module.Free.chooseBasis ℤ Λ) ht x
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
omit [MeasurableSpace E] [BorelSpace E] in
theorem latticeGaussian_fourier_summable_norm {t : ℝ} (ht : 0 < t) (x : E) :
    Summable (fun ξ : euclideanDualLattice Λ =>
      ‖(Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x‖) := by
  simpa only [norm_mul, norm_euclideanCharacter, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), zero_sub, norm_neg, div_eq_mul_inv] using
    lattice_gaussian_summable (euclideanDualLattice Λ) (inv_pos.mpr ht) 0
omit [MeasurableSpace E] [BorelSpace E] in
theorem latticeGaussian_fourier_summable {t : ℝ} (ht : 0 < t) (x : E) :
    Summable (fun ξ : euclideanDualLattice Λ =>
      (Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x) :=
  (latticeGaussian_fourier_summable_norm Λ ht x).of_norm
theorem normalizedLatticeGaussian_zero_eq_dual {t : ℝ} (ht : 0 < t) :
    normalizedLatticeGaussian Λ t 0 = latticeGaussianMass (euclideanDualLattice Λ) t⁻¹ 0 := by
  apply Complex.ofReal_injective
  rw [normalizedLatticeGaussian_poisson Λ ht]
  simp only [euclideanCharacter_zero, mul_one, latticeGaussianMass, Complex.ofReal_tsum,
    zero_sub, norm_neg, div_eq_mul_inv]
theorem normalizedLatticeGaussian_le_origin {t : ℝ} (ht : 0 < t) (x : E) :
    normalizedLatticeGaussian Λ t x ≤ normalizedLatticeGaussian Λ t 0 := by
  calc
    _ = ‖(normalizedLatticeGaussian Λ t x : ℂ)‖ := by
      simp only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (normalizedLatticeGaussian_nonneg Λ t x)]
    _ = ‖∑' ξ : euclideanDualLattice Λ,
        (Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x‖ := by
      rw [normalizedLatticeGaussian_poisson Λ ht]
    _ ≤ ∑' ξ : euclideanDualLattice Λ,
        ‖(Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x‖ :=
      norm_tsum_le_tsum_norm (latticeGaussian_fourier_summable_norm Λ ht x)
    _ = latticeGaussianMass (euclideanDualLattice Λ) t⁻¹ 0 := by
      simp only [norm_mul, norm_euclideanCharacter, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), latticeGaussianMass,
        zero_sub, norm_neg, div_eq_mul_inv]
    _ = _ := (normalizedLatticeGaussian_zero_eq_dual Λ ht).symm
theorem normalizedLatticeGaussian_origin_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    normalizedLatticeGaussian Λ s 0 ≤ normalizedLatticeGaussian Λ t 0 := by
  rw [normalizedLatticeGaussian_zero_eq_dual Λ hs,
    normalizedLatticeGaussian_zero_eq_dual Λ (hs.trans_le hst)]
  exact latticeGaussianMass_antitone (euclideanDualLattice Λ) (inv_pos.mpr (hs.trans_le hst))
    (inv_le_inv₀ (hs.trans_le hst) hs |>.mpr hst) 0
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem latticeGaussianMean_fourier (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {t : ℝ} (ht : 0 < t) (k : ℕ) (α : E) (N : ℕ) :
    (latticeGaussianMean Λ t k α N : ℂ) =
      ∑' ξ : euclideanDualLattice Λ,
        (Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * monomialCharacterMean k α N ξ := by
  unfold monomialCharacterMean
  simp only [← mul_div_assoc, Finset.mul_sum]
  rw [tsum_div_const]
  rw [Summable.tsum_finsetSum (s := Finset.Icc (-(N : ℤ)) (N : ℤ))
    (fun (n : ℤ) _ => latticeGaussian_fourier_summable Λ ht ((n : ℝ) ^ k • α))]
  simp only [← normalizedLatticeGaussian_poisson Λ ht]
  simp only [latticeGaussianMean, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
theorem latticeGaussianMass_quarter_temperature {t : ℝ} (ht : 0 < t) :
    latticeGaussianMass Λ (t / 4) 0 ≤
      (2 : ℝ) ^ Module.finrank ℝ E * latticeGaussianMass Λ t 0 := by
  have hmono := normalizedLatticeGaussian_origin_mono Λ (show 0 < t / 4 by positivity)
    (show t / 4 ≤ t by linarith)
  have hsqrt : Real.sqrt (t / 4) = Real.sqrt t / 2 := by
    rw [Real.sqrt_div ht.le]
    norm_num
  have hn := latticeGaussianNormalizer_pos Λ ht
  have htwo : (0 : ℝ) < 2 ^ Module.finrank ℝ E := by positivity
  have hnorm : latticeGaussianNormalizer Λ (t / 4) =
      latticeGaussianNormalizer Λ t / (2 : ℝ) ^ Module.finrank ℝ E := by
    unfold latticeGaussianNormalizer
    rw [hsqrt, div_pow]
    ring
  change latticeGaussianNormalizer Λ (t / 4) * latticeGaussianMass Λ (t / 4) 0 ≤
    latticeGaussianNormalizer Λ t * latticeGaussianMass Λ t 0 at hmono
  rw [hnorm, div_mul_eq_mul_div] at hmono
  have h := (div_le_iff₀ htwo).mp hmono
  nlinarith
noncomputable def latticeGaussianTail (t R : ℝ) : ℝ :=
  ∑' m : Λ, if R < ‖(m : E)‖ then Real.exp (-Real.pi * t * ‖(m : E)‖ ^ 2) else 0
omit [MeasurableSpace E] [BorelSpace E] [IsZLattice ℝ Λ] in
theorem latticeGaussianTail_summable {t : ℝ} (ht : 0 < t) (R : ℝ) :
    Summable (fun m : Λ => if R < ‖(m : E)‖ then Real.exp (-Real.pi * t * ‖(m : E)‖ ^ 2) else 0) := by
  classical
  convert! (lattice_gaussian_summable Λ ht 0).indicator {m : Λ | R < ‖(m : E)‖} using 1
  funext m
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, zero_sub, norm_neg]
theorem latticeGaussianTail_bound {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) :
    latticeGaussianTail Λ t R ≤ Real.exp (-Real.pi * t * R ^ 2 / 2) *
      (2 : ℝ) ^ Module.finrank ℝ E * latticeGaussianMass Λ t 0 := by
  classical
  have hpoint (m : Λ) :
      (if R < ‖(m : E)‖ then Real.exp (-Real.pi * t * ‖(m : E)‖ ^ 2) else 0) ≤
        Real.exp (-Real.pi * t * R ^ 2 / 2) * Real.exp (-Real.pi * (t / 4) * ‖(m : E)‖ ^ 2) := by
    split_ifs with hm
    · rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : R ^ 2 ≤ ‖(m : E)‖ ^ 2 := pow_le_pow_left₀ hR hm.le 2
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le ht.le) (sub_nonneg.mpr hsq),
        mul_nonneg (mul_nonneg Real.pi_pos.le ht.le) (sq_nonneg ‖(m : E)‖)]
    · positivity
  have hs := (lattice_gaussian_summable Λ (show 0 < t / 4 by positivity) 0).mul_left
    (Real.exp (-Real.pi * t * R ^ 2 / 2))
  simp only [zero_sub, norm_neg] at hs
  have h := (latticeGaussianTail_summable Λ ht R).tsum_le_tsum hpoint hs
  rw [tsum_mul_left] at h
  have h' : latticeGaussianTail Λ t R ≤ Real.exp (-Real.pi * t * R ^ 2 / 2) *
      latticeGaussianMass Λ (t / 4) 0 := by
    simpa only [latticeGaussianTail, latticeGaussianMass, zero_sub, norm_neg] using h
  exact h'.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (latticeGaussianMass_quarter_temperature Λ ht) (Real.exp_pos _).le)
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
theorem latticeGaussianMass_le_origin {t : ℝ} (ht : 0 < t) (x : E) :
    latticeGaussianMass Λ t x ≤ latticeGaussianMass Λ t 0 := by
  have h := normalizedLatticeGaussian_le_origin Λ ht x
  exact (mul_le_mul_iff_right₀ (latticeGaussianNormalizer_pos Λ ht)).mp h
theorem normalizedLatticeGaussian_le_of_far {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R)
    (x : E) (hfar : ∀ m : Λ, R ≤ ‖x - (m : E)‖) :
    normalizedLatticeGaussian Λ t x ≤ Real.exp (-Real.pi * t * R ^ 2 / 2) *
      (2 : ℝ) ^ Module.finrank ℝ E * normalizedLatticeGaussian Λ t 0 := by
  have hpoint (m : Λ) : Real.exp (-Real.pi * t * ‖x - (m : E)‖ ^ 2) ≤
      Real.exp (-Real.pi * t * R ^ 2 / 2) * Real.exp (-Real.pi * (t / 4) * ‖x - (m : E)‖ ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq := pow_le_pow_left₀ hR (hfar m) 2
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le ht.le) (sub_nonneg.mpr hsq),
      mul_nonneg (mul_nonneg Real.pi_pos.le ht.le) (sq_nonneg ‖x - (m : E)‖)]
  have hs := (lattice_gaussian_summable Λ (show 0 < t / 4 by positivity) x).mul_left
    (Real.exp (-Real.pi * t * R ^ 2 / 2))
  have hsum := (lattice_gaussian_summable Λ ht x).tsum_le_tsum hpoint hs
  rw [tsum_mul_left] at hsum
  have hmass : latticeGaussianMass Λ t x ≤ Real.exp (-Real.pi * t * R ^ 2 / 2) *
      ((2 : ℝ) ^ Module.finrank ℝ E * latticeGaussianMass Λ t 0) := by
    exact hsum.trans (mul_le_mul_of_nonneg_left
      ((latticeGaussianMass_le_origin Λ (by positivity : 0 < t / 4) x).trans
        (latticeGaussianMass_quarter_temperature Λ ht)) (Real.exp_pos _).le)
  have hnorm := mul_le_mul_of_nonneg_left hmass (latticeGaussianNormalizer_pos Λ ht).le
  change latticeGaussianNormalizer Λ t * latticeGaussianMass Λ t x ≤ _
  calc
    _ ≤ latticeGaussianNormalizer Λ t * (Real.exp (-Real.pi * t * R ^ 2 / 2) *
        ((2 : ℝ) ^ Module.finrank ℝ E * latticeGaussianMass Λ t 0)) := hnorm
    _ = _ := by change _ = _ * _ * (latticeGaussianNormalizer Λ t * latticeGaussianMass Λ t 0); ring
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
theorem normalizedLatticeGaussian_origin_ge_one {t : ℝ} (ht : 0 < t) :
    1 ≤ normalizedLatticeGaussian Λ t 0 := by
  rw [normalizedLatticeGaussian_zero_eq_dual Λ ht]
  have h := (lattice_gaussian_summable (euclideanDualLattice Λ) (inv_pos.mpr ht) 0).le_tsum
    (0 : euclideanDualLattice Λ) (fun _ _ => (Real.exp_pos _).le)
  simpa only [latticeGaussianMass, Submodule.coe_zero, sub_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, Real.exp_zero] using h
theorem exists_short_dual_correlation {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R)
    (k : ℕ) (α : E) (N : ℕ)
    (htail : Real.exp (-Real.pi / t * R ^ 2 / 2) * (2 : ℝ) ^ Module.finrank ℝ E *
      normalizedLatticeGaussian Λ t 0 ≤ 1 / 4)
    (hsmall : latticeGaussianMean Λ t k α N < 1 / 2) :
    ∃ ξ : E, ξ ∈ euclideanDualLattice Λ ∧ ξ ≠ 0 ∧ ‖ξ‖ ≤ R ∧
      (8 * normalizedLatticeGaussian Λ t 0)⁻¹ < ‖monomialCharacterMean k α N ξ‖ := by
  classical
  let A := normalizedLatticeGaussian Λ t 0
  let w : euclideanDualLattice Λ → ℝ := fun ξ => Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2)
  let c : euclideanDualLattice Λ → ℂ := fun ξ => monomialCharacterMean k α N (ξ : E)
  have hA : 0 < A := normalizedLatticeGaussian_pos Λ ht 0
  have hw : Summable w := by
    simpa only [w, zero_sub, norm_neg, div_eq_mul_inv] using
      lattice_gaussian_summable (euclideanDualLattice Λ) (inv_pos.mpr ht) 0
  have hwA : (∑' ξ, w ξ) = A := by
    rw [show A = latticeGaussianMass (euclideanDualLattice Λ) t⁻¹ 0 from
      normalizedLatticeGaussian_zero_eq_dual Λ ht]
    simp only [w, latticeGaussianMass, zero_sub, norm_neg, div_eq_mul_inv]
  have htailsum : (∑' ξ : euclideanDualLattice Λ, if ‖(ξ : E)‖ ≤ R then 0 else w ξ) ≤ (1 / 4 : ℝ) := by
    have h := latticeGaussianTail_bound (euclideanDualLattice Λ) (inv_pos.mpr ht) hR
    rw [← normalizedLatticeGaussian_zero_eq_dual Λ ht] at h
    have he : (∑' ξ : euclideanDualLattice Λ, if ‖(ξ : E)‖ ≤ R then 0 else w ξ) =
        latticeGaussianTail (euclideanDualLattice Λ) t⁻¹ R := by
      apply tsum_congr
      intro ξ
      simp only [w, ← not_lt, ite_not, div_eq_mul_inv]
    rw [he]
    exact h.trans (by simpa only [div_eq_mul_inv] using htail)
  have hδA : (8 * A)⁻¹ * A = (1 / 8 : ℝ) := by field_simp
  have hmean : (∑' ξ, (w ξ : ℂ) * c ξ).re = latticeGaussianMean Λ t k α N := by
    have h := congrArg Complex.re (latticeGaussianMean_fourier Λ ht k α N)
    simpa only [Complex.ofReal_re, w, c] using h.symm
  obtain ⟨ξ, hξ, hξR, hlarge⟩ := exists_large_allowed_coefficient w c
    (fun ξ => ‖(ξ : E)‖ ≤ R) (0 : euclideanDualLattice Λ)
    hw (fun ξ => (Real.exp_pos _).le) (by simp [w]) (by simp [c])
    (fun ξ => monomialCharacterMean_norm_le_one k α N ξ) (by positivity : 0 ≤ (8 * A)⁻¹)
    hwA.le htailsum (by rw [hmean, hδA]; linarith)
  refine ⟨ξ, ξ.property, ?_, hξR, hlarge⟩
  intro he
  exact hξ (Subtype.ext he)
end Erdos3
end
section
namespace Erdos3
noncomputable def schmidtRadiusFactor (d : ℕ) (A : ℝ) : ℝ :=
  4 * ((d : ℝ) + Real.log A + 1)
theorem schmidtRadiusFactor_pos (d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    0 < schmidtRadiusFactor d A := by
  have hlog := Real.log_nonneg hA
  unfold schmidtRadiusFactor
  positivity
theorem gaussian_tail_radius_bound (d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    Real.exp (-Real.pi * (schmidtRadiusFactor d A) ^ 2 / 2) * (2 : ℝ) ^ d * A ≤ 1 / 4 := by
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hlog := Real.log_nonneg hA
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have htwo : (2 : ℝ) ^ d ≤ Real.exp (d : ℝ) := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he d
    simpa only [← Real.exp_nat_mul, mul_one] using h
  have hexponent : -Real.pi * (schmidtRadiusFactor d A) ^ 2 / 2 + d + Real.log A ≤ -4 := by
    have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hsq := mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (schmidtRadiusFactor d A))
    unfold schmidtRadiusFactor at *
    nlinarith [sq_nonneg ((d : ℝ) + Real.log A)]
  have hsmall : Real.exp (-4 : ℝ) ≤ 1 / 4 := by
    rw [Real.exp_neg]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos 4)).mpr
    nlinarith [Real.add_one_le_exp (4 : ℝ)]
  calc
    _ ≤ Real.exp (-Real.pi * (schmidtRadiusFactor d A) ^ 2 / 2) * Real.exp (d : ℝ) * A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htwo (Real.exp_pos _).le) hApos.le
    _ = Real.exp (-Real.pi * (schmidtRadiusFactor d A) ^ 2 / 2 + d + Real.log A) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hApos]
    _ ≤ Real.exp (-4 : ℝ) := Real.exp_le_exp.mpr hexponent
    _ ≤ _ := hsmall
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem exists_logarithmically_short_dual_correlation (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {t : ℝ} (ht : 0 < t) (k : ℕ) (α : E) (N : ℕ)
    (hsmall : latticeGaussianMean Λ t k α N < 1 / 2) :
    ∃ ξ : E, ξ ∈ euclideanDualLattice Λ ∧ ξ ≠ 0 ∧
      ‖ξ‖ ≤ Real.sqrt t * schmidtRadiusFactor (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) ∧
      (8 * normalizedLatticeGaussian Λ t 0)⁻¹ < ‖monomialCharacterMean k α N ξ‖ := by
  have hA := normalizedLatticeGaussian_origin_ge_one Λ ht
  have hfactor := schmidtRadiusFactor_pos (Module.finrank ℝ E) hA
  apply exists_short_dual_correlation Λ ht (mul_nonneg (Real.sqrt_nonneg _) hfactor.le) k α N _ hsmall
  have h := gaussian_tail_radius_bound (Module.finrank ℝ E) hA
  have he : -Real.pi / t *
      (Real.sqrt t * schmidtRadiusFactor (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0)) ^ 2 / 2 =
      -Real.pi * (schmidtRadiusFactor (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0)) ^ 2 / 2 := by
    rw [mul_pow, Real.sq_sqrt ht.le]
    field_simp
  rwa [he]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]
noncomputable def partitionCell (cell : Ω → ι) (i : ι) : Finset Ω := by
  classical
  exact Finset.univ.filter (fun x => cell x = i)
omit [Fintype ι] in
theorem mem_partitionCell (cell : Ω → ι) (i : ι) (x : Ω) :
    x ∈ partitionCell cell i ↔ cell x = i := by
  classical
  simp [partitionCell]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
def truncatedProgressionLength (N a q H : ℕ) : ℕ :=
  if a < N then min H ((N - 1 - a) / q + 1) else 0
theorem lt_truncatedProgressionLength_iff {N a q H j : ℕ} (hq : 0 < q) :
    j < truncatedProgressionLength N a q H ↔ j < H ∧ a + q * j < N := by
  by_cases ha : a < N
  · simp only [truncatedProgressionLength, ite_eq_left ha, lt_min_iff]
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hq, Nat.mul_comm j q]
    omega
  · simp only [truncatedProgressionLength, ite_eq_right ha, Nat.not_lt_zero, false_iff,
      not_and]
    omega
def progressionBlockLabel {N : ℕ} (q H : ℕ) (hq : 0 < q) (n : Fin N) :
    Fin q × Fin (N / q / H + 1) :=
  (⟨n.val % q, Nat.mod_lt _ hq⟩,
    ⟨n.val / q / H, Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.div_le_div_right (Nat.le_of_lt n.isLt)))⟩)
def progressionBlockStart {N q H : ℕ} (i : Fin q × Fin (N / q / H + 1)) : ℕ :=
  i.1.val + q * (H * i.2.val)
theorem progressionBlock_reconstruct {N q H : ℕ} (hq : 0 < q) (n : Fin N) :
    progressionBlockStart (progressionBlockLabel q H hq n) + q * (n.val / q % H) =
      n.val := by
  dsimp [progressionBlockStart, progressionBlockLabel]
  calc
    _ = n.val % q + q * (n.val / q % H + H * (n.val / q / H)) := by ring
    _ = n.val := by rw [Nat.mod_add_div, Nat.mod_add_div]
theorem progressionBlockLabel_of_point {N q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (i : Fin q × Fin (N / q / H + 1)) {j : ℕ} (hj : j < H)
    (hpoint : progressionBlockStart i + q * j < N) :
    progressionBlockLabel q H hq ⟨progressionBlockStart i + q * j, hpoint⟩ = i := by
  apply Prod.ext <;> apply Fin.ext
  · simp [progressionBlockLabel, progressionBlockStart, Nat.add_mod,
      Nat.mod_eq_of_lt i.1.isLt]
  · change (i.1.val + q * (H * i.2.val) + q * j) / q / H = i.2.val
    rw [show i.1.val + q * (H * i.2.val) + q * j =
      i.1.val + q * (H * i.2.val + j) by ring]
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt i.1.isLt, zero_add]
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hH, Nat.div_eq_of_lt hj, zero_add]
theorem progressionBlockLabel_eq_iff {N q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (i : Fin q × Fin (N / q / H + 1)) (n : Fin N) :
    progressionBlockLabel q H hq n = i ↔
      ∃ j < truncatedProgressionLength N (progressionBlockStart i) q H,
        n.val = progressionBlockStart i + q * j := by
  constructor
  · intro hi
    have heq := progressionBlock_reconstruct (H := H) hq n
    rw [hi] at heq
    exact ⟨n.val / q % H,
      (lt_truncatedProgressionLength_iff hq).mpr
        ⟨Nat.mod_lt _ hH, lt_of_eq_of_lt heq n.isLt⟩,
      heq.symm⟩
  · rintro ⟨j, hj, hn⟩
    have hj' := (lt_truncatedProgressionLength_iff hq).mp hj
    have heq := progressionBlockLabel_of_point hq hH i hj'.1 hj'.2
    have hfin : n = ⟨progressionBlockStart i + q * j, hj'.2⟩ := Fin.ext hn
    rwa [← hfin] at heq
noncomputable def progressionBlockEquiv {N q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (i : Fin q × Fin (N / q / H + 1)) :
    Fin (truncatedProgressionLength N (progressionBlockStart i) q H) ≃
      ↥(partitionCell (progressionBlockLabel q H hq) i) := by
  let point (j : Fin (truncatedProgressionLength N (progressionBlockStart i) q H)) :
      ↥(partitionCell (progressionBlockLabel q H hq) i) :=
    ⟨⟨progressionBlockStart i + q * j.val,
        ((lt_truncatedProgressionLength_iff hq).mp j.isLt).2⟩,
      (mem_partitionCell _ _ _).mpr
        (progressionBlockLabel_of_point hq hH i
          ((lt_truncatedProgressionLength_iff hq).mp j.isLt).1 _)⟩
  apply Equiv.ofBijective point
  constructor
  · intro j k hjk
    apply Fin.ext
    have heq : progressionBlockStart i + q * j.val =
        progressionBlockStart i + q * k.val := congrArg (fun n => n.val.val) hjk
    exact mul_left_cancel₀ hq.ne' (Nat.add_left_cancel heq)
  · intro n
    obtain ⟨j, hj, hn⟩ := (progressionBlockLabel_eq_iff hq hH i n.val).mp
      ((mem_partitionCell _ _ _).mp n.property)
    exact ⟨⟨j, hj⟩, Subtype.ext (Fin.ext hn.symm)⟩
theorem progressionBlock_label_count (N q H : ℕ) :
    Fintype.card (Fin q × Fin (N / q / H + 1)) ≤ N / H + q := by
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_add, Nat.mul_one]
  apply Nat.add_le_add_right
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm q H, ← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _
theorem progressionBlock_label_count_mul (N q H : ℕ) :
    Fintype.card (Fin q × Fin (N / q / H + 1)) * H ≤ N + q * H := by
  calc
    _ ≤ (N / H + q) * H := Nat.mul_le_mul_right H (progressionBlock_label_count N q H)
    _ = N / H * H + q * H := Nat.add_mul _ _ _
    _ ≤ N + q * H := Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
theorem progressionBlock_label_count_mul_le_twice {N q H : ℕ} (hfit : q * H ≤ N) :
    Fintype.card (Fin q × Fin (N / q / H + 1)) * H ≤ 2 * N := by
  have h := progressionBlock_label_count_mul N q H
  omega
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
structure FiniteProgressionPartition (N : ℕ) where
  Label : Type
  labelFintype : Fintype Label
  start : Label → ℕ
  step : Label → ℕ
  length : Label → ℕ
  step_pos : ∀ i, 0 < step i
  equiv : (Σ i : Label, Fin (length i)) ≃ Fin N
  equiv_val : ∀ i (j : Fin (length i)), (equiv ⟨i, j⟩).val = start i + step i * j.val
instance {N : ℕ} (P : FiniteProgressionPartition N) : Fintype P.Label := P.labelFintype
namespace FiniteProgressionPartition
variable {N : ℕ} (P : FiniteProgressionPartition N)
def point (i : P.Label) (j : Fin (P.length i)) : Fin N := P.equiv ⟨i, j⟩
@[simp] theorem point_val (i : P.Label) (j : Fin (P.length i)) :
    (P.point i j).val = P.start i + P.step i * j.val := P.equiv_val i j
theorem point_lt (i : P.Label) {j : ℕ} (hj : j < P.length i) :
    P.start i + P.step i * j < N := by
  simpa only [P.point_val] using (P.point i ⟨j, hj⟩).isLt
def cell (n : Fin N) : P.Label := (P.equiv.symm n).1
def offset (n : Fin N) : Fin (P.length (P.cell n)) := (P.equiv.symm n).2
@[simp] theorem cell_point (i : P.Label) (j : Fin (P.length i)) :
    P.cell (P.point i j) = i := by simp [cell, point]
@[simp] theorem point_cell_offset (n : Fin N) : P.point (P.cell n) (P.offset n) = n := by
  exact P.equiv.apply_symm_apply n
noncomputable def blocks (N q H : ℕ) (hq : 0 < q) (hH : 0 < H) :
    FiniteProgressionPartition N where
  Label := Fin q × Fin (N / q / H + 1)
  labelFintype := inferInstance
  start := progressionBlockStart
  step := fun _ => q
  length := fun i => truncatedProgressionLength N (progressionBlockStart i) q H
  step_pos := fun _ => hq
  equiv := (Equiv.sigmaCongrRight (fun i => (progressionBlockEquiv hq hH i).trans
    (Equiv.subtypeEquivRight (fun n => mem_partitionCell (progressionBlockLabel q H hq) i n)))).trans
    (Equiv.sigmaFiberEquiv (progressionBlockLabel q H hq))
  equiv_val := fun _ _ => rfl
end FiniteProgressionPartition
end Erdos3
end
section
namespace Erdos3
def mergedIntervalLength (N H k : ℕ) : ℕ :=
  if k + 1 = N / H then N - H * k else H
theorem mergedInterval_start_le {N H k : ℕ} (hk : k < N / H) : H * k ≤ N := by
  have hq : H * (N / H) ≤ N := by simpa only [mul_comm] using Nat.div_mul_le_self N H
  exact (Nat.mul_le_mul_left H hk.le).trans hq
theorem mergedInterval_point_lt {N H k j : ℕ} (hk : k < N / H)
    (hj : j < mergedIntervalLength N H k) : H * k + j < N := by
  by_cases hlast : k + 1 = N / H
  · have hstart := mergedInterval_start_le hk
    simp only [mergedIntervalLength, hlast, ite_true] at hj
    omega
  · have hjH : j < H := by simpa only [mergedIntervalLength, hlast, ite_false] using hj
    have hstep := Nat.mul_le_mul_left H (Nat.succ_le_of_lt hk)
    have hq : H * (N / H) ≤ N := by simpa only [mul_comm] using Nat.div_mul_le_self N H
    nlinarith
theorem mergedInterval_index_unique {N H k l j t : ℕ}
    (hk : k < N / H) (hl : l < N / H)
    (hj : j < mergedIntervalLength N H k) (ht : t < mergedIntervalLength N H l)
    (heq : H * k + j = H * l + t) : k = l := by
  rcases lt_trichotomy k l with hkl | hkl | hlk
  · have hlast : k + 1 ≠ N / H := by omega
    have hjH : j < H := by simpa only [mergedIntervalLength, hlast, ite_false] using hj
    have hstep := Nat.mul_le_mul_left H (Nat.succ_le_of_lt hkl)
    nlinarith
  · exact hkl
  · have hlast : l + 1 ≠ N / H := by omega
    have htH : t < H := by simpa only [mergedIntervalLength, hlast, ite_false] using ht
    have hstep := Nat.mul_le_mul_left H (Nat.succ_le_of_lt hlk)
    nlinarith
theorem exists_mergedInterval_coordinate {N H y : ℕ} (hH : 0 < H) (hHN : H ≤ N) (hy : y < N) :
    ∃ k < N / H, ∃ j < mergedIntervalLength N H k, H * k + j = y := by
  have hq : 0 < N / H := Nat.div_pos hHN hH
  let k := min (y / H) (N / H - 1)
  have hkleft : k ≤ y / H := Nat.min_le_left _ _
  have hkright : k ≤ N / H - 1 := Nat.min_le_right _ _
  have hk : k < N / H := by omega
  have hdivy : H * (y / H) ≤ y := by simpa only [mul_comm] using Nat.div_mul_le_self y H
  have hstart : H * k ≤ y := (Nat.mul_le_mul_left H hkleft).trans hdivy
  have hj : y - H * k < mergedIntervalLength N H k := by
    by_cases hlast : k + 1 = N / H
    · simp only [mergedIntervalLength, hlast, ite_true]
      omega
    · have hkeq : k = y / H := by
        by_cases hle : y / H ≤ N / H - 1
        · exact min_eq_left hle
        · have heq : k = N / H - 1 := min_eq_right (le_of_not_ge hle)
          omega
      have hdiv := Nat.mod_add_div y H
      have hrem := Nat.mod_lt y hH
      rw [← hkeq] at hdiv
      simp only [mergedIntervalLength, hlast, ite_false]
      omega
  exact ⟨k, hk, y - H * k, hj, by omega⟩
end Erdos3
end
section
namespace Erdos3
theorem truncatedProgressionLength_le (N a q H : ℕ) :
    truncatedProgressionLength N a q H ≤ H := by
  unfold truncatedProgressionLength
  split_ifs
  · exact min_le_left _ _
  · exact Nat.zero_le _
namespace FiniteProgressionPartition
variable {N : ℕ} (P : FiniteProgressionPartition N)
noncomputable def restrict (M : ℕ) (hMN : M ≤ N) : FiniteProgressionPartition M := by
  let len (i : P.Label) := truncatedProgressionLength M (P.start i) (P.step i) (P.length i)
  have hlen (i : P.Label) : len i ≤ P.length i := truncatedProgressionLength_le _ _ _ _
  let emb : (Σ i : P.Label, Fin (len i)) → Σ i : P.Label, Fin (P.length i) :=
    Sigma.map id (fun i j => ⟨j.val, j.isLt.trans_le (hlen i)⟩)
  have hemb : Function.Injective emb := by
    apply Function.injective_id.sigma_map
    intro i x y h
    apply Fin.ext
    exact congrArg (fun z : Fin (P.length i) => z.val) h
  let f (x : Σ i : P.Label, Fin (len i)) : Fin M :=
    ⟨P.start x.1 + P.step x.1 * x.2.val,
      ((lt_truncatedProgressionLength_iff (P.step_pos x.1)).mp x.2.isLt).2⟩
  have hrel (x : Σ i : P.Label, Fin (len i)) : (P.equiv (emb x)).val = (f x).val :=
    P.equiv_val x.1 _
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply hemb
      apply P.equiv.injective
      apply Fin.ext
      rw [hrel, hrel, h]
    · intro n
      let y := P.equiv.symm ⟨n.val, n.isLt.trans_le hMN⟩
      have hy : P.start y.1 + P.step y.1 * y.2.val = n.val := by
        rw [← P.equiv_val]
        exact congrArg Fin.val (P.equiv.apply_symm_apply _)
      have hj : y.2.val < len y.1 :=
        (lt_truncatedProgressionLength_iff (P.step_pos y.1)).mpr ⟨y.2.isLt, by rw [hy]; exact n.isLt⟩
      exact ⟨⟨y.1, ⟨y.2.val, hj⟩⟩, Fin.ext hy⟩
  exact {
    Label := P.Label
    labelFintype := P.labelFintype
    start := P.start
    step := P.step
    length := len
    step_pos := P.step_pos
    equiv := Equiv.ofBijective f hf
    equiv_val := fun _ _ => rfl }
theorem restrict_length_le (M : ℕ) (hMN : M ≤ N) (i : P.Label) :
    (P.restrict M hMN).length i ≤ P.length i := truncatedProgressionLength_le _ _ _ _
@[simp] theorem restrict_start (M : ℕ) (hMN : M ≤ N) (i : P.Label) :
    (P.restrict M hMN).start i = P.start i := rfl
@[simp] theorem restrict_step (M : ℕ) (hMN : M ≤ N) (i : P.Label) :
    (P.restrict M hMN).step i = P.step i := rfl
@[simp] theorem restrict_card (M : ℕ) (hMN : M ≤ N) :
    Fintype.card (P.restrict M hMN).Label = Fintype.card P.Label := rfl
end FiniteProgressionPartition
end Erdos3
end
section
namespace Erdos3.FiniteProgressionPartition
noncomputable def mergedIntervals (N H : ℕ) (hH : 0 < H) (hHN : H ≤ N) :
    FiniteProgressionPartition N := by
  let len : Fin (N / H) → ℕ := fun k => mergedIntervalLength N H k.val
  let f : (Σ k : Fin (N / H), Fin (len k)) → Fin N := fun x =>
    ⟨H * x.1.val + x.2.val, mergedInterval_point_lt x.1.isLt x.2.isLt⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨k, j⟩ ⟨l, t⟩ heq
      have he : H * k.val + j.val = H * l.val + t.val := congrArg Fin.val heq
      have hkl : k = l := Fin.ext (mergedInterval_index_unique k.isLt l.isLt j.isLt t.isLt he)
      cases hkl
      have hjt : j = t := Fin.ext (Nat.add_left_cancel he)
      cases hjt
      rfl
    · intro y
      obtain ⟨k, hk, j, hj, heq⟩ := exists_mergedInterval_coordinate hH hHN y.isLt
      exact ⟨⟨⟨k, hk⟩, ⟨j, hj⟩⟩, Fin.ext heq⟩
  exact {
    Label := Fin (N / H)
    labelFintype := inferInstance
    start := fun k => H * k.val
    step := fun _ => 1
    length := len
    step_pos := fun _ => Nat.zero_lt_one
    equiv := Equiv.ofBijective f hf
    equiv_val := fun _ _ => by simp only [Equiv.ofBijective_apply, f, one_mul] }
@[simp] theorem mergedIntervals_start (N H : ℕ) (hH : 0 < H) (hHN : H ≤ N)
    (k : (mergedIntervals N H hH hHN).Label) :
    (mergedIntervals N H hH hHN).start k = H * k.val := rfl
@[simp] theorem mergedIntervals_step (N H : ℕ) (hH : 0 < H) (hHN : H ≤ N)
    (k : (mergedIntervals N H hH hHN).Label) :
    (mergedIntervals N H hH hHN).step k = 1 := rfl
@[simp] theorem mergedIntervals_card (N H : ℕ) (hH : 0 < H) (hHN : H ≤ N) :
    Fintype.card (mergedIntervals N H hH hHN).Label = N / H := Fintype.card_fin _
end Erdos3.FiniteProgressionPartition
end
section
namespace Erdos3.FiniteProgressionPartition
variable {N : ℕ} (P : FiniteProgressionPartition N)
noncomputable def bind (Q : ∀ i : P.Label, FiniteProgressionPartition (P.length i)) :
    FiniteProgressionPartition N where
  Label := Σ i : P.Label, (Q i).Label
  labelFintype := inferInstance
  start := fun x => P.start x.1 + P.step x.1 * (Q x.1).start x.2
  step := fun x => P.step x.1 * (Q x.1).step x.2
  length := fun x => (Q x.1).length x.2
  step_pos := fun x => Nat.mul_pos (P.step_pos x.1) ((Q x.1).step_pos x.2)
  equiv := (Equiv.sigmaAssoc (fun i j => Fin ((Q i).length j))).trans
    ((Equiv.sigmaCongrRight (fun i => (Q i).equiv)).trans P.equiv)
  equiv_val := by
    intro x j
    change (P.equiv ⟨x.1, (Q x.1).equiv ⟨x.2, j⟩⟩).val = _
    rw [P.equiv_val, (Q x.1).equiv_val]
    ring
@[simp] theorem bind_start (Q : ∀ i : P.Label, FiniteProgressionPartition (P.length i))
    (i : P.Label) (j : (Q i).Label) :
    (P.bind Q).start ⟨i, j⟩ = P.start i + P.step i * (Q i).start j := rfl
@[simp] theorem bind_step (Q : ∀ i : P.Label, FiniteProgressionPartition (P.length i))
    (i : P.Label) (j : (Q i).Label) :
    (P.bind Q).step ⟨i, j⟩ = P.step i * (Q i).step j := rfl
@[simp] theorem bind_length (Q : ∀ i : P.Label, FiniteProgressionPartition (P.length i))
    (i : P.Label) (j : (Q i).Label) : (P.bind Q).length ⟨i, j⟩ = (Q i).length j := rfl
theorem bind_card (Q : ∀ i : P.Label, FiniteProgressionPartition (P.length i)) :
    Fintype.card (P.bind Q).Label = ∑ i : P.Label, Fintype.card (Q i).Label := Fintype.card_sigma
theorem bind_card_mul_le (Q : ∀ i : P.Label, FiniteProgressionPartition (P.length i))
    (H B : ℕ) (hQ : ∀ i, Fintype.card (Q i).Label * H ≤ B) :
    Fintype.card (P.bind Q).Label * H ≤ Fintype.card P.Label * B := by
  classical
  rw [P.bind_card, Finset.sum_mul]
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset P.Label)) => hQ i)
end Erdos3.FiniteProgressionPartition
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
theorem sum_integerInterval_eq_range {M : Type*} [AddCommMonoid M]
    (f : ℤ → M) (u v : ℤ) :
    (∑ x ∈ Finset.Ico u v, f x) =
      ∑ n ∈ Finset.range (v - u).toNat, f (u + (n : ℤ)) := by
  symm
  apply Finset.sum_bij (fun (n : ℕ) _ => u + (n : ℤ))
  · intro n hn
    simp only [Finset.mem_range] at hn
    simp only [Finset.mem_Ico]
    omega
  · intro n hn m hm heq
    omega
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    refine ⟨(x - u).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro n hn
    rfl
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
structure FiniteProbabilityWeights (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1
namespace FiniteProbabilityWeights
variable {Ω : Type*} [Fintype Ω] (p : FiniteProbabilityWeights Ω)
end FiniteProbabilityWeights
end Erdos3
end
section
namespace Erdos3
open MeasureTheory
open scoped BigOperators
variable {C Ω : Type*} [MeasurableSpace C] [Fintype Ω]
variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
variable (law : C → FiniteProbabilityWeights Ω)
end Erdos3
end
section
namespace Erdos3
open MeasureTheory
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open MeasureTheory
end Erdos3
end
section
namespace Erdos3.FiniteProbabilityWeights
open scoped Classical BigOperators NNReal
end Erdos3.FiniteProbabilityWeights
end
end OAI
end
section
namespace OAI
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H] [Fintype H]
def multiplicativeDerivative (f : H → ℂ) (h : H) : H → ℂ :=
  fun x ↦ f x * star (f (x + h))
end Erdos3
end
section
open scoped BigOperators
namespace Erdos3
def conjugationPower : ℕ → (ℂ →+* ℂ)
  | 0 => RingHom.id ℂ
  | n + 1 => (starRingEnd ℂ).comp (conjugationPower n)
variable {H : Type*} [AddCommGroup H]
def cubeProduct (f : H → ℂ) (hs : List H) (x : H) : ℂ :=
  (hs.sublists'.map fun ks ↦ conjugationPower ks.length (f (x + ks.sum))).prod
@[simp] theorem cubeProduct_nil (f : H → ℂ) (x : H) : cubeProduct f [] x = f x := by
  simp [cubeProduct, conjugationPower]
variable [Fintype H]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3.FiniteProbabilityWeights
open scoped BigOperators
variable {Ω H : Type*} [Fintype Ω] (p : FiniteProbabilityWeights Ω)
variable [Fintype H]
end Erdos3.FiniteProbabilityWeights
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H] [Fintype H]
def crossDerivative (f g : H → ℂ) (h : H) : H → ℂ :=
  fun x ↦ f x * star (g (x + h))
omit [Fintype H] in
@[simp] theorem crossDerivative_self (f : H → ℂ) (h : H) :
    crossDerivative f f h = multiplicativeDerivative f h := rfl
theorem mul_star_re_eq_norm_sq (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  change (z * (starRingEnd ℂ) z).re = ‖z‖ ^ 2
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
end Erdos3
end
section
namespace Erdos3.FiniteProbabilityWeights
open scoped BigOperators
variable {J : Type*} [Fintype J] [DecidableEq J] {Ω : J → Type*} [∀ j, Fintype (Ω j)]
noncomputable def pi (p : ∀ j, FiniteProbabilityWeights (Ω j)) :
    FiniteProbabilityWeights (∀ j, Ω j) := by
  classical
  exact {
    weight := fun x => ∏ j, (p j).weight (x j)
    nonneg := fun x => Finset.prod_nonneg (fun j _ => (p j).nonneg (x j))
    total := by
      calc
        _ = ∏ j, ∑ x, (p j).weight x := (Fintype.prod_sum _).symm
        _ = ∏ _j : J, (1 : ℝ) := Finset.prod_congr rfl (fun j _ => (p j).total)
        _ = 1 := by simp }
end Erdos3.FiniteProbabilityWeights
end
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H] [Fintype H]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
theorem finite_support_shift_sum {V : Type*} [AddCommMonoid V]
    (Q T : Finset G) (f : G → V) (s : G)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ x ∈ Q, x + s ∈ T) :
    (∑ x ∈ T, f (x - s)) = ∑ x ∈ Q, f x := by
  have hsub : Q.image (fun x => x + s) ⊆ T := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hcover y hy
  calc
    _ = ∑ x ∈ Q.image (fun x => x + s), f (x - s) := by
      symm
      apply Finset.sum_subset hsub
      intro x _ hx
      apply hsupport
      intro hq
      exact hx (Finset.mem_image.mpr ⟨x - s, hq, sub_add_cancel x s⟩)
    _ = ∑ x ∈ Q, f x := by
      rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
      simp
noncomputable def shiftCorrelation (Q : Finset G) (f : G → ℂ) (h : G) : ℂ :=
  ∑ x ∈ Q, f x * star (f (x + h))
theorem finite_support_shift_pair (Q T : Finset G) (f : G → ℂ) (s t : G)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ x ∈ Q, x + s ∈ T) :
    (∑ x ∈ T, f (x - s) * star (f (x - t))) = shiftCorrelation Q f (s - t) := by
  have hid (x : G) : x - s + (s - t) = x - t := by abel
  simpa only [shiftCorrelation, hid] using finite_support_shift_sum Q T
    (fun x => f x * star (f (x + (s - t)))) s
    (fun x hx => by rw [hsupport x hx, zero_mul]) hcover
theorem norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ x ∈ S, f x‖ ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, ‖f x‖ ^ 2 := by
  have hnorm := norm_sum_le S f
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun x => ‖f x‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by simpa only [mul_comm] using hcs)
theorem finite_shift_energy (Q T S : Finset G) (f : G → ℂ)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T) :
    (∑ x ∈ T, ‖∑ s ∈ S, f (x - s)‖ ^ 2) =
      ∑ s ∈ S, ∑ t ∈ S, (shiftCorrelation Q f (s - t)).re := by
  have heq : (∑ x ∈ T, (∑ s ∈ S, f (x - s)) * star (∑ t ∈ S, f (x - t))) =
      ∑ s ∈ S, ∑ t ∈ S, shiftCorrelation Q f (s - t) := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    exact finite_support_shift_pair Q T f t s hsupport (hcover t ht)
  simpa only [Complex.re_sum, mul_star_re_eq_norm_sq] using congrArg Complex.re heq
theorem finite_shift_cauchy (Q T S : Finset G) (f : G → ℂ)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T) :
    (S.card : ℝ) ^ 2 * ‖∑ x ∈ Q, f x‖ ^ 2 ≤
      (T.card : ℝ) * ∑ s ∈ S, ∑ t ∈ S, (shiftCorrelation Q f (s - t)).re := by
  have hsum : (∑ x ∈ T, ∑ s ∈ S, f (x - s)) = (S.card : ℂ) * ∑ x ∈ Q, f x := by
    rw [Finset.sum_comm]
    have hshift : ∀ s ∈ S, (∑ x ∈ T, f (x - s)) = ∑ x ∈ Q, f x :=
      fun s hs => finite_support_shift_sum Q T f s hsupport (hcover s hs)
    rw [Finset.sum_congr rfl hshift]
    simp
  have hcs := norm_sum_sq_le_card_mul_sum_norm_sq T (fun x => ∑ s ∈ S, f (x - s))
  rw [hsum, norm_mul, Complex.norm_natCast, mul_pow,
    finite_shift_energy Q T S f hsupport hcover] at hcs
  exact hcs
theorem finite_shift_cauchy_norm (Q T S : Finset G) (f : G → ℂ)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T) :
    (S.card : ℝ) ^ 2 * ‖∑ x ∈ Q, f x‖ ^ 2 ≤
      (T.card : ℝ) * ∑ s ∈ S, ∑ t ∈ S, ‖shiftCorrelation Q f (s - t)‖ := by
  apply (finite_shift_cauchy Q T S f hsupport hcover).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro s _
  exact Finset.sum_le_sum (fun t _ => Complex.re_le_norm _)
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
theorem shiftCorrelation_norm_le (Q : Finset G) (f : G → ℂ)
    (hsupport : ∀ x, x ∉ Q → f x = 0) (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) (h : G) :
    ‖shiftCorrelation Q f h‖ ≤ Q.card := by
  have hall (x : G) : ‖f x‖ ≤ 1 := by
    by_cases hx : x ∈ Q
    · exact hf x hx
    · simp only [hsupport x hx, norm_zero, zero_le_one]
  unfold shiftCorrelation
  calc
    _ ≤ ∑ x ∈ Q, ‖f x * star (f (x + h))‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ Q, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [norm_mul, norm_star]
      exact (mul_le_mul (hf x hx) (hall (x + h)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (Q.card : ℝ) := by simp
theorem many_large_shift_pairs (Q T S : Finset G) (f : G → ℂ)
    (hQ : Q.Nonempty) (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T)
    (hT : T.card ≤ 2 * Q.card)
    {δ : ℝ} (hδ : 0 < δ) (hshift : 8 ≤ δ ^ 2 * S.card)
    (hscore : δ * Q.card ≤ ‖∑ x ∈ Q, f x‖) :
    δ ^ 2 * (S.card : ℝ) ^ 2 / 8 ≤
      (((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧
        δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f (p.1 - p.2)‖)).card : ℝ) := by
  let good := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧
    δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f (p.1 - p.2)‖)
  have hN : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have hS : S.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hshift
    norm_num at hshift
  have hH : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTR : (T.card : ℝ) ≤ 2 * Q.card := by exact_mod_cast hT
  have hterm (p : G × G) : ‖shiftCorrelation Q f (p.1 - p.2)‖ ≤
      δ ^ 2 * Q.card / 8 +
        (if p.1 ≠ p.2 ∧ δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f (p.1 - p.2)‖
          then (Q.card : ℝ) else 0) +
        (if p.1 = p.2 then (Q.card : ℝ) else 0) := by
    have hbound := shiftCorrelation_norm_le Q f hsupport hf (p.1 - p.2)
    have hnonneg : 0 ≤ δ ^ 2 * Q.card / 8 := by positivity
    by_cases heq : p.1 = p.2
    · simp only [heq, ne_eq, not_true_eq_false, false_and, ite_false, ite_true]
      rw [heq] at hbound
      linarith
    · by_cases hlarge : δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f (p.1 - p.2)‖
      · simp only [heq, ne_eq, not_false_eq_true, hlarge, and_self, ite_true, ite_false]
        linarith
      · simp only [heq, ne_eq, not_false_eq_true, hlarge, and_false, ite_false]
        linarith
  have hgood : (∑ p ∈ S ×ˢ S,
      if p.1 ≠ p.2 ∧ δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f (p.1 - p.2)‖
        then (Q.card : ℝ) else 0) = good.card * (Q.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, good]
  have hdiag : (∑ p ∈ S ×ˢ S, if p.1 = p.2 then (Q.card : ℝ) else 0) =
      (S.card : ℝ) * Q.card := by
    rw [Finset.sum_product]
    simp only [Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl (fun s hs => by rw [ite_eq_left hs])]
    simp
  have hsum : (∑ s ∈ S, ∑ t ∈ S, ‖shiftCorrelation Q f (s - t)‖) ≤
      (S.card : ℝ) ^ 2 * (δ ^ 2 * Q.card / 8) + good.card * (Q.card : ℝ) + S.card * Q.card := by
    rw [← Finset.sum_product S S (fun p : G × G => ‖shiftCorrelation Q f (p.1 - p.2)‖)]
    apply (Finset.sum_le_sum (fun p (_ : p ∈ S ×ˢ S) => hterm p)).trans_eq
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hgood, hdiag]
    simp only [Finset.sum_const, Finset.card_product, Nat.cast_mul, nsmul_eq_mul]
    ring
  have hupper := (finite_shift_cauchy_norm Q T S f hsupport hcover).trans
    (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  have hupper' := hupper.trans (mul_le_mul_of_nonneg_right hTR
    (show 0 ≤ (S.card : ℝ) ^ 2 * (δ ^ 2 * Q.card / 8) + good.card * (Q.card : ℝ) +
      S.card * Q.card by positivity))
  have hlower := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hδ.le hN.le) hscore 2) (sq_nonneg (S.card : ℝ))
  have hcombined := hlower.trans hupper'
  have hshift' := mul_le_mul_of_nonneg_right hshift
    (mul_nonneg hH.le (sq_nonneg (Q.card : ℝ)))
  change δ ^ 2 * (S.card : ℝ) ^ 2 / 8 ≤ (good.card : ℝ)
  by_contra hnone
  have hsmall := mul_lt_mul_of_pos_right (lt_of_not_ge hnone) (sq_pos_of_pos hN)
  have hpos : 0 < (S.card : ℝ) * (Q.card : ℝ) ^ 2 := mul_pos hH (sq_pos_of_pos hN)
  nlinarith
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
theorem card_pairs_le_card_differences_mul (S : Finset G) (A : Finset (G × G))
    (hA : A ⊆ S ×ˢ S) :
    A.card ≤ (A.image (fun p => p.1 - p.2)).card * S.card := by
  let f (p : G × G) := (p.1 - p.2, p.2)
  have hf : Function.Injective f := by
    intro p q heq
    have hdiff := congrArg Prod.fst heq
    have hsecond := congrArg Prod.snd heq
    change p.1 - p.2 = q.1 - q.2 at hdiff
    change p.2 = q.2 at hsecond
    apply Prod.ext
    · rw [hsecond] at hdiff
      have := congrArg (fun x : G => x + q.2) hdiff
      simpa only [sub_add_cancel] using this
    · exact hsecond
  have hsub : A.image f ⊆ (A.image (fun p => p.1 - p.2)) ×ˢ S := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨q, hq, rfl⟩, (Finset.mem_product.mp (hA hq)).2⟩
  calc
    _ = (A.image f).card := (Finset.card_image_of_injective A hf).symm
    _ ≤ ((A.image (fun p => p.1 - p.2)) ×ˢ S).card := Finset.card_le_card hsub
    _ = _ := Finset.card_product _ _
theorem many_large_shift_differences (Q T S : Finset G) (f : G → ℂ)
    (hQ : Q.Nonempty) (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T)
    (hT : T.card ≤ 2 * Q.card)
    {δ : ℝ} (hδ : 0 < δ) (hshift : 8 ≤ δ ^ 2 * S.card)
    (hscore : δ * Q.card ≤ ‖∑ x ∈ Q, f x‖) :
    ∃ D : Finset G, δ ^ 2 * S.card / 8 ≤ (D.card : ℝ) ∧
      ∀ h ∈ D, h ≠ 0 ∧ (∃ s ∈ S, ∃ t ∈ S, h = s - t) ∧
        δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f h‖ := by
  let good := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧
    δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f (p.1 - p.2)‖)
  let D := good.image (fun p => p.1 - p.2)
  have hS : S.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hshift
    norm_num at hshift
  have hH : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hpairs : δ ^ 2 * (S.card : ℝ) ^ 2 / 8 ≤ (good.card : ℝ) :=
    many_large_shift_pairs Q T S f hQ hsupport hf hcover hT hδ hshift hscore
  have hcount : (good.card : ℝ) ≤ (D.card : ℝ) * S.card := by
    exact_mod_cast card_pairs_le_card_differences_mul S good (Finset.filter_subset _ _)
  refine ⟨D, ?_, ?_⟩
  · apply (mul_le_mul_iff_left₀ hH).mp
    calc
      _ = δ ^ 2 * (S.card : ℝ) ^ 2 / 8 := by ring
      _ ≤ (D.card : ℝ) * S.card := hpairs.trans hcount
  · intro h hh
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hpS, hpne, hpbound⟩ := Finset.mem_filter.mp hp
    obtain ⟨hps, hpt⟩ := Finset.mem_product.mp hpS
    exact ⟨sub_ne_zero.mpr hpne, ⟨p.1, hps, p.2, hpt, rfl⟩, hpbound⟩
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
theorem many_large_interval_shifts (f : ℤ → ℂ) {N H : ℕ}
    (hN : 0 < N) (hH : H ≤ N)
    (hsupport : ∀ x, x ∉ Finset.Ico (0 : ℤ) (N : ℤ) → f x = 0)
    (hf : ∀ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), ‖f x‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hshift : 8 ≤ δ ^ 2 * H)
    (hscore : δ * N ≤ ‖∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), f x‖) :
    ∃ D : Finset ℤ, δ ^ 2 * H / 8 ≤ (D.card : ℝ) ∧
      ∀ h ∈ D, h ≠ 0 ∧ |h| < (H : ℤ) ∧
        δ ^ 2 * N / 8 ≤ ‖shiftCorrelation (Finset.Ico (0 : ℤ) (N : ℤ)) f h‖ := by
  let Q := Finset.Ico (0 : ℤ) (N : ℤ)
  let S := Finset.Ico (0 : ℤ) (H : ℤ)
  let T := Finset.Ico (0 : ℤ) ((N + H : ℕ) : ℤ)
  have hQ : Q.Nonempty := Finset.nonempty_Ico.mpr (by exact_mod_cast hN)
  have hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T := by
    intro s hs x hx
    simp only [S, Q, T, Finset.mem_Ico, Nat.cast_add] at *
    omega
  have hT : T.card ≤ 2 * Q.card := by
    simp only [T, Q, Int.card_Ico, sub_zero, Int.toNat_natCast]
    omega
  obtain ⟨D, hD, hgood⟩ := many_large_shift_differences Q T S f hQ hsupport hf hcover hT
    hδ (by simpa only [S, Int.card_Ico, sub_zero, Int.toNat_natCast] using hshift)
    (by simpa only [Q, Int.card_Ico, sub_zero, Int.toNat_natCast] using hscore)
  refine ⟨D, ?_, ?_⟩
  · simpa only [S, Int.card_Ico, sub_zero, Int.toNat_natCast] using hD
  · intro h hh
    obtain ⟨hne, ⟨s, hs, t, ht, rfl⟩, hcorr⟩ := hgood h hh
    refine ⟨hne, ?_, ?_⟩
    · simp only [S, Finset.mem_Ico] at hs ht
      rw [abs_lt]
      omega
    · simpa only [Q, Int.card_Ico, sub_zero, Int.toNat_natCast] using hcorr
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
def weylNextBudget (k B K : ℕ) : ℕ :=
  2 * K + 32 * B ^ 2 + 128 * B ^ 2 * K +
    65536 * 2 ^ k * B ^ 4 * K ^ 3 +
    128 * (k + 1) * B ^ 2 * K ^ 2 + 98304 * 2 ^ k * B ^ 4 * K ^ 3
theorem weylNextBudget_bounds (k B K : ℕ) :
    2 * K ≤ weylNextBudget k B K ∧
    32 * B ^ 2 ≤ weylNextBudget k B K ∧
    128 * B ^ 2 * K ≤ weylNextBudget k B K ∧
    65536 * 2 ^ k * B ^ 4 * K ^ 3 ≤ weylNextBudget k B K ∧
    128 * (k + 1) * B ^ 2 * K ^ 2 ≤ weylNextBudget k B K ∧
    98304 * 2 ^ k * B ^ 4 * K ^ 3 ≤ weylNextBudget k B K := by
  unfold weylNextBudget
  omega
def weylBudget : ℕ → ℕ → ℕ
  | 0, B => B
  | j + 1, B => weylNextBudget (j + 1) B (weylBudget j (8 * B ^ 2))
theorem weylBudget_pos (j : ℕ) {B : ℕ} (hB : 0 < B) : 0 < weylBudget j B := by
  cases j with
  | zero => exact hB
  | succ j =>
    have hb : 0 < 32 * B ^ 2 := by positivity
    exact lt_of_lt_of_le hb (weylNextBudget_bounds _ _ _).2.1
end Erdos3
end
section
namespace Erdos3
open Polynomial
open scoped BigOperators
noncomputable def weylBudgetPolynomial : ℕ → Polynomial ℕ
  | 0 => X
  | j + 1 =>
    let R := (weylBudgetPolynomial j).comp (C 8 * X ^ 2)
    C 2 * R + C 32 * X ^ 2 + C 128 * X ^ 2 * R +
      C (65536 * 2 ^ (j + 1)) * X ^ 4 * R ^ 3 +
      C (128 * (j + 2)) * X ^ 2 * R ^ 2 + C (98304 * 2 ^ (j + 1)) * X ^ 4 * R ^ 3
theorem weylBudgetPolynomial_eval (j B : ℕ) :
    (weylBudgetPolynomial j).eval B = weylBudget j B := by
  induction j generalizing B with
  | zero => simp only [weylBudgetPolynomial, eval_X, weylBudget]
  | succ j ih =>
    simp only [weylBudgetPolynomial, eval_add, eval_mul, eval_pow, eval_C, eval_X,
      eval_comp, ih, weylBudget, weylNextBudget]
theorem natPolynomial_eval_le_one_mul_pow (P : Polynomial ℕ) {B : ℕ} (hB : 1 ≤ B) :
    P.eval B ≤ P.eval 1 * B ^ P.natDegree := by
  rw [eval_eq_sum_range, eval_eq_sum_range]
  simp only [one_pow, mul_one, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_left _ (pow_le_pow_right' hB (by simpa only [Finset.mem_range,
    Nat.lt_succ_iff] using hi))
theorem weylBudget_polynomial_bound (j : ℕ) :
    ∃ A d : ℕ, 0 < A ∧ 0 < d ∧ ∀ B : ℕ, 1 ≤ B → weylBudget j B ≤ A * B ^ d := by
  let P := weylBudgetPolynomial j
  refine ⟨P.eval 1, P.natDegree + 1, ?_, by omega, ?_⟩
  · change 0 < (weylBudgetPolynomial j).eval 1
    rw [weylBudgetPolynomial_eval]
    exact weylBudget_pos j (by decide)
  · intro B hB
    rw [← weylBudgetPolynomial_eval]
    exact (natPolynomial_eval_le_one_mul_pow P hB).trans
      (Nat.mul_le_mul_left _ (pow_le_pow_right' hB (by omega)))
end Erdos3
end
section
namespace Erdos3
def weylShiftDenom (B K : ℕ) : ℕ := 128 * B ^ 2 * K
noncomputable def weylShiftDensity (B K : ℕ) : ℝ := 1 / (32 * (B : ℝ) ^ 2 * K)
noncomputable def weylShiftError (k N K : ℕ) : ℝ := (2 : ℝ) ^ k * K / (N : ℝ) ^ k
theorem weylShiftDenom_pos {B K : ℕ} (hB : 0 < B) (hK : 0 < K) :
    0 < weylShiftDenom B K := by unfold weylShiftDenom; positivity
theorem weylShiftDensity_pos {B K : ℕ} (hB : 0 < B) (hK : 0 < K) :
    0 < weylShiftDensity B K := by unfold weylShiftDensity; positivity
theorem weylShiftDensity_le_one {B K : ℕ} (hB : 0 < B) (hK : 0 < K) :
    weylShiftDensity B K ≤ 1 := by
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  unfold weylShiftDensity
  apply (div_le_one (by positivity : 0 < 32 * (B : ℝ) ^ 2 * K)).mpr
  have hsq : (1 : ℝ) ≤ (B : ℝ) ^ 2 := one_le_pow₀ hBR
  nlinarith only [mul_le_mul hsq hKR (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg (B : ℝ))]
theorem weylShiftDensity_mul_denom {B K : ℕ} (hB : 0 < B) (hK : 0 < K) :
    weylShiftDensity B K * weylShiftDenom B K = 4 := by
  unfold weylShiftDensity weylShiftDenom
  push_cast
  have hb : (B : ℝ) ≠ 0 := by positivity
  have hk : (K : ℝ) ≠ 0 := by positivity
  field_simp
  ring
theorem weylShiftDensity_card_bound {N B K : ℕ} (hB : 0 < B) (hK : 0 < K)
    (hN : 2 ≤ N) :
    (K : ℝ) * (weylShiftDensity B K * N) ≤ (1 / (B : ℝ)) ^ 2 * (N / 2 : ℕ) / 8 := by
  have hb : (B : ℝ) ≠ 0 := by positivity
  have hk : (K : ℝ) ≠ 0 := by positivity
  have hn : (N : ℝ) ≤ 4 * (N / 2 : ℕ) := by exact_mod_cast (show N ≤ 4 * (N / 2) by omega)
  have hleft : (K : ℝ) * (weylShiftDensity B K * N) = (N : ℝ) / (32 * (B : ℝ) ^ 2) := by
    unfold weylShiftDensity
    field_simp
  have hright : (1 / (B : ℝ)) ^ 2 * (N / 2 : ℕ) / 8 =
      (4 * (N / 2 : ℕ) : ℝ) / (32 * (B : ℝ) ^ 2) := by field_simp; ring
  rw [hleft, hright]
  exact div_le_div_of_nonneg_right hn (by positivity)
theorem weylShiftError_small {k N B K : ℕ} (hk : 0 < k) (hB : 0 < B)
    (hK : 0 < K) (hN : 0 < N)
    (hlarge : 65536 * 2 ^ k * B ^ 4 * K ^ 3 ≤ N) :
    16 * ((weylShiftDenom B K : ℝ) * weylShiftError k N K) ≤ weylShiftDensity B K := by
  have hBR : (B : ℝ) ≠ 0 := by positivity
  have hKR : (K : ℝ) ≠ 0 := by positivity
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpower : (N : ℝ) ≤ (N : ℝ) ^ k := le_self_pow₀ hNR hk.ne'
  have hl : (65536 : ℝ) * 2 ^ k * (B : ℝ) ^ 4 * (K : ℝ) ^ 3 ≤ (N : ℝ) ^ k :=
    (by exact_mod_cast hlarge : (65536 : ℝ) * 2 ^ k * (B : ℝ) ^ 4 * (K : ℝ) ^ 3 ≤ N).trans hpower
  unfold weylShiftDensity
  apply (le_div_iff₀ (by positivity : 0 < 32 * (B : ℝ) ^ 2 * K)).mpr
  have hid : 16 * ((weylShiftDenom B K : ℝ) * weylShiftError k N K) *
      (32 * (B : ℝ) ^ 2 * K) =
      (65536 * (2 : ℝ) ^ k * (B : ℝ) ^ 4 * (K : ℝ) ^ 3) / (N : ℝ) ^ k := by
    unfold weylShiftDenom weylShiftError
    push_cast
    ring
  rw [hid]
  exact (div_le_one (by positivity : 0 < (N : ℝ) ^ k)).mpr hl
theorem weylShiftError_of_half_length {k N M K : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hhalf : N ≤ 2 * M) :
    (K : ℝ) / (M : ℝ) ^ k ≤ weylShiftError k N K := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : (N : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hhalf
  have hp := pow_le_pow_left₀ hNR.le hh k
  rw [mul_pow] at hp
  unfold weylShiftError
  apply (div_le_div_iff₀ (by positivity : 0 < (M : ℝ) ^ k) (by positivity : 0 < (N : ℝ) ^ k)).mpr
  have hm := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) K)
  nlinarith only [hm]
theorem weylShiftError_output (k N B K : ℕ) :
    24 * weylShiftDenom B K * weylShiftError k N K / (weylShiftDensity B K * N) =
      (98304 * (2 : ℝ) ^ k * (B : ℝ) ^ 4 * (K : ℝ) ^ 3) / (N : ℝ) ^ (k + 1) := by
  unfold weylShiftDenom weylShiftError weylShiftDensity
  push_cast
  rw [pow_succ]
  field_simp
  ring
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
open CircleFourier
theorem norm_linear_interval_sum (u v : ℤ) (a b : ℝ) :
    ‖∑ x ∈ Finset.Ico u v,
      character (((x : ℝ) * a + b : ℝ) : CircleFourier.Circle)‖ =
      ‖geometricCharacterSum (v - u).toNat (a : CircleFourier.Circle)‖ := by
  rw [sum_integerInterval_eq_range]
  have heq (n : ℕ) :
      character ((((u + (n : ℤ) : ℤ) : ℝ) * a + b : ℝ) : CircleFourier.Circle) =
        character (((u : ℝ) * a + b : ℝ) : CircleFourier.Circle) *
          character (n • (a : CircleFourier.Circle)) := by
    have hr : ((u + (n : ℤ) : ℤ) : ℝ) * a + b = (u : ℝ) * a + b + n • a := by
      simp only [Int.cast_add, Int.cast_natCast, nsmul_eq_mul]
      ring
    rw [hr, AddCircle.coe_add, AddCircle.coe_nsmul, character_add]
  simp_rw [heq]
  rw [← Finset.mul_sum, norm_mul, norm_character, one_mul]
  rfl
theorem linear_interval_inverse (u v : ℤ) (a b : ℝ) {S : ℝ} (hS : 0 < S)
    (hlarge : S ≤ ‖∑ x ∈ Finset.Ico u v,
      character (((x : ℝ) * a + b : ℝ) : CircleFourier.Circle)‖) :
    integerDistance (a : CircleFourier.Circle) ≤ 1 / (2 * S) := by
  rw [norm_linear_interval_sum] at hlarge
  have h := two_mul_integerDistance_mul_norm_geometricCharacterSum_le_one
    (v - u).toNat (a : CircleFourier.Circle)
  have hmul := mul_le_mul_of_nonneg_left hlarge
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (integerDistance_nonneg (a : CircleFourier.Circle)))
  apply (le_div_iff₀ (by positivity : 0 < 2 * S)).mpr
  nlinarith only [h, hmul]
theorem polynomial_linear_eval (P : Polynomial ℝ) (hP : P.natDegree ≤ 1) (x : ℝ) :
    P.eval x = x * P.coeff 1 + P.coeff 0 := by
  conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hP]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring
theorem linear_polynomial_interval_inverse (P : Polynomial ℝ) (hP : P.natDegree ≤ 1)
    (u v : ℤ) {S : ℝ} (hS : 0 < S)
    (hlarge : S ≤ ‖∑ x ∈ Finset.Ico u v,
      character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖) :
    integerDistance (P.coeff 1 : CircleFourier.Circle) ≤ 1 / (2 * S) := by
  simp_rw [polynomial_linear_eval P hP] at hlarge
  exact linear_interval_inverse u v (P.coeff 1) (P.coeff 0) hS hlarge
end Erdos3
end
section
namespace Erdos3
open Polynomial
open scoped NNReal
theorem affine_comp_top_coeff (P : Polynomial ℝ) {k : ℕ} (hP : P.natDegree ≤ k)
    (a q : ℝ) (hq : q ≠ 0) :
    (P.comp (C q * X + C a)).coeff k = P.coeff k * q ^ k := by
  have hdeg : (P.comp (C q * X + C a)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_linear hq, mul_one]
  by_cases heq : P.natDegree = k
  · have hc := coeff_comp_degree_mul_degree (p := P) (q := C q * X + C a)
      (by rw [natDegree_linear hq]; decide)
    rw [natDegree_linear hq, mul_one, leadingCoeff_linear hq, heq] at hc
    simpa only [Polynomial.leadingCoeff, heq] using hc
  · have hlt : P.natDegree < k := lt_of_le_of_ne hP heq
    rw [coeff_eq_zero_of_natDegree_lt (hdeg ▸ hlt),
      coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
noncomputable def affinePhaseRemainder (P : Polynomial ℝ) (k : ℕ) (a q : ℝ) :
    Polynomial ℝ := (P.comp (C q * X + C a)).erase k
theorem affinePhaseRemainder_degree (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree ≤ k + 1) (a q : ℝ) (hq : q ≠ 0) :
    (affinePhaseRemainder P (k + 1) a q).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases heq : n = k + 1
  · simp [affinePhaseRemainder, heq]
  · rw [affinePhaseRemainder, erase_ne _ heq]
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_comp, natDegree_linear hq, mul_one]
    omega
theorem affinePhaseRemainder_eval (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree ≤ k) (a q x : ℝ) (hq : q ≠ 0) :
    P.eval (a + q * x) = (affinePhaseRemainder P k a q).eval x +
      (P.coeff k * q ^ k) * x ^ k := by
  have heq := congrArg (fun Q : Polynomial ℝ => Q.eval x)
    (monomial_add_erase (P.comp (C q * X + C a)) k)
  rw [eval_add, eval_monomial, affine_comp_top_coeff P hP a q hq] at heq
  simpa only [affinePhaseRemainder, eval_comp, eval_add, eval_mul, eval_C, eval_X,
    add_comm (q * x) a, add_comm] using heq.symm
theorem affinePhaseRemainder_error (P : Polynomial ℝ) {k H : ℕ}
    (hP : P.natDegree ≤ k) (a q : ℝ) (hq : q ≠ 0) (m : ℤ) {τ : ℝ}
    (hτ : 0 ≤ τ) (happrox : |P.coeff k * q ^ k - m| ≤ τ)
    {j : ℕ} (hj : j < H) :
    |P.eval (a + q * j) -
      ((affinePhaseRemainder P k a q).eval (j : ℝ) + ((m * (j : ℤ) ^ k : ℤ) : ℝ))| ≤
      τ * (H : ℝ) ^ k := by
  have hjR : (j : ℝ) ≤ H := by exact_mod_cast hj.le
  calc
    _ = |(P.coeff k * q ^ k - m) * (j : ℝ) ^ k| := by
      rw [affinePhaseRemainder_eval P hP a q j hq]
      push_cast
      congr 1
      ring
    _ = |P.coeff k * q ^ k - m| * (j : ℝ) ^ k := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) k)]
    _ ≤ τ * (H : ℝ) ^ k :=
      mul_le_mul happrox (pow_le_pow_left₀ (Nat.cast_nonneg _) hjR k)
        (pow_nonneg (Nat.cast_nonneg _) _) hτ
end Erdos3
end
section
namespace Erdos3
open Polynomial
noncomputable def polynomialShiftDifference (P : Polynomial ℝ) (h : ℝ) : Polynomial ℝ :=
  P - P.comp (X + C h)
theorem polynomialShiftDifference_eval (P : Polynomial ℝ) (h x : ℝ) :
    (polynomialShiftDifference P h).eval x = P.eval x - P.eval (x + h) := by
  simp only [polynomialShiftDifference, eval_sub, eval_comp, eval_add, eval_X, eval_C]
theorem polynomialShiftDifference_degree (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree ≤ k + 1) (h : ℝ) :
    (polynomialShiftDifference P h).natDegree ≤ k := by
  have htop : (P.comp (X + C h)).coeff (k + 1) = P.coeff (k + 1) := by
    simpa only [C_1, one_mul, one_pow, mul_one] using
      affine_comp_top_coeff P hP h 1 one_ne_zero
  have hdeg : (P.comp (X + C h)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [polynomialShiftDifference, coeff_sub]
  by_cases heq : n = k + 1
  · rw [heq, htop, sub_self]
  · have hlt : P.natDegree < n := by omega
    rw [coeff_eq_zero_of_natDegree_lt hlt,
      coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hlt), sub_self]
theorem affine_shift_next_coeff (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree ≤ k + 1) (h : ℝ) :
    (P.comp (X + C h)).coeff k = P.coeff k + (k + 1 : ℝ) * h * P.coeff (k + 1) := by
  have hD : (hasseDeriv k P).natDegree ≤ 1 := by
    apply (natDegree_hasseDeriv_le P k).trans
    omega
  rw [← taylor_apply, taylor_coeff]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hD]
  simp only [eval_add, eval_mul, eval_C, eval_X, hasseDeriv_coeff, zero_add,
    Nat.choose_self, Nat.cast_one, one_mul]
  rw [Nat.add_comm 1 k, Nat.choose_succ_self_right]
  push_cast
  ring
theorem polynomialShiftDifference_top_coeff (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree ≤ k + 1) (h : ℝ) :
    (polynomialShiftDifference P h).coeff k = -(k + 1 : ℝ) * h * P.coeff (k + 1) := by
  rw [polynomialShiftDifference, coeff_sub, affine_shift_next_coeff P hP h]
  ring
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
open CircleFourier
noncomputable def intervalPolynomialPhase (N : ℕ) (P : Polynomial ℝ) (x : ℤ) : ℂ :=
  if x ∈ Finset.Ico (0 : ℤ) (N : ℤ) then character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle) else 0
theorem intervalPolynomialPhase_support (N : ℕ) (P : Polynomial ℝ) (x : ℤ)
    (hx : x ∉ Finset.Ico (0 : ℤ) (N : ℤ)) : intervalPolynomialPhase N P x = 0 := by
  simp only [intervalPolynomialPhase, ite_eq_right hx]
theorem intervalPolynomialPhase_norm_le (N : ℕ) (P : Polynomial ℝ) (x : ℤ) :
    ‖intervalPolynomialPhase N P x‖ ≤ 1 := by
  unfold intervalPolynomialPhase
  split_ifs <;> simp only [norm_character, norm_zero, le_refl, zero_le_one]
theorem intervalPolynomialPhase_sum (N : ℕ) (P : Polynomial ℝ) :
    (∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), intervalPolynomialPhase N P x) =
      ∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle) := by
  apply Finset.sum_congr rfl
  intro x hx
  simp only [intervalPolynomialPhase, ite_eq_left hx]
theorem integerInterval_overlap (N : ℕ) (h : ℤ) :
    (Finset.Ico (0 : ℤ) (N : ℤ)).filter (fun x => x + h ∈ Finset.Ico (0 : ℤ) (N : ℤ)) =
      Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico, max_le_iff, lt_min_iff]
  omega
theorem intervalPolynomialPhase_correlation (N : ℕ) (P : Polynomial ℝ) (h : ℤ) :
    shiftCorrelation (Finset.Ico (0 : ℤ) (N : ℤ)) (intervalPolynomialPhase N P) h =
      ∑ x ∈ Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h)),
        character (((polynomialShiftDifference P (h : ℝ)).eval (x : ℝ) : ℝ) : CircleFourier.Circle) := by
  rw [← integerInterval_overlap, Finset.sum_filter]
  unfold shiftCorrelation
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hxh : x + h ∈ Finset.Ico (0 : ℤ) (N : ℤ)
  · simp only [intervalPolynomialPhase, ite_eq_left hx, ite_eq_left hxh,
      polynomialShiftDifference_eval, Int.cast_add]
    rw [AddCircle.coe_sub, sub_eq_add_neg, character_add, character_neg]
  · simp only [intervalPolynomialPhase, ite_eq_left hx, ite_eq_right hxh,
      star_zero, mul_zero]
theorem integerInterval_overlap_card_lower (N H : ℕ) (h : ℤ)
    (hh : |h| < (H : ℤ)) :
    N - H ≤ (Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h))).card := by
  simp only [Int.card_Ico]
  have hbounds := abs_lt.mp hh
  omega
theorem many_polynomial_weyl_shifts (P : Polynomial ℝ) {k N H : ℕ}
    (hP : P.natDegree ≤ k + 1) (hN : 0 < N) (hH : H ≤ N)
    {δ : ℝ} (hδ : 0 < δ) (hshift : 8 ≤ δ ^ 2 * H)
    (hscore : δ * N ≤ ‖∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖) :
    ∃ D : Finset ℤ, δ ^ 2 * H / 8 ≤ (D.card : ℝ) ∧
      ∀ h ∈ D, h ≠ 0 ∧ |h| < (H : ℤ) ∧
        ∃ R : Polynomial ℝ, R.natDegree ≤ k ∧
          R.coeff k = -(k + 1 : ℝ) * (h : ℝ) * P.coeff (k + 1) ∧
          N - H ≤ (Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h))).card ∧
          δ ^ 2 * N / 8 ≤ ‖∑ x ∈ Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h)),
            character ((R.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖ := by
  obtain ⟨D, hD, hgood⟩ := many_large_interval_shifts (intervalPolynomialPhase N P)
    hN hH (intervalPolynomialPhase_support N P)
    (fun x _ => intervalPolynomialPhase_norm_le N P x) hδ hshift
    (by rwa [intervalPolynomialPhase_sum])
  refine ⟨D, hD, ?_⟩
  intro h hh
  obtain ⟨hne, hbound, hcorr⟩ := hgood h hh
  refine ⟨hne, hbound, polynomialShiftDifference P (h : ℝ),
    polynomialShiftDifference_degree P hP (h : ℝ),
    polynomialShiftDifference_top_coeff P hP (h : ℝ),
    integerInterval_overlap_card_lower N H h hbound, ?_⟩
  rwa [intervalPolynomialPhase_correlation] at hcorr
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
open Polynomial CircleFourier
theorem polynomial_translate_degree (P : Polynomial ℝ) (u : ℝ) :
    (P.comp (X + C u)).natDegree = P.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]
theorem polynomial_translate_top_coeff (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree ≤ k) (u : ℝ) :
    (P.comp (X + C u)).coeff k = P.coeff k := by
  simpa only [C_1, one_mul, one_pow, mul_one] using affine_comp_top_coeff P hP u 1 one_ne_zero
theorem polynomial_interval_sum_translate (P : Polynomial ℝ) (u v : ℤ) :
    (∑ x ∈ Finset.Ico u v, character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle)) =
      ∑ x ∈ Finset.Ico (0 : ℤ) ((v - u).toNat : ℤ),
        character (((P.comp (X + C (u : ℝ))).eval (x : ℝ) : ℝ) : CircleFourier.Circle) := by
  rw [sum_integerInterval_eq_range, sum_integerInterval_eq_range]
  simp only [sub_zero, Int.toNat_natCast, zero_add]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Int.cast_add, Int.cast_natCast, eval_comp, eval_add, eval_X, eval_C]
  rw [add_comm (n : ℝ) (u : ℝ)]
theorem integerInterval_overlap_card_le (N : ℕ) (h : ℤ) :
    (Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h))).card ≤ N := by
  rw [← integerInterval_overlap]
  have hh := Finset.card_filter_le (Finset.Ico (0 : ℤ) (N : ℤ))
    (fun x => x + h ∈ Finset.Ico (0 : ℤ) (N : ℤ))
  simpa only [Int.card_Ico, sub_zero, Int.toNat_natCast] using hh
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
open CircleFourier
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
open CircleFourier
noncomputable def polynomialExponentialSum (P : Polynomial ℝ) (N : ℕ) : ℂ :=
  ∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle)
def LeadingWeylBound (k B K : ℕ) : Prop :=
  ∀ (P : Polynomial ℝ), P.natDegree ≤ k → ∀ N : ℕ, 0 < N → K ≤ N →
    (N : ℝ) / B ≤ ‖polynomialExponentialSum P N‖ →
    ∃ q : ℕ, 0 < q ∧ q ≤ K ∧ ∃ p : ℤ,
      |(q : ℝ) * P.coeff k - p| ≤ (K : ℝ) / (N : ℝ) ^ k
theorem leadingWeylBound_one {B : ℕ} (hB : 1 ≤ B) : LeadingWeylBound 1 B B := by
  intro P hP N hN hBN hscore
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h := linear_polynomial_interval_inverse P hP 0 N (div_pos hNR hBR) hscore
  rw [integerDistance_coe] at h
  refine ⟨1, by decide, hB, round (P.coeff 1), ?_⟩
  simp only [Nat.cast_one, one_mul, pow_one]
  calc
    _ ≤ 1 / (2 * ((N : ℝ) / B)) := h
    _ = (B : ℝ) / (2 * N) := by field_simp
    _ ≤ (B : ℝ) / N := div_le_div_of_nonneg_left hBR.le hNR (by linarith)
theorem LeadingWeylBound.on_integer_interval {k B K : ℕ} (hbound : LeadingWeylBound k B K)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ k) (u v : ℤ)
    (hM : 0 < (v - u).toNat) (hKM : K ≤ (v - u).toNat)
    (hscore : ((v - u).toNat : ℝ) / B ≤
      ‖∑ x ∈ Finset.Ico u v, character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖) :
    ∃ q : ℕ, 0 < q ∧ q ≤ K ∧ ∃ p : ℤ,
      |(q : ℝ) * P.coeff k - p| ≤ (K : ℝ) / ((v - u).toNat : ℝ) ^ k := by
  rw [polynomial_interval_sum_translate] at hscore
  obtain ⟨q, hq, hqK, p, hp⟩ := hbound (P.comp (Polynomial.X + Polynomial.C (u : ℝ)))
    (by rwa [polynomial_translate_degree]) (v - u).toNat hM hKM hscore
  rw [polynomial_translate_top_coeff P hP] at hp
  exact ⟨q, hq, hqK, p, hp⟩
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
open CircleFourier
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
open CircleFourier
theorem LeadingWeylBound.step {k B K : ℕ} (hk : 0 < k) (hB : 2 ≤ B) (hK : 0 < K)
    (ih : LeadingWeylBound k (8 * B ^ 2) K) :
    LeadingWeylBound (k + 1) B (weylNextBudget k B K) := by
  classical
  intro P hP N hN hbudget hscore
  obtain ⟨hb₁, hb₂, hb₃, hb₄, hb₅, hb₆⟩ := weylNextBudget_bounds k B K
  have h₂K := hb₁.trans hbudget
  have h₃₂ := hb₂.trans hbudget
  have hQbound := hb₃.trans hbudget
  have hsmallbound := hb₄.trans hbudget
  have hBpos : 0 < B := by omega
  have hBsq : 0 < B ^ 2 := pow_pos hBpos 2
  have hN₂ : 2 ≤ N := by omega
  have hBR : (0 : ℝ) < B := Nat.cast_pos.mpr hBpos
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ : 0 < 1 / (B : ℝ) := one_div_pos.mpr hBR
  have hshift : 8 ≤ (1 / (B : ℝ)) ^ 2 * (N / 2 : ℕ) := by
    have hh : 8 * B ^ 2 ≤ N / 2 := by omega
    have hhR : (8 : ℝ) * (B : ℝ) ^ 2 ≤ (N / 2 : ℕ) := by exact_mod_cast hh
    calc
      8 ≤ (N / 2 : ℕ) / (B : ℝ) ^ 2 := (le_div_iff₀ (by positivity)).mpr hhR
      _ = (1 / (B : ℝ)) ^ 2 * (N / 2 : ℕ) := by field_simp
  have hscore' : (1 / (B : ℝ)) * N ≤ ‖polynomialExponentialSum P N‖ := by
    have hid : (1 / (B : ℝ)) * N = (N : ℝ) / B := by ring
    rwa [hid]
  obtain ⟨D, hDsize, hDgood⟩ := many_polynomial_weyl_shifts P hP hN (Nat.div_le_self N 2)
    hδ hshift hscore'
  let α : ℝ := -(k + 1 : ℝ) * P.coeff (k + 1)
  have hchoice : ∀ h : ℤ, ∃ (q : ℕ) (p : ℤ), (0 < q ∧ q ≤ K) ∧
      (h ∈ D → |(q : ℝ) * ((h : ℝ) * α) - p| ≤ weylShiftError k N K) := by
    intro h
    by_cases hh : h ∈ D
    · obtain ⟨hne, hshort, R, hR, hcoeff, hlength, hlarge⟩ := hDgood h hh
      let u := max 0 (-h)
      let v := min (N : ℤ) ((N : ℤ) - h)
      let M := (v - u).toNat
      have hML : N - N / 2 ≤ M := by
        simpa only [Int.card_Ico] using hlength
      have hKM : K ≤ M := by omega
      have hM : 0 < M := lt_of_lt_of_le hK hKM
      have hMN : M ≤ N := by
        simpa only [Int.card_Ico] using integerInterval_overlap_card_le N h
      have hMbias : (M : ℝ) / (8 * B ^ 2 : ℕ) ≤
          ‖∑ x ∈ Finset.Ico u v, character ((R.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖ := by
        calc
          _ ≤ (N : ℝ) / (8 * B ^ 2 : ℕ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hMN) (by positivity)
          _ = (1 / (B : ℝ)) ^ 2 * N / 8 := by push_cast; field_simp
          _ ≤ _ := hlarge
      obtain ⟨q, hq, hqK, p, hp⟩ := ih.on_integer_interval R hR u v hM hKM hMbias
      refine ⟨q, p, ⟨hq, hqK⟩, fun _ => ?_⟩
      have hid : R.coeff k = (h : ℝ) * α := by rw [hcoeff]; dsimp [α]; ring
      rw [hid] at hp
      exact hp.trans (weylShiftError_of_half_length hM hN (by omega))
    · exact ⟨1, 0, ⟨by decide, hK⟩, fun hd => (hh hd).elim⟩
  choose q p hq hp using hchoice
  have hsmall := weylShiftError_small hk hBpos hK hN hsmallbound
  have hρ := weylShiftDensity_pos hBpos hK
  have hρone := weylShiftDensity_le_one hBpos hK
  have hρQ := weylShiftDensity_mul_denom hBpos hK
  have hρN : 4 ≤ weylShiftDensity B K * N := by
    rw [← hρQ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hQbound) hρ.le
  obtain ⟨r, hr, hrQK, m, hm⟩ := varying_denominator_multiples_approximation D q p
    hN hK (weylShiftDenom_pos hBpos hK) hρ
    (by unfold weylShiftError; positivity) hρQ.ge hρN hsmall
    (by linarith only [hsmall, hρone])
    ((weylShiftDensity_card_bound hBpos hK hN₂).trans hDsize)
    (fun h hh => (hDgood h hh).2.1.le.trans (by exact_mod_cast Nat.div_le_self N 2))
    (fun h _ => hq h) hp
  refine ⟨(k + 1) * r, Nat.mul_pos (by omega) hr, ?_, -m, ?_⟩
  · calc
      (k + 1) * r ≤ (k + 1) * (weylShiftDenom B K * K) := Nat.mul_le_mul_left _ hrQK
      _ = 128 * (k + 1) * B ^ 2 * K ^ 2 := by unfold weylShiftDenom; ring
      _ ≤ _ := hb₅
  · have hid : (((k + 1) * r : ℕ) : ℝ) * P.coeff (k + 1) - ((-m : ℤ) : ℝ) =
        -((r : ℝ) * α - m) := by dsimp [α]; push_cast; ring
    rw [hid, abs_neg]
    apply hm.trans
    rw [weylShiftError_output]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hb₆
end Erdos3
end
section
namespace Erdos3
theorem leadingWeylBound_all_degrees (j : ℕ) {B : ℕ} (hB : 2 ≤ B) :
    LeadingWeylBound (j + 1) B (weylBudget j B) := by
  induction j generalizing B with
  | zero => exact leadingWeylBound_one (by omega)
  | succ j ih =>
    have hB' : 2 ≤ 8 * B ^ 2 := by
      have : 0 < B ^ 2 := pow_pos (by omega) 2
      omega
    exact LeadingWeylBound.step (by omega) hB (weylBudget_pos j (by omega)) (ih hB')
theorem polynomial_weyl_inverse (j : ℕ) (P : Polynomial ℝ) {B N : ℕ}
    (hB : 2 ≤ B) (hP : P.natDegree ≤ j + 1) (hN : 0 < N)
    (hsize : weylBudget j B ≤ N)
    (hscore : (N : ℝ) / B ≤ ‖polynomialExponentialSum P N‖) :
    ∃ q : ℕ, 0 < q ∧ q ≤ weylBudget j B ∧ ∃ p : ℤ,
      |(q : ℝ) * P.coeff (j + 1) - p| ≤ (weylBudget j B : ℝ) / (N : ℝ) ^ (j + 1) :=
  leadingWeylBound_all_degrees j hB P hP N hN hsize hscore
end Erdos3
end
section
namespace Erdos3
theorem exists_reciprocal_bias_integer {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    ∃ B : ℕ, 2 ≤ B ∧ (B : ℝ) ≤ 3 / δ ∧ 1 ≤ δ * B := by
  let B := ⌈2 / δ⌉₊
  have hlo : 2 / δ ≤ (B : ℝ) := Nat.le_ceil _
  have hhi : (B : ℝ) < 2 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have htwo : (2 : ℝ) ≤ 2 / δ := (le_div_iff₀ hδ).mpr (by linarith)
  refine ⟨B, by exact_mod_cast htwo.trans hlo, ?_, ?_⟩
  · have hb := mul_lt_mul_of_pos_right hhi hδ
    have hid : (2 / δ + 1) * δ = 2 + δ := by field_simp
    rw [hid] at hb
    apply (le_div_iff₀ hδ).mpr
    linarith
  · have hb := (div_le_iff₀ hδ).mp hlo
    nlinarith only [hb]
theorem polynomial_weyl_inverse_power_bound (j : ℕ) :
    ∃ C d : ℕ, 0 < C ∧ 0 < d ∧
      ∀ (P : Polynomial ℝ) (N : ℕ) (δ : ℝ),
        P.natDegree ≤ j + 1 → 0 < N → 0 < δ → δ ≤ 1 →
        (C : ℝ) ≤ δ ^ d * N →
        δ * N ≤ ‖polynomialExponentialSum P N‖ →
        ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ C / δ ^ d ∧ ∃ p : ℤ,
          |(q : ℝ) * P.coeff (j + 1) - p| ≤ C / (δ ^ d * (N : ℝ) ^ (j + 1)) := by
  obtain ⟨A, d, hA, hd, hbudget⟩ := weylBudget_polynomial_bound j
  refine ⟨A * 3 ^ d, d, by positivity, hd, ?_⟩
  intro P N δ hP hN hδ hδone hsize hscore
  obtain ⟨B, hB, hBupper, hBlower⟩ := exists_reciprocal_bias_integer hδ hδone
  have hBR : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδd : 0 < δ ^ d := pow_pos hδ d
  have hbudgetR : (weylBudget j B : ℝ) ≤ (A * 3 ^ d : ℕ) / δ ^ d := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg B : (0 : ℝ) ≤ B) hBupper d
    have hbp : (weylBudget j B : ℝ) ≤ (A : ℝ) * (B : ℝ) ^ d := by
      exact_mod_cast hbudget B (by omega)
    apply hbp.trans
    have hm := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) A)
    simpa only [div_pow, mul_div_assoc, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hm
  have hsizeB : weylBudget j B ≤ N := by
    have hs : ((A * 3 ^ d : ℕ) : ℝ) / δ ^ d ≤ N := (div_le_iff₀ hδd).mpr (by nlinarith only [hsize])
    exact_mod_cast hbudgetR.trans hs
  have hscoreB : (N : ℝ) / B ≤ ‖polynomialExponentialSum P N‖ := by
    apply le_trans _ hscore
    apply (div_le_iff₀ hBR).mpr
    have hm := mul_le_mul_of_nonneg_right hBlower hNR.le
    nlinarith only [hm]
  obtain ⟨q, hq, hqbound, p, hp⟩ := polynomial_weyl_inverse j P hB hP hN hsizeB hscoreB
  refine ⟨q, hq, (Nat.cast_le.mpr hqbound).trans hbudgetR, p, hp.trans ?_⟩
  calc
    (weylBudget j B : ℝ) / (N : ℝ) ^ (j + 1) ≤
        (((A * 3 ^ d : ℕ) : ℝ) / δ ^ d) / (N : ℝ) ^ (j + 1) :=
      div_le_div_of_nonneg_right hbudgetR (by positivity)
    _ = _ := by rw [div_div]
end Erdos3
end
section
namespace Erdos3
open Polynomial CircleFourier
def PolynomialIntervalPowerBound (k C d : ℕ) : Prop :=
      ∀ (P : Polynomial ℝ) (u v : ℤ) (δ : ℝ),
        P.natDegree ≤ k → 0 < (v - u).toNat → 0 < δ → δ ≤ 1 →
        (C : ℝ) ≤ δ ^ d * (v - u).toNat →
        δ * (v - u).toNat ≤
          ‖∑ n ∈ Finset.Ico u v, character ((P.eval (n : ℝ) : ℝ) : CircleFourier.Circle)‖ →
        ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ C / δ ^ d ∧ ∃ p : ℤ,
          |(q : ℝ) * P.coeff k - p| ≤ C / (δ ^ d * ((v - u).toNat : ℝ) ^ k)
theorem polynomial_weyl_inverse_power_interval (j : ℕ) :
    ∃ C d : ℕ, 0 < C ∧ 0 < d ∧ PolynomialIntervalPowerBound (j + 1) C d := by
  obtain ⟨C, d, hC, hd, hW⟩ := polynomial_weyl_inverse_power_bound j
  refine ⟨C, d, hC, hd, ?_⟩
  intro P u v δ hP hN hδ hδone hsize hscore
  rw [polynomial_interval_sum_translate] at hscore
  obtain ⟨q, hq, hqbound, p, hp⟩ := hW (P.comp (X + Polynomial.C (u : ℝ)))
    (v - u).toNat δ (by rwa [polynomial_translate_degree]) hN hδ hδone hsize hscore
  rw [polynomial_translate_top_coeff P hP] at hp
  exact ⟨q, hq, hqbound, p, hp⟩
end Erdos3
end
section
namespace Erdos3
open Polynomial CircleFourier
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem PolynomialIntervalPowerBound.monomial_character_mean {k C d : ℕ}
    (hW : PolynomialIntervalPowerBound k C d) (α ξ : E) (N : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hsize : (C : ℝ) ≤ δ ^ d * (2 * N + 1))
    (hscore : δ ≤ ‖monomialCharacterMean k α N ξ‖) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ C / δ ^ d ∧ ∃ p : ℤ,
      |(q : ℝ) * inner ℝ ξ α - p| ≤ C / (δ ^ d * (2 * (N : ℝ) + 1) ^ k) := by
  let P : Polynomial ℝ := Polynomial.C (inner ℝ ξ α) * X ^ k
  have hP : P.natDegree ≤ k := natDegree_C_mul_X_pow_le _ _
  have hlength : (((N : ℤ) + 1 - -(N : ℤ)).toNat) = 2 * N + 1 := by omega
  have hset : Finset.Ico (-(N : ℤ)) ((N : ℤ) + 1) = Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hcard : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
    rw [← hset, Int.card_Ico, hlength]
  have hsum : (∑ n ∈ Finset.Ico (-(N : ℤ)) ((N : ℤ) + 1), character ((P.eval (n : ℝ) : ℝ) : CircleFourier.Circle)) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), euclideanCharacter ξ ((n : ℝ) ^ k • α) := by
    rw [hset]
    apply Finset.sum_congr rfl
    intro n _
    simp only [P, eval_mul, eval_C, eval_pow, eval_X, euclideanCharacter, inner_smul_right]
    rw [mul_comm (inner ℝ ξ α)]
  have hscore' : δ * ((N : ℤ) + 1 - -(N : ℤ)).toNat ≤
      ‖∑ n ∈ Finset.Ico (-(N : ℤ)) ((N : ℤ) + 1), character ((P.eval (n : ℝ) : ℝ) : CircleFourier.Circle)‖ := by
    rw [monomialCharacterMean, norm_div, Complex.norm_natCast, hcard] at hscore
    rw [hsum, hlength]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 * N + 1 : ℕ))).mp hscore
  obtain ⟨q, hq, hqbound, p, hp⟩ := hW P (-(N : ℤ)) ((N : ℤ) + 1) δ hP
    (by rw [hlength]; omega) hδ hδone (by simpa only [hlength, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] using hsize) hscore'
  refine ⟨q, hq, hqbound, p, ?_⟩
  simpa only [P, coeff_C_mul_X_pow, ite_true, hlength, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one] using hp
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem PolynomialIntervalPowerBound.short_dual_vector {k C d : ℕ}
    (hW : PolynomialIntervalPowerBound k C d)
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {t : ℝ} (ht : 0 < t) (α : E) (N : ℕ)
    (hsize : (C : ℝ) * (8 * normalizedLatticeGaussian Λ t 0) ^ d ≤ 2 * N + 1)
    (hsmall : latticeGaussianMean Λ t k α N < 1 / 2) :
    ∃ ξ : E, ξ ∈ euclideanDualLattice Λ ∧ ξ ≠ 0 ∧
      ‖ξ‖ ≤ Real.sqrt t * schmidtRadiusFactor (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) ∧
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ C * (8 * normalizedLatticeGaussian Λ t 0) ^ d ∧
        ∃ p : ℤ, |(q : ℝ) * inner ℝ ξ α - p| ≤
          C * (8 * normalizedLatticeGaussian Λ t 0) ^ d / (2 * (N : ℝ) + 1) ^ k := by
  obtain ⟨ξ, hξΛ, hξ, hnorm, hscore⟩ :=
    exists_logarithmically_short_dual_correlation Λ ht k α N hsmall
  have hA := normalizedLatticeGaussian_origin_ge_one Λ ht
  let B := 8 * normalizedLatticeGaussian Λ t 0
  have hB : 0 < B := by dsimp [B]; linarith
  have hBone : 1 ≤ B := by dsimp [B]; linarith
  have hδone : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hBone
  have hsize' : (C : ℝ) ≤ (B⁻¹) ^ d * (2 * N + 1) := by
    rw [inv_pow, inv_mul_eq_div]
    exact (le_div_iff₀ (pow_pos hB d)).mpr hsize
  obtain ⟨q, hq, hqbound, p, hp⟩ := hW.monomial_character_mean α ξ N (inv_pos.mpr hB) hδone
    hsize' hscore.le
  refine ⟨ξ, hξΛ, hξ, hnorm, q, hq, ?_, p, ?_⟩
  · simpa only [B, inv_pow, div_inv_eq_mul] using hqbound
  · simpa only [B, div_mul_eq_div_div, inv_pow, div_inv_eq_mul] using hp
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
theorem integerDistance_le_abs_sub_integer (x : ℝ) (p : ℤ) :
    CircleFourier.integerDistance (x : CircleFourier.Circle) ≤ |x - p| := by
  rw [CircleFourier.integerDistance_coe]
  exact round_le x p
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem primitiveNormal_dilation_identity (α ξ ζ : E) (m p : ℤ) (q j : ℕ)
    (hξ : ξ = (m : ℝ) • ζ) :
    inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) -
        (((q : ℤ) * m) ^ j * p : ℤ) =
      ((((q : ℤ) * m : ℤ) : ℝ) ^ j) * ((q : ℝ) * inner ℝ ξ α - p) := by
  rw [hξ, inner_smul_right, real_inner_smul_left, pow_succ]
  push_cast
  ring
theorem primitiveNormal_dilation_error (α ξ ζ : E) (m p : ℤ) (q j : ℕ)
    (hξ : ξ = (m : ℝ) • ζ) {η : ℝ}
    (happrox : |(q : ℝ) * inner ℝ ξ α - p| ≤ η) :
    CircleFourier.integerDistance
        ((inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) : ℝ) : CircleFourier.Circle) ≤
      |(((q : ℤ) * m : ℤ) : ℝ)| ^ j * η := by
  calc
    _ ≤ |inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) -
        (((q : ℤ) * m) ^ j * p : ℤ)| := integerDistance_le_abs_sub_integer _ _
    _ = |(((q : ℤ) * m : ℤ) : ℝ)| ^ j * |(q : ℝ) * inner ℝ ξ α - p| := by
      rw [primitiveNormal_dilation_identity α ξ ζ m p q j hξ, abs_mul, abs_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left happrox (pow_nonneg (abs_nonneg _) _)
variable [FiniteDimensional ℝ E]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem dualLattice_sqrt_temperature_le (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ζ : E) (hζ : ζ ≠ 0) (hζdual : ζ ∈ euclideanDualLattice Λ)
    {t : ℝ} (ht : 0 < t) :
    Real.sqrt t ≤ ‖ζ‖ * (Real.exp Real.pi * normalizedLatticeGaussian Λ t 0) := by
  have h := latticeGaussianMass_mul_scaled_norm_ge (euclideanDualLattice Λ)
    ζ hζdual hζ (inv_pos.mpr ht)
  rw [← normalizedLatticeGaussian_zero_eq_dual Λ ht, Real.sqrt_inv] at h
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hmul := mul_le_mul_of_nonneg_left h hs.le
  have hid : Real.sqrt t *
      (Real.sqrt t⁻¹ * ‖ζ‖ * normalizedLatticeGaussian Λ t 0) =
      ‖ζ‖ * normalizedLatticeGaussian Λ t 0 := by
    rw [Real.sqrt_inv]
    field_simp
  rw [Real.sqrt_inv] at hid
  rw [hid] at hmul
  have hh := mul_le_mul_of_nonneg_left hmul (Real.exp_pos Real.pi).le
  have he : Real.exp Real.pi * Real.exp (-Real.pi) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    _ = Real.exp Real.pi * (Real.sqrt t * Real.exp (-Real.pi)) := by rw [mul_left_comm, he, mul_one]
    _ ≤ Real.exp Real.pi * (‖ζ‖ * normalizedLatticeGaussian Λ t 0) := hh
    _ = _ := by ring
theorem exists_temperature_bounded_primitive_normal
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (ξ : E) (hξ : ξ ≠ 0) (hξdual : ξ ∈ euclideanDualLattice Λ)
    {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L) (hnorm : ‖ξ‖ ≤ Real.sqrt t * L) :
    ∃ (m : ℤ) (ζ w : E), m ≠ 0 ∧ ξ = (m : ℝ) • ζ ∧ ζ ≠ 0 ∧
      ‖ζ‖ ≤ Real.sqrt t * L ∧ ζ ∈ euclideanDualLattice Λ ∧
      w ∈ Λ ∧ inner ℝ ζ w = 1 ∧
      Real.sqrt t ≤ ‖ζ‖ * (Real.exp Real.pi * normalizedLatticeGaussian Λ t 0) ∧
      |(m : ℝ)| ≤ L * (Real.exp Real.pi * normalizedLatticeGaussian Λ t 0) := by
  obtain ⟨m, ζ, w, hm, hsplit, hζ, hζnorm, hint, hwΛ, hw⟩ :=
    exists_primitive_lattice_normal Λ (IsZLattice.span_top (K := ℝ)) ξ hξ
      ((mem_euclideanDualLattice Λ ξ).mp hξdual)
  have hζdual := (mem_euclideanDualLattice Λ ζ).mpr hint
  have hs := dualLattice_sqrt_temperature_le Λ ζ hζ hζdual ht
  refine ⟨m, ζ, w, hm, hsplit, hζ, hζnorm.trans hnorm, hζdual, hwΛ, hw, hs, ?_⟩
  have hbound : |(m : ℝ)| * ‖ζ‖ ≤
      (L * (Real.exp Real.pi * normalizedLatticeGaussian Λ t 0)) * ‖ζ‖ := by
    calc
      |(m : ℝ)| * ‖ζ‖ = ‖ξ‖ := by rw [hsplit, norm_smul, Real.norm_eq_abs]
      _ ≤ Real.sqrt t * L := hnorm
      _ ≤ (‖ζ‖ * (Real.exp Real.pi * normalizedLatticeGaussian Λ t 0)) * L :=
        mul_le_mul_of_nonneg_right hs hL
      _ = _ := by ring
  nlinarith [norm_pos_iff.mpr hζ]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
theorem hasSum_geometric_natAbs {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℤ => r ^ n.natAbs) ((1 - r)⁻¹ + r * (1 - r)⁻¹) := by
  have h := hasSum_geometric_of_lt_one hr hr1
  apply HasSum.of_nat_of_neg_add_one
  · simpa using h
  · convert! h.mul_left r using 1
    funext n
    have hn : (-((n : ℤ) + 1)).natAbs = n + 1 := by
      rw [Int.natAbs_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega]
      rfl
    rw [hn, pow_succ, mul_comm]
theorem integer_geometric_sum_bound {t : ℝ} (ht : 0 < t) :
    (∑' n : ℤ, (Real.exp (-1 / t)) ^ n.natAbs) ≤ 1 + 2 * t := by
  let r := Real.exp (-1 / t)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) ht)
  rw [(hasSum_geometric_natAbs hr.le hr1).tsum_eq]
  have hs : 0 < 1 - r := by linarith
  have he : r * Real.exp (1 / t) = 1 := by
    dsimp [r]
    rw [← Real.exp_add, show -1 / t + 1 / t = 0 by ring, Real.exp_zero]
  have hlin : t * r + r ≤ t := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / t)) (mul_pos ht hr).le
    have hl : t * r * (1 / t + 1) = t * r + r := by field_simp; ring
    have hu : t * r * Real.exp (1 / t) = t := by rw [mul_assoc, he, mul_one]
    rwa [hl, hu] at h
  have hid : (1 - r)⁻¹ + r * (1 - r)⁻¹ = (1 + r) / (1 - r) := by ring
  rw [hid]
  apply (div_le_iff₀ hs).mpr
  nlinarith
theorem integer_gaussian_le_geometric (n : ℤ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-Real.pi / t * (n : ℝ) ^ 2) ≤ (Real.exp (-1 / t)) ^ n.natAbs := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hn : (n.natAbs : ℝ) ≤ (n.natAbs : ℝ) ^ 2 := by
    exact_mod_cast (show n.natAbs ≤ n.natAbs ^ 2 by simpa only [pow_two] using Nat.le_mul_self n.natAbs)
  have habs : (n.natAbs : ℝ) = |(n : ℝ)| := by simp
  rw [habs, sq_abs] at hn
  have hpi : |(n : ℝ)| ≤ Real.pi * (n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ Real.pi - 1 by linarith [Real.pi_gt_three]) (sq_nonneg (n : ℝ))]
  have hmul := mul_le_mul_of_nonneg_right hpi (inv_nonneg.mpr ht.le)
  rw [habs]
  simp only [div_eq_mul_inv] at hmul ⊢
  nlinarith
theorem integer_gaussian_sum_bound {t : ℝ} (ht : 0 < t) (s : Finset ℤ) :
    (∑ n ∈ s, Real.exp (-Real.pi / t * (n : ℝ) ^ 2)) ≤ 1 + 2 * t := by
  have hr0 : 0 ≤ Real.exp (-1 / t) := (Real.exp_pos _).le
  have hr1 : Real.exp (-1 / t) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) ht)
  calc
    _ ≤ ∑ n ∈ s, (Real.exp (-1 / t)) ^ n.natAbs :=
      Finset.sum_le_sum fun n _ => integer_gaussian_le_geometric n ht
    _ ≤ ∑' n : ℤ, (Real.exp (-1 / t)) ^ n.natAbs :=
      (hasSum_geometric_natAbs hr0 hr1).summable.sum_le_tsum s (fun n _ => by positivity)
    _ ≤ _ := integer_geometric_sum_bound ht
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
theorem finite_product_mass_bound {ι κ : Type*} [Fintype ι]
    (f : κ → ℝ) (hf : ∀ x, 0 ≤ f x) {B : ℝ}
    (hB : ∀ s : Finset κ, ∑ x ∈ s, f x ≤ B) (s : Finset (ι → κ)) :
    (∑ z ∈ s, ∏ i, f (z i)) ≤ B ^ Fintype.card ι := by
  classical
  let T := s.biUnion (fun z => Finset.univ.image z)
  have hsub : s ⊆ Fintype.piFinset (fun _ : ι => T) := by
    intro z hz
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  calc
    _ ≤ ∑ z ∈ Fintype.piFinset (fun _ : ι => T), ∏ i, f (z i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => Finset.prod_nonneg fun i _ => hf (z i))
    _ = (∑ x ∈ T, f x) ^ Fintype.card ι := by
      rw [Finset.sum_prod_piFinset]
      simp only [Finset.prod_const, Finset.card_univ]
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => hf x) (hB T) _
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
variable (ι : Type*) [Fintype ι]
theorem standardLatticeGaussian_mass_bound {t : ℝ} (ht : 0 < t) :
    latticeGaussianMass (standardEuclideanLattice ι) t⁻¹ 0 ≤ (1 + 2 * t) ^ Fintype.card ι := by
  classical
  have hpoint (z : ι → ℤ) :
      Real.exp (-Real.pi * t⁻¹ * ‖(0 : EuclideanSpace ℝ ι) -
          (standardEuclideanEquiv ι z : EuclideanSpace ℝ ι)‖ ^ 2) =
        ∏ i, Real.exp (-Real.pi / t * (z i : ℝ) ^ 2) := by
    change Real.exp (-Real.pi * t⁻¹ * ‖(0 : EuclideanSpace ℝ ι) -
      (standardEuclideanPoint ι z : EuclideanSpace ℝ ι)‖ ^ 2) = _
    rw [zero_sub, norm_neg, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    simp only [standardEuclideanPoint_apply, div_eq_mul_inv]
  unfold latticeGaussianMass
  rw [← (standardEuclideanEquiv ι).tsum_eq]
  simp_rw [hpoint]
  apply Real.tsum_le_of_sum_le
  · intro z
    exact Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
  · intro s
    exact finite_product_mass_bound (fun n : ℤ => Real.exp (-Real.pi / t * (n : ℝ) ^ 2))
      (fun _ => (Real.exp_pos _).le) (integer_gaussian_sum_bound ht) s
theorem standardLatticeGaussian_origin_bound {t : ℝ} (ht : 0 < t) :
    normalizedLatticeGaussian (standardEuclideanLattice ι) t 0 ≤ (1 + 2 * t) ^ Fintype.card ι := by
  rw [normalizedLatticeGaussian_zero_eq_dual _ ht, standardEuclideanLattice_self_dual]
  exact standardLatticeGaussian_mass_bound ι ht
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem exists_positive_monomial_index (Λ : Submodule ℤ E) (α : E) (k N : ℕ)
    (n : ℤ) (hn : n ≠ 0) (hnN : |n| ≤ (N : ℤ))
    (m : E) (hm : m ∈ Λ) {R : ℝ} (happrox : ‖(n : ℝ) ^ k • α - m‖ < R) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ v ∈ Λ, ‖(q : ℝ) ^ k • α - v‖ < R := by
  by_cases hsign : 0 ≤ n
  · let q := n.toNat
    have hqZ : (q : ℤ) = n := Int.toNat_of_nonneg hsign
    have hqR : (q : ℝ) = (n : ℝ) := by exact_mod_cast hqZ
    refine ⟨q, by omega, ?_, m, hm, ?_⟩
    · rw [abs_of_nonneg hsign] at hnN
      omega
    · simpa only [hqR] using happrox
  · let q := (-n).toNat
    have hqZ : (q : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    have hqR : (q : ℝ) = -(n : ℝ) := by exact_mod_cast hqZ
    have hv : (-1 : ℝ) ^ k • m ∈ Λ := by
      have h := Λ.smul_mem ((-1 : ℤ) ^ k) hm
      simpa only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one] using h
    refine ⟨q, by omega, ?_, (-1 : ℝ) ^ k • m, hv, ?_⟩
    · rw [abs_of_neg (by omega)] at hnN
      omega
    · rw [hqR, neg_eq_neg_one_mul, mul_pow, mul_smul, ← smul_sub, norm_smul]
      simpa only [norm_pow, norm_neg, norm_one, one_pow, one_mul] using happrox
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
theorem polynomial_partition_exponent_step (k p w d : ℕ) :
    (p * (d + 1) ^ (2 * k)) * ((k + 3) * w * (d + 1) ^ 2 + 1) ≤
      (p * ((k + 3) * w + 1)) * (d + 1) ^ (2 * (k + 1)) := by
  have hd : 1 ≤ (d + 1) ^ 2 := one_le_pow₀ (by omega)
  have hfactor : (k + 3) * w * (d + 1) ^ 2 + 1 ≤
      ((k + 3) * w + 1) * (d + 1) ^ 2 := by nlinarith
  have h := Nat.mul_le_mul_left (p * (d + 1) ^ (2 * k)) hfactor
  have hid : (p * (d + 1) ^ (2 * k)) * (((k + 3) * w + 1) * (d + 1) ^ 2) =
      (p * ((k + 3) * w + 1)) * (d + 1) ^ (2 * (k + 1)) := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    ring
  rwa [hid] at h
theorem polynomial_partition_error_step (k : ℕ) {L : ℝ} (hL : 0 ≤ L)
    {H T : ℕ} (hH : 0 < H) (hHT : H ≤ T) :
    L / T + (k : ℝ) * L / H ≤ ((k + 1 : ℕ) : ℝ) * L / H := by
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hHTR : (H : ℝ) ≤ T := by exact_mod_cast hHT
  have h := div_le_div_of_nonneg_left hL hHR hHTR
  calc
    _ ≤ L / H + (k : ℝ) * L / H := add_le_add h le_rfl
    _ = _ := by push_cast; ring
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
theorem exists_schmidt_shorter_interval {K : ℝ} (hK : 0 < K) (N : ℕ)
    (hN : 2 * K ≤ N) :
    ∃ H : ℕ, 0 < H ∧ K * H ≤ N ∧ (N : ℝ) ≤ 2 * K * H := by
  let H := ⌊(N : ℝ) / K⌋₊
  have hquot : 2 ≤ (N : ℝ) / K := (le_div_iff₀ hK).mpr (by nlinarith)
  have hH : 1 ≤ H := (Nat.le_floor_iff (by positivity)).mpr (by norm_num; linarith)
  have hupper : K * (H : ℝ) ≤ N := by
    have h := Nat.floor_le (show 0 ≤ (N : ℝ) / K by positivity)
    simpa only [mul_comm] using (le_div_iff₀ hK).mp h
  have hlower : (N : ℝ) < K * ((H : ℝ) + 1) := by
    exact (div_lt_iff₀ hK).mp (Nat.lt_floor_add_one ((N : ℝ) / K)) |>.trans_eq (by ring)
  refine ⟨H, by omega, hupper, ?_⟩
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  nlinarith
theorem schmidt_monomial_interval_budget (j : ℕ) {H N Q B S ε : ℝ}
    (hH : 0 ≤ H) (hN : 0 < N) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hHQ : H * Q ≤ N) (hHBS : H * B * S ≤ ε * N) :
    H ^ (j + 1) * Q ^ j * (B / N ^ (j + 1)) * S ≤ ε := by
  have hp := pow_le_pow_left₀ (mul_nonneg hH hQ) hHQ j
  have hmul := mul_le_mul hp hHBS (by positivity : 0 ≤ H * B * S)
    (pow_nonneg hN.le j)
  have hid : H ^ (j + 1) * Q ^ j * (B / N ^ (j + 1)) * S =
      ((H * Q) ^ j * (H * B * S)) / N ^ (j + 1) := by
    rw [mul_pow, pow_succ H]
    ring
  rw [hid]
  apply (div_le_iff₀ (pow_pos hN _)).mpr
  calc
    _ ≤ N ^ j * (ε * N) := hmul
    _ = ε * N ^ (j + 1) := by rw [pow_succ]; ring
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
noncomputable def schmidtStepFactor (C e d : ℕ) (A : ℝ) : ℝ :=
  1 + (C : ℝ) * (8 * A) ^ e * (Real.exp Real.pi * A) *
    (schmidtRadiusFactor d A + (d : ℝ) + 1)
theorem schmidtStepFactor_bounds (C e d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    1 ≤ schmidtStepFactor C e d A ∧
    (C : ℝ) * (8 * A) ^ e ≤ schmidtStepFactor C e d A ∧
    (C : ℝ) * (8 * A) ^ e * (schmidtRadiusFactor d A * (Real.exp Real.pi * A)) ≤
      schmidtStepFactor C e d A ∧
    (C : ℝ) * (8 * A) ^ e * (Real.exp Real.pi * A) ≤
      ((d : ℝ) + 1)⁻¹ * schmidtStepFactor C e d A := by
  have hA0 : 0 ≤ A := by linarith
  have hB : 0 ≤ (C : ℝ) * (8 * A) ^ e := by positivity
  have hL : 1 ≤ schmidtRadiusFactor d A := by
    unfold schmidtRadiusFactor
    nlinarith [Real.log_nonneg hA, Nat.cast_nonneg (α := ℝ) d]
  have hS : 1 ≤ Real.exp Real.pi * A := by
    have he : 1 ≤ Real.exp Real.pi := by linarith [Real.add_one_le_exp Real.pi, Real.pi_pos]
    nlinarith
  have hR : 0 < (d : ℝ) + 1 := by positivity
  have hBS : 0 ≤ (C : ℝ) * (8 * A) ^ e * (Real.exp Real.pi * A) := by positivity
  have hQ : (C : ℝ) * (8 * A) ^ e * (schmidtRadiusFactor d A * (Real.exp Real.pi * A)) ≤
      schmidtStepFactor C e d A := by
    unfold schmidtStepFactor
    nlinarith [mul_nonneg hBS hR.le]
  refine ⟨?_, ?_, hQ, ?_⟩
  · unfold schmidtStepFactor
    have : 0 ≤ schmidtRadiusFactor d A + (d : ℝ) + 1 := by linarith
    nlinarith [mul_nonneg hBS this]
  · calc
      _ ≤ (C : ℝ) * (8 * A) ^ e * (Real.exp Real.pi * A) := le_mul_of_one_le_right hB hS
      _ ≤ ((C : ℝ) * (8 * A) ^ e * (Real.exp Real.pi * A)) * schmidtRadiusFactor d A :=
        le_mul_of_one_le_right hBS hL
      _ ≤ schmidtStepFactor C e d A := by nlinarith [hQ]
  · rw [inv_mul_eq_div]
    apply (le_div_iff₀ hR).mpr
    unfold schmidtStepFactor
    nlinarith [mul_nonneg hBS (by linarith : 0 ≤ schmidtRadiusFactor d A)]
theorem schmidt_step_epsilon_bounds (d : ℕ) :
    0 < ((d : ℝ) + 1)⁻¹ ∧ ((d : ℝ) + 1)⁻¹ ≤ 1 := by
  have hd : (1 : ℝ) ≤ (d : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  exact ⟨inv_pos.mpr (by positivity), inv_le_one_of_one_le₀ hd⟩
theorem schmidt_step_epsilon_budget {r d : ℕ} (hr : r ≤ d) :
    (r : ℝ) * ((d : ℝ) + 1)⁻¹ ≤ 1 := by
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity : 0 < (d : ℝ) + 1)).mpr
  have hr' : (r : ℝ) ≤ d := by exact_mod_cast hr
  linarith
end Erdos3
end
section
namespace Erdos3
theorem schmidtRadiusFactor_mono {d D : ℕ} {A U : ℝ} (hd : d ≤ D)
    (hA : 0 < A) (hAU : A ≤ U) :
    schmidtRadiusFactor d A ≤ schmidtRadiusFactor D U := by
  have hlog := Real.log_le_log hA hAU
  have hd' : (d : ℝ) ≤ D := by exact_mod_cast hd
  unfold schmidtRadiusFactor
  linarith
theorem schmidtStepFactor_mono (C e : ℕ) {d D : ℕ} {A U : ℝ} (hd : d ≤ D)
    (hA : 1 ≤ A) (hAU : A ≤ U) :
    schmidtStepFactor C e d A ≤ schmidtStepFactor C e D U := by
  have hA0 : 0 ≤ A := by linarith
  have hU0 : 0 ≤ U := hA0.trans hAU
  have hL0 := (schmidtRadiusFactor_pos d hA).le
  have hL := schmidtRadiusFactor_mono hd (by linarith : 0 < A) hAU
  have hd' : (d : ℝ) ≤ D := by exact_mod_cast hd
  have hB := pow_le_pow_left₀ (by positivity : 0 ≤ 8 * A)
    (by linarith : 8 * A ≤ 8 * U) e
  have hC := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg C : (0 : ℝ) ≤ C)
  have hS := mul_le_mul_of_nonneg_left hAU (Real.exp_pos Real.pi).le
  have hBS := mul_le_mul hC hS (by positivity) (by positivity)
  have hlast : schmidtRadiusFactor d A + (d : ℝ) + 1 ≤
      schmidtRadiusFactor D U + (D : ℝ) + 1 := by linarith
  unfold schmidtStepFactor
  exact add_le_add_right (mul_le_mul hBS hlast (by positivity) (by positivity)) 1
end Erdos3
end
section
namespace Erdos3
noncomputable def schmidtMassMultiplier (d : ℕ) (A : ℝ) : ℝ :=
  Real.exp 10 * ((d : ℝ) + Real.log A + 1) ^ 2
noncomputable def schmidtMassCeiling (d : ℕ) (A : ℝ) : ℝ :=
  A * (schmidtMassMultiplier d A) ^ d
theorem schmidtMassMultiplier_ge_one (d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    1 ≤ schmidtMassMultiplier d A := by
  have hZ : 1 ≤ (d : ℝ) + Real.log A + 1 := by
    have := Real.log_nonneg hA
    have := Nat.cast_nonneg (α := ℝ) d
    linarith
  have hsq : 1 ≤ ((d : ℝ) + Real.log A + 1) ^ 2 := one_le_pow₀ hZ
  have he : 1 ≤ Real.exp (10 : ℝ) := by linarith [Real.add_one_le_exp (10 : ℝ)]
  change 1 ≤ Real.exp 10 * ((d : ℝ) + Real.log A + 1) ^ 2
  nlinarith
theorem schmidtMassCeiling_ge (d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    A ≤ schmidtMassCeiling d A :=
  le_mul_of_one_le_right (by linarith) (one_le_pow₀ (schmidtMassMultiplier_ge_one d hA))
theorem schmidtMassBudget_closes (d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    Real.exp 1 * schmidtRadiusFactor d (schmidtMassCeiling d A) ≤
      schmidtMassMultiplier d A := by
  let Z := (d : ℝ) + Real.log A + 1
  have hApos : 0 < A := by linarith
  have hZ : 1 ≤ Z := by
    dsimp [Z]
    have := Real.log_nonneg hA
    have := Nat.cast_nonneg (α := ℝ) d
    linarith
  have hZpos : 0 < Z := by linarith
  have hDZ : (d : ℝ) ≤ Z := by dsimp [Z]; linarith [Real.log_nonneg hA]
  have hZsq : Z ≤ Z ^ 2 := by nlinarith
  have hDsq : (d : ℝ) ≤ Z ^ 2 := hDZ.trans hZsq
  have hDlog : (d : ℝ) * Real.log Z ≤ Z ^ 2 := by
    have h := mul_le_mul hDZ (Real.log_le_self hZpos.le) (Real.log_nonneg hZ) hZpos.le
    nlinarith
  have hMpos : 0 < schmidtMassMultiplier d A := by
    have := schmidtMassMultiplier_ge_one d hA
    linarith
  have hlogM : Real.log (schmidtMassMultiplier d A) = 10 + 2 * Real.log Z := by
    change Real.log (Real.exp 10 * Z ^ 2) = _
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hZpos 2).ne', Real.log_exp, Real.log_pow]
    norm_num
  have hlogU : Real.log (schmidtMassCeiling d A) = Real.log A + (d : ℝ) * (10 + 2 * Real.log Z) := by
    unfold schmidtMassCeiling
    rw [Real.log_mul hApos.ne' (pow_pos hMpos d).ne', Real.log_pow, hlogM]
  have hLU : schmidtRadiusFactor d (schmidtMassCeiling d A) ≤ 52 * Z ^ 2 := by
    unfold schmidtRadiusFactor
    rw [hlogU]
    have hZeq : (d : ℝ) + Real.log A + 1 = Z := rfl
    nlinarith
  have he : 52 * Real.exp (1 : ℝ) ≤ Real.exp (10 : ℝ) := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo 9
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    calc
      _ ≤ Real.exp 9 * Real.exp 1 := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; norm_num
  calc
    _ ≤ Real.exp 1 * (52 * Z ^ 2) := mul_le_mul_of_nonneg_left hLU (Real.exp_pos _).le
    _ ≤ Real.exp 10 * Z ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg Z)]
    _ = _ := rfl
end Erdos3
end
section
namespace Erdos3
noncomputable def schmidtDegreeConstant (C e : ℕ) : ℝ :=
  (10 + 8 * Real.exp (4 * Real.pi + 1)) *
    (1 + 2 * Real.exp Real.pi * (C : ℝ) * (8 : ℝ) ^ e)
theorem schmidt_uniform_cost_bounds (C e d : ℕ) {U M : ℝ}
    (hU : 1 ≤ U) (hM : 1 ≤ M) (hLM : Real.exp 1 * schmidtRadiusFactor d U ≤ M) :
    let V := schmidtDegreeConstant C e * U ^ (e + 1) * M ^ 2
    2 ≤ V ∧ 4 * schmidtStepFactor C e d U + 1 ≤ V ∧
      2 * Real.exp (4 * Real.pi + 1) * schmidtRadiusFactor d U * schmidtStepFactor C e d U ≤ V := by
  let b := 2 * Real.exp Real.pi * (C : ℝ) * (8 : ℝ) ^ e
  let X := (1 + b) * U ^ (e + 1) * M
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hU0 : 0 ≤ U := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hL0 := (schmidtRadiusFactor_pos d hU).le
  have he1 : 1 ≤ Real.exp (1 : ℝ) := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL : schmidtRadiusFactor d U ≤ M := by nlinarith
  have hd : (d : ℝ) + 1 ≤ schmidtRadiusFactor d U := by
    unfold schmidtRadiusFactor
    have := Real.log_nonneg hU
    have := Nat.cast_nonneg (α := ℝ) d
    linarith
  have hpow : 1 ≤ U ^ (e + 1) := one_le_pow₀ hU
  have hUM : 1 ≤ U ^ (e + 1) * M := by nlinarith
  have hX : 1 ≤ X := by dsimp [X]; nlinarith
  have hK : schmidtStepFactor C e d U ≤ X := by
    have hfactor : schmidtRadiusFactor d U + (d : ℝ) + 1 ≤ 2 * M := by linarith
    have hmult := mul_le_mul_of_nonneg_left hfactor
      (show 0 ≤ (C : ℝ) * (8 * U) ^ e * (Real.exp Real.pi * U) by positivity)
    have hid : (C : ℝ) * (8 * U) ^ e * (Real.exp Real.pi * U) * (2 * M) =
        b * (U ^ (e + 1) * M) := by dsimp [b]; rw [mul_pow, pow_succ]; ring
    rw [hid] at hmult
    dsimp [schmidtStepFactor, X]
    nlinarith
  have hXM : X ≤ X * M := le_mul_of_one_le_right (by linarith) hM
  have hXM0 : 0 ≤ X * M := by positivity
  have hVeq : schmidtDegreeConstant C e * U ^ (e + 1) * M ^ 2 =
      (10 + 8 * Real.exp (4 * Real.pi + 1)) * (X * M) := by
    dsimp [schmidtDegreeConstant, X, b]
    ring
  dsimp only
  rw [hVeq]
  have hVlarge : 5 * X ≤ (10 + 8 * Real.exp (4 * Real.pi + 1)) * (X * M) := by
    nlinarith [mul_nonneg (Real.exp_pos (4 * Real.pi + 1)).le hXM0]
  refine ⟨by linarith, by linarith, ?_⟩
  have hK0 := (schmidtStepFactor_bounds C e d hU).1.trans' (by norm_num : (0 : ℝ) ≤ 1)
  have hLK := mul_le_mul hL hK hK0 hM0
  have hscaled := mul_le_mul_of_nonneg_left hLK
    (show 0 ≤ 2 * Real.exp (4 * Real.pi + 1) by positivity)
  nlinarith [mul_nonneg (Real.exp_pos (4 * Real.pi + 1)).le hXM0]
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem schmidt_primitive_dilation_room (α ξ ζ : E) (m p : ℤ) (q j H N : ℕ)
    (hξ : ξ = (m : ℝ) • ζ) (hζ : ζ ≠ 0) (hN : 0 < N)
    {t Q B S ε : ℝ} (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hs : Real.sqrt t ≤ ‖ζ‖ * S)
    (ha : |(((q : ℤ) * m : ℤ) : ℝ)| ≤ Q)
    (happrox : |(q : ℝ) * inner ℝ ξ α - p| ≤ B / (2 * (N : ℝ) + 1) ^ (j + 1))
    (hHQ : (H : ℝ) * Q ≤ N) (hHBS : (H : ℝ) * B * S ≤ ε * N) :
    Real.sqrt t * ((H : ℝ) ^ (j + 1) *
      (CircleFourier.integerDistance
        ((inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) : ℝ) : CircleFourier.Circle) /
        ‖ζ‖)) ≤ ε := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hnorm : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have happrox' : |(q : ℝ) * inner ℝ ξ α - p| ≤ B / (N : ℝ) ^ (j + 1) := by
    apply happrox.trans
    exact div_le_div_of_nonneg_left hB (pow_pos hNR _) (pow_le_pow_left₀ hNR.le (by linarith) _)
  have herr := primitiveNormal_dilation_error α ξ ζ m p q j hξ happrox'
  have hs' : Real.sqrt t / ‖ζ‖ ≤ S := (div_le_iff₀ hnorm).mpr (by nlinarith [hs])
  have hpow := pow_le_pow_left₀ (abs_nonneg (((q : ℤ) * m : ℤ) : ℝ)) ha j
  have herr' := herr.trans (mul_le_mul_of_nonneg_right hpow (div_nonneg hB (pow_nonneg hNR.le _)))
  calc
    _ = ((H : ℝ) ^ (j + 1) * CircleFourier.integerDistance
        ((inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) : ℝ) : CircleFourier.Circle)) *
        (Real.sqrt t / ‖ζ‖) := by ring
    _ ≤ ((H : ℝ) ^ (j + 1) * (Q ^ j * (B / (N : ℝ) ^ (j + 1)))) * S := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left herr' (by positivity)
      · exact hs'
      · exact div_nonneg (Real.sqrt_nonneg _) hnorm.le
      · positivity
    _ = (H : ℝ) ^ (j + 1) * Q ^ j * (B / (N : ℝ) ^ (j + 1)) * S := by ring
    _ ≤ ε := schmidt_monomial_interval_budget j (Nat.cast_nonneg _) hNR hQ hB hS hHQ hHBS
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem exists_schmidt_dilated_mean_transfer
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α ξ ζ w : E) (m p : ℤ) (q j H N : ℕ)
    (hm : m ≠ 0) (hq : 0 < q) (hξ : ξ = (m : ℝ) • ζ)
    (hζ : ζ ≠ 0) (hζdual : ζ ∈ euclideanDualLattice Λ) (hwΛ : w ∈ Λ) (hw : inner ℝ ζ w = 1)
    (hN : 0 < N) {t Q B S ε L K : ℝ}
    (ht : 0 < t) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hbudget : (Module.finrank ℝ (normalFunctional ζ).ker : ℝ) * ε ≤ 1)
    (hs : Real.sqrt t ≤ ‖ζ‖ * S) (hnorm : ‖ζ‖ ≤ Real.sqrt t * L)
    (ha : |(((q : ℤ) * m : ℤ) : ℝ)| ≤ Q)
    (happrox : |(q : ℝ) * inner ℝ ξ α - p| ≤ B / (2 * (N : ℝ) + 1) ^ (j + 1))
    (hHQ : (H : ℝ) * Q ≤ N) (hHBS : (H : ℝ) * B * S ≤ ε * N)
    (hK : 1 ≤ K) (hlength : (N : ℝ) ≤ 2 * K * H) :
    ∃ β : (normalFunctional ζ).ker,
      latticeGaussianMean (latticeHyperplane Λ (normalFunctional ζ))
          (t * (1 + ε) ^ 2) (j + 1) β H ≤
        (2 * Real.exp (4 * Real.pi + 1) * L * K) * latticeGaussianMean Λ t (j + 1) α N ∧
      normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ζ))
          (t * (1 + ε) ^ 2) 0 ≤ Real.exp 1 * L * normalizedLatticeGaussian Λ t 0 := by
  have hroom := schmidt_primitive_dilation_room α ξ ζ m p q j H N hξ hζ hN
    hQ hB hS hs ha happrox hHQ hHBS
  obtain ⟨β, hmean, hmass⟩ := exists_schmidt_gaussian_mean_transfer Λ ζ hζ hζdual w hwΛ hw
    ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) ht hε hεone hbudget hroom
  have ha0 : (q : ℤ) * m ≠ 0 := mul_ne_zero (by exact_mod_cast hq.ne') hm
  have hsize : |(((q : ℤ) * m : ℤ) : ℝ)| * H ≤ N := by
    calc
      _ ≤ Q * H := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
      _ ≤ N := by nlinarith [hHQ]
  have hdilate := latticeGaussianMean_dilation_loss Λ t (j + 1) α ((q : ℤ) * m) ha0 H N
    hsize hK hlength
  have hspos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hmean0 := latticeGaussianMean_nonneg Λ t (j + 1) α N
  have hmass0 := normalizedLatticeGaussian_nonneg Λ t 0
  have hnorm' := mul_le_mul_of_nonneg_left hnorm (Real.exp_pos 1).le
  have hmean' := hmean.trans (mul_le_mul hnorm' hdilate
    (latticeGaussianMean_nonneg Λ t (j + 1) _ H) (by positivity))
  have hmass' := hmass.trans (mul_le_mul_of_nonneg_right hnorm' hmass0)
  refine ⟨β, ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left hmean' (Real.exp_pos (4 * Real.pi)).le
    have he : Real.exp (4 * Real.pi) * Real.exp (-4 * Real.pi) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    have he' : Real.exp (4 * Real.pi) * Real.exp 1 = Real.exp (4 * Real.pi + 1) :=
      (Real.exp_add _ _).symm
    have hleft : Real.exp (4 * Real.pi) *
        (Real.exp (-4 * Real.pi) * Real.sqrt t *
          latticeGaussianMean (latticeHyperplane Λ (normalFunctional ζ))
            (t * (1 + ε) ^ 2) (j + 1) β H) =
        Real.sqrt t * latticeGaussianMean (latticeHyperplane Λ (normalFunctional ζ))
          (t * (1 + ε) ^ 2) (j + 1) β H := by rw [← mul_assoc, ← mul_assoc, he, one_mul]
    rw [hleft] at hh
    have hright : Real.exp (4 * Real.pi) *
        (Real.exp 1 * (Real.sqrt t * L) * (2 * K * latticeGaussianMean Λ t (j + 1) α N)) =
        Real.sqrt t * ((2 * Real.exp (4 * Real.pi + 1) * L * K) *
          latticeGaussianMean Λ t (j + 1) α N) := by rw [← he']; ring
    rw [hright] at hh
    exact (mul_le_mul_iff_right₀ hspos).mp hh
  · have hright : Real.exp 1 * (Real.sqrt t * L) * normalizedLatticeGaussian Λ t 0 =
        Real.sqrt t * (Real.exp 1 * L * normalizedLatticeGaussian Λ t 0) := by ring
    rw [hright] at hmass'
    exact (mul_le_mul_iff_right₀ hspos).mp hmass'
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem PolynomialIntervalPowerBound.dimension_reduction {j C e : ℕ}
    (hW : PolynomialIntervalPowerBound (j + 1) C e)
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {t : ℝ} (ht : 0 < t) (α : E) (N : ℕ)
    (hN : 2 * schmidtStepFactor C e (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) ≤ N)
    (hsmall : latticeGaussianMean Λ t (j + 1) α N < 1 / 2) :
    let A := normalizedLatticeGaussian Λ t 0
    let d := Module.finrank ℝ E
    let L := schmidtRadiusFactor d A
    let K := schmidtStepFactor C e d A
    let ε := ((d : ℝ) + 1)⁻¹
    ∃ (ζ : E) (H : ℕ) (β : (normalFunctional ζ).ker),
      ζ ≠ 0 ∧ ζ ∈ euclideanDualLattice Λ ∧
      IsZLattice ℝ (latticeHyperplane Λ (normalFunctional ζ)) ∧
      Module.finrank ℝ (normalFunctional ζ).ker + 1 = d ∧
      0 < H ∧ K * H ≤ N ∧ (N : ℝ) ≤ 2 * K * H ∧
      latticeGaussianMean (latticeHyperplane Λ (normalFunctional ζ))
          (t * (1 + ε) ^ 2) (j + 1) β H ≤
        (2 * Real.exp (4 * Real.pi + 1) * L * K) * latticeGaussianMean Λ t (j + 1) α N ∧
      normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ζ))
          (t * (1 + ε) ^ 2) 0 ≤ Real.exp 1 * L * A := by
  let A := normalizedLatticeGaussian Λ t 0
  let d := Module.finrank ℝ E
  let L := schmidtRadiusFactor d A
  let K := schmidtStepFactor C e d A
  let ε := ((d : ℝ) + 1)⁻¹
  let B := (C : ℝ) * (8 * A) ^ e
  let S := Real.exp Real.pi * A
  have hA : 1 ≤ A := normalizedLatticeGaussian_origin_ge_one Λ ht
  have hA0 : 0 ≤ A := by linarith
  have hL : 0 < L := schmidtRadiusFactor_pos d hA
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  obtain ⟨hK, hBK, hQK, hSK⟩ := schmidtStepFactor_bounds C e d hA
  change 1 ≤ K at hK
  change B ≤ K at hBK
  change B * (L * S) ≤ K at hQK
  change B * S ≤ ε * K at hSK
  change 2 * K ≤ N at hN
  have hKpos : 0 < K := by linarith
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  have hsize : B ≤ 2 * (N : ℝ) + 1 := by linarith
  obtain ⟨ξ, hξdual, hξ, hξnorm, q, hq, hqB, p, hp⟩ :=
    hW.short_dual_vector Λ ht α N hsize hsmall
  obtain ⟨m, ζ, w, hm, hsplit, hζ, hζnorm, hζdual, hwΛ, hw, hs, hmLS⟩ :=
    exists_temperature_bounded_primitive_normal Λ ξ hξ hξdual ht hL.le hξnorm
  change Real.sqrt t ≤ ‖ζ‖ * S at hs
  change |(m : ℝ)| ≤ L * S at hmLS
  have hqB' : (q : ℝ) ≤ B := hqB
  have ha : |(((q : ℤ) * m : ℤ) : ℝ)| ≤ B * (L * S) := by
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
    exact mul_le_mul hqB' hmLS (abs_nonneg _) hB
  obtain ⟨H, hH, hHN, hNH⟩ := exists_schmidt_shorter_interval hKpos N hN
  have hHQ : (H : ℝ) * (B * (L * S)) ≤ N := by
    have hh := mul_le_mul_of_nonneg_left hQK (Nat.cast_nonneg H : (0 : ℝ) ≤ H)
    nlinarith [hh]
  obtain ⟨hε, hεone⟩ := schmidt_step_epsilon_bounds d
  have hHBS : (H : ℝ) * B * S ≤ ε * N := by
    have hh := mul_le_mul_of_nonneg_left hSK (Nat.cast_nonneg H : (0 : ℝ) ≤ H)
    have hh' := mul_le_mul_of_nonneg_left hHN hε.le
    nlinarith [hh, hh']
  have hdim : Module.finrank ℝ (normalFunctional ζ).ker + 1 = d :=
    hyperplane_finrank (normalFunctional ζ) w hw
  have hbudget : (Module.finrank ℝ (normalFunctional ζ).ker : ℝ) * ε ≤ 1 :=
    schmidt_step_epsilon_budget (by omega : Module.finrank ℝ (normalFunctional ζ).ker ≤ d)
  have hΓ := latticeHyperplane_isZLattice Λ (normalFunctional ζ)
    ((mem_euclideanDualLattice Λ ζ).mp hζdual) w hwΛ hw
  obtain ⟨β, hmean, hmass⟩ := exists_schmidt_dilated_mean_transfer Λ α ξ ζ w m p q j H N
    hm hq hsplit hζ hζdual hwΛ hw hNpos ht (by positivity) hB hS hL.le
    hε.le hεone hbudget hs hζnorm ha hp hHQ hHBS hK hNH
  exact ⟨ζ, H, β, hζ, hζdual, hΓ, hdim, hH, hHN, hNH, hmean, hmass⟩
end Erdos3
end
section
namespace Erdos3
theorem one_le_power_mul_of_one_le_mul {V F : ℝ} (hV : 1 ≤ V) (hF : 0 ≤ F)
    (h : 1 ≤ V * F) (d : ℕ) : 1 ≤ V ^ (d + 1) * F := by
  calc
    1 ≤ V * F := h
    _ ≤ V ^ d * (V * F) :=
      le_mul_of_one_le_left (mul_nonneg (by linarith) hF) (one_le_pow₀ hV)
    _ = V ^ (d + 1) * F := by rw [pow_succ]; ring
theorem PolynomialIntervalPowerBound.gaussian_mean_iteration
    {j C e D : ℕ} (hW : PolynomialIntervalPowerBound (j + 1) C e)
    {M U V : ℝ} (hM : 1 ≤ M) (hU : 1 ≤ U)
    (hLM : Real.exp 1 * schmidtRadiusFactor D U ≤ M)
    (hV : 2 ≤ V) (hKV : 4 * schmidtStepFactor C e D U + 1 ≤ V)
    (hTV : 2 * Real.exp (4 * Real.pi + 1) * schmidtRadiusFactor D U *
      schmidtStepFactor C e D U ≤ V) (d : ℕ) :
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
      {t : ℝ}, 0 < t → ∀ (α : E) (N : ℕ),
      Module.finrank ℝ E = d → d ≤ D →
      normalizedLatticeGaussian Λ t 0 * M ^ d ≤ U →
      1 ≤ V ^ (d + 1) * latticeGaussianMean Λ t (j + 1) α N := by
  have hVone : 1 ≤ V := by linarith
  have hV0 : 0 ≤ V := by linarith
  have hM0 : 0 ≤ M := by linarith
  induction d with
  | zero =>
    intro E _ _ _ _ _ Λ _ _ t ht α N hdim hd hmass
    rw [latticeGaussianMean_of_finrank_zero Λ hdim]
    simpa using hVone
  | succ d ih =>
    intro E _ _ _ _ _ Λ _ _ t ht α N hdim hd hmass
    have hA := normalizedLatticeGaussian_origin_ge_one Λ ht
    have hA0 : 0 ≤ normalizedLatticeGaussian Λ t 0 := by linarith
    have hAU : normalizedLatticeGaussian Λ t 0 ≤ U := by
      exact (le_mul_of_one_le_right hA0 (one_le_pow₀ hM)).trans hmass
    have hdimD : Module.finrank ℝ E ≤ D := by omega
    have hL := schmidtRadiusFactor_mono hdimD (by linarith : 0 < normalizedLatticeGaussian Λ t 0) hAU
    have hK := schmidtStepFactor_mono C e hdimD hA hAU
    have hF0 := latticeGaussianMean_nonneg Λ t (j + 1) α N
    by_cases hsmall : latticeGaussianMean Λ t (j + 1) α N < 1 / 2
    · by_cases hN : 2 * schmidtStepFactor C e (Module.finrank ℝ E)
          (normalizedLatticeGaussian Λ t 0) ≤ (N : ℝ)
      · obtain ⟨ζ, H, β, hζ, hζdual, hΓ, hdrop, hH, hHN, hNH, hmean, hmass'⟩ :=
          hW.dimension_reduction Λ ht α N hN hsmall
        let : IsZLattice ℝ (latticeHyperplane Λ (normalFunctional ζ)) := hΓ
        have hdim' : Module.finrank ℝ (normalFunctional ζ).ker = d := by omega
        have ht' : 0 < t * (1 + ((Module.finrank ℝ E : ℝ) + 1)⁻¹) ^ 2 := by positivity
        have hLM' : Real.exp 1 * schmidtRadiusFactor (Module.finrank ℝ E)
            (normalizedLatticeGaussian Λ t 0) ≤ M :=
          (mul_le_mul_of_nonneg_left hL (Real.exp_pos 1).le).trans hLM
        have hmassM := hmass'.trans (mul_le_mul_of_nonneg_right hLM' hA0)
        have hinvariant : normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ζ))
            (t * (1 + ((Module.finrank ℝ E : ℝ) + 1)⁻¹) ^ 2) 0 * M ^ d ≤ U := by
          calc
            _ ≤ (M * normalizedLatticeGaussian Λ t 0) * M ^ d :=
              mul_le_mul_of_nonneg_right hmassM (pow_nonneg hM0 _)
            _ = normalizedLatticeGaussian Λ t 0 * M ^ (d + 1) := by rw [pow_succ]; ring
            _ ≤ U := hmass
        have hih := ih (normalFunctional ζ).ker (latticeHyperplane Λ (normalFunctional ζ))
          ht' β H hdim' (by omega) hinvariant
        have hT : 2 * Real.exp (4 * Real.pi + 1) *
            schmidtRadiusFactor (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) *
            schmidtStepFactor C e (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) ≤ V := by
          apply le_trans _ hTV
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hL (by positivity)
          · exact hK
          · exact (schmidtStepFactor_bounds C e (Module.finrank ℝ E) hA).1.trans' (by norm_num)
          · have := (schmidtRadiusFactor_pos D hU).le; positivity
        have hmeanV := hmean.trans (mul_le_mul_of_nonneg_right hT hF0)
        calc
          1 ≤ V ^ (d + 1) * latticeGaussianMean (latticeHyperplane Λ (normalFunctional ζ))
              (t * (1 + ((Module.finrank ℝ E : ℝ) + 1)⁻¹) ^ 2) (j + 1) β H := hih
          _ ≤ V ^ (d + 1) * (V * latticeGaussianMean Λ t (j + 1) α N) :=
            mul_le_mul_of_nonneg_left hmeanV (pow_nonneg hV0 _)
          _ = V ^ (d + 1 + 1) * latticeGaussianMean Λ t (j + 1) α N := by rw [pow_succ]; ring
      · have hzero := hA.trans (latticeGaussianMean_zero_term Λ t j N α)
        have hNV : 2 * (N : ℝ) + 1 ≤ V := by linarith
        have hVF := hzero.trans (mul_le_mul_of_nonneg_right hNV hF0)
        exact one_le_power_mul_of_one_le_mul hVone hF0 hVF (d + 1)
    · have hVF : 1 ≤ V * latticeGaussianMean Λ t (j + 1) α N := by nlinarith
      exact one_le_power_mul_of_one_le_mul hVone hF0 hVF (d + 1)
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem PolynomialIntervalPowerBound.gaussian_mean_lower_bound {j C e : ℕ}
    (hW : PolynomialIntervalPowerBound (j + 1) C e)
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {t : ℝ} (ht : 0 < t) (α : E) (N : ℕ) :
    let A := normalizedLatticeGaussian Λ t 0
    let d := Module.finrank ℝ E
    let M := schmidtMassMultiplier d A
    1 ≤ (schmidtDegreeConstant C e * A ^ (e + 1) * M ^ (d * (e + 1) + 2)) ^ (d + 1) *
      latticeGaussianMean Λ t (j + 1) α N := by
  let A := normalizedLatticeGaussian Λ t 0
  let d := Module.finrank ℝ E
  let M := schmidtMassMultiplier d A
  let U := schmidtMassCeiling d A
  have hA : 1 ≤ A := normalizedLatticeGaussian_origin_ge_one Λ ht
  have hM : 1 ≤ M := schmidtMassMultiplier_ge_one d hA
  have hU : 1 ≤ U := hA.trans (schmidtMassCeiling_ge d hA)
  have hLM := schmidtMassBudget_closes d hA
  obtain ⟨hV, hKV, hTV⟩ := schmidt_uniform_cost_bounds C e d hU hM hLM
  have h := hW.gaussian_mean_iteration hM hU hLM hV hKV hTV d E Λ ht α N rfl le_rfl le_rfl
  have hid : schmidtDegreeConstant C e * U ^ (e + 1) * M ^ 2 =
      schmidtDegreeConstant C e * A ^ (e + 1) * M ^ (d * (e + 1) + 2) := by
    change schmidtDegreeConstant C e * (A * M ^ d) ^ (e + 1) * M ^ 2 = _
    rw [mul_pow, ← pow_mul, pow_add]
    ring
  rw [hid] at h
  exact h
end Erdos3
end
section
namespace Erdos3
noncomputable def schmidtMeanDenominator (C e d : ℕ) (A : ℝ) : ℝ :=
  (schmidtDegreeConstant C e * A ^ (e + 1) *
    (schmidtMassMultiplier d A) ^ (d * (e + 1) + 2)) ^ (d + 1)
theorem schmidtMeanDenominator_pos (C e d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    0 < schmidtMeanDenominator C e d A := by
  have hApos : 0 < A := by linarith
  have hMpos : 0 < schmidtMassMultiplier d A := by
    have := schmidtMassMultiplier_ge_one d hA
    linarith
  unfold schmidtMeanDenominator schmidtDegreeConstant
  positivity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem exists_positive_lattice_approx_of_gaussian_mean
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : E) (j N : ℕ) {t R D : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hD : 0 < D)
    (hmean : 1 ≤ D * latticeGaussianMean Λ t (j + 1) α N)
    (hlength : 2 * D * normalizedLatticeGaussian Λ t 0 < 2 * (N : ℝ) + 1)
    (htail : 2 * D * (Real.exp (-Real.pi * t * R ^ 2 / 2) *
      (2 : ℝ) ^ Module.finrank ℝ E * normalizedLatticeGaussian Λ t 0) < 1) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ v ∈ Λ, ‖(q : ℝ) ^ (j + 1) • α - v‖ < R := by
  obtain ⟨n, hn, hnN, hscore⟩ := exists_nonzero_index_of_gaussian_mean Λ t α j N hD
    (show 0 ≤ Real.exp (-Real.pi * t * R ^ 2 / 2) *
      (2 : ℝ) ^ Module.finrank ℝ E * normalizedLatticeGaussian Λ t 0 from
      mul_nonneg (by positivity) (normalizedLatticeGaussian_nonneg Λ t 0)) hmean hlength htail
  have hnear : ∃ m : Λ, ‖(n : ℝ) ^ (j + 1) • α - (m : E)‖ < R := by
    by_contra! hfar
    exact (normalizedLatticeGaussian_le_of_far Λ ht hR _ hfar).not_gt hscore
  obtain ⟨m, hm⟩ := hnear
  exact exists_positive_monomial_index Λ α (j + 1) N n hn hnN (m : E) m.property hm
theorem PolynomialIntervalPowerBound.lattice_recurrence {j C e : ℕ}
    (hW : PolynomialIntervalPowerBound (j + 1) C e)
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : E) (N : ℕ) {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R)
    (hlength : 2 * schmidtMeanDenominator C e (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) *
      normalizedLatticeGaussian Λ t 0 < 2 * (N : ℝ) + 1)
    (htail : 2 * schmidtMeanDenominator C e (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) *
      (Real.exp (-Real.pi * t * R ^ 2 / 2) * (2 : ℝ) ^ Module.finrank ℝ E *
        normalizedLatticeGaussian Λ t 0) < 1) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ v ∈ Λ, ‖(q : ℝ) ^ (j + 1) • α - v‖ < R := by
  exact exists_positive_lattice_approx_of_gaussian_mean Λ α j N ht hR
    (schmidtMeanDenominator_pos C e _ (normalizedLatticeGaussian_origin_ge_one Λ ht))
    (hW.gaussian_mean_lower_bound Λ ht α N) hlength htail
end Erdos3
end
section
namespace Erdos3
def schmidtRecurrenceExponent (e : ℕ) : ℕ := 15 * (e + 1) + 23
theorem schmidt_recurrence_mass_bounds (d : ℕ) {A X : ℝ}
    (hX : 2 ≤ X) (hd : (d : ℝ) + 1 ≤ X) (hconst : 121 * Real.exp 10 ≤ X)
    (hA : 1 ≤ A) (hAU : A ≤ (1 + 2 * X ^ 8) ^ d) :
    A ≤ X ^ (10 * d) ∧ schmidtMassMultiplier d A ≤ X ^ 5 := by
  have hX0 : 0 ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hX8 : 1 ≤ X ^ 8 := one_le_pow₀ hX1
  have hX2 : 3 ≤ X ^ 2 := by nlinarith
  have hbase : 1 + 2 * X ^ 8 ≤ X ^ 10 := by
    have h := mul_le_mul_of_nonneg_right hX2 (pow_nonneg hX0 8)
    have heq : X ^ 2 * X ^ 8 = X ^ 10 := by ring
    rw [heq] at h
    nlinarith
  have hAX : A ≤ X ^ (10 * d) := by
    calc
      A ≤ (1 + 2 * X ^ 8) ^ d := hAU
      _ ≤ (X ^ 10) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ = _ := (pow_mul X 10 d).symm
  refine ⟨hAX, ?_⟩
  have hApos : 0 < A := by linarith
  have hlogA : Real.log A ≤ (10 * (d : ℝ)) * Real.log X := by
    have h := Real.log_le_log hApos hAX
    simpa only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] using h
  have hdX : (d : ℝ) ≤ X := by linarith
  have hlogX0 := Real.log_nonneg hX1
  have hprod : (d : ℝ) * Real.log X ≤ X ^ 2 := by
    have h := mul_le_mul hdX (Real.log_le_self hX0) hlogX0 hX0
    nlinarith
  have hZ0 : 0 ≤ (d : ℝ) + Real.log A + 1 := by
    have := Real.log_nonneg hA
    positivity
  have hZ : (d : ℝ) + Real.log A + 1 ≤ 11 * X ^ 2 := by nlinarith
  have hsq := pow_le_pow_left₀ hZ0 hZ 2
  calc
    schmidtMassMultiplier d A ≤ Real.exp 10 * (11 * X ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
    _ = (121 * Real.exp 10) * X ^ 4 := by ring
    _ ≤ X * X ^ 4 := mul_le_mul_of_nonneg_right hconst (pow_nonneg hX0 4)
    _ = X ^ 5 := by ring
theorem schmidt_recurrence_denominator_bound (C e d : ℕ) {A X : ℝ}
    (hX : 2 ≤ X) (hA : 1 ≤ A) (hc : schmidtDegreeConstant C e ≤ X)
    (hAX : A ≤ X ^ (10 * d)) (hMX : schmidtMassMultiplier d A ≤ X ^ 5) :
    2 * schmidtMeanDenominator C e d A * (2 : ℝ) ^ d * A ≤
      X ^ (schmidtRecurrenceExponent e * (d + 1) ^ 2) := by
  have hX0 : 0 ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hc0 : 0 ≤ schmidtDegreeConstant C e := by unfold schmidtDegreeConstant; positivity
  have hM0 : 0 ≤ schmidtMassMultiplier d A := by unfold schmidtMassMultiplier; positivity
  have hinner : schmidtDegreeConstant C e * A ^ (e + 1) *
      schmidtMassMultiplier d A ^ (d * (e + 1) + 2) ≤ X ^ (15 * d * (e + 1) + 11) := by
    have hmul := mul_le_mul (mul_le_mul hc (pow_le_pow_left₀ hA0 hAX (e + 1))
      (pow_nonneg hA0 _) hX0)
      (pow_le_pow_left₀ hM0 hMX (d * (e + 1) + 2))
      (pow_nonneg hM0 _) (by positivity)
    calc
      _ ≤ X * (X ^ (10 * d)) ^ (e + 1) * (X ^ 5) ^ (d * (e + 1) + 2) := hmul
      _ = X ^ (15 * d * (e + 1) + 11) := by
        rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
        congr 1
        ring
  have hD := pow_le_pow_left₀ (by positivity) hinner (d + 1)
  change schmidtMeanDenominator C e d A ≤ (X ^ (15 * d * (e + 1) + 11)) ^ (d + 1) at hD
  rw [← pow_mul] at hD
  have hD0 := (schmidtMeanDenominator_pos C e d hA).le
  have htwo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hX d
  have htotal := mul_le_mul (mul_le_mul (mul_le_mul hX hD hD0 hX0) htwo
    (by positivity) (by positivity)) hAX hA0 (by positivity)
  calc
    _ ≤ X * X ^ ((15 * d * (e + 1) + 11) * (d + 1)) * X ^ d * X ^ (10 * d) := htotal
    _ = X ^ (((15 * d * (e + 1) + 11) * (d + 1) + 1) + d + 10 * d) := by
      rw [← pow_succ', ← pow_add, ← pow_add]
    _ ≤ _ := by
      apply pow_le_pow_right₀ hX1
      unfold schmidtRecurrenceExponent
      nlinarith
end Erdos3
end
section
namespace Erdos3
theorem monomial_recurrence_tail_budget (p d : ℕ) {X R : ℝ}
    (hX : 2 ≤ X) (hd : (d : ℝ) + 1 ≤ X) (hp : (p : ℝ) ≤ X)
    (hXR : 1 ≤ X * R) :
    X ^ (p * (d + 1) ^ 2) * Real.exp (-Real.pi * X ^ 8 * R ^ 2 / 2) < 1 := by
  have hX0 : 0 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlog : Real.log X ≤ X := Real.log_le_self hX0
  have hsq := pow_le_pow_left₀ (show 0 ≤ (d : ℝ) + 1 by positivity) hd 2
  have hdegree : (p : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ X ^ 3 := by
    have h := mul_le_mul hp hsq (sq_nonneg _) hX0
    nlinarith
  have hexponent : ((p * (d + 1) ^ 2 : ℕ) : ℝ) * Real.log X ≤ X ^ 4 := by
    have h := mul_le_mul hdegree hlog hlog0 (pow_nonneg hX0 3)
    push_cast
    nlinarith
  have hpower : X ^ (p * (d + 1) ^ 2) ≤ Real.exp (X ^ 4) := by
    calc
      _ = Real.exp (((p * (d + 1) ^ 2 : ℕ) : ℝ) * Real.log X) := by
        rw [Real.exp_nat_mul, Real.exp_log hXpos]
      _ ≤ _ := Real.exp_le_exp.mpr hexponent
  have hXR2 : 1 ≤ (X * R) ^ 2 := one_le_pow₀ hXR
  have henergy : X ^ 6 ≤ X ^ 8 * R ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hXR2 (pow_nonneg hX0 6)
    nlinarith [show X ^ 6 * (X * R) ^ 2 = X ^ 8 * R ^ 2 by ring]
  have h6 : 4 * X ^ 4 ≤ X ^ 6 := by
    have hx2 : (4 : ℝ) ≤ X ^ 2 := by nlinarith
    have h := mul_le_mul_of_nonneg_right hx2 (pow_nonneg hX0 4)
    nlinarith [show X ^ 2 * X ^ 4 = X ^ 6 by ring]
  have hnegative : X ^ 4 + (-Real.pi * X ^ 8 * R ^ 2 / 2) < 0 := by
    have hE0 : 0 ≤ X ^ 8 * R ^ 2 := by positivity
    have hpi := mul_nonneg (show 0 ≤ Real.pi - 3 by linarith [Real.pi_gt_three]) hE0
    have h4 : 0 < X ^ 4 := pow_pos hXpos _
    nlinarith
  calc
    _ ≤ Real.exp (X ^ 4) * Real.exp (-Real.pi * X ^ 8 * R ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hpower (Real.exp_pos _).le
    _ = Real.exp (X ^ 4 + (-Real.pi * X ^ 8 * R ^ 2 / 2)) := (Real.exp_add _ _).symm
    _ < 1 := Real.exp_lt_one_iff.mpr hnegative
theorem schmidt_recurrence_numeric_conditions (C e d N : ℕ) {A X R : ℝ}
    (hX : 2 ≤ X) (hd : (d : ℝ) + 1 ≤ X) (hp : (schmidtRecurrenceExponent e : ℝ) ≤ X)
    (hconst : 121 * Real.exp 10 ≤ X) (hc : schmidtDegreeConstant C e ≤ X)
    (hXR : 1 ≤ X * R) (hA : 1 ≤ A) (hAU : A ≤ (1 + 2 * X ^ 8) ^ d)
    (hN : X ^ (schmidtRecurrenceExponent e * (d + 1) ^ 2) ≤ N) :
    2 * schmidtMeanDenominator C e d A * A < 2 * (N : ℝ) + 1 ∧
      2 * schmidtMeanDenominator C e d A *
        (Real.exp (-Real.pi * X ^ 8 * R ^ 2 / 2) * (2 : ℝ) ^ d * A) < 1 := by
  obtain ⟨hAX, hMX⟩ := schmidt_recurrence_mass_bounds d hX hd hconst hA hAU
  have hbound := schmidt_recurrence_denominator_bound C e d hX hA hc hAX hMX
  have hD0 := (schmidtMeanDenominator_pos C e d hA).le
  have hA0 : 0 ≤ A := by linarith
  constructor
  · have htwo : 1 ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left htwo (show 0 ≤ 2 * schmidtMeanDenominator C e d A * A by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  · have hmul := mul_le_mul_of_nonneg_right hbound
      (Real.exp_pos (-Real.pi * X ^ 8 * R ^ 2 / 2)).le
    have htail := monomial_recurrence_tail_budget (schmidtRecurrenceExponent e) d hX hd hp hXR
    nlinarith
end Erdos3
end
section
namespace Erdos3
noncomputable def schmidtRecurrenceBase (C e : ℕ) : ℝ :=
  2 + 121 * Real.exp 10 + schmidtDegreeConstant C e + schmidtRecurrenceExponent e
theorem schmidtRecurrenceBase_bounds (C e : ℕ) :
    2 ≤ schmidtRecurrenceBase C e ∧ 121 * Real.exp 10 ≤ schmidtRecurrenceBase C e ∧
      schmidtDegreeConstant C e ≤ schmidtRecurrenceBase C e ∧
      (schmidtRecurrenceExponent e : ℝ) ≤ schmidtRecurrenceBase C e := by
  have hc : 0 ≤ schmidtDegreeConstant C e := by unfold schmidtDegreeConstant; positivity
  have hp : (0 : ℝ) ≤ schmidtRecurrenceExponent e := Nat.cast_nonneg _
  have he := (Real.exp_pos (10 : ℝ)).le
  unfold schmidtRecurrenceBase
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith
theorem PolynomialIntervalPowerBound.simultaneous_monomial_recurrence_at_scale
    {j C e : ℕ} (hW : PolynomialIntervalPowerBound (j + 1) C e)
    {ι : Type*} [Fintype ι] (α : ι → ℝ) (N : ℕ) {X R : ℝ}
    (hX : schmidtRecurrenceBase C e ≤ X) (hd : (Fintype.card ι : ℝ) + 1 ≤ X)
    (hR : 0 < R) (hXR : 1 ≤ X * R)
    (hN : X ^ (schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2) ≤ N) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ m : ι → ℤ, ∀ i, |(q : ℝ) ^ (j + 1) * α i - m i| < R := by
  obtain ⟨h2, hconst, hc, hp⟩ := schmidtRecurrenceBase_bounds C e
  have hXpos : 0 < X := by linarith
  have ht : 0 < X ^ 8 := pow_pos hXpos _
  let a : EuclideanSpace ℝ ι := WithLp.toLp 2 α
  have hA := normalizedLatticeGaussian_origin_ge_one (standardEuclideanLattice ι) ht
  have hAU := standardLatticeGaussian_origin_bound ι ht
  obtain ⟨hlength, htail⟩ := schmidt_recurrence_numeric_conditions C e (Fintype.card ι) N
    (h2.trans hX) hd (hp.trans hX) (hconst.trans hX) (hc.trans hX) hXR hA hAU hN
  obtain ⟨q, hq, hqN, v, hv, hclose⟩ := hW.lattice_recurrence (standardEuclideanLattice ι) a N ht hR.le
    (by simpa only [finrank_euclideanSpace] using hlength)
    (by simpa only [finrank_euclideanSpace] using htail)
  choose m hm using (mem_standardEuclideanLattice ι v).mp hv
  refine ⟨q, hq, hqN, m, fun i => ?_⟩
  calc
    |(q : ℝ) ^ (j + 1) * α i - m i| = ‖((q : ℝ) ^ (j + 1) • a - v) i‖ := by
      change _ = |(q : ℝ) ^ (j + 1) * α i - v i|
      rw [hm i]
    _ ≤ ‖(q : ℝ) ^ (j + 1) • a - v‖ := PiLp.norm_apply_le _ i
    _ < R := hclose
theorem PolynomialIntervalPowerBound.simultaneous_monomial_recurrence
    {j C e : ℕ} (hW : PolynomialIntervalPowerBound (j + 1) C e)
    {ι : Type*} [Fintype ι] (α : ι → ℝ) (N : ℕ) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1)
    (hN : (schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / R) ^
      (schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2) ≤ N) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ m : ι → ℤ, ∀ i, |(q : ℝ) ^ (j + 1) * α i - m i| < R := by
  have hK := (schmidtRecurrenceBase_bounds C e).1
  have hd : (1 : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) (Fintype.card ι); linarith
  have hK0 : 0 ≤ schmidtRecurrenceBase C e := by linarith
  have hd0 : 0 ≤ (Fintype.card ι : ℝ) + 1 := by linarith
  have hbase : schmidtRecurrenceBase C e ≤
      schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / R := by
    apply (le_div_iff₀ hR).mpr
    nlinarith
  have hdim : (Fintype.card ι : ℝ) + 1 ≤
      schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / R := by
    apply (le_div_iff₀ hR).mpr
    nlinarith
  have hprod : 1 ≤ (schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / R) * R := by
    rw [div_mul_cancel₀ _ hR.ne']
    nlinarith
  exact hW.simultaneous_monomial_recurrence_at_scale α N hbase hdim hR hprod hN
theorem simultaneous_monomial_recurrence (j : ℕ) :
    ∃ (K : ℝ) (p : ℕ), 1 ≤ K ∧ 0 < p ∧
      ∀ (ι : Type*) [Fintype ι] (α : ι → ℝ) (N : ℕ) (R : ℝ), 0 < R → R ≤ 1 →
        (K * ((Fintype.card ι : ℝ) + 1) / R) ^ (p * (Fintype.card ι + 1) ^ 2) ≤ N →
        ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ m : ι → ℤ, ∀ i, |(q : ℝ) ^ (j + 1) * α i - m i| < R := by
  obtain ⟨C, e, hC, he, hW⟩ := polynomial_weyl_inverse_power_interval j
  refine ⟨schmidtRecurrenceBase C e, schmidtRecurrenceExponent e,
    (show 1 ≤ schmidtRecurrenceBase C e by linarith [(schmidtRecurrenceBase_bounds C e).1]), ?_, ?_⟩
  · unfold schmidtRecurrenceExponent
    omega
  · intro ι _ α N R hR hR1 hN
    exact hW.simultaneous_monomial_recurrence α N hR hR1 hN
end Erdos3
end
section
namespace Erdos3
open Polynomial
theorem PolynomialIntervalPowerBound.polynomial_coordinate_reduction
    {j C e : ℕ} (hW : PolynomialIntervalPowerBound (j + 1) C e)
    {ι : Type*} [Fintype ι] (P : ι → Polynomial ℝ)
    (hP : ∀ i, (P i).natDegree ≤ j + 1) (H : ℕ) (hH : 0 < H)
    (hsize : schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) ≤ H) :
    ∃ q : ℕ, 0 < q ∧
      q ≤ H ^ ((j + 3) * schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2) ∧
      ∃ m : ι → ℤ, ∀ a : ℝ, ∃ R : ι → Polynomial ℝ,
        (∀ i, (R i).natDegree ≤ j) ∧ ∀ n < H, ∀ i,
          |(P i).eval (a + q * n) -
            ((R i).eval (n : ℝ) + ((m i * (n : ℤ) ^ (j + 1) : ℤ) : ℝ))| ≤ 1 / (H : ℝ) := by
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  let τ := 1 / (H : ℝ) ^ (j + 2)
  let Q := H ^ ((j + 3) * schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ1 : τ ≤ 1 := by
    dsimp [τ]
    have hp : (1 : ℝ) ≤ (H : ℝ) ^ (j + 2) := one_le_pow₀ hH1
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp
  have hbase : schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / τ ≤ (H : ℝ) ^ (j + 3) := by
    dsimp [τ]
    rw [one_div, div_inv_eq_mul]
    exact (mul_le_mul_of_nonneg_right hsize (pow_nonneg hHR.le (j + 2))).trans_eq
      (pow_succ' (H : ℝ) (j + 2)).symm
  have hQ : (schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / τ) ^
      (schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2) ≤ (Q : ℝ) := by
    have hnonneg : 0 ≤ schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / τ := by
      have := (schmidtRecurrenceBase_bounds C e).1
      positivity
    have h := pow_le_pow_left₀ hnonneg hbase (schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2)
    simpa only [Q, Nat.cast_pow, ← pow_mul, Nat.mul_assoc] using h
  obtain ⟨q, hq, hqQ, m, hm⟩ := hW.simultaneous_monomial_recurrence
    (fun i => (P i).coeff (j + 1)) Q hτ hτ1 hQ
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨q, hq, hqQ, m, fun a => ⟨(fun i => affinePhaseRemainder (P i) (j + 1) a q),
    (fun i => affinePhaseRemainder_degree (P i) (hP i) a q hqR), ?_⟩⟩
  intro n hn i
  have hm' : |(P i).coeff (j + 1) * (q : ℝ) ^ (j + 1) - m i| ≤ τ := by
    simpa only [mul_comm] using (hm i).le
  have h := affinePhaseRemainder_error (P i) (hP i) a q hqR (m i) hτ.le hm' hn
  have hid : τ * (H : ℝ) ^ (j + 1) = 1 / (H : ℝ) := by
    dsimp [τ]
    rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
    field_simp
  simpa only [hid] using h
end Erdos3
end
section
namespace Erdos3
open Polynomial
open scoped NNReal
end Erdos3
end
section
namespace Erdos3
universe u
open Polynomial
def PolynomialCoordinatePartitionBound (k : ℕ) (K : ℝ) (p : ℕ) : Prop :=
  ∀ (ι : Type u) [Fintype ι] (P : ι → Polynomial ℝ),
    (∀ i, (P i).natDegree ≤ k) → ∀ (N H : ℕ), 0 < H →
    K * ((Fintype.card ι : ℝ) + 1) ≤ H →
    H ^ (p * (Fintype.card ι + 1) ^ (2 * k)) ≤ N →
    ∃ (Q : FiniteProgressionPartition N) (z : Q.Label → ι → ℝ) (m : Q.Label → ℕ → ι → ℤ),
      Fintype.card Q.Label * H ≤ 2 ^ k * N ∧
      ∀ i n, n < Q.length i → ∀ j,
        |(P j).eval ((Q.start i + Q.step i * n : ℕ) : ℝ) - m i n j - z i j| ≤ (k : ℝ) / H
theorem PolynomialCoordinatePartitionBound.step {k p C e : ℕ} {K : ℝ}
    (hp : 0 < p) (hpartition : PolynomialCoordinatePartitionBound.{u} k K p)
    (hW : PolynomialIntervalPowerBound (k + 1) C e) :
    PolynomialCoordinatePartitionBound.{u} (k + 1) (max K (schmidtRecurrenceBase C e))
      (p * ((k + 3) * schmidtRecurrenceExponent e + 1)) := by
  intro ι _ P hP N H hH hscale hsize
  let d := Fintype.card ι
  let r := p * (d + 1) ^ (2 * k)
  let T := H ^ r
  have hr : 0 < r := Nat.mul_pos hp (pow_pos (by omega : 0 < d + 1) _)
  have hT : 0 < T := pow_pos hH _
  have hHT : H ≤ T := by
    simpa only [pow_one] using (show H ^ 1 ≤ H ^ r from pow_le_pow_right₀ (by omega) (by omega))
  have hscaleK : K * ((Fintype.card ι : ℝ) + 1) ≤ H :=
    (mul_le_mul_of_nonneg_right (le_max_left K _) (by positivity)).trans hscale
  have hscaleW : schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) ≤ T := by
    have h := (mul_le_mul_of_nonneg_right (le_max_right K _) (by positivity)).trans hscale
    exact h.trans (by exact_mod_cast hHT)
  have hsizeT : T ^ (((k + 3) * schmidtRecurrenceExponent e * (d + 1) ^ 2) + 1) ≤ N := by
    apply le_trans _ hsize
    change (H ^ r) ^ _ ≤ H ^ _
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by omega) (polynomial_partition_exponent_step k p (schmidtRecurrenceExponent e) d)
  obtain ⟨q, hq, hqbound, top, hreduce⟩ := hW.polynomial_coordinate_reduction P hP T hT hscaleW
  have hfit : q * T ≤ N := by
    calc
      _ ≤ T ^ ((k + 3) * schmidtRecurrenceExponent e * (d + 1) ^ 2) * T :=
        Nat.mul_le_mul_right T hqbound
      _ = T ^ (((k + 3) * schmidtRecurrenceExponent e * (d + 1) ^ 2) + 1) := (pow_succ _ _).symm
      _ ≤ N := hsizeT
  let B := FiniteProgressionPartition.blocks N q T hq hT
  have hBlength (i : B.Label) : B.length i ≤ T := truncatedProgressionLength_le _ _ _ _
  have hBcard : Fintype.card B.Label * T ≤ 2 * N := progressionBlock_label_count_mul_le_twice hfit
  choose R hRdegree hRerror using (fun i : B.Label => hreduce (B.start i : ℝ))
  have hlocal (i : B.Label) := hpartition ι (R i) (hRdegree i) T H hH hscaleK le_rfl
  choose Q z m hQcard hQerror using hlocal
  let child (i : B.Label) := (Q i).restrict (B.length i) (hBlength i)
  let result := B.bind child
  let index (i : result.Label) (n : ℕ) := (child i.1).start i.2 + (child i.1).step i.2 * n
  let integers (i : result.Label) (n : ℕ) (j : ι) : ℤ :=
    top j * (index i n : ℤ) ^ (k + 1) + m i.1 i.2 n j
  refine ⟨result, (fun i => z i.1 i.2), integers, ?_, ?_⟩
  · have hchild (i : B.Label) : Fintype.card (child i).Label * H ≤ 2 ^ k * T := hQcard i
    calc
      Fintype.card result.Label * H ≤ Fintype.card B.Label * (2 ^ k * T) :=
        B.bind_card_mul_le child H _ hchild
      _ = 2 ^ k * (Fintype.card B.Label * T) := by ring
      _ ≤ 2 ^ k * (2 * N) := Nat.mul_le_mul_left _ hBcard
      _ = 2 ^ (k + 1) * N := by rw [pow_succ]; ring
  · rintro ⟨i, j⟩ n hn a
    let s := index ⟨i, j⟩ n
    have hsB : s < B.length i := (child i).point_lt j hn
    have hsT : s < T := hsB.trans_le (hBlength i)
    have houter := hRerror i s hsT a
    have hnQ : n < (Q i).length j := hn.trans_le ((Q i).restrict_length_le _ (hBlength i) j)
    have hinner := hQerror i j n hnQ a
    change |(R i a).eval (s : ℝ) - m i j n a - z i j a| ≤ (k : ℝ) / H at hinner
    have hindex : result.start ⟨i, j⟩ + result.step ⟨i, j⟩ * n = B.start i + q * s := by
      change (B.start i + q * (child i).start j) + (q * (child i).step j) * n = _
      dsimp [s, index]
      ring
    rw [hindex]
    have houter' : |(P a).eval ((B.start i + q * s : ℕ) : ℝ) -
        ((R i a).eval (s : ℝ) + ((top a * (s : ℤ) ^ (k + 1) : ℤ) : ℝ))| ≤ 1 / (T : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_mul] using houter
    have hid : (P a).eval ((B.start i + q * s : ℕ) : ℝ) - integers ⟨i, j⟩ n a - z i j a =
        ((P a).eval ((B.start i + q * s : ℕ) : ℝ) -
          ((R i a).eval (s : ℝ) + ((top a * (s : ℤ) ^ (k + 1) : ℤ) : ℝ))) +
        ((R i a).eval (s : ℝ) - m i j n a - z i j a) := by
      dsimp [integers, s]
      push_cast
      ring
    rw [hid]
    calc
      _ ≤ |(P a).eval ((B.start i + q * s : ℕ) : ℝ) -
          ((R i a).eval (s : ℝ) + ((top a * (s : ℤ) ^ (k + 1) : ℤ) : ℝ))| +
          |(R i a).eval (s : ℝ) - m i j n a - z i j a| := abs_add_le _ _
      _ ≤ 1 / (T : ℝ) + (k : ℝ) / H := add_le_add houter' hinner
      _ ≤ _ := by simpa only [mul_one] using polynomial_partition_error_step k (by norm_num : (0 : ℝ) ≤ 1) hH hHT
end Erdos3
end
end OAI
end
section
namespace LeanProofs.GowersSzemeredi
theorem centered_monomial_of_integer_approximation {N q k : Nat} [NeZero N]
    (a : ZMod N) (b : Int) {R : Real}
    (h : |(q : Real) ^ k * ((a.valMinAbs : Real) / N) - b| < R) :
    (centeredAbs ((q : ZMod N) ^ k * a) : Real) < R * N := by
  let E : Int := (q : Int) ^ k * a.valMinAbs - b * N
  have hN : (0 : Real) < N := by exact_mod_cast NeZero.pos N
  have hcast : (E : ZMod N) = (q : ZMod N) ^ k * a := by
    simp [E, ZMod.coe_valMinAbs]
  have hE : (E : Real) = N * ((q : Real) ^ k * ((a.valMinAbs : Real) / N) - b) := by
    dsimp [E]
    push_cast
    field_simp
  have hcenter : (centeredAbs (E : ZMod N) : Real) ≤ (E.natAbs : Real) := by
    exact_mod_cast recurrence_centeredAbs_intCast_le (N := N) E
  rw [hcast] at hcenter
  calc
    _ ≤ (E.natAbs : Real) := hcenter
    _ = |(E : Real)| := by simp
    _ = N * |(q : Real) ^ k * ((a.valMinAbs : Real) / N) - b| := by
      rw [hE, abs_mul, abs_of_pos hN]
    _ < N * R := mul_lt_mul_of_pos_left h hN
    _ = R * N := mul_comm _ _
def UniformModularMonomialRecurrence (k : Nat) (K : Real) (p : Nat) : Prop :=
  ∀ (N : Nat) [NeZero N] (ι : Type) [Fintype ι]
    (a : ι → ZMod N) (M : Nat) (R : Real), 0 < R → R ≤ 1 →
    (K * ((Fintype.card ι : Real) + 1) / R) ^
      (p * (Fintype.card ι + 1) ^ 2) ≤ M →
    ∀ j : Fin k, ∃ q : Nat, 0 < q ∧ q ≤ M ∧ ∀ i,
      (centeredAbs ((q : ZMod N) ^ (j.val + 1) * a i) : Real) < R * N
end LeanProofs.GowersSzemeredi
end
section
namespace LeanProofs.GowersSzemeredi
theorem diameterAtMost_add_image {N : Nat} {X : Type*} [DecidableEq X]
    (A : Finset X) (f g : X → ZMod N) {s t : Nat}
    (hf : diameterAtMost (A.image f) s) (hg : diameterAtMost (A.image g) t) :
    diameterAtMost (A.image fun x => f x + g x) (s + t) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (ha (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hb (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
  apply Finset.mem_image.mpr
  refine ⟨⟨(i : Nat) + j, by
    change (i : Nat) + j < s + t + 1
    have hi : (i : Nat) < s + 1 := i.isLt
    have hj : (j : Nat) < t + 1 := j.isLt
    omega⟩, Finset.mem_univ _, ?_⟩
  change a + b + ((i : Nat) + (j : Nat) : Nat) * (1 : ZMod N) = f x + g x
  have hi' : a + (i : Nat) = f x := by simpa [modInterval] using hi
  have hj' : b + (j : Nat) = g x := by simpa [modInterval] using hj
  rw [← hi', ← hj']
  push_cast
  ring
theorem diameterAtMostReal_add_image {N : Nat} {X : Type*} [DecidableEq X]
    (A : Finset X) (f g : X → ZMod N) {s t : Real}
    (hf : diameterAtMostReal (A.image f) s) (hg : diameterAtMostReal (A.image g) t) :
    diameterAtMostReal (A.image fun x => f x + g x) (s + t) := by
  obtain ⟨d, hd, hds⟩ := hf
  obtain ⟨e, he, het⟩ := hg
  refine ⟨d + e, diameterAtMost_add_image A f g hd he, ?_⟩
  push_cast
  exact add_le_add hds het
theorem diameterAtMost_bounded_multiples {N : Nat} [NeZero N]
    {X : Type*} [DecidableEq X] (A : Finset X) (a : ZMod N)
    (w : X → Nat) (L : Nat) (hw : ∀ x, x ∈ A → w x ≤ L) :
    diameterAtMost (A.image fun x => a * (w x : ZMod N)) (L * centeredAbs a) := by
  obtain ⟨b, idx, hidx⟩ : ∃ b : ZMod N, ∃ idx : X → Nat, ∀ x ∈ A,
      idx x ≤ L * centeredAbs a ∧ b + (idx x : ZMod N) * 1 = a * w x := by
    have hcast := ZMod.natCast_natAbs_valMinAbs a
    unfold centeredAbs
    split at hcast
    · exact ⟨0, fun x => w x * a.valMinAbs.natAbs, fun x hx =>
        ⟨Nat.mul_le_mul_right _ (hw x hx), by rw [Nat.cast_mul, hcast]; ring⟩⟩
    · exact ⟨a * L, fun x => (L - w x) * a.valMinAbs.natAbs, fun x hx =>
        ⟨Nat.mul_le_mul_right _ (Nat.sub_le _ _), by
          rw [Nat.cast_mul, Nat.cast_sub (hw x hx), hcast]; ring⟩⟩
  refine ⟨b, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨⟨idx x, Nat.lt_succ_of_le (hidx x hx).1⟩, Finset.mem_univ _,
    (hidx x hx).2⟩
end LeanProofs.GowersSzemeredi
end
section
open scoped BigOperators
open Finset
namespace LeanProofs.GowersSzemeredi
def MonomialFamilyClosed {ι : Type*} (F : Finset (Finset ι)) : Prop :=
  ∀ S ∈ F, ∀ T, T ⊆ S → T ∈ F
def multiaffineEval {ι R : Type*} [CommRing R]
    (F : Finset (Finset ι)) (c : Finset ι → R) (x : ι → R) : R :=
  ∑ S ∈ F, c S * ∏ i ∈ S, x i
def multiaffineAffineCoeff {ι R : Type*} [DecidableEq ι] [CommRing R]
    (F : Finset (Finset ι)) (c : Finset ι → R) (a : ι → R) (d : R)
    (T : Finset ι) : R :=
  d ^ T.card * ∑ S ∈ F, if T ⊆ S then c S * ∏ i ∈ S \ T, a i else 0
theorem multiaffine_monomial_affine {ι R : Type*} [DecidableEq ι] [CommRing R]
    (S : Finset ι) (a x : ι → R) (d : R) :
    (∏ i ∈ S, (a i + d * x i)) =
      ∑ T ∈ S.powerset, (d ^ T.card * ∏ i ∈ S \ T, a i) * ∏ i ∈ T, x i := by
  rw [show (fun i => a i + d * x i) = (fun i => d * x i + a i) by funext i; ring, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  ring
theorem multiaffineEval_affine {ι R : Type*} [DecidableEq ι] [CommRing R]
    (F : Finset (Finset ι)) (hF : MonomialFamilyClosed F)
    (c : Finset ι → R) (a x : ι → R) (d : R) :
    multiaffineEval F c (fun i => a i + d * x i) =
      multiaffineEval F (multiaffineAffineCoeff F c a d) x := by
  unfold multiaffineEval multiaffineAffineCoeff
  simp_rw [multiaffine_monomial_affine, Finset.mul_sum]
  refine (Finset.sum_comm' (t' := F) (s' := fun T => F.filter (T ⊆ ·)) fun S T => ?_).trans
    (Finset.sum_congr rfl fun T _ => ?_)
  · simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun h => ⟨h, hF S h.1 T h.2⟩, fun h => h.1⟩
  · rw [Finset.sum_mul, Finset.sum_filter]
    exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
theorem multiaffineAffineCoeff_maximal {ι R : Type*} [DecidableEq ι] [CommRing R]
    (F : Finset (Finset ι)) (A : Finset ι) (hA : A ∈ F)
    (hmax : ∀ S ∈ F, A ⊆ S → S = A)
    (c : Finset ι → R) (a : ι → R) (d : R) :
    multiaffineAffineCoeff F c a d A = c A * d ^ A.card := by
  unfold multiaffineAffineCoeff
  rw [Finset.sum_eq_single A]
  · simp [mul_comm]
  · intro S hS hSA
    have hnot : ¬ A ⊆ S := fun h => hSA (hmax S hS h)
    simp [hnot]
  · exact fun h => (h hA).elim
theorem MonomialFamilyClosed.erase_maximal {ι : Type*} [DecidableEq ι]
    {F : Finset (Finset ι)} (hF : MonomialFamilyClosed F) (A : Finset ι)
    (hmax : ∀ S ∈ F, A ⊆ S → S = A) : MonomialFamilyClosed (F.erase A) := by
  intro S hS T hTS
  obtain ⟨hSA, hSF⟩ := Finset.mem_erase.mp hS
  apply Finset.mem_erase.mpr
  refine ⟨?_, hF S hSF T hTS⟩
  intro hTA
  subst T
  exact hSA (hmax S hSF hTS)
theorem multiaffine_affine_height_drop {ι R : Type*} [DecidableEq ι] [CommRing R]
    (F : Finset (Finset ι)) (hF : MonomialFamilyClosed F)
    (A : Finset ι) (hA : A ∈ F) (hmax : ∀ S ∈ F, A ⊆ S → S = A)
    (c : Finset ι → R) (a x : ι → R) (d : R) :
    multiaffineEval F c (fun i => a i + d * x i) =
      c A * d ^ A.card * (∏ i ∈ A, x i) +
        multiaffineEval (F.erase A) (multiaffineAffineCoeff F c a d) x := by
  rw [multiaffineEval_affine F hF]
  unfold multiaffineEval
  rw [← Finset.add_sum_erase _ _ hA, multiaffineAffineCoeff_maximal F A hA hmax]
theorem monomialFamily_exists_maximal {ι : Type*} [DecidableEq ι]
    (F : Finset (Finset ι)) (hF : F.Nonempty) :
    ∃ A ∈ F, ∀ S ∈ F, A ⊆ S → S = A := by
  obtain ⟨A, hA, hmax⟩ := F.exists_max_image Finset.card hF
  refine ⟨A, hA, ?_⟩
  intro S hS hAS
  exact (Finset.eq_of_subset_of_card_le hAS (hmax S hS)).symm
def boolMonomialEquiv (k : Nat) : (Fin k → Bool) ≃ Finset (Fin k) where
  toFun e := Finset.univ.filter fun i => e i
  invFun S := fun i => decide (i ∈ S)
  left_inv e := by funext i; simp
  right_inv S := by ext i; simp
theorem isMultilinear_iff_multiaffineEval {N k : Nat} (mu : Point N k → ZMod N) :
    IsMultilinear mu ↔ ∃ c : Finset (Fin k) → ZMod N,
      ∀ x, mu x = multiaffineEval Finset.univ c x := by
  have hprod (e : Fin k → Bool) (x : Point N k) :
      (∏ i ∈ boolMonomialEquiv k e, x i) = ∏ i, if e i then x i else 1 := by
    simp [boolMonomialEquiv, Finset.prod_filter]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun S => c ((boolMonomialEquiv k).symm S), ?_⟩
    intro x
    rw [hc, multiaffineEval, ← (boolMonomialEquiv k).sum_comp]
    apply Finset.sum_congr rfl
    intro e _
    simp only [Equiv.symm_apply_apply, hprod]
  · rintro ⟨c, hc⟩
    refine ⟨fun e => c (boolMonomialEquiv k e), ?_⟩
    intro x
    rw [hc, multiaffineEval, ← (boolMonomialEquiv k).sum_comp]
    apply Finset.sum_congr rfl
    intro e _
    rw [hprod]
theorem diameterAtMost_multiaffine_monomial {N k u : Nat} [NeZero N]
    (B : Finset (Fin k → Nat)) (S : Finset (Fin k)) (a : ZMod N)
    (hB : ∀ x ∈ B, ∀ i ∈ S, x i ≤ u) :
    diameterAtMost (B.image fun x => a * ∏ i ∈ S, (x i : ZMod N))
      (u ^ S.card * centeredAbs a) := by
  have hprod (x : Fin k → Nat) (hx : x ∈ B) : (∏ i ∈ S, x i) ≤ u ^ S.card := by
    calc
      (∏ i ∈ S, x i) ≤ ∏ _i ∈ S, u := Finset.prod_le_prod' (hB x hx)
      _ = u ^ S.card := Finset.prod_const _
  simpa only [Nat.cast_prod] using
    diameterAtMost_bounded_multiples B a (fun x => ∏ i ∈ S, x i) (u ^ S.card) hprod
end LeanProofs.GowersSzemeredi
end
section
open scoped BigOperators
open Finset
namespace LeanProofs.GowersSzemeredi
theorem diameterAtMost_indexModel_monomial {N k u : Nat} [NeZero N]
    (P : Box N k) (S : Finset (Fin k)) (a : ZMod N)
    (hlen : ∀ i, (P.axis i).length ≤ u) :
    diameterAtMost ((boxIndexModel P).carrier.image fun x => a * ∏ i ∈ S, x i)
      (u ^ S.card * centeredAbs a) := by
  have h := diameterAtMost_multiaffine_monomial (boxIndexSet (boxIndexModel P)) S a
    (fun x hx i _ => (Finset.mem_range.mp (Fintype.mem_piFinset.mp hx i)).le.trans (hlen i))
  rw [Box.carrier_eq_index_image, Finset.image_image]
  simpa [Function.comp_def, boxIndexPoint, boxIndexModel, modInterval] using h
end LeanProofs.GowersSzemeredi
end
section
open scoped BigOperators
open Finset
namespace LeanProofs.GowersSzemeredi
theorem simultaneous_multiaffine_box_height_step {N k : Nat} [NeZero N]
    (hk : 0 < k) (F : Finset (Finset (Fin k))) (hF : MonomialFamilyClosed F)
    (A : Finset (Fin k)) (hA : A ∈ F) (hmax : ∀ S ∈ F, A ⊆ S → S = A)
    (q : Nat) (c : Fin q → Finset (Fin k) → ZMod N) (P : Box N k) (hP : P.IsProper)
    (p u : Nat) (hp : 0 < p) (hu : 1 ≤ u) (hsize : p * u ^ 2 ≤ P.width)
    (W D E : Real) (hW : 0 < W)
    (hcoeff : ∀ a, (u : Real) ^ A.card *
      centeredAbs (c a A * ((p : ZMod N) * P.commonDiff) ^ A.card) ≤ E)
    (hchild : ∀ (B : Box N k), B.IsProper → u - 1 ≤ B.width → B.width ≤ u →
      ∀ c' : Fin q → Finset (Fin k) → ZMod N,
        ∃ L : Nat, ∃ R : Fin L → Box N k,
          IsBoxPartition R B ∧ (∀ j, (R j).IsProper) ∧
          (∀ j, W ≤ (R j).width) ∧
          ∀ a j, diameterAtMostReal ((R j).carrier.image (multiaffineEval (F.erase A) (c' a))) D) :
    ∃ M : Nat, ∃ Q : Fin M → Box N k,
      IsBoxPartition Q P ∧ (∀ j, (Q j).IsProper) ∧
      (∀ j, W ≤ (Q j).width) ∧
      ∀ a j, diameterAtMostReal ((Q j).carrier.image (multiaffineEval F (c a))) (E + D) := by
  classical
  obtain ⟨M, Q, hQpart, hQproper, hQwidth, hQlengths, hQstep⟩ :=
    section5_box_residue_partition P hP hk p u hp hu hsize
  have hQupper (i : Fin M) (j : Fin k) : ((Q i).axis j).length ≤ u := by
    rcases (hQlengths i j).2 with h | h <;> omega
  have hQwidthUpper (i : Fin M) : (Q i).width ≤ u :=
    ((Q i).width_le_axis_length ⟨0, hk⟩).trans (hQupper i ⟨0, hk⟩)
  let c' (i : Fin M) (a : Fin q) := multiaffineAffineCoeff F (c a)
    (fun j => ((Q i).axis j).start) (Q i).commonDiff
  choose L R hRpart hRproper hRwidth hRdiam using fun i =>
    hchild (boxIndexModel (Q i)) (boxIndexModel_isProper (Q i) (hQproper i))
      (by simpa using hQwidth i) (by simpa using hQwidthUpper i) (c' i)
  have hRnonempty (i : Fin M) (j : Fin (L i)) : (R i j).carrier.Nonempty := by
    apply Box.carrier_nonempty_of_axis_pos
    intro l
    have hw : 0 < (R i j).width := by exact_mod_cast hW.trans_le (hRwidth i j)
    exact hw.trans_le ((R i j).width_le_axis_length l)
  let T (i : Fin M) (j : Fin (L i)) := boxAffineTransport (Q i) (R i j)
  have hTpart (i : Fin M) : IsBoxPartition (T i) (Q i) :=
    boxAffineTransport_partition (Q i) (hQproper i) (R i) (hRpart i)
  have hTproper (i : Fin M) (j : Fin (L i)) : (T i j).IsProper :=
    boxAffineTransport_isProper (Q i) (R i j) (hQproper i) (hRproper i j)
      (hRnonempty i j) (IsPartition.cell_subset (hRpart i) j)
  let b (a : Fin q) := c a A * ((p : ZMod N) * P.commonDiff) ^ A.card
  have hlead (a : Fin q) (i : Fin M) : diameterAtMostReal
      ((boxIndexModel (Q i)).carrier.image fun x => b a * ∏ l ∈ A, x l) E := by
    refine ⟨u ^ A.card * centeredAbs (b a),
      diameterAtMost_indexModel_monomial (Q i) A (b a) (hQupper i), ?_⟩
    simpa only [Nat.cast_mul, Nat.cast_pow] using hcoeff a
  have hTdiam (a : Fin q) (i : Fin M) (j : Fin (L i)) :
      diameterAtMostReal ((T i j).carrier.image (multiaffineEval F (c a))) (E + D) := by
    have hsmall := diameterAtMostReal_mono
      (Finset.image_mono (fun x : Point N k => b a * ∏ l ∈ A, x l)
        (IsPartition.cell_subset (hRpart i) j)) (hlead a i) le_rfl
    have hsum := diameterAtMostReal_add_image (R i j).carrier
      (fun x => b a * ∏ l ∈ A, x l) (multiaffineEval (F.erase A) (c' i a))
      hsmall (hRdiam i a j)
    have himage : (T i j).carrier.image (multiaffineEval F (c a)) =
        (R i j).carrier.image (fun x => b a * ∏ l ∈ A, x l +
          multiaffineEval (F.erase A) (c' i a) x) := by
      rw [show T i j = boxAffineTransport (Q i) (R i j) from rfl,
        boxAffineTransport_carrier, Finset.image_image]
      apply Finset.image_congr
      intro x _
      change multiaffineEval F (c a) (fun l => ((Q i).axis l).start + (Q i).commonDiff * x l) = _
      rw [multiaffine_affine_height_drop F hF A hA hmax]
      change c a A * (Q i).commonDiff ^ A.card * (∏ l ∈ A, x l) +
        multiaffineEval (F.erase A) (c' i a) x = _
      rw [hQstep]
    rw [himage]
    exact hsum
  refine ⟨∑ i, L i, boxFlatten L T, boxFlatten_partition P Q L T hQpart hTpart, ?_, ?_, ?_⟩
  · intro j
    let z := (section5NatFlattenEquiv L).symm j
    exact hTproper z.1 z.2
  · intro j
    let z := (section5NatFlattenEquiv L).symm j
    exact hRwidth z.1 z.2
  · intro a j
    let z := (section5NatFlattenEquiv L).symm j
    exact hTdiam a z.1 z.2
end LeanProofs.GowersSzemeredi
end
section
open scoped BigOperators
open Finset
namespace LeanProofs.GowersSzemeredi
theorem simultaneous_height_exponent_bound (k h p e d : Nat) (hp : 0 < p) :
    (2 + 2 * k * (p * (d + 1) ^ (2 * h))) * (e * (d + 1) ^ 2) +
      4 * (p * (d + 1) ^ (2 * h)) ≤
    (p * (2 * (k + 1) * e + 4)) * (d + 1) ^ (2 * (h + 1)) := by
  have hr : 1 ≤ p * (d + 1) ^ (2 * h) := Nat.mul_pos hp (by positivity)
  have hd : 1 ≤ (d + 1) ^ 2 := one_le_pow₀ (by omega)
  have ha : 2 + 2 * k * (p * (d + 1) ^ (2 * h)) ≤
      2 * (k + 1) * (p * (d + 1) ^ (2 * h)) := by nlinarith
  have hb := Nat.mul_le_mul_right (e * (d + 1) ^ 2) ha
  have hc := Nat.mul_le_mul_left (4 * (p * (d + 1) ^ (2 * h))) hd
  rw [show 2 * (h + 1) = 2 * h + 2 by omega, pow_add]
  nlinarith only [hb, hc]
private theorem simultaneous_constant_box_partition {N k : Nat} [NeZero N]
    (P : Box N k) (hP : P.IsProper) (q : Nat)
    (f : Fin q → Point N k → ZMod N) (a : Fin q → ZMod N)
    (hf : ∀ i x, f i x = a i) (H : Nat) (D : Real)
    (hH : H ≤ P.width) (hD : 0 ≤ D) :
    ∃ M : Nat, ∃ Q : Fin M → Box N k,
      IsBoxPartition Q P ∧ (∀ j, (Q j).IsProper) ∧
      (∀ j, (H : Real) ≤ (Q j).width) ∧
      ∀ i j, diameterAtMostReal ((Q j).carrier.image (f i)) D := by
  classical
  refine ⟨1, fun _ => P, ?_, fun _ => hP, fun _ => by exact_mod_cast hH, ?_⟩
  · constructor
    · intro x; simp
    · intro i j hij
      exact ((bne_iff_ne.mp hij) (Subsingleton.elim i j)).elim
  · intro i _
    refine ⟨0, ⟨a i, ?_⟩, by simpa using hD⟩
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    rw [hf, modInterval_one_carrier]; exact Finset.mem_singleton_self _
def SimultaneousMultiaffinePartitionBound (k h : Nat) (K : Real) (p : Nat) : Prop :=
  ∀ (N : Nat) [NeZero N] (q : Nat) (F : Finset (Finset (Fin k))),
    MonomialFamilyClosed F → F.card = h →
    ∀ (c : Fin q → Finset (Fin k) → ZMod N) (P : Box N k), P.IsProper →
    ∀ H : Nat, 0 < H → K * ((q : Real) + 1) ≤ H →
      H ^ (p * (q + 1) ^ (2 * h)) ≤ P.width →
      ∃ M : Nat, ∃ Q : Fin M → Box N k,
        IsBoxPartition Q P ∧ (∀ j, (Q j).IsProper) ∧
        (∀ j, (H : Real) ≤ (Q j).width) ∧
        ∀ i j, diameterAtMostReal ((Q j).carrier.image (multiaffineEval F (c i)))
          ((h : Real) / H * N)
theorem simultaneousMultiaffinePartitionBound_zero (k : Nat) :
    SimultaneousMultiaffinePartitionBound k 0 2 1 := by
  intro N _ q F _ hcard c P hP H _ _ hsize
  have hF : F = ∅ := Finset.card_eq_zero.mp hcard
  apply simultaneous_constant_box_partition P hP q (fun i => multiaffineEval F (c i)) (fun _ => 0)
  · intro i x
    simp [hF, multiaffineEval]
  · simpa using hsize
  · simp
theorem SimultaneousMultiaffinePartitionBound.step {k h p e : Nat} {K C : Real}
    (hk : 0 < k) (hK : 2 ≤ K) (hp : 0 < p) (hC : 1 ≤ C)
    (hrec : UniformModularMonomialRecurrence k C e)
    (hpartition : SimultaneousMultiaffinePartitionBound k h K p) :
    SimultaneousMultiaffinePartitionBound k (h + 1) (max K C)
      (p * (2 * (k + 1) * e + 4)) := by
  classical
  intro N _ q F hF hcard c P hP H hH hscale hsize
  have hscaleK : K * ((q : Real) + 1) ≤ H :=
    (mul_le_mul_of_nonneg_right (le_max_left K C) (by positivity)).trans hscale
  have hscaleC : C * ((q : Real) + 1) ≤ H :=
    (mul_le_mul_of_nonneg_right (le_max_right K C) (by positivity)).trans hscale
  have hH2 : 2 ≤ H := by
    have hc : (1 : Real) ≤ (q : Real) + 1 := by norm_num
    have hh : (2 : Real) ≤ H :=
      hK.trans ((le_mul_of_one_le_right (by linarith : 0 ≤ K) hc).trans hscaleK)
    exact_mod_cast hh
  have hexppos : 0 < (p * (2 * (k + 1) * e + 4)) * (q + 1) ^ (2 * (h + 1)) := by positivity
  have hHP : H ≤ P.width := by
    apply le_trans _ hsize
    simpa only [pow_one] using (pow_le_pow_right₀ (by omega : 1 ≤ H) (show 1 ≤ _ by omega))
  have hFnonempty : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A, hA, hmax⟩ := monomialFamily_exists_maximal F hFnonempty
  by_cases hAempty : A = ∅
  · have hFsingle : F = {∅} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨by simpa [hAempty] using hA, ?_⟩
      intro S hS
      simpa [hAempty] using hmax S hS (by simp [hAempty])
    apply simultaneous_constant_box_partition P hP q (fun i => multiaffineEval F (c i)) (fun i => c i ∅)
    · intro i x
      simp [hFsingle, multiaffineEval]
    · exact hHP
    · positivity
  have hd : 1 ≤ A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hAempty)
  have hdk : A.card ≤ k := by simpa using Finset.card_le_univ A
  let r := p * (q + 1) ^ (2 * h)
  let T := H ^ r
  let u := T + 1
  let B := (2 + 2 * k * r) * (e * (q + 1) ^ 2)
  let M := H ^ B
  let R : Real := ((H : Real) * (u : Real) ^ k)⁻¹
  have hr : 0 < r := Nat.mul_pos hp (by positivity)
  have hT : 0 < T := pow_pos hH _
  have hHT : H ≤ T := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by omega : 1 ≤ H) (show 1 ≤ r by omega))
  have hT2 : 2 ≤ T := hH2.trans hHT
  have hu : 1 ≤ u := by dsimp [u]; omega
  have huT : u ≤ T ^ 2 := by dsimp [u]; nlinarith
  have hHR : (0 : Real) < H := by exact_mod_cast hH
  have huR : (0 : Real) < u := by exact_mod_cast (show 0 < u by omega)
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : R ≤ 1 := by
    apply (inv_le_one₀ (by positivity : (0 : Real) < H * (u : Real) ^ k)).mpr
    have hu1 : (1 : Real) ≤ (u : Real) ^ k := one_le_pow₀ (by exact_mod_cast hu)
    have hh1 : (1 : Real) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
    nlinarith
  have huPow : (u : Real) ^ k ≤ (H : Real) ^ (2 * k * r) := by
    have hh := Nat.pow_le_pow_left huT k
    dsimp [T] at hh
    rw [← pow_mul, ← pow_mul] at hh
    convert (show (u : Real) ^ k ≤ (H : Real) ^ (r * (2 * k)) by exact_mod_cast hh) using 1
    ring
  have hbase : C * ((q : Real) + 1) / R ≤ (H : Real) ^ (2 + 2 * k * r) := by
    dsimp [R]
    rw [div_inv_eq_mul]
    calc
      _ ≤ (H : Real) * (H * (u : Real) ^ k) := mul_le_mul_of_nonneg_right hscaleC (by positivity)
      _ ≤ (H : Real) * (H * (H : Real) ^ (2 * k * r)) := by gcongr
      _ = _ := by rw [pow_add]; ring
  have hM : (C * ((Fintype.card (Fin q) : Real) + 1) / R) ^
      (e * (Fintype.card (Fin q) + 1) ^ 2) ≤ M := by
    simp only [Fintype.card_fin]
    have hC0 : 0 ≤ C := (by norm_num : (0 : Real) ≤ 1).trans hC
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ C * ((q : Real) + 1) / R) hbase (e * (q + 1) ^ 2)
    simpa only [M, B, Nat.cast_pow, ← pow_mul] using hh
  obtain ⟨s, hs, hsM, hsmall⟩ := hrec N (Fin q)
    (fun i => c i A * P.commonDiff ^ A.card) M R hR hR1 hM ⟨A.card - 1, by omega⟩
  have hsu : s * u ^ 2 ≤ P.width := by
    calc
      _ ≤ M * (T ^ 2) ^ 2 := Nat.mul_le_mul hsM (Nat.pow_le_pow_left huT 2)
      _ = H ^ (B + 4 * r) := by dsimp [M, T]; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ H ^ ((p * (2 * (k + 1) * e + 4)) * (q + 1) ^ (2 * (h + 1))) :=
        pow_le_pow_right₀ (by omega) (simultaneous_height_exponent_bound k h p e q hp)
      _ ≤ P.width := hsize
  have hcoeff (i : Fin q) : (u : Real) ^ A.card *
      centeredAbs (c i A * ((s : ZMod N) * P.commonDiff) ^ A.card) ≤ (1 / H : Real) * N := by
    have hid : (s : ZMod N) ^ ((A.card - 1) + 1) * (c i A * P.commonDiff ^ A.card) =
        c i A * ((s : ZMod N) * P.commonDiff) ^ A.card := by
      rw [Nat.sub_add_cancel hd, mul_pow]
      ring
    have hh := hsmall i
    change (centeredAbs ((s : ZMod N) ^ ((A.card - 1) + 1) * (c i A * P.commonDiff ^ A.card)) : Real) < R * N at hh
    rw [hid] at hh
    calc
      _ ≤ (u : Real) ^ k * (R * N) := mul_le_mul
        (pow_le_pow_right₀ (by exact_mod_cast hu) hdk) hh.le (by positivity) (by positivity)
      _ = _ := by dsimp [R]; field_simp
  have hchild (Q : Box N k) (hQ : Q.IsProper) (hlow : u - 1 ≤ Q.width)
      (_hhigh : Q.width ≤ u) (c' : Fin q → Finset (Fin k) → ZMod N) :
      ∃ L : Nat, ∃ S : Fin L → Box N k,
        IsBoxPartition S Q ∧ (∀ j, (S j).IsProper) ∧
        (∀ j, (H : Real) ≤ (S j).width) ∧
        ∀ i j, diameterAtMostReal ((S j).carrier.image (multiaffineEval (F.erase A) (c' i)))
          ((h : Real) / H * N) := by
    apply hpartition N q (F.erase A) (hF.erase_maximal A hmax)
      (by rw [Finset.card_erase_of_mem hA, hcard]; omega) c' Q hQ H hH hscaleK
    simpa only [u, Nat.add_sub_cancel] using hlow
  obtain ⟨L, Q, hQpart, hQproper, hQwidth, hQdiam⟩ :=
    simultaneous_multiaffine_box_height_step hk F hF A hA hmax q c P hP s u hs hu hsu
      H ((h : Real) / H * N) ((1 / H : Real) * N) hHR hcoeff hchild
  refine ⟨L, Q, hQpart, hQproper, hQwidth, ?_⟩
  intro i j
  convert hQdiam i j using 1
  push_cast
  ring
def MultilinearPartitionBoundAt (k : Nat) (K : Real) (p : Nat) : Prop :=
      ∀ (N : Nat) [NeZero N] (q : Nat) (P : Box N k), P.IsProper →
        ∀ mu : Fin q → Point N k → ZMod N, (∀ i, MultilinearOn P.carrier (mu i)) →
        ∀ H : Nat, 0 < H → K * ((q : Real) + 1) ≤ H →
          H ^ (p * (q + 1) ^ (2 * (2 ^ k))) ≤ P.width →
          ∃ M : Nat, ∃ Q : Fin M → Box N k,
            IsBoxPartition Q P ∧ (∀ j, (Q j).IsProper) ∧
            (∀ j, (H : Real) ≤ (Q j).width) ∧
            ∀ i j, diameterAtMostReal ((Q j).carrier.image (mu i)) ((2 ^ k : Real) / H * N)
theorem multilinearPartitionBoundAt_of {k : Nat} {K : Real} {p : Nat}
    (hpartition : SimultaneousMultiaffinePartitionBound k (2 ^ k) K p) :
    MultilinearPartitionBoundAt k K p := by
  classical
  unfold MultilinearPartitionBoundAt
  intro N _ q P hP mu hmu H hH hscale hsize
  choose psi hpsi heq using hmu
  choose c hc using (fun i => (isMultilinear_iff_multiaffineEval (psi i)).mp (hpsi i))
  obtain ⟨M, Q, hQpart, hQproper, hQwidth, hQdiam⟩ := hpartition N q Finset.univ
    (fun _ _ _ _ => Finset.mem_univ _) (by simp) c P hP H hH hscale hsize
  refine ⟨M, Q, hQpart, hQproper, hQwidth, ?_⟩
  intro i j
  have himage : (Q j).carrier.image (mu i) = (Q j).carrier.image (multiaffineEval Finset.univ (c i)) := by
    apply Finset.image_congr
    intro x hx
    exact (heq i x (IsPartition.cell_subset hQpart j hx)).trans (hc i x)
  rw [himage]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hQdiam i j
end LeanProofs.GowersSzemeredi
end
section
namespace LeanProofs.GowersSzemeredi
open Classical
section Weyl
open Polynomial
def schmidtWeylA (j : Nat) : Nat := (OAI.Erdos3.weylBudgetPolynomial j).eval 1
def schmidtWeylD (j : Nat) : Nat := (OAI.Erdos3.weylBudgetPolynomial j).natDegree + 1
def schmidtWeylC (j : Nat) : Nat := schmidtWeylA j * 3 ^ schmidtWeylD j
theorem weylBudget_le_explicit (j : Nat) {B : Nat} (hB : 1 ≤ B) :
    OAI.Erdos3.weylBudget j B ≤ schmidtWeylA j * B ^ schmidtWeylD j := by
  rw [← OAI.Erdos3.weylBudgetPolynomial_eval]
  exact (OAI.Erdos3.natPolynomial_eval_le_one_mul_pow _ hB).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (Nat.le_succ _)))
theorem polynomial_weyl_inverse_power_bound_explicit (j : Nat) :
    ∀ (P : Polynomial Real) (N : Nat) (δ : Real),
      P.natDegree ≤ j + 1 → 0 < N → 0 < δ → δ ≤ 1 →
      (schmidtWeylC j : Real) ≤ δ ^ schmidtWeylD j * N →
      δ * N ≤ ‖OAI.Erdos3.polynomialExponentialSum P N‖ →
      ∃ q : Nat, 0 < q ∧ (q : Real) ≤ schmidtWeylC j / δ ^ schmidtWeylD j ∧ ∃ p : Int,
        |(q : Real) * P.coeff (j + 1) - p| ≤
          schmidtWeylC j / (δ ^ schmidtWeylD j * (N : Real) ^ (j + 1)) := by
  intro P N δ hP hN hδ hδone hsize hscore
  obtain ⟨B, hB, hBupper, hBlower⟩ := OAI.Erdos3.exists_reciprocal_bias_integer hδ hδone
  have hBR : (0 : Real) < B := by exact_mod_cast (show 0 < B by omega)
  have hNR : (0 : Real) < N := Nat.cast_pos.mpr hN
  have hδd : 0 < δ ^ schmidtWeylD j := pow_pos hδ _
  have hbudgetR : (OAI.Erdos3.weylBudget j B : Real) ≤
      (schmidtWeylC j : Real) / δ ^ schmidtWeylD j := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg B : (0 : Real) ≤ B) hBupper (schmidtWeylD j)
    have hbp : (OAI.Erdos3.weylBudget j B : Real) ≤
        (schmidtWeylA j : Real) * (B : Real) ^ schmidtWeylD j := by
      exact_mod_cast weylBudget_le_explicit j (B := B) (by omega)
    apply hbp.trans
    have hm := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := Real) (schmidtWeylA j))
    simpa only [schmidtWeylC, div_pow, mul_div_assoc, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat] using hm
  have hsizeB : OAI.Erdos3.weylBudget j B ≤ N := by
    have hs : (schmidtWeylC j : Real) / δ ^ schmidtWeylD j ≤ N :=
      (div_le_iff₀ hδd).mpr (by nlinarith only [hsize])
    exact_mod_cast hbudgetR.trans hs
  have hscoreB : (N : Real) / B ≤ ‖OAI.Erdos3.polynomialExponentialSum P N‖ := by
    apply le_trans _ hscore
    apply (div_le_iff₀ hBR).mpr
    have hm := mul_le_mul_of_nonneg_right hBlower hNR.le
    nlinarith only [hm]
  obtain ⟨q, hq, hqbound, p, hp⟩ :=
    OAI.Erdos3.polynomial_weyl_inverse j P hB hP hN hsizeB hscoreB
  refine ⟨q, hq, (Nat.cast_le.mpr hqbound).trans hbudgetR, p, hp.trans ?_⟩
  calc
    (OAI.Erdos3.weylBudget j B : Real) / (N : Real) ^ (j + 1) ≤
        ((schmidtWeylC j : Real) / δ ^ schmidtWeylD j) / (N : Real) ^ (j + 1) :=
      div_le_div_of_nonneg_right hbudgetR (by positivity)
    _ = _ := by rw [div_div]
theorem polynomial_weyl_inverse_power_interval_explicit (j : Nat) :
    OAI.Erdos3.PolynomialIntervalPowerBound (j + 1) (schmidtWeylC j) (schmidtWeylD j) := by
  intro P u v δ hP hN hδ hδone hsize hscore
  rw [OAI.Erdos3.polynomial_interval_sum_translate] at hscore
  obtain ⟨q, hq, hqbound, p, hp⟩ := polynomial_weyl_inverse_power_bound_explicit j
    (P.comp (Polynomial.X + Polynomial.C (u : Real))) (v - u).toNat δ
    (by rwa [OAI.Erdos3.polynomial_translate_degree]) hN hδ hδone hsize hscore
  rw [OAI.Erdos3.polynomial_translate_top_coeff P hP] at hp
  exact ⟨q, hq, hqbound, p, hp⟩
end Weyl
def schmidtMonomialK (j : Nat) : Real :=
  OAI.Erdos3.schmidtRecurrenceBase (schmidtWeylC j) (schmidtWeylD j)
def schmidtMonomialP (j : Nat) : Nat :=
  OAI.Erdos3.schmidtRecurrenceExponent (schmidtWeylD j)
theorem one_le_schmidtMonomialK (j : Nat) : 1 ≤ schmidtMonomialK j := by
  have h := (OAI.Erdos3.schmidtRecurrenceBase_bounds (schmidtWeylC j) (schmidtWeylD j)).1
  unfold schmidtMonomialK
  linarith
theorem simultaneous_modular_monomial_recurrence_explicit (j : Nat) :
    ∀ (N : Nat) [NeZero N] (ι : Type) [Fintype ι]
      (a : ι → ZMod N) (M : Nat) (R : Real), 0 < R → R ≤ 1 →
      (schmidtMonomialK j * ((Fintype.card ι : Real) + 1) / R) ^
        (schmidtMonomialP j * (Fintype.card ι + 1) ^ 2) ≤ M →
      ∃ q : Nat, 0 < q ∧ q ≤ M ∧ ∀ i,
        (centeredAbs ((q : ZMod N) ^ (j + 1) * a i) : Real) < R * N := by
  intro N _ ι _ a M R hR hR1 hM
  obtain ⟨q, hq, hqM, b, hb⟩ :=
    (polynomial_weyl_inverse_power_interval_explicit j).simultaneous_monomial_recurrence
      (fun i => (a i).valMinAbs / (N : Real)) M hR hR1 hM
  exact ⟨q, hq, hqM, fun i => centered_monomial_of_integer_approximation (a i) (b i) (hb i)⟩
def uniformSchmidtK (k : Nat) : Real := 1 + ∑ j : Fin k, schmidtMonomialK j
def uniformSchmidtP (k : Nat) : Nat := 1 + ∑ j : Fin k, schmidtMonomialP j
theorem one_le_uniformSchmidtK (k : Nat) : 1 ≤ uniformSchmidtK k := by
  unfold uniformSchmidtK
  have : 0 ≤ ∑ j : Fin k, schmidtMonomialK j :=
    Finset.sum_nonneg fun j _ => zero_le_one.trans (one_le_schmidtMonomialK j)
  linarith
theorem uniform_modular_monomial_recurrence_explicit (k : Nat) :
    UniformModularMonomialRecurrence k (uniformSchmidtK k) (uniformSchmidtP k) := by
  have hK0 (j : Fin k) : 0 ≤ schmidtMonomialK j :=
    zero_le_one.trans (one_le_schmidtMonomialK j)
  have hKC (j : Fin k) : schmidtMonomialK j ≤ uniformSchmidtK k := by
    have h := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => hK0 i)
      (Finset.mem_univ j)
    unfold uniformSchmidtK
    linarith
  have hpe (j : Fin k) : schmidtMonomialP j ≤ uniformSchmidtP k := by
    have h := Finset.single_le_sum
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => Nat.zero_le (schmidtMonomialP i))
      (Finset.mem_univ j)
    unfold uniformSchmidtP
    omega
  have hC := one_le_uniformSchmidtK k
  intro N _ ι _ a M R hR hR1 hM j
  apply simultaneous_modular_monomial_recurrence_explicit j N ι a M R hR hR1
  have hc : (1 : Real) ≤ (Fintype.card ι : Real) + 1 := by norm_num
  have hbase : 1 ≤ uniformSchmidtK k * ((Fintype.card ι : Real) + 1) / R := by
    rw [le_div_iff₀ hR, one_mul]
    exact hR1.trans (by simpa using mul_le_mul hC hc (by norm_num) (by linarith))
  calc
    _ ≤ (uniformSchmidtK k * ((Fintype.card ι : Real) + 1) / R) ^
          (schmidtMonomialP j * (Fintype.card ι + 1) ^ 2) :=
      pow_le_pow_left₀ (by have := hK0 j; positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hKC j) (by positivity)) hR.le) _
    _ ≤ (uniformSchmidtK k * ((Fintype.card ι : Real) + 1) / R) ^
          (uniformSchmidtP k * (Fintype.card ι + 1) ^ 2) :=
      pow_le_pow_right₀ hbase (Nat.mul_le_mul_right _ (hpe j))
    _ ≤ M := hM
def multiaffinePartitionK (k : Nat) : Nat → Real
  | 0 => 2
  | h + 1 => max (multiaffinePartitionK k h) (uniformSchmidtK k)
def multiaffinePartitionP (k : Nat) : Nat → Nat
  | 0 => 1
  | h + 1 => multiaffinePartitionP k h * (2 * (k + 1) * uniformSchmidtP k + 4)
theorem two_le_multiaffinePartitionK (k h : Nat) : 2 ≤ multiaffinePartitionK k h := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans (le_max_left _ _)
theorem multiaffinePartitionP_pos (k h : Nat) : 0 < multiaffinePartitionP k h := by
  induction h with
  | zero => exact Nat.one_pos
  | succ h ih => exact Nat.mul_pos ih (by omega)
theorem simultaneous_multiaffine_partition_bound_explicit (k : Nat) (hk : 0 < k) (h : Nat) :
    SimultaneousMultiaffinePartitionBound k h (multiaffinePartitionK k h)
      (multiaffinePartitionP k h) := by
  induction h with
  | zero => exact simultaneousMultiaffinePartitionBound_zero k
  | succ h ih =>
    exact ih.step hk (two_le_multiaffinePartitionK k h) (multiaffinePartitionP_pos k h)
      (one_le_uniformSchmidtK k) (uniform_modular_monomial_recurrence_explicit k)
theorem multilinearPartitionBoundAt_explicit (k : Nat) (hk : 0 < k) :
    MultilinearPartitionBoundAt k (multiaffinePartitionK k (2 ^ k))
      (multiaffinePartitionP k (2 ^ k)) :=
  multilinearPartitionBoundAt_of (simultaneous_multiaffine_partition_bound_explicit k hk (2 ^ k))
end LeanProofs.GowersSzemeredi
end
section
namespace LeanProofs.GowersSzemeredi
theorem uniformSchmidtK_le_of {k : Nat} {B : Real} (hB : ∀ j : Fin k, schmidtMonomialK j ≤ B) :
    uniformSchmidtK k ≤ 1 + k * B := by
  unfold uniformSchmidtK
  have : ∑ j : Fin k, schmidtMonomialK j ≤ ∑ _j : Fin k, B := Finset.sum_le_sum fun j _ => hB j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith
theorem uniformSchmidtP_le_of {k B : Nat} (hB : ∀ j : Fin k, schmidtMonomialP j ≤ B) :
    uniformSchmidtP k ≤ 1 + k * B := by
  unfold uniformSchmidtP
  have : ∑ j : Fin k, schmidtMonomialP j ≤ ∑ _j : Fin k, B := Finset.sum_le_sum fun j _ => hB j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega
theorem multiaffinePartitionK_le_of {k : Nat} {B : Real} (hB : uniformSchmidtK k ≤ B) (h2 : 2 ≤ B)
    (h : Nat) : multiaffinePartitionK k h ≤ B := by
  induction h with
  | zero => exact h2
  | succ h ih => exact max_le ih hB
theorem multiaffinePartitionP_le_pow (k h : Nat) :
    multiaffinePartitionP k h ≤ (2 * (k + 1) * uniformSchmidtP k + 4) ^ h := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    show multiaffinePartitionP k h * (2 * (k + 1) * uniformSchmidtP k + 4) ≤ _
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ih
end LeanProofs.GowersSzemeredi
end
section
namespace LeanProofs.GowersSzemeredi
open Polynomial
theorem two_pow_natDegree_le_eval_two (P : Polynomial ℕ) (hP : P ≠ 0) :
    2 ^ P.natDegree ≤ P.eval 2 := by
  rw [eval_eq_sum_range]
  have hlc : 1 ≤ P.coeff P.natDegree :=
    Nat.one_le_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP)
  calc 2 ^ P.natDegree ≤ P.coeff P.natDegree * 2 ^ P.natDegree := Nat.le_mul_of_pos_left _ hlc
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * 2 ^ i :=
      Finset.single_le_sum (f := fun i => P.coeff i * 2 ^ i) (fun _ _ => Nat.zero_le _)
        (Finset.self_mem_range_succ _)
end LeanProofs.GowersSzemeredi
end
section
open scoped BigOperators
namespace LeanProofs.GowersSzemeredi
alias centeredAbs_natCast_le := lemma55_centeredAbs_natCast_le
alias centeredAbs_intCast_le := lemma55_centeredAbs_intCast_le
theorem diameterAtMost.centeredAbs_sub_le {N d : Nat} [NeZero N]
    {A : Finset (ZMod N)} (h : diameterAtMost A d) {x y : ZMod N}
    (hx : x ∈ A) (hy : y ∈ A) : centeredAbs (x - y) ≤ d := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (ha hx)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (ha hy)
  have heq : x - y = (((i.val : Int) - j.val : Int) : ZMod N) := by
    dsimp [modInterval] at hi hj
    rw [← hi, ← hj]
    push_cast; ring
  rw [heq]
  apply (centeredAbs_intCast_le _).trans
  have hi' : i.val < d + 1 := i.isLt
  have hj' : j.val < d + 1 := j.isLt
  omega
theorem diameterAtMostReal.centeredAbs_sub_le {N : Nat} [NeZero N]
    {A : Finset (ZMod N)} {s : Real} (h : diameterAtMostReal A s)
    {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A) :
    (centeredAbs (x - y) : Real) ≤ s := by
  obtain ⟨d, hd, hds⟩ := h
  exact (show (centeredAbs (x - y) : Real) ≤ d by
    exact_mod_cast hd.centeredAbs_sub_le hx hy).trans hds
theorem ModAP.adjacent_mem {N : Nat} (P : ModAP N) (hP : 2 ≤ P.length)
    {y : ZMod N} (hy : y ∈ P.carrier) :
    y + P.step ∈ P.carrier ∨ y - P.step ∈ P.carrier := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  by_cases hi : i.val + 1 < P.length
  · left
    apply Finset.mem_image.mpr
    refine ⟨⟨i.val + 1, hi⟩, Finset.mem_univ _, ?_⟩
    dsimp
    push_cast; ring
  · right
    apply Finset.mem_image.mpr
    refine ⟨⟨i.val - 1, by have := i.isLt; omega⟩, Finset.mem_univ _, ?_⟩
    dsimp
    rw [Nat.cast_sub (by omega : 1 ≤ i.val)]
    push_cast; ring
def boxCons {N k : Nat} (P : Box N k) (I : ModAP N)
    (hstep : I.step = P.commonDiff) : Box N (k + 1) where
  axis := Fin.cons I P.axis
  commonDiff := P.commonDiff
  axis_step := by intro i; refine Fin.cases hstep (fun j => P.axis_step j) i
def boxTail {N k : Nat} (P : Box N (k + 1)) : Box N k where
  axis i := P.axis i.succ
  commonDiff := P.commonDiff
  axis_step i := P.axis_step i.succ
theorem boxCons_isProper {N k : Nat} (P : Box N k) (I : ModAP N)
    (hstep : I.step = P.commonDiff) (hP : P.IsProper) (hI : I.IsProper) :
    (boxCons P I hstep).IsProper := by
  intro i; exact Fin.cases hI (fun j => hP j) i
theorem boxTail_isProper {N k : Nat} (P : Box N (k + 1)) (hP : P.IsProper) :
    (boxTail P).IsProper := fun i => hP i.succ
theorem boxTail_width {N k : Nat} (P : Box N (k + 1)) (hk : 0 < k) :
    P.width ≤ (boxTail P).width :=
  (boxTail P).le_width_of_le_axis hk (fun i => P.width_le_axis_length i.succ)
theorem boxCons_width {N k m : Nat} (P : Box N k) (I : ModAP N)
    (hstep : I.step = P.commonDiff) (hm : m ≤ P.width) (hI : m ≤ I.length) :
    m ≤ (boxCons P I hstep).width := by
  apply Box.le_width_of_le_axis _ (by omega)
  exact fun i => Fin.cases hI (fun j => hm.trans (P.width_le_axis_length j)) i
@[simp] theorem mem_boxTail_cons {N k : Nat} [NeZero N]
    (P : Box N (k + 1)) (y : ZMod N) (x : Point N k) :
    Fin.cons y x ∈ P.carrier ↔ y ∈ (P.axis 0).carrier ∧ x ∈ (boxTail P).carrier := by
  simp only [Box.carrier, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h 0, fun i => h i.succ⟩,
    fun h i => Fin.cases h.1 h.2 i⟩
@[simp] theorem boxTail_boxCons {N k : Nat} (P : Box N k) (I : ModAP N)
    (hstep : I.step = P.commonDiff) : boxTail (boxCons P I hstep) = P := by
  cases P; rfl
theorem box_slice_partition {N k M : Nat} [NeZero N] (P : Box N k)
    (I : ModAP N) (hstep : I.step = P.commonDiff)
    (Q : Fin M → Box N (k + 1)) (hQ : IsBoxPartition Q (boxCons P I hstep))
    (y : ZMod N) (hy : y ∈ I.carrier) :
    ∃ L : Nat, ∃ j : Fin L → Fin M,
      (∀ a, y ∈ ((Q (j a)).axis 0).carrier) ∧
      IsBoxPartition (fun a => boxTail (Q (j a))) P := by
  let S := {a : Fin M // y ∈ ((Q a).axis 0).carrier}
  let e := Fintype.equivFin S
  have hmem (x : Point N k) : Fin.cons y x ∈ (boxCons P I hstep).carrier ↔ x ∈ P.carrier := by
    rw [mem_boxTail_cons, boxTail_boxCons]; exact and_iff_right hy
  refine ⟨Fintype.card S, fun a => (e.symm a).val, fun a => (e.symm a).property,
    fun x => ⟨fun hx => ?_, fun ⟨a, ha⟩ => (hmem x).mp ((hQ.1 _).mpr
      ⟨_, (mem_boxTail_cons _ _ _).mpr ⟨(e.symm a).property, ha⟩⟩)⟩, fun a b hab => ?_⟩
  · obtain ⟨c, hc⟩ := (hQ.1 _).mp ((hmem x).mpr hx)
    obtain ⟨hcy, hcx⟩ := (mem_boxTail_cons _ _ _).mp hc
    exact ⟨e ⟨c, hcy⟩, by simpa only [Equiv.symm_apply_apply] using hcx⟩
  · exact Finset.disjoint_left.mpr fun x hxa hxb => Finset.disjoint_left.mp
      (hQ.2 _ _ (bne_iff_ne.mpr fun he => bne_iff_ne.mp hab (e.symm.injective (Subtype.ext he))))
      ((mem_boxTail_cons _ _ _).mpr ⟨(e.symm a).property, hxa⟩)
      ((mem_boxTail_cons _ _ _).mpr ⟨(e.symm b).property, hxb⟩)
end LeanProofs.GowersSzemeredi
end
section
namespace LeanProofs.GowersSzemeredi
theorem IsMultilinear.mul_new_coordinate {N k : Nat}
    {mu : Point N k → ZMod N} (hmu : IsMultilinear mu) :
    IsMultilinear (fun z : Point N (k + 1) => mu (Fin.tail z) * z 0) := by
  obtain ⟨c, hc⟩ := hmu
  refine ⟨fun e => if e 0 then c (Fin.tail e) else 0, ?_⟩
  intro z
  dsimp only
  rw [hc, ← (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv, Fin.prod_univ_succ, Fin.tail, Finset.mul_sum, mul_comm, mul_left_comm]
theorem lifted_diameter_commonDiff {N k : Nat} [NeZero N]
    (Q : Box N (k + 1)) (mu : Point N k → ZMod N) (s : Real)
    (hdiam : diameterAtMostReal
      (Q.carrier.image (fun z => mu (Fin.tail z) * z 0)) s)
    (hwidth : 2 ≤ Q.width) (y : ZMod N) (hy : y ∈ (Q.axis 0).carrier)
    (x : Point N k) (hx : x ∈ (boxTail Q).carrier) :
    (centeredAbs (mu x * Q.commonDiff) : Real) ≤ s := by
  have hmem (w : ZMod N) (hw : w ∈ (Q.axis 0).carrier) :
      mu x * w ∈ Q.carrier.image (fun z => mu (Fin.tail z) * z 0) :=
    Finset.mem_image.mpr ⟨Fin.cons w x, (mem_boxTail_cons _ _ _).mpr ⟨hw, hx⟩, by simp⟩
  rw [← Q.axis_step 0]
  obtain h | h := (Q.axis 0).adjacent_mem (hwidth.trans (Q.width_le_axis_length 0)) hy
  · simpa [mul_add] using hdiam.centeredAbs_sub_le (hmem _ h) (hmem _ hy)
  · simpa [mul_sub] using hdiam.centeredAbs_sub_le (hmem _ hy) (hmem _ h)
end LeanProofs.GowersSzemeredi
end
section
namespace LeanProofs.GowersSzemeredi
def CommonDiffPartitionBoundAt (k : Nat) (K : Real) (p : Nat) : Prop :=
      ∀ (N : Nat) [NeZero N] (q : Nat) (P : Box N k), P.IsProper →
        ∀ mu : Fin q → Point N k → ZMod N, (∀ i, IsMultilinear (mu i)) →
        ∀ H : Nat, 0 < H → K * ((q : Real) + 1) ≤ H →
          H ^ (p * (q + 1) ^ (2 * (2 ^ (k + 1)))) ≤ P.width →
          ∃ M : Nat, ∃ Q : Fin M → Box N k,
            IsBoxPartition Q P ∧ (∀ j, (Q j).IsProper) ∧
            (∀ j, (H : Real) ≤ (Q j).width) ∧
            ∀ i j x, x ∈ (Q j).carrier →
              (centeredAbs (mu i x * (Q j).commonDiff) : Real) ≤
                ((2 : Real) ^ (k + 1) / H) * N
theorem commonDiffPartitionBoundAt_of (k : Nat) {K : Real} {p : Nat} (hK : 2 ≤ K) (hp : 0 < p)
    (hpartition : MultilinearPartitionBoundAt (k + 1) K p) : CommonDiffPartitionBoundAt k K p := by
  classical
  unfold CommonDiffPartitionBoundAt
  intro N _ q P hP mu hmu H hH hscale hsize
  have hPW : 0 < P.width := (pow_pos hH _).trans_le hsize
  have hk : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst k
    simp [Box.width] at hPW
  have hH2 : (2 : Real) ≤ H := by
    have hc : (1 : Real) ≤ (q : Real) + 1 := by norm_num
    exact hK.trans ((le_mul_of_one_le_right (by linarith : 0 ≤ K) hc).trans hscale)
  let i0 : Fin k := ⟨0, hk⟩
  let I := P.axis i0
  let R := boxCons P I (P.axis_step i0)
  let nu (i : Fin q) (z : Point N (k + 1)) := mu i (Fin.tail z) * z 0
  have hR : R.IsProper := boxCons_isProper P I _ hP (hP i0)
  have hsizeR : H ^ (p * (q + 1) ^ (2 * (2 ^ (k + 1)))) ≤ R.width :=
    boxCons_width P I _ hsize (hsize.trans (P.width_le_axis_length i0))
  have hnu : ∀ i, MultilinearOn R.carrier (nu i) :=
    fun i => ⟨nu i, (hmu i).mul_new_coordinate, fun _ _ => rfl⟩
  obtain ⟨M, Q, hpart, hproper, hwidth, hdiam⟩ := hpartition N q R hR nu hnu H hH hscale hsizeR
  have hy : I.start ∈ I.carrier := by
    refine Finset.mem_image.mpr ⟨⟨0, hPW.trans_le (P.width_le_axis_length i0)⟩, Finset.mem_univ _, ?_⟩
    simp
  obtain ⟨L, j, hj, hslice⟩ := box_slice_partition P I (P.axis_step i0) Q hpart I.start hy
  refine ⟨L, fun a => boxTail (Q (j a)), hslice,
    fun a => boxTail_isProper _ (hproper _), ?_, ?_⟩
  · intro a
    exact (hwidth _).trans (by exact_mod_cast boxTail_width (Q (j a)) hk)
  · intro i a x hx
    have hw : 2 ≤ (Q (j a)).width := by exact_mod_cast hH2.trans (hwidth (j a))
    exact lifted_diameter_commonDiff (Q (j a)) (mu i) _ (hdiam i (j a)) hw I.start (hj a) x hx
def CommonDiffPartitionTwoBoundAt (k : Nat) (K : Real) (p : Nat) : Prop :=
      ∀ (N : Nat) [NeZero N] (q : Nat) (P : Box N k), P.IsProper →
        ∀ mu : Fin q → Point N k → ZMod N, (∀ i, IsMultilinear (mu i)) →
        ∀ H : Nat, 0 < H → K * ((q : Real) + 1) ≤ H →
          H ^ (p * (q + 1) ^ (2 * (2 ^ (k + 1)))) ≤ P.width →
          ∃ M : Nat, ∃ Q : Fin M → Box N k,
            IsBoxPartition Q P ∧ (∀ j, (Q j).IsProper) ∧
            (∀ j, (H : Real) ≤ (Q j).width) ∧
            ∀ i j x, x ∈ (Q j).carrier →
              (centeredAbs (mu i x * (Q j).commonDiff) : Real) ≤ (2 / H : Real) * N
theorem commonDiffPartitionTwoBoundAt_of (k : Nat) {K : Real} {p : Nat} (hK : 2 ≤ K) (hp : 0 < p)
    (hpartition : CommonDiffPartitionBoundAt k K p) :
    CommonDiffPartitionTwoBoundAt k K ((k + 1) * p) := by
  unfold CommonDiffPartitionTwoBoundAt
  intro N _ q P hP mu hmu H hH hscale hsize
  have hH2 : 2 ≤ H := by
    have hc : (1 : Real) ≤ (q : Real) + 1 := by norm_num
    have hh := hK.trans ((le_mul_of_one_le_right (by linarith : 0 ≤ K) hc).trans hscale)
    exact_mod_cast hh
  let T := 2 ^ k * H
  have hT : 0 < T := Nat.mul_pos (by positivity) hH
  have hHT : H ≤ T := Nat.le_mul_of_pos_left H (by positivity)
  have hscaleT : K * ((q : Real) + 1) ≤ T := hscale.trans (by exact_mod_cast hHT)
  have hTpow : T ≤ H ^ (k + 1) := by
    calc
      _ ≤ H ^ k * H := Nat.mul_le_mul_right H (Nat.pow_le_pow_left hH2 k)
      _ = _ := (pow_succ H k).symm
  have hsizeT : T ^ (p * (q + 1) ^ (2 * (2 ^ (k + 1)))) ≤ P.width := by
    apply le_trans _ hsize
    apply le_trans (Nat.pow_le_pow_left hTpow _)
    rw [← pow_mul]
    exact le_of_eq (congrArg (fun n => H ^ n) (by ring))
  obtain ⟨M, Q, hpart, hproper, hwidth, hsmall⟩ := hpartition N q P hP mu hmu T hT hscaleT hsizeT
  refine ⟨M, Q, hpart, hproper, fun j => (show (H : Real) ≤ T by exact_mod_cast hHT).trans (hwidth j), ?_⟩
  intro i j x hx
  have h := hsmall i j x hx
  have hHR : (0 : Real) < H := by exact_mod_cast hH
  convert h using 1
  dsimp [T]
  push_cast
  rw [pow_succ]
  field_simp
end LeanProofs.GowersSzemeredi
end
section
namespace LeanProofs.GowersSzemeredi
theorem exists_rounded_power_scale (C E m : Nat) (hC : 2 ≤ C) (hE : 0 < E)
    (hm : C ^ (2 * E) ≤ m) :
    ∃ H : Nat, 0 < H ∧ C ≤ H ∧ H ^ E ≤ m ∧
      (m : Real) ^ (((2 * E : Nat) : Real)⁻¹) ≤ H := by
  have hm0 : 0 < m := (pow_pos (by omega : 0 < C) _).trans_le hm
  have hmR : (0 : Real) < m := by exact_mod_cast hm0
  have hEr : ((2 * E : Nat) : Real) ≠ 0 := by exact_mod_cast (by omega : 2 * E ≠ 0)
  let x := (m : Real) ^ (((2 * E : Nat) : Real)⁻¹)
  have hx : 0 < x := Real.rpow_pos_of_pos hmR _
  have hroot : x ^ (2 * E) = m := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmR.le, inv_mul_cancel₀ hEr, Real.rpow_one]
  have hCx : (C : Real) ≤ x := by
    apply le_of_pow_le_pow_left₀ (by omega : 2 * E ≠ 0) hx.le
    rw [hroot]
    exact_mod_cast hm
  have hx2 : (2 : Real) ≤ x := (by exact_mod_cast hC : (2 : Real) ≤ C).trans hCx
  let H := Nat.ceil x
  have hxH : x ≤ (H : Real) := Nat.le_ceil x
  have hH : 0 < H := Nat.ceil_pos.mpr hx
  have hHx : (H : Real) ≤ x ^ 2 := by
    have hc := (Nat.ceil_lt_add_one hx.le).le
    change (H : Real) ≤ x + 1 at hc
    nlinarith
  refine ⟨H, hH, by exact_mod_cast hCx.trans hxH, ?_, hxH⟩
  have hh : (H : Real) ^ E ≤ m := by
    calc
      _ ≤ (x ^ 2) ^ E := pow_le_pow_left₀ (by positivity) hHx _
      _ = m := by rw [← pow_mul, hroot]
  exact_mod_cast hh
def section16SimultaneousExponent (k p q : Nat) : Real :=
  ((2 * (p * (q + 1) ^ (2 * (2 ^ (k + 1)))) : Nat) : Real)⁻¹
def section16SimultaneousThreshold (k K p q : Nat) : Nat :=
  (K * (q + 1)) ^ (2 * (p * (q + 1) ^ (2 * (2 ^ (k + 1)))))
def PolynomialSection16RecurrenceProfileAt (k : Nat) (K p : Nat) : Prop :=
      ∀ (N q m : Nat) [NeZero N] (P : Box N k), P.IsProper →
        ∀ mu : Fin q → Point N k → ZMod N, (∀ i, IsMultilinear (mu i)) →
        section16SimultaneousThreshold k K p q ≤ m → m ≤ P.width →
        ∃ M : Nat, ∃ Q : Fin M → Box N k,
          IsBoxPartition Q P ∧ (∀ j, (Q j).IsProper) ∧
          (∀ j, (m : Real) ^ section16SimultaneousExponent k p q ≤ (Q j).width) ∧
          ∀ i j x, x ∈ (Q j).carrier →
            (centeredAbs (mu i x * (Q j).commonDiff) : Real) ≤
              2 * (m : Real) ^ (-section16SimultaneousExponent k p q) * N
theorem polynomialSection16RecurrenceProfileAt_of (k : Nat) {K : Real} {p : Nat} (hK : 2 ≤ K)
    (hp : 0 < p) (hpartition : CommonDiffPartitionTwoBoundAt k K p) :
    PolynomialSection16RecurrenceProfileAt k (Nat.ceil K) p := by
  unfold PolynomialSection16RecurrenceProfileAt
  let C := Nat.ceil K
  have hKC : K ≤ (C : Real) := Nat.le_ceil K
  have hC : 2 ≤ C := by exact_mod_cast hK.trans hKC
  intro N q m _ P hP mu hmu hm hmP
  let E := p * (q + 1) ^ (2 * (2 ^ (k + 1)))
  have hE : 0 < E := Nat.mul_pos hp (by positivity)
  have hCq : 2 ≤ C * (q + 1) := hC.trans (Nat.le_mul_of_pos_right C (by omega))
  obtain ⟨H, hH, hCH, hHm, hrootH⟩ := exists_rounded_power_scale (C * (q + 1)) E m hCq hE hm
  have hscale : K * ((q : Real) + 1) ≤ H := by
    calc
      _ ≤ (C : Real) * ((q : Real) + 1) := mul_le_mul_of_nonneg_right hKC (by positivity)
      _ ≤ H := by exact_mod_cast hCH
  obtain ⟨M, Q, hpart, hproper, hwidth, hsmall⟩ :=
    hpartition N q P hP mu hmu H hH hscale (hHm.trans hmP)
  refine ⟨M, Q, hpart, hproper, fun j => hrootH.trans (hwidth j), ?_⟩
  intro i j x hx
  have hm0 : 0 < m := (pow_pos hH _).trans_le hHm
  have hmR : (0 : Real) < m := by exact_mod_cast hm0
  have hrootpos : 0 < (m : Real) ^ section16SimultaneousExponent k p q := Real.rpow_pos_of_pos hmR _
  have hinv : (H : Real)⁻¹ ≤ (m : Real) ^ (-section16SimultaneousExponent k p q) := by
    rw [Real.rpow_neg hmR.le]
    exact inv_anti₀ hrootpos hrootH
  calc
    _ ≤ (2 / H : Real) * N := hsmall i j x hx
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by norm_num)) (Nat.cast_nonneg N)
end LeanProofs.GowersSzemeredi
end
section
namespace LeanProofs.GowersSzemeredi
open Polynomial
theorem weylNextBudget_le (k B K : Nat) (hB : 1 ≤ B) (hK : 1 ≤ K) :
    OAI.Erdos3.weylNextBudget k B K ≤ 2 ^ (k + 18) * B ^ 4 * K ^ 3 := by
  unfold OAI.Erdos3.weylNextBudget
  have hk : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have hA : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hB2 : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by norm_num)
  have hB4 : 1 ≤ B ^ 4 := Nat.one_le_pow _ _ hB
  have hK1 : K ≤ K ^ 3 := le_self_pow hK (by norm_num)
  have hK2 : K ^ 2 ≤ K ^ 3 := Nat.pow_le_pow_right hK (by norm_num)
  have hK3 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ hK
  rw [pow_add 2 k 18]
  linarith [Nat.mul_le_mul (Nat.mul_le_mul hA hB4) hK1, Nat.mul_le_mul (Nat.mul_le_mul hA hB2) hK3,
    Nat.mul_le_mul (Nat.mul_le_mul hA hB2) hK1, Nat.mul_le_mul (Nat.mul_le_mul hk hB2) hK2]
def weylBudgetDeg : Nat → Nat
  | 0 => 1
  | j + 1 => 6 * weylBudgetDeg j + 4
def weylBudgetLog : Nat → Nat
  | 0 => 0
  | j + 1 => 3 * weylBudgetLog j + 9 * weylBudgetDeg j + j + 19
theorem weylBudget_le_gen : ∀ (j : Nat) {B : Nat}, 1 ≤ B →
    OAI.Erdos3.weylBudget j B ≤ 2 ^ weylBudgetLog j * B ^ weylBudgetDeg j
  | 0, B, _ => by simp [OAI.Erdos3.weylBudget, weylBudgetLog, weylBudgetDeg]
  | j + 1, B, hB => by
    have hB8 : 1 ≤ 8 * B ^ 2 := le_trans hB (by nlinarith [Nat.one_le_pow 2 B hB])
    have ih := weylBudget_le_gen j hB8
    have hK : 1 ≤ OAI.Erdos3.weylBudget j (8 * B ^ 2) := OAI.Erdos3.weylBudget_pos j (by omega)
    have hstep := weylNextBudget_le (j + 1) B _ hB hK
    show OAI.Erdos3.weylNextBudget (j + 1) B (OAI.Erdos3.weylBudget j (8 * B ^ 2)) ≤ _
    refine hstep.trans ?_
    have hK' : OAI.Erdos3.weylBudget j (8 * B ^ 2) ≤ 2 ^ (weylBudgetLog j + 3 * weylBudgetDeg j) * B ^ (2 * weylBudgetDeg j) := by
      refine ih.trans (le_of_eq ?_)
      rw [mul_pow, show (8 : Nat) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, pow_add]
      ring
    have h3 := Nat.pow_le_pow_left hK' 3
    calc 2 ^ (j + 1 + 18) * B ^ 4 * OAI.Erdos3.weylBudget j (8 * B ^ 2) ^ 3
        ≤ 2 ^ (j + 1 + 18) * B ^ 4 * (2 ^ (weylBudgetLog j + 3 * weylBudgetDeg j) * B ^ (2 * weylBudgetDeg j)) ^ 3 :=
          Nat.mul_le_mul_left _ h3
      _ = 2 ^ weylBudgetLog (j + 1) * B ^ weylBudgetDeg (j + 1) := by
          simp only [weylBudgetLog, weylBudgetDeg]
          rw [mul_pow, ← pow_mul, ← pow_mul]
          rw [show 3 * weylBudgetLog j + 9 * weylBudgetDeg j + j + 19 = (j + 1 + 18) + (weylBudgetLog j + 3 * weylBudgetDeg j) * 3 by ring,
            show 6 * weylBudgetDeg j + 4 = 4 + 2 * weylBudgetDeg j * 3 by ring, pow_add, pow_add]
          ring
theorem weylBudgetDeg_succ_le : ∀ j : Nat, weylBudgetDeg j + 1 ≤ 6 ^ (j + 1)
  | 0 => by simp [weylBudgetDeg]
  | j + 1 => by
    have ih := weylBudgetDeg_succ_le j
    show 6 * weylBudgetDeg j + 4 + 1 ≤ 6 ^ (j + 1 + 1)
    rw [pow_succ]
    omega
theorem weylBudgetLog_le : ∀ j : Nat, weylBudgetLog j ≤ (j + 10) * 6 ^ (j + 2)
  | 0 => by simp [weylBudgetLog]
  | j + 1 => by
    have ih := weylBudgetLog_le j
    have hE := weylBudgetDeg_succ_le j
    show 3 * weylBudgetLog j + 9 * weylBudgetDeg j + j + 19 ≤ (j + 1 + 10) * 6 ^ (j + 1 + 2)
    have h6 : 6 ^ (j + 1 + 2) = 6 ^ (j + 2) * 6 := by rw [show j + 1 + 2 = (j + 2) + 1 by ring, pow_succ]
    have h6' : 6 ^ (j + 2) = 6 ^ (j + 1) * 6 := by rw [pow_succ]
    have hpos : 36 ≤ 6 ^ (j + 2) := by
      calc 36 = 6 ^ 2 := by norm_num
        _ ≤ 6 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [h6]
    nlinarith
theorem weylBudgetPolynomial_eval_one_le_gen (j : Nat) :
    (OAI.Erdos3.weylBudgetPolynomial j).eval 1 ≤ 2 ^ weylBudgetLog j := by
  rw [OAI.Erdos3.weylBudgetPolynomial_eval]
  simpa using weylBudget_le_gen j (B := 1) le_rfl
theorem weylBudgetPolynomial_natDegree_le_gen (j : Nat) :
    (OAI.Erdos3.weylBudgetPolynomial j).natDegree ≤ weylBudgetLog j + weylBudgetDeg j := by
  have hne : OAI.Erdos3.weylBudgetPolynomial j ≠ 0 := by
    intro h
    have hpos := OAI.Erdos3.weylBudget_pos j (B := 1) (by norm_num)
    rw [← OAI.Erdos3.weylBudgetPolynomial_eval, h] at hpos
    simp at hpos
  have h1 := two_pow_natDegree_le_eval_two _ hne
  rw [OAI.Erdos3.weylBudgetPolynomial_eval] at h1
  have h2 := weylBudget_le_gen j (B := 2) (by norm_num)
  rw [← pow_add] at h2
  have h3 := h1.trans h2
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h3
theorem schmidt_base_formula_le_gen (C e c : Nat) (hC : (C : Real) ≤ 2 ^ c) :
    2 + 121 * Real.exp 10 + (10 + 8 * Real.exp (4 * Real.pi + 1)) *
        (1 + 2 * Real.exp Real.pi * (C : Real) * (8 : Real) ^ e) +
      ((15 * (e + 1) + 23 : Nat) : Real) ≤ 2 ^ (c + 3 * e + 35) := by
  have hexp (x : Real) (n : Nat) (h : x ≤ n) : Real.exp x ≤ 3 ^ n :=
    (Real.exp_le_exp.mpr h).trans ((Real.exp_one_pow n).symm.trans_le
      (pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) n))
  have hpi := Real.pi_lt_d2
  have h10 := hexp 10 10 (by norm_num)
  have h14 := hexp (4 * Real.pi + 1) 14 (by push_cast; linarith)
  set X : Real := (2 : Real) ^ (c + 3 * e) with hXdef
  have hX1 : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hCe : (C : Real) * 8 ^ e ≤ X := by
    rw [hXdef, pow_add, pow_mul]
    exact mul_le_mul hC (by norm_num) (by positivity) (by positivity)
  have he : ((e + 1 : Nat) : Real) ≤ 2 ^ e := by exact_mod_cast Nat.lt_two_pow_self (n := e)
  have he' : (2 : Real) ^ e ≤ X := by
    rw [hXdef]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hin := mul_le_mul (hexp Real.pi 4 (by push_cast; linarith)) hCe (by positivity)
    (by positivity)
  have hprod := mul_le_mul (show 10 + 8 * Real.exp (4 * Real.pi + 1) ≤ 2 ^ 26 by linarith)
    (show 1 + 2 * Real.exp Real.pi * (C : Real) * 8 ^ e ≤ 1 + 2 * 81 * X by linarith)
    (by positivity) (by positivity)
  rw [pow_add, ← hXdef]
  push_cast at he ⊢
  linarith
def schmidtKExp (j : Nat) : Nat := weylBudgetLog j + 5 * (weylBudgetLog j + weylBudgetDeg j + 1) + 35
def schmidtPBnd (j : Nat) : Nat := 15 * (weylBudgetLog j + weylBudgetDeg j + 2) + 23
theorem weylBudgetDeg_mono : Monotone weylBudgetDeg := by
  refine monotone_nat_of_le_succ fun j => ?_
  show weylBudgetDeg j ≤ 6 * weylBudgetDeg j + 4
  omega
theorem weylBudgetLog_mono : Monotone weylBudgetLog := by
  refine monotone_nat_of_le_succ fun j => ?_
  show weylBudgetLog j ≤ 3 * weylBudgetLog j + 9 * weylBudgetDeg j + j + 19
  omega
theorem schmidtKExp_mono : Monotone schmidtKExp := fun a b h => by
  unfold schmidtKExp
  have h1 := weylBudgetLog_mono h
  have h2 := weylBudgetDeg_mono h
  omega
theorem schmidtPBnd_mono : Monotone schmidtPBnd := fun a b h => by
  unfold schmidtPBnd
  have h1 := weylBudgetLog_mono h
  have h2 := weylBudgetDeg_mono h
  omega
theorem six_pow_le (n : Nat) : 6 ^ n ≤ 2 ^ (3 * n) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
theorem weylBudgetDegLog_le (k : Nat) : weylBudgetLog k + weylBudgetDeg k + 2 ≤ 2 ^ (4 * k + 11) := by
  have hF := weylBudgetLog_le k
  have hE := weylBudgetDeg_succ_le k
  have h1 : 6 ^ (k + 2) ≤ 2 ^ (3 * k + 6) := by
    have := six_pow_le (k + 2); rwa [show 3 * (k + 2) = 3 * k + 6 by ring] at this
  have h2 : 6 ^ (k + 1) ≤ 2 ^ (3 * k + 3) := by
    have := six_pow_le (k + 1); rwa [show 3 * (k + 1) = 3 * k + 3 by ring] at this
  have h3 : k + 10 ≤ 2 ^ (k + 4) := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    have h16 : 2 ^ (k + 4) = 2 ^ k * 16 := by rw [pow_add]; norm_num
    omega
  have h4 : (k + 10) * 6 ^ (k + 2) ≤ 2 ^ (4 * k + 10) := by
    calc (k + 10) * 6 ^ (k + 2) ≤ 2 ^ (k + 4) * 2 ^ (3 * k + 6) := Nat.mul_le_mul h3 h1
      _ = 2 ^ (4 * k + 10) := by rw [← pow_add]; ring_nf
  have h5 : 2 ^ (3 * k + 3) < 2 ^ (4 * k + 10) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h6 : 2 ^ (4 * k + 11) = 2 ^ (4 * k + 10) * 2 := by rw [pow_succ]
  have hFa : weylBudgetLog k ≤ 2 ^ (4 * k + 10) := hF.trans h4
  have hEa : weylBudgetDeg k + 1 ≤ 2 ^ (3 * k + 3) := hE.trans h2
  rw [h6]
  omega
theorem schmidtKExp_le (k : Nat) : schmidtKExp k ≤ 2 ^ (4 * k + 14) := by
  have h := weylBudgetDegLog_le k
  unfold schmidtKExp
  have h14 : 2 ^ (4 * k + 14) = 2 ^ (4 * k + 11) * 8 := by
    rw [show 4 * k + 14 = (4 * k + 11) + 3 by ring, pow_add]; norm_num
  have h11 : 2 ^ 11 ≤ 2 ^ (4 * k + 11) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
theorem schmidtPBnd_le (k : Nat) : schmidtPBnd k ≤ 2 ^ (4 * k + 16) := by
  have h := weylBudgetDegLog_le k
  unfold schmidtPBnd
  have h16 : 2 ^ (4 * k + 16) = 2 ^ (4 * k + 11) * 32 := by
    rw [show 4 * k + 16 = (4 * k + 11) + 5 by ring, pow_add]; norm_num
  have h11 : 2 ^ 11 ≤ 2 ^ (4 * k + 11) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
theorem uniform_base_le (k E : Nat) :
    (1 : Real) + (k + 1) * 2 ^ E ≤ 2 ^ (E + k + 2) ∧ (2 : Real) ≤ 2 ^ (E + k + 2) := by
  have hk : ((k + 1 : Nat) : Real) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
  push_cast at hk
  have hE1 : (1 : Real) ≤ 2 ^ E := one_le_pow₀ (by norm_num)
  have hsplit : (2 : Real) ^ (E + k + 2) = 2 ^ E * 2 ^ k * 4 := by rw [pow_add, pow_add]; norm_num
  rw [hsplit]
  constructor <;> nlinarith
theorem family_constants_poly_le (k : Nat) {MK : Real} {MP Pu : Nat}
    (hMK : MK ≤ 2 ^ (schmidtKExp k + k + 2)) (hPu : Pu ≤ 1 + (k + 1) * schmidtPBnd k)
    (hMP : MP ≤ (2 * (k + 1 + 1) * Pu + 4) ^ (2 ^ (k + 1))) :
    ((⌈MK⌉₊ : Nat) : Real) + (((k + 1) * MP : Nat) : Real) ≤
      2 ^ ((2 : Nat) ^ (4 * k + 16)) := by
  have hp {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right Nat.zero_lt_two h
  have hk (n : Nat) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hin : 2 * (k + 1 + 1) * Pu + 4 ≤ 2 ^ (6 * k + 20) := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hk (k + 1)))
      (hPu.trans (Nat.add_le_add_left (Nat.mul_le_mul (hk k) (schmidtPBnd_le k)) 1))
    have h2 : 2 * 2 ^ (k + 1) * (1 + 2 ^ k * 2 ^ (4 * k + 16)) =
        4 * 2 ^ k + 2 ^ (6 * k + 18) := by ring
    have h3 : 2 ^ (6 * k + 20) = 4 * 2 ^ (6 * k + 18) := by ring
    have h4 : 8 * 2 ^ k ≤ 2 ^ (6 * k + 18) :=
      (by ring : 8 * 2 ^ k = 2 ^ (k + 3)).trans_le (hp (by omega))
    have := hk k
    omega
  have hMP' : (k + 1) * MP ≤ 2 ^ (k + (6 * k + 20) * 2 ^ (k + 1)) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (hk k) (hMP.trans (Nat.pow_le_pow_left hin _))
  have hT := hk (4 * k + 14)
  have hexp : k + (6 * k + 20) * 2 ^ (k + 1) ≤ 2 * 2 ^ (4 * k + 14) := by
    have h1 : 6 * k + 20 ≤ 2 ^ (k + 5) := by
      have : 2 ^ (k + 5) = 32 * 2 ^ k := by ring
      have := hk k
      omega
    have h2 := Nat.mul_le_mul_right (2 ^ (k + 1)) h1
    have h3 : 2 ^ (k + 5) * 2 ^ (k + 1) = 2 ^ (2 * k + 6) := by ring
    have h4 := hp (show 2 * k + 6 ≤ 4 * k + 14 by omega)
    omega
  have hE : schmidtKExp k + k + 2 ≤ 2 * 2 ^ (4 * k + 14) := by have := schmidtKExp_le k; omega
  have hKc : ⌈MK⌉₊ ≤ 2 ^ (schmidtKExp k + k + 2) := Nat.ceil_le.mpr (by exact_mod_cast hMK)
  have hsum := Nat.add_le_add (hKc.trans (hp hE)) (hMP'.trans (hp hexp))
  rw [← two_mul, ← pow_succ'] at hsum
  have h16 : 2 ^ (4 * k + 16) = 4 * 2 ^ (4 * k + 14) := by ring
  exact_mod_cast hsum.trans (hp (show 2 * 2 ^ (4 * k + 14) + 1 ≤ 2 ^ (4 * k + 16) by omega))
theorem family_constants_tower_le (k : Nat) {MK : Real} {MP Pu : Nat}
    (hMK : MK ≤ 2 ^ (schmidtKExp k + k + 2)) (hPu : Pu ≤ 1 + (k + 1) * schmidtPBnd k)
    (hMP : MP ≤ (2 * (k + 1 + 1) * Pu + 4) ^ (2 ^ (k + 1))) :
    ((⌈MK⌉₊ : Nat) : Real) + (((k + 1) * MP : Nat) : Real) ≤
      2 ^ ((2 : Nat) ^ ((2 : Nat) ^ (k + 5))) := by
  refine (family_constants_poly_le k hMK hPu hMP).trans ?_
  apply pow_le_pow_right₀ (by norm_num)
  apply Nat.pow_le_pow_right (by norm_num)
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have h32 : 2 ^ (k + 5) = 2 ^ k * 32 := by rw [pow_add]; norm_num
  omega
end LeanProofs.GowersSzemeredi
end
section
namespace LeanProofs.GowersSzemeredi
theorem section16RecurrenceProfileWith_explicit (k : Nat) :
    Section16RecurrenceProfileWith k
      (familyRecThr k (Nat.ceil (multiaffinePartitionK (k + 1) (2 ^ (k + 1))))
        ((k + 1) * multiaffinePartitionP (k + 1) (2 ^ (k + 1))))
      (familyRecExp k ((k + 1) * multiaffinePartitionP (k + 1) (2 ^ (k + 1)))) := by
  have hK := two_le_multiaffinePartitionK (k + 1) (2 ^ (k + 1))
  have hp := multiaffinePartitionP_pos (k + 1) (2 ^ (k + 1))
  exact polynomialSection16RecurrenceProfileAt_of k hK (Nat.mul_pos (Nat.succ_pos k) hp)
    (commonDiffPartitionTwoBoundAt_of k hK hp
      (commonDiffPartitionBoundAt_of k hK hp
        (multilinearPartitionBoundAt_explicit (k + 1) (Nat.succ_pos k))))
theorem schmidtWeylD_le_gen (j : Nat) : schmidtWeylD j ≤ weylBudgetLog j + weylBudgetDeg j + 1 := by
  unfold schmidtWeylD
  have := weylBudgetPolynomial_natDegree_le_gen j
  omega
theorem schmidtWeylC_le_gen (j : Nat) :
    (schmidtWeylC j : Real) ≤ 2 ^ (weylBudgetLog j + 2 * schmidtWeylD j) := by
  have hA : schmidtWeylA j ≤ 2 ^ weylBudgetLog j := by
    unfold schmidtWeylA; exact weylBudgetPolynomial_eval_one_le_gen j
  have h3 : 3 ^ schmidtWeylD j ≤ 2 ^ (2 * schmidtWeylD j) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have hC : schmidtWeylC j ≤ 2 ^ (weylBudgetLog j + 2 * schmidtWeylD j) := by
    unfold schmidtWeylC
    rw [pow_add]
    exact Nat.mul_le_mul hA h3
  exact_mod_cast hC
theorem schmidtMonomialK_le_gen (j : Nat) : schmidtMonomialK j ≤ 2 ^ schmidtKExp j := by
  have hC := schmidtWeylC_le_gen j
  have hD := schmidtWeylD_le_gen j
  unfold schmidtMonomialK OAI.Erdos3.schmidtRecurrenceBase OAI.Erdos3.schmidtDegreeConstant
    OAI.Erdos3.schmidtRecurrenceExponent
  refine (schmidt_base_formula_le_gen _ _ _ hC).trans (pow_le_pow_right₀ (by norm_num) ?_)
  unfold schmidtKExp
  omega
theorem schmidtMonomialP_le_gen (j : Nat) : schmidtMonomialP j ≤ schmidtPBnd j := by
  have hD := schmidtWeylD_le_gen j
  unfold schmidtMonomialP OAI.Erdos3.schmidtRecurrenceExponent schmidtPBnd
  omega
theorem explicit_family_constants_le (k : Nat) :
    ((⌈multiaffinePartitionK (k + 1) (2 ^ (k + 1))⌉₊ : Nat) : Real) +
        (((k + 1) * multiaffinePartitionP (k + 1) (2 ^ (k + 1)) : Nat) : Real) ≤
      2 ^ ((2 : Nat) ^ ((2 : Nat) ^ (k + 5))) := by
  have hU : uniformSchmidtK (k + 1) ≤ 2 ^ (schmidtKExp k + k + 2) := by
    have h := uniformSchmidtK_le_of (k := k + 1) (B := 2 ^ schmidtKExp k) fun j =>
      (schmidtMonomialK_le_gen j).trans
        (pow_le_pow_right₀ (by norm_num) (schmidtKExp_mono (by have := j.isLt; omega)))
    push_cast at h
    exact h.trans (uniform_base_le k (schmidtKExp k)).1
  have hMK := multiaffinePartitionK_le_of hU (uniform_base_le k (schmidtKExp k)).2 (2 ^ (k + 1))
  have hPu : uniformSchmidtP (k + 1) ≤ 1 + (k + 1) * schmidtPBnd k :=
    uniformSchmidtP_le_of fun j =>
      (schmidtMonomialP_le_gen j).trans (schmidtPBnd_mono (by have := j.isLt; omega))
  exact family_constants_tower_le k hMK hPu (multiaffinePartitionP_le_pow (k + 1) (2 ^ (k + 1)))
end LeanProofs.GowersSzemeredi
end
end

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R3.H1 :=
  ⟨fun k => ⌈LeanProofs.GowersSzemeredi.multiaffinePartitionK (k + 1) (2 ^ (k + 1))⌉₊,
   fun k => (k + 1) * LeanProofs.GowersSzemeredi.multiaffinePartitionP (k + 1) (2 ^ (k + 1)),
   fun k => by have h := (LeanProofs.GowersSzemeredi.two_le_multiaffinePartitionK (k + 1) (2 ^ (k + 1))).trans (Nat.le_ceil _); exact_mod_cast h,
   fun k => Nat.mul_pos (Nat.succ_pos k) (LeanProofs.GowersSzemeredi.multiaffinePartitionP_pos _ _),
   fun k _ => LeanProofs.GowersSzemeredi.section16RecurrenceProfileWith_explicit k,
   LeanProofs.GowersSzemeredi.explicit_family_constants_le⟩
