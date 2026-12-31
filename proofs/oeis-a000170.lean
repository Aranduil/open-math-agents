import OMAStatements.S_oeis_a000170
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-
OEIS A000170. A doubling test for Cloitre's strong queens conjecture.
Conjecture by Benoit Cloitre. The upstream statement credits Dugongue and Claude Code.
See https://oeis.org/A000170 and statements/oeis-a000170.lean in open-math-agents.
Based on the G2.2 and C2 research project of Gabriel Arellano.
Gabriel Arellano chose the slope-free test, prioritized balance and uniform
deletion errors, and set the target of an exact Lean refutation. OpenAI
systems developed the mathematical argument, wrote the Lean proofs and
performed the local checks. No independent human proof verification is claimed.

The final section combines the entropy estimate with the determinant gain.
The earlier conditional lemmas are intermediate interfaces.
-/

namespace OMA.S_oeis_a000170
open Filter
def Strong : Prop :=
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / ((n.factorial : ℝ) / c ^ n)) atTop (nhds 1)
end OMA.S_oeis_a000170

-- Base.lean
section PartBase
/-! A cell is the finite set of its four labels. A board can be any residual support. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι]

abbrev Board (ι : Type) := Finset (Finset ι)
def LinearBoard (S : Board ι) : Prop :=
  (∀ b ∈ S, b.card = 4) ∧ (∀ b ∈ S, ∀ e ∈ S, b ≠ e → (b ∩ e).card ≤ 1)

def star (S : Board ι) (i : ι) := S.filter fun b => i ∈ b
def kept (S : Board ι) (e : Finset ι) := S.filter fun b => Disjoint b e
def lost (S : Board ι) (e : Finset ι) := S.filter fun b => ¬ Disjoint b e
def load (S : Board ι) (p : Finset ι → ℝ) (i : ι) := ∑ b ∈ star S i, p b
def along (x : ι → ℝ) (b : Finset ι) := ∑ i ∈ b, x i
def update (p : Finset ι → ℝ) (x : ι → ℝ) (b : Finset ι) := p b * exp (along x b)
def balance (S : Board ι) (p : Finset ι → ℝ) (s : ι → ℝ) : Prop :=
  ∀ i, s i + load S p i = 1

end QD
end
end PartBase

-- Operators.lean
section PartOperators
/-! Full parent coordinates are retained for the fixed point. Only surviving
labels are interpreted in the child. The gauge may be any multiple of the
signed axis vector. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι]

def action (S : Board ι) (p : Finset ι → ℝ) (s x : ι → ℝ) (i : ι) :=
  s i * x i + ∑ b ∈ star S i, p b * along x b

def chi (e : Finset ι) (i : ι) : ℝ := if i ∈ e then 1 else 0

def source (S : Board ι) (p : Finset ι → ℝ) (e : Finset ι) (i : ι) :=
  if i ∈ e then 3*p e else load (lost S e) p i

def remExp (x : ℝ) := exp x - 1 - x

def rhs (S : Board ι) (p : Finset ι → ℝ) (s : ι → ℝ) (e : Finset ι)
    (x : ι → ℝ) (i : ι) :=
  if i ∈ e then 3*p e else
    load (lost S e) p i + (∑ b ∈ star (lost S e) i, p b * along x b) -
    s i * remExp (x i) - ∑ b ∈ star (kept S e) i, p b * remExp (along x b)

variable [Fintype ι]

def shifted (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m : ℝ) (x : ι → ℝ) (i : ι) :=
  action S p s x i + g i * ((∑ j, g j * x j) / (2*m))

structure Solver (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m K : ℝ) where
  V : (ι → ℝ) → ι → ℝ
  solve : ∀ y, shifted S p s g m (V y) = y
  lip : ∀ y z : ι → ℝ, ∀ d : ℝ, 0 ≤ d → (∀ i, |y i-z i| ≤ d) →
    ∀ i, |V y i-V z i| ≤ K*d
  zero : V 0 = 0

structure Parent (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m ρ : ℝ) : Prop where
  lin : LinearBoard S
  bal : balance S p s
  slack : ∀ i, 0 ≤ s i
  weights : ∀ b ∈ S, 0 ≤ p b ∧ p b ≤ ρ
  total : ∑ b ∈ S, p b = m
  axes : ∀ b ∈ S, along g b = 0
  gauge : ∀ i, s i * g i = 0

end QD
end
end PartOperators

-- Geometry.lean
section PartGeometry
/-! Ordinary queens as a finite linear four-uniform hypergraph.
Rows and columns are distinct label families, as are the two ordinary,
nonperiodic diagonal directions. Every support, including a residual
support with missing cells, is permitted. -/
namespace QD
open Finset
namespace Queens
variable {n : ℕ}

abbrev Square (n : ℕ) := Fin n × Fin n
abbrev Label (n : ℕ) :=
  (Fin n ⊕ Fin n) ⊕ (Fin (2*n-1) ⊕ Fin (2*n-1))

def diff (x : Square n) : Fin (2*n-1) :=
  ⟨x.1.val + (n-1-x.2.val), by omega⟩
def plus (x : Square n) : Fin (2*n-1) :=
  ⟨x.1.val + x.2.val, by omega⟩

def labels (x : Square n) : Finset (Label n) :=
  {Sum.inl (.inl x.1), Sum.inl (.inr x.2), Sum.inr (.inl (diff x)), Sum.inr (.inr (plus x))}

def support (T : Finset (Square n)) := T.image labels

@[simp] theorem labelCard (x : Square n) : (labels x).card = 4 := by
  simp [labels]

lemma diff_eq_iff (x y : Square n) :
    diff x = diff y ↔
    (x.1.val : ℤ)-x.2.val = (y.1.val : ℤ)-y.2.val := by
  rw [Fin.ext_iff]
  unfold diff
  simp only
  omega

lemma plus_eq_iff (x y : Square n) :
    plus x = plus y ↔
    (x.1.val : ℤ)+x.2.val = (y.1.val : ℤ)+y.2.val := by
  rw [Fin.ext_iff]
  unfold plus
  simp only
  omega

theorem labelsInjective : Function.Injective (labels (n:=n)) := by
  intro x y heq
  have hr : Sum.inl (Sum.inl x.1) ∈ labels y := by rw [←heq]; simp [labels]
  have hc : Sum.inl (Sum.inr x.2) ∈ labels y := by rw [←heq]; simp [labels]
  simp [labels] at hr hc
  exact Prod.ext hr hc

@[simp] theorem supportCard (T : Finset (Square n)) :
    (support T).card = T.card := card_image_of_injective _ labelsInjective

theorem intersection {x y : Square n} (hne : x ≠ y) :
    (labels x ∩ labels y).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  rw [mem_inter] at ha hb
  rcases a with (a|a)|(a|a) <;> rcases b with (b|b)|(b|b) <;>
    simp [labels] at ha hb ⊢
  all_goals
    first
    | exact ha.1.trans hb.1.symm
    | exfalso
      apply hne
      apply Prod.ext <;> apply Fin.ext <;>
        simp only [Fin.ext_iff, diff, plus] at ha hb <;> omega

theorem disjoint_iff {x y : Square n} :
    Disjoint (labels x) (labels y) ↔
    x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ diff x ≠ diff y ∧ plus x ≠ plus y := by
  simp [labels,eq_comm]

/-- Exactly the ordinary-board diagonal predicate in the A000170 statement.
    The equivalence holds for every permutation, including at the empty size. -/
theorem permutationTest (σ : Equiv.Perm (Fin n)) :
    (∀ i j : Fin n, i ≠ j → Disjoint (labels (i,σ i)) (labels (j,σ j))) ↔
    (∀ i j : Fin n, i ≠ j → |((σ i : ℕ) : ℤ) - (σ j : ℕ)| ≠
       |((i : ℕ) : ℤ) - (j : ℕ)|) := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro h
  have he : σ i ≠ σ j := fun hj => h (σ.injective hj)
  rw [disjoint_iff,and_iff_right h,and_iff_right he]
  simp only [ne_eq,diff_eq_iff,plus_eq_iff,abs_eq_abs]
  omega


theorem linear (T : Finset (Square n)) : LinearBoard (support T) := by
  constructor
  · intro b hb
    obtain ⟨x, _, rfl⟩ := mem_image.mp hb
    exact labelCard x
  · intro b hb e he hne
    obtain ⟨x, _, rfl⟩ := mem_image.mp hb
    obtain ⟨y, _, rfl⟩ := mem_image.mp he
    exact intersection (fun h => hne (congrArg labels h))

/-- The survivor support by the four ordinary geometric exclusions. -/
def remove (T : Finset (Square n)) (x : Square n) : Finset (Square n) :=
  T.filter fun y => y.1 ≠ x.1 ∧ y.2 ≠ x.2 ∧ diff y ≠ diff x ∧ plus y ≠ plus x

theorem delete (T : Finset (Square n)) (x : Square n) :
    kept (support T) (labels x) = support (remove T x) := by
  ext b
  simp only [kept,support,remove,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hd⟩
    exact ⟨y,⟨hy,disjoint_iff.mp hd⟩,rfl⟩
  · rintro ⟨y,⟨hy,hd⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,disjoint_iff.mpr hd⟩

end Queens

variable {ι : Type} [DecidableEq ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {ρ : ℝ}

/-- Inject the deleted cells through a surviving label into the pivot's
    four labels. If two cells shared both, linearity forces equality. -/
theorem incident_card (lin : LinearBoard S) (he : e ∈ S) (i : ι) (hi : i ∉ e) :
    (star (lost S e) i).card ≤ 4 := by
  classical
  have pick (b : Finset ι) (h : b ∈ star (lost S e) i) : ∃ j, j ∈ b ∧ j ∈ e := by
    exact not_disjoint_iff.mp (mem_filter.mp (mem_filter.mp h).1).2
  let f : ↥(star (lost S e) i) → ↥e :=
    fun b => ⟨(pick b b.property).choose,(pick b b.property).choose_spec.2⟩
  have inj : Function.Injective f := by
    intro b a eq
    apply Subtype.ext
    have hb := mem_filter.mp b.property
    have ha := mem_filter.mp a.property
    have jb : (f b).val ∈ b.val := (pick b b.property).choose_spec.1
    have ja : (f b).val ∈ a.val := by rw [eq]; exact (pick a a.property).choose_spec.1
    by_contra hne
    have cd := lin.2 _ (mem_filter.mp hb.1).1 _ (mem_filter.mp ha.1).1 hne
    have hii := card_le_one.mp cd i (mem_inter.mpr ⟨hb.2,ha.2⟩)
       (f b).val (mem_inter.mpr ⟨jb,ja⟩)
    exact hi (hii.symm ▸ (f b).property)
  exact (card_le_card_of_injective inj).trans_eq (lin.1 e he)

theorem lost_load (lin : LinearBoard S) (he : e ∈ S) (hρ : 0 ≤ ρ)
    (cap : ∀ b ∈ S, p b ≤ ρ) (i : ι) (hi : i ∉ e) :
    load (lost S e) p i ≤ 4*ρ := by
  unfold load
  have h := sum_le_card_nsmul (star (lost S e) i) p ρ
    (fun b hb => cap b (mem_filter.mp (mem_filter.mp hb).1).1)
  rw [nsmul_eq_mul] at h
  have h' : ((star (lost S e) i).card : ℝ) ≤ 4 := by
    exact_mod_cast incident_card lin he i hi
  exact h.trans (mul_le_mul_of_nonneg_right h' hρ)

theorem lost_total (_he : e ∈ S) (hc : e.card=4) (hp : ∀ b ∈ S, 0 ≤ p b)
    (hd : ∀ i, load S p i ≤ 1) : ∑ b ∈ lost S e, p b ≤ 4 := by
  calc
    _ ≤ ∑ b ∈ lost S e, ∑ i ∈ e, (if i ∈ b then p b else 0) := by
      apply sum_le_sum
      intro b hb
      obtain ⟨hb',hn⟩ := mem_filter.mp hb
      obtain ⟨j,hj,hje⟩ := not_disjoint_iff.mp hn
      have h := single_le_sum (f:=fun i => if i ∈ b then p b else 0)
        (fun i _ => ite_nonneg (hp b hb') le_rfl) hje
      rw [if_pos hj] at h
      exact h
    _ ≤ ∑ i ∈ e, load S p i := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      unfold load star
      rw [sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun b hb _ => ite_nonneg (hp b hb) le_rfl)
    _ ≤ ∑ _i ∈ e, (1:ℝ) := sum_le_sum (fun i _ => hd i)
    _ = 4 := by simp [hc]

end QD
end PartGeometry

-- Contraction.lean
section PartContraction
namespace QD

/-- Two tangent inequalities sandwich the difference between the two
    exponential remainders. No derivative estimate is required. -/
private theorem expDiffUp {u v R : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R)
    (hR : R ≤ 1) (hle : v ≤ u) :
    |(Real.exp u - 1 - u) - (Real.exp v - 1 - v)| ≤ 2 * R * |u-v| := by
  have lo := Real.add_one_le_exp (u - v)
  have hi := Real.add_one_le_exp (v - u)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at lo hi
  have eu := (abs_le.mp (Real.abs_exp_sub_one_le (hu.trans hR))).2
  have ev := (abs_le.mp (Real.abs_exp_sub_one_le (hv.trans hR))).1
  have bu : Real.exp u - 1 ≤ 2 * R := by linarith
  have bv : -(2 * R) ≤ Real.exp v - 1 := by linarith
  have hd := sub_nonneg.mpr hle
  rw [abs_of_nonneg hd]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right bv hd]
  · linarith [mul_le_mul_of_nonneg_right bu hd]

theorem expDiffSharp {u v R : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) (hR : R ≤ 1) :
    |(Real.exp u - 1 - u) - (Real.exp v - 1 - v)| ≤ 2 * R * |u-v| := by
  rcases le_total v u with h|h
  · exact expDiffUp hu hv hR h
  · rw [abs_sub_comm, abs_sub_comm u v]
    exact expDiffUp hv hu hR h

theorem expDiff {u v R : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) (hR : R ≤ 1/4) :
    |(Real.exp u - 1 - u) - (Real.exp v - 1 - v)| ≤ 4 * R * |u-v| := by
  have h := (abs_nonneg u).trans hu
  refine (expDiffSharp hu hv (by linarith)).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem expQuad {u R : ℝ} (hu : |u| ≤ R) (hR : R ≤ 1/4) :
    |Real.exp u - 1 - u| ≤ R^2 := by
  refine (Real.abs_exp_sub_one_sub_id_le (hu.trans (by linarith))).trans ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hu 2

/-- The box is an ordinary closed ball for the sup metric on a finite product.
    The finite index type may be empty, and the radius may be zero. -/
theorem boxFixedPoint {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ι → ℝ) (r : ℝ)
    (hr : 0 ≤ r) (start : ∀ i, |F 0 i| ≤ r/2)
    (lip : ∀ x y : ι → ℝ, (∀ i, |x i| ≤ r) → (∀ i, |y i| ≤ r) →
      ∀ d : ℝ, 0 ≤ d → (∀ i, |x i - y i| ≤ d) → ∀ i, |F x i - F y i| ≤ d/2) :
    ∃ x, F x = x ∧ ∀ i, |x i| ≤ r := by
  let S := Metric.closedBall (0 : ι → ℝ) r
  have box (x : ι → ℝ) : x ∈ S ↔ ∀ i, |x i| ≤ r := by
    simp only [S, Metric.mem_closedBall, dist_pi_le_iff hr, Real.dist_eq, Pi.zero_apply, sub_zero]
  have z : (0 : ι → ℝ) ∈ S := Metric.mem_closedBall_self hr
  have maps : Set.MapsTo F S S := by
    intro x hx
    apply (box _).mpr
    intro i
    have h := lip x 0 ((box _).mp hx) ((box _).mp z) r hr
      (by simpa using (box _).mp hx) i
    have h' := (abs_le.mp (start i))
    have h'' := abs_le.mp h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let K : NNReal := ⟨1/2, by norm_num⟩
  have hc : ContractingWith K (maps.restrict F S S) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · change (1:ℝ)/2 < 1
      norm_num
    intro x y
    change dist (F x) (F y) ≤ ((1:ℝ)/2) * dist (x : ι → ℝ) (y : ι → ℝ)
    rw [one_div, inv_mul_eq_div]
    refine (dist_pi_le_iff (by positivity)).mpr ?_
    intro i
    rw [Real.dist_eq]
    exact lip x y ((box _).mp x.property) ((box _).mp y.property)
      _ dist_nonneg (fun b => by simpa [Real.dist_eq] using dist_le_pi_dist (x : ι → ℝ) (y : ι → ℝ) b) i
  have complete : IsComplete S := Metric.isClosed_closedBall.isComplete
  obtain ⟨x, hx, hfx, _⟩ := ContractingWith.exists_fixedPoint' complete maps hc z (edist_ne_top _ _)
  exact ⟨x, hfx, (box _).mp hx⟩

end QD
end PartContraction

-- Force.lean
section PartForce
/-! An exact Newton equation on the full parent label set. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g : ι → ℝ} {m ρ r : ℝ}

theorem split_star (S : Board ι) (e : Finset ι) (i : ι) (f : Finset ι → ℝ) :
    (∑ b ∈ star (kept S e) i, f b) + (∑ b ∈ star (lost S e) i, f b) =
      ∑ b ∈ star S i, f b := by
  have hh : star (kept S e) i = (star S i).filter (fun b => Disjoint b e) := by
    ext; simp [star,kept, and_left_comm, and_comm]
  have hl : star (lost S e) i = (star S i).filter (fun b => ¬ Disjoint b e) := by
    ext; simp [star,lost, and_left_comm, and_comm]
  rw [hh,hl,sum_filter_add_sum_filter_not]

theorem rhs_start (S : Board ι) (p : Finset ι → ℝ) (s : ι → ℝ) (e : Finset ι) :
    rhs S p s e 0 = source S p e := by
  ext i
  simp [rhs,source,along,remExp]

theorem chi_along (b e : Finset ι) : along (chi e) b = ((b ∩ e).card : ℝ) := by
  unfold along chi
  rw [← sum_filter]
  have u : b.filter (fun i => i ∈ e) = b ∩ e := by ext; simp
  simp [u]

lemma meet_one (lin : LinearBoard S) (he : e ∈ S) {b : Finset ι}
    (hb : b ∈ S) (hne : b ≠ e) (h : ¬ Disjoint b e) : (b ∩ e).card = 1 := by
  have pos := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp h)
  exact le_antisymm (lin.2 b hb e he hne) pos

/-- On deleted coordinates the source really is 3p_e. On the other
coordinates it counts each lost incident cell exactly once. -/
theorem source_action (lin : LinearBoard S) (bal : balance S p s) (he : e ∈ S) (i : ι) :
    source S p e i = action S p s (chi e) i - chi e i := by
  unfold action source
  simp_rw [chi_along]
  by_cases hi : i ∈ e
  · have hsum : ∑ b ∈ star S i, p b * ((b ∩ e).card : ℝ) =
        load S p i + 3*p e := by
      have hei : e ∈ star S i := mem_filter.mpr ⟨he,hi⟩
      calc
        _ = ∑ b ∈ star S i, (p b + if e = b then 3*p e else 0) := by
          refine sum_congr rfl fun b hb => ?_
          rcases eq_or_ne b e with rfl | ne
          · simp [lin.1 _ he]; ring
          · have hd : ¬ Disjoint b e := not_disjoint_iff.mpr ⟨i,(mem_filter.mp hb).2,hi⟩
            rw [meet_one lin he (mem_filter.mp hb).1 ne hd, if_neg ne.symm]
            simp
        _ = _ := by simp [sum_add_distrib, load, hei]
    rw [hsum, if_pos hi, chi, if_pos hi]
    linarith [bal i]
  · have ha : ∑ b ∈ star S i, p b * ((b ∩ e).card : ℝ) = load (lost S e) p i := by
      rw [← split_star S e i]
      have hzero : (∑ b ∈ star (kept S e) i, p b * ((b ∩ e).card : ℝ)) = 0 := by
        apply sum_eq_zero
        intro b hb
        have hd : Disjoint b e := (mem_filter.mp (mem_filter.mp hb).1).2
        simp [disjoint_iff_inter_eq_empty.mp hd]
      rw [hzero,zero_add]
      refine sum_congr rfl fun b hb => ?_
      obtain ⟨hb1,hib⟩ := mem_filter.mp hb
      obtain ⟨hb2,hnd⟩ := mem_filter.mp hb1
      have hne : b ≠ e := by rintro rfl; contradiction
      rw [meet_one lin he hb2 hne hnd]
      simp
    rw [ha, if_neg hi, chi, if_neg hi]
    ring

omit [DecidableEq ι] in
lemma bound_along {x : ι → ℝ} {b : Finset ι} (hb : b.card = 4)
    (hx : ∀ i, |x i| ≤ r) : |along x b| ≤ 4*r := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [hb] using sum_le_card_nsmul b (fun i => |x i|) r (fun i _ => hx i)

omit [DecidableEq ι] in
lemma bound_block {A : Board ι} {f : Finset ι → ℝ} {L : ℝ}
    (hp : ∀ b ∈ A, 0 ≤ p b) (hf : ∀ b ∈ A, |f b| ≤ L) :
    |∑ b ∈ A, p b * f b| ≤ (∑ b ∈ A, p b)*L := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro b hb
  rw [abs_mul, abs_of_nonneg (hp b hb)]
  exact mul_le_mul_of_nonneg_left (hf b hb) (hp b hb)

lemma Parent.load_bounds (A : Parent S p s g m ρ) (i : ι) :
    0 ≤ load S p i ∧ load S p i ≤ 1 := by
  exact ⟨sum_nonneg fun b hb => (A.weights b (mem_filter.mp hb).1).1,
    by linarith [A.bal i, A.slack i]⟩

lemma Parent.force (A : Parent S p s g m ρ) (he : e ∈ S) (i : ι) :
    |source S p e i| ≤ 4*ρ := by
  have h := A.weights e he
  unfold source
  split
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rename_i hi
    have hz : 0 ≤ load (lost S e) p i :=
      sum_nonneg fun b hb => (A.weights b (mem_filter.mp (mem_filter.mp hb).1).1).1
    rw [abs_of_nonneg hz]
    exact lost_load A.lin he (h.1.trans h.2) (fun b hb => (A.weights b hb).2) i hi

lemma Parent.rhs_lip (A : Parent S p s g m ρ) (he : e ∈ S)
    (hr : 0 ≤ r) (hr' : r ≤ 1/8) {x y : ι → ℝ}
    (hx : ∀ i, |x i| ≤ r) (hy : ∀ i, |y i| ≤ r) {d : ℝ} (hd : 0 ≤ d)
    (hdiff : ∀ i, |x i - y i| ≤ d) (i : ι) :
    |rhs S p s e x i - rhs S p s e y i| ≤ (16*ρ + 32*r)*d := by
  have hρ := (A.weights e he).1.trans (A.weights e he).2
  by_cases hi : i ∈ e
  · simp only [rhs,if_pos hi,sub_self,abs_zero]
    positivity
  have hL : load (lost S e) p i ≤ 4*ρ :=
    lost_load A.lin he hρ (fun b hb => (A.weights b hb).2) i hi
  have h0 : 0 ≤ load (lost S e) p i :=
    sum_nonneg fun b hb => (A.weights b (mem_filter.mp (mem_filter.mp hb).1).1).1
  have hsum : s i + load (kept S e) p i ≤ 1 := by
    have hs : load (kept S e) p i + load (lost S e) p i = load S p i :=
      split_star S e i p
    linarith [A.bal i]
  have hsub {b : Finset ι} (hb : b ∈ S) : |along x b - along y b| ≤ 4*d := by
    simpa only [along,sum_sub_distrib] using
      bound_along (x:=fun j => x j - y j) (A.lin.1 b hb) hdiff
  have hlost : |∑ b ∈ star (lost S e) i, p b * (along x b - along y b)| ≤
      load (lost S e) p i * (4*d) :=
    bound_block (fun b hb => (A.weights b (mem_filter.mp (mem_filter.mp hb).1).1).1)
      (fun b hb => hsub (mem_filter.mp (mem_filter.mp hb).1).1)
  have hkeep : |∑ b ∈ star (kept S e) i, p b *
      (remExp (along x b) - remExp (along y b))| ≤ load (kept S e) p i * (32*r*d) := by
    refine bound_block (fun b hb => (A.weights b (mem_filter.mp (mem_filter.mp hb).1).1).1) ?_
    intro b hb
    have h := (mem_filter.mp (mem_filter.mp hb).1).1
    have h4 := A.lin.1 _ h
    apply (expDiffSharp (bound_along h4 hx) (bound_along h4 hy) (by linarith)).trans
    linarith only [mul_le_mul_of_nonneg_left (hsub h) hr]
  have hs : |s i * (remExp (x i)-remExp (y i))| ≤ s i * (32*r*d) := by
    rw [abs_mul,abs_of_nonneg (A.slack i)]
    apply mul_le_mul_of_nonneg_left _ (A.slack i)
    apply (expDiffSharp (hx i) (hy i) (by linarith)).trans
    linarith only [mul_le_mul_of_nonneg_left (hdiff i) hr, mul_nonneg hr hd]
  rw [abs_le] at hlost hkeep hs ⊢
  simp only [mul_sub,sum_sub_distrib] at hlost hkeep hs
  simp only [rhs,if_neg hi]
  have ha := mul_le_mul_of_nonneg_right hsum (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) hr) hd)
  have hb := mul_le_mul_of_nonneg_right hL hd
  constructor <;> linarith only [hs,hlost,hkeep,ha,hb]
end QD
end
end PartForce

-- Projection.lean
section PartProjection
/-! Projection is done after the fixed point. Deleted coordinates stay in
the ambient type, with slack one, no incidence and zero gauge in the child. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h : ι → ℝ} {m ρ : ℝ}

def trim (g : ι → ℝ) (e : Finset ι) (i : ι) := if i ∈ e then 0 else g i
def nextSlack (s : ι → ℝ) (e : Finset ι) (x : ι → ℝ) (i : ι) :=
  if i ∈ e then 1 else s i * exp (x i)

theorem trimmed_along (g : ι → ℝ) {b : Finset ι} (hb : b ∈ kept S e) :
    along (trim g e) b = along g b := by
  refine sum_congr rfl fun i hi => ?_
  exact if_neg (disjoint_left.mp (mem_filter.mp hb).2 hi)

variable [Fintype ι]
lemma dot_load (S : Board ι) (p : Finset ι → ℝ) (g : ι → ℝ) :
    ∑ i, g i * load S p i = ∑ b ∈ S, p b * along g b := by
  simp only [load,star,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp [along, mul_comm, Finset.mul_sum]

theorem trim_sum (g : ι → ℝ) (e : Finset ι) :
    ∑ i, trim g e i = ∑ i, g i - along g e := by
  have hh (i : ι) : trim g e i = g i - if i ∈ e then g i else 0 := by
    by_cases hi : i ∈ e <;> simp [trim,hi]
  simp only [hh,sum_sub_distrib,← sum_filter,along]
  simp

lemma Parent.gauge_sum (A : Parent S p s g m ρ) : ∑ i, g i = 0 := by
  have h (i : ι) : g i = g i * load S p i := by
    linarith only [A.gauge i,congrArg (fun z : ℝ => z * g i) (A.bal i)]
  rw [sum_congr rfl (fun i _ => h i),dot_load]
  exact sum_eq_zero fun b hb => by rw [A.axes b hb,mul_zero]

lemma Parent.extended (A : Parent S p s g m ρ)
    (fixeq : shifted S p s g m h = rhs S p s e h) (i : ι) :
    nextSlack s e h i + load (kept S e) (update p h) i +
      trim g e i * ((∑ j, g j * h j)/(2*m)) = 1 := by
  by_cases hi : i ∈ e
  · have hs : star (kept S e) i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro b hb
      exact disjoint_left.mp (mem_filter.mp (mem_filter.mp hb).1).2 (mem_filter.mp hb).2 hi
    simp [nextSlack,hi,load,hs,trim]
  · have hf := congrFun fixeq i
    simp only [shifted,action,rhs,if_neg hi,remExp,mul_sub,mul_one,sum_sub_distrib] at hf
    have H := A.bal i
    unfold load at H
    rw [← split_star S e i] at H
    rw [← split_star S e i (fun b => p b * along h b)] at hf
    simp only [nextSlack,trim,if_neg hi,load,update]
    unfold load at hf
    linarith only [hf,H]

theorem Parent.balanced_child (A : Parent S p s g m ρ) (he : e ∈ S)
    (hm : 0 < m) (live : ∃ i, i ∉ e ∧ g i ≠ 0) (fixeq : shifted S p s g m h = rhs S p s e h) :
    balance (kept S e) (update p h) (nextSlack s e h) ∧ ∑ j, g j * h j = 0 := by
  let t := (∑ j, g j * h j)/(2*m)
  have hc : ∑ i, trim g e i * load (kept S e) (update p h) i = 0 := by
    rw [dot_load]
    exact sum_eq_zero fun b hb => by
      rw [trimmed_along g hb, A.axes b (mem_filter.mp hb).1,mul_zero]
  have hs : ∑ i, trim g e i = 0 := by rw [trim_sum,A.gauge_sum,A.axes e he,sub_zero]
  have ht (i : ι) : trim g e i * load (kept S e) (update p h) i +
      (trim g e i)^2 * t = trim g e i := by
    have hq : trim g e i * nextSlack s e h i = 0 := by
      by_cases hi : i ∈ e
      · simp [trim,hi]
      · simp only [trim,nextSlack, if_neg hi]
        rw [← mul_assoc, mul_comm (g i), A.gauge i, zero_mul]
    have hl := congrArg (fun z : ℝ => trim g e i * z) (A.extended fixeq i)
    dsimp [t]
    linarith only [hl,hq]
  have ht' := sum_congr (rfl : (univ : Finset ι) = univ) (fun i _ => ht i)
  rw [sum_add_distrib,← sum_mul,hc,hs,zero_add] at ht'
  obtain ⟨i,hi,hg⟩ := live
  have hpos : 0 < ∑ j, (trim g e j)^2 :=
    sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero (by simp [trim,hi,hg])⟩
  have ht0 : t = 0 := (mul_eq_zero.mp ht').resolve_left hpos.ne'
  have hg0 := (div_eq_zero_iff.mp ht0).resolve_right (mul_ne_zero (by norm_num) hm.ne')
  exact ⟨fun i => by simpa [hg0] using A.extended fixeq i, hg0⟩
end QD
end
end PartProjection

-- Hessian.lean
section PartHessian
/-! The shifted parent operator is a linear map. Its departure from identity
has uniformly small entries and bounded row sums. The total estimate counts
incidences, so it remains valid with arbitrarily many unused labels. -/
noncomputable section
namespace QD
open Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {S : Board ι} {p : Finset ι → ℝ} {s g : ι → ℝ} {m ρ : ℝ}

def shiftMap (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m : ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := shifted S p s g m
  map_add' x y := by
    funext i
    simp only [shifted,action,along,Pi.add_apply,mul_add,sum_add_distrib,add_div]
    ring
  map_smul' c x := by
    funext i
    have H (b : Finset ι) : along (c • x) b = c * along x b := by
      simp only [along,Pi.smul_apply,smul_eq_mul,mul_sum]
    have J : (∑ j, g j * (c • x) j) = c * ∑ j, g j * x j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    have U : (∑ b ∈ star S i, p b * along (c • x) b) =
        c * ∑ b ∈ star S i, p b * along x b := by
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      rw [H]
      ring
    change shifted S p s g m (c • x) i = c * shifted S p s g m x i
    unfold shifted action
    rw [J,U,Pi.smul_apply,smul_eq_mul]
    ring

@[simp] theorem shiftMap_apply (x : ι → ℝ) :
    shiftMap S p s g m x = shifted S p s g m x := rfl

def neighbour (S : Board ι) (p : Finset ι → ℝ) (i j : ι) :=
  ∑ b ∈ star S i, if j ∈ b.erase i then p b else 0

def offMatrix (S : Board ι) (p : Finset ι → ℝ) (g : ι → ℝ) (m : ℝ) (i j : ι) :=
  neighbour S p i j + g i * g j / (2*m)

lemma neighbourEval (S : Board ι) (p : Finset ι → ℝ) (i : ι) (x : ι → ℝ) :
    (∑ j, neighbour S p i j * x j) =
       ∑ b ∈ star S i, p b * ∑ j ∈ b.erase i, x j := by
  simp only [neighbour,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp only [ite_mul,zero_mul,sum_ite_mem,univ_inter,mul_sum]

lemma offForm (A : Parent S p s g m ρ) (x : ι → ℝ) (i : ι) :
    shiftMap S p s g m x i = x i + ∑ j, offMatrix S p g m i j * x j := by
  have K : (∑ j, g i * g j / (2*m) * x j) = g i * ((∑ j, g j * x j)/(2*m)) := by
    simp only [div_eq_mul_inv,sum_mul,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have E : (∑ b ∈ star S i, p b * along x b) =
      load S p i * x i + ∑ b ∈ star S i, p b * ∑ j ∈ b.erase i, x j := by
    rw [load,sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    rw [along,←add_sum_erase b x (mem_filter.mp hb).2,mul_add]
  rw [shiftMap_apply,shifted,action,E]
  simp only [offMatrix,add_mul,sum_add_distrib]
  rw [neighbourEval,K]
  linarith only [congrArg (fun r : ℝ => r*x i) (A.bal i)]

omit [Fintype ι] in
lemma neighbourCap (A : Parent S p s g m ρ) (hρ : 0 ≤ ρ) (i j : ι) :
    0 ≤ neighbour S p i j ∧ neighbour S p i j ≤ ρ := by
  let U := (star S i).filter (fun b => j ∈ b.erase i)
  have size : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb e he
    have rb := mem_filter.mp hb
    have re := mem_filter.mp he
    have sb := mem_filter.mp rb.1
    have se := mem_filter.mp re.1
    have ub := mem_erase.mp rb.2
    have ue := mem_erase.mp re.2
    by_contra hne
    exact ub.1 (card_le_one.mp (A.lin.2 b sb.1 e se.1 hne)
      j (mem_inter.mpr ⟨ub.2,ue.2⟩) i (mem_inter.mpr ⟨sb.2,se.2⟩))
  have sub : U ⊆ S := fun _ hb => (mem_filter.mp (mem_filter.mp hb).1).1
  unfold neighbour
  rw [←sum_filter]
  constructor
  · exact sum_nonneg (fun b hb => (A.weights b (sub hb)).1)
  · have h := sum_le_card_nsmul U p ρ (fun b hb => (A.weights b (sub hb)).2)
    rw [nsmul_eq_mul] at h
    have hs : (U.card : ℝ) ≤ 1 := by exact_mod_cast size
    exact h.trans ((mul_le_mul_of_nonneg_right hs hρ).trans_eq (one_mul _))

lemma neighbourRow (A : Parent S p s g m ρ) (i : ι) :
    (∑ j, neighbour S p i j) = 3*load S p i := by
  have h := neighbourEval S p i (fun _ => 1)
  simp only [mul_one] at h
  rw [h,load,mul_sum]
  apply sum_congr rfl
  intro b hb
  obtain ⟨hs,hi⟩ := mem_filter.mp hb
  simp [card_erase_of_mem hi,A.lin.1 b hs,mul_comm]

lemma allLoads (A : Parent S p s g m ρ) :
    (∑ i, load S p i) = 4*m := by
  simp only [load,star,sum_filter]
  rw [sum_comm,←A.total,mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [sum_ite_mem,univ_inter,sum_const,A.lin.1 b hb]
  simp [nsmul_eq_mul]


/-- Entrywise and aggregate bounds for the actual shifted parent operator.
    In fact the sum over all entries is at most 14*m. -/
theorem offBounds (A : Parent S p s g m ρ)
    (hm : 0 < m) (hmρ : 1/(2*m) ≤ ρ)
    (hg : ∑ i, |g i| = 2*m) (hg' : ∀ i, |g i| ≤ 1) :
    (∀ x i, shiftMap S p s g m x i =
        x i + ∑ j, offMatrix S p g m i j * x j) ∧
    (∀ i j, |offMatrix S p g m i j| ≤ 2*ρ) ∧
    (∀ i, ∑ j, |offMatrix S p g m i j| ≤ 4) ∧
    (∑ i, ∑ j, |offMatrix S p g m i j|) ≤ 16*m := by
  have hm2 : 0 < 2*m := by positivity
  have hρ : 0 ≤ ρ := le_trans (by positivity) hmρ
  have H (i j : ι) : |offMatrix S p g m i j| ≤
      neighbour S p i j + |g i| * |g j| / (2*m) := by
    unfold offMatrix
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_div,abs_mul,abs_of_pos hm2,abs_of_nonneg (neighbourCap A hρ i j).1]
  have R (i : ι) : ∑ j, |offMatrix S p g m i j| ≤ 3*load S p i + |g i| := by
    have H' := sum_le_sum (s:=univ) (fun j _ => H i j)
    rw [sum_add_distrib,neighbourRow A] at H'
    simp only [div_eq_mul_inv,←sum_mul,←mul_sum,hg] at H'
    have h : |g i| * (2*m)*(2*m)⁻¹ = |g i| := by field_simp
    rw [h] at H'
    exact H'
  refine ⟨offForm A,?_,?_,?_⟩
  · intro i j
    have cap : |g i| * |g j| ≤ 1 :=
      (mul_le_mul (hg' i) (hg' j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h := (div_le_div_of_nonneg_right cap hm2.le).trans hmρ
    linarith only [H i j,h,(neighbourCap A hρ i j).2]
  · intro i
    linarith only [R i,A.bal i,A.slack i,hg' i]
  · have Z := sum_le_sum (s:=univ) (fun i _ => R i)
    rw [sum_add_distrib,←mul_sum,allLoads A,hg] at Z
    linarith only [Z,hm]

end QD
end
end PartHessian

-- Gap.lean
section PartGap
/-! An explicit inverse bound from a quadratic gap for D = I+B.
    The number of coordinates need not be controlled by the board size.
    The total and row bounds refer to B alone, including its diagonal. -/

namespace QD
open Finset
variable {ι : Type} [Fintype ι]

theorem gapSquare (D : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (γ : ℝ)
    (gap : ∀ x, γ * (∑ i, (x i)^2) ≤ ∑ i, x i * D x i) (hγ : 0 < γ) (y : ι → ℝ) :
    γ^2 * (∑ i, (y i)^2) ≤ ∑ i, (D y i)^2 := by
  have hn : 0 ≤ ∑ i, (y i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases hn.eq_or_lt with he|hp
  · rw [← he, mul_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = (γ * ∑ i, (y i)^2)^2 := by ring
    _ ≤ (∑ i, y i * D y i)^2 := pow_le_pow_left₀ (mul_nonneg hγ.le hn) (gap y) 2
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq univ y (D y)

private theorem rowBound (B : ι → ι → ℝ) (v : ι → ℝ) (d : ℝ)
    (hv : ∀ i, |v i| ≤ d) (i : ι) :
    |∑ j, B i j * v j| ≤ (∑ j, |B i j|) * d := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)

private theorem energyBound (B : ι → ι → ℝ) (v : ι → ℝ) (d m : ℝ)
    (hv : ∀ i, |v i| ≤ d)
    (row : ∀ i, ∑ j, |B i j| ≤ 4) (total : ∑ i, ∑ j, |B i j| ≤ 16*m) :
    (∑ i, (∑ j, B i j * v j)^2) ≤ 64*m*d^2 := by
  calc
    _ ≤ ∑ i, (∑ j, |B i j|) * (4*d^2) := by
      apply sum_le_sum
      intro i _
      have hr : 0 ≤ ∑ j, |B i j| := sum_nonneg fun _ _ => abs_nonneg _
      have hs := pow_le_pow_left₀ (abs_nonneg _) (rowBound B v d hv i) 2
      rw [sq_abs, mul_pow] at hs
      refine hs.trans ?_
      calc
        _ = (∑ j, |B i j|) * (∑ j, |B i j|) * d^2 := by rw [sq]
        _ ≤ (∑ j, |B i j|) * 4 * d^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (row i) hr) (sq_nonneg _)
        _ = _ := by ring
    _ = (∑ i, ∑ j, |B i j|) * (4*d^2) := (sum_mul _ _ _).symm
    _ ≤ (16*m)*(4*d^2) := mul_le_mul_of_nonneg_right total (by positivity)
    _ = _ := by ring

private theorem weightedRowSq (B : ι → ι → ℝ) (ρ : ℝ)
    (entry : ∀ i j, |B i j| ≤ ρ) (row : ∀ i, ∑ j, |B i j| ≤ 4)
    (hρ : 0 ≤ ρ) (i : ι) : ∑ j, (B i j)^2 ≤ 4*ρ := by
  calc
    _ ≤ ∑ j, |B i j| * ρ := by
      apply sum_le_sum
      intro j _
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left (entry i j) (abs_nonneg _)
    _ = (∑ j, |B i j|) * ρ := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (row i) hρ

/-- Write v = D x and y = x - v, so that D y = -B v.
    The gap controls y in quadratic mean. A final row estimate controls B y. -/
theorem coordinateBound (D : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (B : ι → ι → ℝ) (ρ m C γ : ℝ)
    (form : ∀ x i, D x i = x i + ∑ j, B i j * x j)
    (entry : ∀ i j, |B i j| ≤ ρ) (row : ∀ i, ∑ j, |B i j| ≤ 4)
    (total : ∑ i, ∑ j, |B i j| ≤ 16*m)
    (gap : ∀ x, γ * (∑ i, (x i)^2) ≤ ∑ i, x i * D x i)
    (hγ : 0 < γ) (hρ : 0 ≤ ρ) (hm : 0 ≤ m) (hC : ρ*m ≤ C)
    (x v : ι → ℝ) (d : ℝ) (hd : 0 ≤ d) (hv : ∀ i, |v i| ≤ d) (he : D x = v) (i : ι) :
    |x i| ≤ (5+(1+256*C)/γ)*d := by
  let y := x - v
  have Dy (l : ι) : D y l = -(∑ j, B l j * v j) := by
    unfold y
    rw [map_sub, he, Pi.sub_apply, form v]
    ring
  have e : γ^2 * (∑ j, (y j)^2) ≤ 64*m*d^2 := by
    refine (gapSquare D γ gap hγ y).trans ?_
    simp only [Dy, neg_sq]
    exact energyBound B v d m hv row total
  have hn : 0 ≤ C := (mul_nonneg hρ hm).trans hC
  have square : (γ * ∑ j, B i j * y j)^2 ≤ ((1+256*C)*d)^2 := by
    calc
      _ = γ^2 * (∑ j, B i j * y j)^2 := mul_pow _ _ _
      _ ≤ γ^2 * ((∑ j, (B i j)^2) * ∑ j, (y j)^2) :=
        mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ (B i) y) (sq_nonneg _)
      _ = (∑ j, (B i j)^2) * (γ^2 * ∑ j, (y j)^2) := by ring
      _ ≤ (4*ρ) * (64*m*d^2) :=
        mul_le_mul (weightedRowSq B ρ entry row hρ i) e
          (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
      _ = 256*(ρ*m)*d^2 := by ring
      _ ≤ 256*C*d^2 := by gcongr
      _ ≤ _ := by
        rw [mul_pow (1+256*C)]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C]) (sq_nonneg _)
  have by' : |∑ j, B i j * y j| ≤ (1+256*C)/γ*d := by
    have hh := abs_le_of_sq_le_sq square (by positivity)
    rw [abs_mul, abs_of_pos hγ] at hh
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ, mul_comm]
    exact hh
  have bv : |∑ j, B i j * v j| ≤ 4*d :=
    (rowBound B v d hv i).trans (mul_le_mul_of_nonneg_right (row i) hd)
  have rel : x i = v i + (-(∑ j, B i j * v j)) + (-(∑ j, B i j * y j)) := by
    have eq := Dy i
    rw [form y] at eq
    have hy : y i = x i - v i := rfl
    linarith
  rw [rel]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg, abs_neg]
  linarith [hv i]

theorem inverseBound (D : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (B : ι → ι → ℝ) (ρ m C γ : ℝ)
    (form : ∀ x i, D x i = x i + ∑ j, B i j * x j)
    (entry : ∀ i j, |B i j| ≤ ρ) (row : ∀ i, ∑ j, |B i j| ≤ 4)
    (total : ∑ i, ∑ j, |B i j| ≤ 16*m)
    (gap : ∀ x, γ * (∑ i, (x i)^2) ≤ ∑ i, x i * D x i)
    (hγ : 0 < γ) (hρ : 0 ≤ ρ) (hm : 0 ≤ m) (hC : ρ*m ≤ C) :
    ∃ V : (ι → ℝ) → ι → ℝ, (∀ y, D (V y) = y) ∧
      (∀ y z : ι → ℝ, ∀ d : ℝ, 0 ≤ d → (∀ i, |y i-z i| ≤ d) →
         ∀ i, |V y i-V z i| ≤ (5+(1+256*C)/γ)*d) ∧ V 0 = 0 := by
  have est := coordinateBound D B ρ m C γ form entry row total gap hγ hρ hm hC
  have inj : Function.Injective D := by
    intro x y he
    have hz : D (x-y) = 0 := by rw [map_sub, he, sub_self]
    have hb := est (x-y) 0 0 le_rfl (by simp) hz
    funext i
    simpa [sub_eq_zero] using hb i
  obtain ⟨V,hV⟩ := (LinearMap.surjective_of_injective inj).hasRightInverse
  refine ⟨V, hV, ?_, inj ((hV 0).trans (map_zero D).symm)⟩
  intro y z d hd h i
  exact est (V y-V z) (y-z) d hd h (by rw [map_sub,hV y,hV z]) i

end QD
end PartGap

-- Motion.lean
section PartMotion
/-! No inverse of a child matrix is required. The same parent solver handles
the fixed point and the linear first variation. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h : ι → ℝ} {m ρ r K C γ : ℝ}

def invConstant (C γ : ℝ) := 5+(1+256*(2*C))/γ
def errorCoeff (K : ℝ) := 8*K^2*(16+256*K)

structure Regular (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m C γ : ℝ)
    : Prop extends Parent S p s g m (C/m) where
  size : 1 < m
  cap : 1 ≤ C
  margin : 0 < γ
  axesTotal : ∑ i, |g i| = 2*m
  axesBound : ∀ i, |g i| ≤ 1
  axesCount : ∀ b ∈ S, along (fun i => |g i|) b = 2
  gap : ∀ x : ι → ℝ, γ * (∑ i, (x i)^2) ≤ ∑ i, x i * shifted S p s g m x i

theorem Regular.hasSolver (A : Regular S p s g m C γ) :
    Nonempty (Solver S p s g m (invConstant C γ)) := by
  have hm : 0 < m := by linarith [A.size]
  have hC : 0 < C := by linarith [A.cap]
  have ht : 1/(2*m) ≤ C/m := by
    field_simp
    linarith [A.cap]
  obtain ⟨form,entry,row,total⟩ := offBounds A.toParent hm ht A.axesTotal A.axesBound
  obtain ⟨V,solve,lip,h0⟩ := inverseBound (shiftMap S p s g m) (offMatrix S p g m)
    (2*(C/m)) m (2*C) γ form entry row total A.gap A.margin (by positivity) hm.le
    (by rw [mul_assoc,div_mul_cancel₀ _ hm.ne'])
  exact ⟨⟨V,solve,lip,h0⟩⟩

theorem Regular.residualAxes (A : Regular S p s g m C γ) (he : e ∈ S) :
    ∑ i, |trim g e i| = 2*(m-1) := by
  have ht : (fun i => |trim g e i|) = trim (fun i => |g i|) e := by
    ext i
    by_cases hi : i ∈ e <;> simp [trim,hi]
  rw [show (∑ i, |trim g e i|) = ∑ i, trim (fun j => |g j|) e i from
        sum_congr rfl fun i _ => congrFun ht i,trim_sum,A.axesTotal,A.axesCount e he]
  ring

theorem Regular.live (A : Regular S p s g m C γ) (he : e ∈ S) :
    ∃ i, i ∉ e ∧ g i ≠ 0 := by
  by_contra! h
  have hz : ∀ i, trim g e i = 0 := by
    intro i
    by_cases hi : i ∈ e
    · simp [trim,hi]
    · simp [trim,hi,h i hi]
  have hsum := A.residualAxes he
  simp only [hz,abs_zero,sum_const_zero] at hsum
  linarith [A.size]

/-- Every solution obeying these bounds is balanced on each surviving label.
w is the full response, and h is an extension of the actual child log change. -/
structure Step (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (e : Finset ι)
    (m r D : ℝ) (h w : ι → ℝ) : Prop where
  response : shifted S p s g m w = source S p e
  equation : shifted S p s g m h = rhs S p s e h
  gauge : ∑ i, g i * h i = 0
  balanced : balance (kept S e) (update p h) (nextSlack s e h)
  small : ∀ i, |h i| ≤ r
  linear : ∀ i, |w i| ≤ r
  error : ∀ i, |h i-w i| ≤ D

theorem Parent.construct (A : Parent S p s g m ρ) (he : e ∈ S) (hm : 0 < m)
    (live : ∃ i, i ∉ e ∧ g i ≠ 0) (V : Solver S p s g m K) (hK : 0 ≤ K)
    (radius : r = 8*K*ρ) (box : r ≤ 1/8) (small : K*(16*ρ + 32*r) ≤ 1/2) :
    ∃ h, Step S p s g e m r (errorCoeff K * ρ^2) h (V.V (source S p e)) := by
  have hρ := (A.weights e he).1.trans (A.weights e he).2
  have hr : 0 ≤ r := by rw [radius]; positivity
  let F : (ι → ℝ) → ι → ℝ := fun x => V.V (rhs S p s e x)
  have st (i : ι) : |V.V (source S p e) i| ≤ r/2 := by
    have H := V.lip (source S p e) 0 (4*ρ) (by positivity)
      (fun j => by simpa using A.force he j) i
    rw [V.zero, Pi.zero_apply, sub_zero] at H
    linarith only [H,radius]
  have start (i : ι) : |F 0 i| ≤ r/2 := by
    simpa [F,rhs_start] using st i
  have lip (x y : ι → ℝ) (hx : ∀ i, |x i| ≤ r) (hy : ∀ i, |y i| ≤ r)
      (d : ℝ) (hd : 0 ≤ d) (hdiff : ∀ i, |x i-y i| ≤ d) (i : ι) :
      |F x i - F y i| ≤ d/2 := by
    refine (V.lip _ _ _ (by positivity : 0 ≤ (16*ρ+32*r)*d)
      (A.rhs_lip he hr box hx hy hd hdiff) i).trans ?_
    linarith only [mul_le_mul_of_nonneg_right small hd]
  obtain ⟨x,hx,bx⟩ := boxFixedPoint F r hr start lip
  have eq : shifted S p s g m x = rhs S p s e x := by
    calc
      _ = shifted S p s g m (F x) := congrArg _ hx.symm
      _ = _ := V.solve _
  obtain ⟨bal,hg⟩ := A.balanced_child he hm live eq
  refine ⟨x,V.solve _,eq,hg,bal,bx,fun i => (st i).trans (by linarith),?_⟩
  intro i
  have hdiff := A.rhs_lip he hr box bx (y:=0) (fun _ => by simpa using hr) hr
    (fun j => by simpa using bx j)
  rw [rhs_start] at hdiff
  have hi := V.lip _ _ _ (by positivity : 0 ≤ (16*ρ+32*r)*r) hdiff i
  change |F x i - _| ≤ _ at hi
  rw [hx] at hi
  refine hi.trans (le_of_eq ?_)
  rw [radius]
  unfold errorCoeff
  ring

def threshold (C K : ℝ) := 2*K*(16+256*K)*C

theorem Regular.parameters (A : Regular S p s g m C γ) (large : threshold C K ≤ m)
    (hK : K = invConstant C γ) :
    0 < K ∧ 0 < C/m ∧ 8*K*(C/m) ≤ 1/8 ∧ K*(16*(C/m)+32*(8*K*(C/m))) ≤ 1/2 := by
  have hm : 0 < m := by linarith [A.size]
  have hC : 0 < C := by linarith [A.cap]
  have hg := A.margin
  have hk : 0 < K := by rw [hK]; unfold invConstant; positivity
  unfold threshold at large
  refine ⟨hk,by positivity,?_,?_⟩
  · field_simp
    have hk5 : 5 ≤ K := by rw [hK]; unfold invConstant; exact le_add_of_nonneg_right (by positivity)
    have h := mul_le_mul_of_nonneg_right hk5 (show 0 ≤ K*C by positivity)
    linarith only [large,h,show 0 ≤ K*C by positivity]
  · field_simp
    linarith only [large]

theorem Regular.step (A : Regular S p s g m C γ) (he : e ∈ S)
    (large : threshold C (invConstant C γ) ≤ m) :
    ∃ h w, Step S p s g e m (8*invConstant C γ*(C/m))
      (errorCoeff (invConstant C γ) * (C/m)^2) h w := by
  obtain ⟨V⟩ := A.hasSolver
  obtain ⟨hk,_,box,sm⟩ := A.parameters large rfl
  obtain ⟨x,hx⟩ := A.toParent.construct he (by linarith [A.size]) (A.live he)
    V hk.le rfl box sm
  exact ⟨x,_,hx⟩
end QD
end
end PartMotion

-- Movement.lean
section PartMovement
/-!
Movement and cubic sums for the deletion step, independent of the total
number of labels. All estimates use only the parent and child balances,
an upper bound on the new log increments, and the total lost mass.
-/

noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h : ι → ℝ} {m ρ r : ℝ}

private lemma small_exp_bounds {a : ℝ} (ha : |a| ≤ 1 / 2) :
    |a| ≤ 2 * |exp a - 1| ∧ |exp a - 1| ≤ 2 * |a| := by
  have ht := abs_exp_sub_one_sub_id_le (show |a| ≤ 1 by linarith)
  have he : a^2 ≤ |a|/2 := by
    have hh := mul_le_mul_of_nonneg_left ha (abs_nonneg a)
    nlinarith [sq_abs a]
  have h₁ := abs_sub_le a (exp a - 1) 0
  have h₂ := abs_sub_le (exp a - 1) a 0
  rw [sub_zero, sub_zero, abs_sub_comm a (exp a-1)] at h₁
  rw [sub_zero, sub_zero] at h₂
  constructor <;> linarith

private lemma kept_along_bound (lin : LinearBoard S) (hmov : ∀ i ∉ e, |h i| ≤ r)
    {b : Finset ι} (hb : b ∈ kept S e) : |along h b| ≤ 4*r := by
  obtain ⟨hbS,hbe⟩ := mem_filter.mp hb
  have hsum := (abs_sum_le_sum_abs h b).trans (sum_le_card_nsmul b (fun i => |h i|) r
    (fun i hi => hmov i (disjoint_left.mp hbe hi)))
  rw [lin.1 b hbS, nsmul_eq_mul] at hsum
  simpa only [along, Nat.cast_ofNat] using hsum

private lemma move_load_error (lin : LinearBoard S)
    (hp : ∀ b ∈ S, 0 ≤ p b) (hr : 0 ≤ r) (small : 8*r ≤ 1)
    (hmov : ∀ i ∉ e, |h i| ≤ r) (i : ι) :
    |load S p i - load (kept S e) (update p h) i| ≤
      load (lost S e) p i + 8*r * load S p i := by
  have hkeep : star (kept S e) i = (star S i).filter (fun b => Disjoint b e) := by
    ext b
    simp [kept, star, and_left_comm, and_comm]
  have hlost : star (lost S e) i = (star S i).filter (fun b => ¬ Disjoint b e) := by
    ext b
    simp [lost, star, and_left_comm, and_comm]
  unfold load
  rw [hkeep, hlost, sum_filter, sum_filter, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum (fun b hb => ?_)
  have hbS := (mem_filter.mp hb).1
  have hb0 := hp b hbS
  by_cases hbe : Disjoint b e
  · rw [if_pos hbe, if_neg (not_not.mpr hbe), zero_add]
    have hb' : b ∈ kept S e := mem_filter.mpr ⟨hbS,hbe⟩
    have hq := kept_along_bound lin hmov hb'
    have hq' := (small_exp_bounds (show |along h b| ≤ 1/2 by linarith)).2
    rw [abs_sub_comm, update, ← mul_sub_one, abs_mul, abs_of_nonneg hb0, mul_comm (8*r)]
    exact mul_le_mul_of_nonneg_left (by linarith) hb0
  · rw [if_neg hbe, if_pos hbe, sub_zero, abs_of_nonneg hb0]
    exact le_add_of_nonneg_right (by positivity)

variable [Fintype ι]

/-- Every label incidence counted once. -/
theorem movement_incidence (hcard : ∀ b ∈ S, b.card = 4) :
    ∑ i, load S p i = 4 * ∑ b ∈ S, p b := by
  unfold load star
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [← sum_filter]
  have he : univ.filter (fun i => i ∈ b) = b := by ext; simp
  rw [he, sum_const, hcard b hb, nsmul_eq_mul, Nat.cast_ofNat]

private lemma movement_partial {U : Board ι} {T : Finset ι}
    (hU : U ⊆ S) (A : Parent S p s g m ρ) :
    ∑ i ∈ T, load U p i ≤ 4 * ∑ b ∈ U, p b := by
  rw [← movement_incidence (fun b hb => A.lin.1 b (hU hb))]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ T) ?_
  exact fun i _ _ => sum_nonneg fun b hb => (A.weights b (hU (mem_filter.mp hb).1)).1

/-- Only lost mass and the total parent mass enter the slack estimate. -/
theorem movement_slack (A : Parent S p s g m ρ)
    (hlost : ∑ b ∈ lost S e, p b ≤ 4) (hr : 0 ≤ r) (small : 8*r ≤ 1)
    (hmov : ∀ i ∉ e, |h i| ≤ r)
    (child : ∀ i ∉ e, s i * exp (h i) + load (kept S e) (update p h) i = 1) :
    ∑ i ∈ univ.filter (fun i => i ∉ e), s i * |h i| ≤ 32 + 64*m*r := by
  let T := univ.filter (fun i => i ∉ e)
  have step (i : ι) (hi : i ∈ T) :
      s i * |h i| ≤ 2 * (load (lost S e) p i + 8*r * load S p i) := by
    have hi' : i ∉ e := (mem_filter.mp hi).2
    have h₁ := (small_exp_bounds (show |h i| ≤ 1/2 by linarith [hmov i hi'])).1
    have h₂ := move_load_error A.lin (fun b hb => (A.weights b hb).1) hr small hmov i
    have h₃ : load S p i - load (kept S e) (update p h) i =
        s i * (exp (h i) - 1) := by linarith only [A.bal i, child i hi']
    rw [h₃, abs_mul, abs_of_nonneg (A.slack i)] at h₂
    linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (A.slack i)]
  apply (sum_le_sum step).trans
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  have h₁ := movement_partial (T:=T) (U:=lost S e) (filter_subset _ _) A
  have h₂ := movement_partial (T:=T) (U:=S) (le_refl _) A
  rw [A.total] at h₂
  linarith only [h₁, hlost, mul_le_mul_of_nonneg_left h₂ hr]

theorem movement_one (A : Parent S p s g m ρ)
    (hlost : ∑ b ∈ lost S e, p b ≤ 4) (hr : 0 ≤ r) (small : 8*r ≤ 1)
    (hmov : ∀ i ∉ e, |h i| ≤ r)
    (child : ∀ i ∉ e, s i * exp (h i) + load (kept S e) (update p h) i = 1) :
    ∑ i ∈ univ.filter (fun i => i ∉ e), |h i| ≤ 32 + 68*m*r := by
  let T := univ.filter (fun i => i ∉ e)
  have step (i : ι) (hi : i ∈ T) :
      |h i| ≤ s i * |h i| + r * load S p i := by
    have h₁ : 0 ≤ load S p i :=
      sum_nonneg fun b hb => (A.weights b (mem_filter.mp hb).1).1
    have h₂ := mul_le_mul_of_nonneg_right (hmov i (mem_filter.mp hi).2) h₁
    linarith only [h₂, congrArg (fun y : ℝ => y * |h i|) (A.bal i)]
  apply (sum_le_sum step).trans
  rw [sum_add_distrib, ← mul_sum]
  have h₁ := movement_partial (T:=T) (U:=S) (le_refl _) A
  rw [A.total] at h₁
  have h₂ : ∑ i ∈ T, s i * |h i| ≤ 32 + 64*m*r :=
    movement_slack A hlost hr small hmov child
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hr]

/-- The two sums that multiply the cubic Taylor remainder bound.
The first sum uses old weights on surviving cells. -/
theorem movement_cube (A : Parent S p s g m ρ)
    (hlost : ∑ b ∈ lost S e, p b ≤ 4) (hr : 0 ≤ r) (small : 8*r ≤ 1)
    (hmov : ∀ i ∉ e, |h i| ≤ r)
    (child : ∀ i ∉ e, s i * exp (h i) + load (kept S e) (update p h) i = 1) :
    (∑ b ∈ kept S e, p b * |along h b|^3)
      + (∑ i ∈ univ.filter (fun i => i ∉ e), s i * |h i|^3)
      ≤ r^2*(32 + 128*m*r) := by
  let T := univ.filter (fun i => i ∉ e)
  have hc : ∑ b ∈ kept S e, p b * |along h b|^3 ≤ m * (4*r)^3 := by
    have H : ∑ b ∈ kept S e, p b ≤ m := by
      rw [← A.total]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun b hb _ => (A.weights b hb).1)
    apply le_trans _ (mul_le_mul_of_nonneg_right H (by positivity : 0 ≤ (4*r)^3))
    rw [sum_mul]
    refine sum_le_sum fun b hb => ?_
    have hp := (A.weights b (mem_filter.mp hb).1).1
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (kept_along_bound A.lin hmov hb) 3) hp
  have hs : ∑ i ∈ T, s i * |h i|^3 ≤ (32 + 64*m*r) * r^2 := by
    have H : ∑ i ∈ T, s i * |h i| ≤ 32 + 64*m*r :=
      movement_slack A hlost hr small hmov child
    apply le_trans _ (mul_le_mul_of_nonneg_right H (sq_nonneg r))
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [pow_succ' _ 2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hmov i (mem_filter.mp hi).2) 2)
      (mul_nonneg (A.slack i) (abs_nonneg _))
  apply (add_le_add hc hs).trans
  exact le_of_eq (by ring)

end QD
end
end PartMovement

-- Potential.lean
section PartPotential
/-!
The potential change on rebalancing, after deleting the pivot and its labels.
The trapezoidal rule uses exact balance at both endpoints. No third derivative
bound is assumed. The loss of deleted incidences appears with a minus sign.
-/

noncomputable section
namespace QD
open Finset Real

def trapRem (a : ℝ) := exp a - 1 - a * (exp a + 1) / 2

theorem trap_bound {a : ℝ} (ha : |a| ≤ 1) : |trapRem a| ≤ |a|^3 := by
  have ht := Real.exp_bound ha (show 0 < 3 by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at ht
  have h₂ : |a * (exp a - 1 - a) / 2| ≤ |a|^3 / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_mul]
    have h := mul_le_mul_of_nonneg_left (abs_exp_sub_one_sub_id_le ha) (abs_nonneg a)
    rw [← sq_abs a] at h
    linarith
  have he : trapRem a =
      (exp a - (1 + a + a^2 / 2)) - a * (exp a - 1 - a) / 2 := by
    unfold trapRem
    ring
  rw [he, sub_eq_add_neg _ (_ / 2)]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  linarith only [ht, h₂, show 0 ≤ |a|^3 by positivity]

variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h : ι → ℝ} {m ρ r : ℝ}

/-- Child potential at the adjusted logs minus the value at the inherited
logs, with the same child support and the same surviving labels. -/
def potentialDelta (S : Board ι) (p : Finset ι → ℝ) (s : ι → ℝ) (e : Finset ι)
    (h : ι → ℝ) :=
  (∑ b ∈ kept S e, (update p h b - p b)) +
    ∑ i ∈ univ.filter (fun i => i ∉ e), (s i * (exp (h i) - 1) - h i)

/-- The weighted sum of cell increments can be taken over the surviving labels. -/
theorem kept_pairing (S : Board ι) (e : Finset ι) (p : Finset ι → ℝ) (h : ι → ℝ) :
    ∑ b ∈ kept S e, p b * along h b =
      ∑ i ∈ univ.filter (fun i => i ∉ e), load (kept S e) p i * h i := by
  simp only [load, star, sum_filter (p := fun b => _ ∈ b), sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  have he : (univ.filter (fun i => i ∉ e)).filter (fun i => i ∈ b) = b := by
    ext i
    have d := disjoint_left.mp (mem_filter.mp hb).2
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hi => d hi
  simp only [ite_mul, zero_mul, ← sum_filter, he, along, mul_sum]

theorem potential_exact (bal : balance S p s)
    (child : ∀ i ∉ e, s i * exp (h i) + load (kept S e) (update p h) i = 1) :
    potentialDelta S p s e h +
        (∑ i ∈ univ.filter (fun i => i ∉ e), load (lost S e) p i * h i) / 2 =
      (∑ b ∈ kept S e, p b * trapRem (along h b))
        + ∑ i ∈ univ.filter (fun i => i ∉ e), s i * trapRem (h i) := by
  let T := univ.filter (fun i => i ∉ e)
  have hc : ∑ b ∈ kept S e, p b * trapRem (along h b) =
      (∑ b ∈ kept S e, (update p h b - p b)) -
        ((∑ i ∈ T, load (kept S e) (update p h) i * h i) +
         (∑ i ∈ T, load (kept S e) p i * h i)) / 2 := by
    unfold T
    rw [← kept_pairing, ← kept_pairing, ← sum_add_distrib, div_eq_mul_inv,
      sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    unfold trapRem update
    ring
  have hs : ∑ i ∈ T, s i * trapRem (h i) =
      (∑ i ∈ T, (s i * (exp (h i) - 1) - h i)) +
        ((∑ i ∈ T, load (kept S e) (update p h) i * h i) +
         (∑ i ∈ T, load (kept S e) p i * h i) +
         (∑ i ∈ T, load (lost S e) p i * h i)) / 2 := by
    rw [← sum_add_distrib, ← sum_add_distrib, div_eq_mul_inv,
      sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hu : load (kept S e) p i + load (lost S e) p i = load S p i :=
      split_star S e i p
    have ht : s i * (exp (h i) + 1) +
        load (kept S e) (update p h) i + load (kept S e) p i + load (lost S e) p i = 2 := by
      linarith only [hu, bal i, child i (mem_filter.mp hi).2]
    unfold trapRem
    linarith only [congrArg (fun y : ℝ => y * h i) ht]
  unfold T at hc hs
  rw [hc, hs, potentialDelta]
  ring

/-- An explicit cubic estimate independent of the number of labels. -/
theorem potential_bound (A : Parent S p s g m ρ)
    (hlost : ∑ b ∈ lost S e, p b ≤ 4) (hr : 0 ≤ r) (small : 8*r ≤ 1)
    (hmov : ∀ i ∉ e, |h i| ≤ r)
    (child : ∀ i ∉ e, s i * exp (h i) + load (kept S e) (update p h) i = 1) :
    |potentialDelta S p s e h +
      (∑ i ∈ univ.filter (fun i => i ∉ e), load (lost S e) p i * h i) / 2|
      ≤ r^2*(32 + 128*m*r) := by
  rw [potential_exact A.bal child]
  apply (abs_add_le _ _).trans
  refine le_trans (add_le_add ?_ ?_) (movement_cube A hlost hr small hmov child)
  · apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro b hb
    have hb' := mem_filter.mp hb
    have h₀ := (A.weights b hb'.1).1
    have he := (abs_sum_le_sum_abs h b).trans (sum_le_card_nsmul b (fun i => |h i|) r
      (fun i hi => hmov i (disjoint_left.mp hb'.2 hi)))
    rw [A.lin.1 b hb'.1, nsmul_eq_mul, Nat.cast_ofNat] at he
    rw [abs_mul, abs_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left (trap_bound (by unfold along; linarith)) h₀
  · apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    rw [abs_mul, abs_of_nonneg (A.slack i)]
    exact mul_le_mul_of_nonneg_left
      (trap_bound (by linarith [hmov i (mem_filter.mp hi).2])) (A.slack i)

end QD
end
end PartPotential

-- Square.lean
section PartSquare
/-!
Square-mass expansion for one actual deletion (C2, §D).
Every cell has four distinct labels and any two different cells meet at most once.
The nonlinear survivor weight is p b * exp (along h b). A deleted cell has
weight zero. In the linear prediction the pivot is counted four times.
-/

noncomputable section
namespace QD
open Finset Real
variable {ι : Type}

private lemma four_bound {b : Finset ι} (hb : b.card = 4) {f : ι → ℝ} {a : ℝ}
    (hf : ∀ i ∈ b, |f i| ≤ a) : |2 * along f b| ≤ 8*a := by
  have h := (abs_sum_le_sum_abs f b).trans (sum_le_card_nsmul b (fun i => |f i|) a hf)
  rw [hb, nsmul_eq_mul] at h
  norm_num at h
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold along
  linarith

/-- Only use Taylor's inequality at labels still present in the child. -/
private lemma survivor_bound {b : Finset ι} {ρ r D p : ℝ} {h w : ι → ℝ}
    (hb : b.card = 4) (hp : 0 ≤ p ∧ p ≤ ρ) (small : 8*r ≤ 1)
    (hmov : ∀ i ∈ b, |h i| ≤ r ∧ |h i - w i| ≤ D) :
    |(p * exp (along h b))^2 - p^2 - p^2 * (2 * along w b)|
      ≤ p * ρ * (64 * r^2 + 8 * D) := by
  have hh : |2 * along h b| ≤ 8*r := four_bound hb (fun i hi => (hmov i hi).1)
  have he : |2 * along h b - 2 * along w b| ≤ 8*D := by
    have e := four_bound (f := fun i => h i - w i) hb (fun i hi => (hmov i hi).2)
    simpa only [along, sum_sub_distrib, mul_sub] using e
  have he' : (2 * along h b)^2 ≤ (8*r)^2 :=
    sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2
  have ht := abs_exp_sub_one_sub_id_le (hh.trans small)
  have hb' : |exp (2 * along h b) - 1 - 2 * along w b| ≤ 64*r^2 + 8*D := by
    apply (abs_sub_le _ (2 * along h b) _).trans
    linarith only [he', ht, he]
  have hid : (p * exp (along h b))^2 - p^2 - p^2 * (2 * along w b) =
      p^2 * (exp (2 * along h b) - 1 - 2 * along w b) := by
    rw [two_mul (along h b), exp_add]
    ring
  rw [hid, abs_mul, abs_sq]
  have hpp : p^2 ≤ p * ρ := by rw [sq]; exact mul_le_mul_of_nonneg_left hp.2 hp.1
  exact mul_le_mul hpp hb' (abs_nonneg _) (mul_nonneg hp.1 (hp.1.trans hp.2))

variable [DecidableEq ι]

/-- The extra three hits of the pivot have total square-mass cost at most 3ρ². -/
private lemma deleted_bound {S : Board ι} {b e : Finset ι} {p ρ r : ℝ} {w : ι → ℝ}
    (lin : LinearBoard S) (he : e ∈ S) (hb : b ∈ S) (hit : ¬ Disjoint b e)
    (hp : 0 ≤ p ∧ p ≤ ρ) (hw : ∀ i, |w i| ≤ r) :
    |0 - p^2 - p^2 * (2 * along w b - ((b ∩ e).card : ℝ))|
      ≤ p * ρ * (8*r) + (if b = e then 3 * ρ^2 else 0) := by
  have hq : |2 * along w b| ≤ 8*r := four_bound (lin.1 b hb) (fun i _ => hw i)
  have hpp : p^2 ≤ p * ρ := by rw [sq]; exact mul_le_mul_of_nonneg_left hp.2 hp.1
  have herr : |-(p^2 * (2 * along w b))| ≤ p * ρ * (8*r) := by
    rw [abs_neg, abs_mul, abs_sq]
    exact mul_le_mul hpp hq (abs_nonneg _) (mul_nonneg hp.1 (hp.1.trans hp.2))
  by_cases pivot : b = e
  · subst b
    rw [if_pos rfl, inter_self, lin.1 e he]
    norm_num
    have hid : 0 - p^2 - p^2 * (2 * along w e - 4) =
        -(p^2 * (2 * along w e)) + 3 * p^2 := by ring
    have hpp' := mul_self_le_mul_self hp.1 hp.2
    have hcost : |3 * p^2| ≤ 3 * ρ^2 := by
      rw [abs_of_nonneg (by positivity)]
      linarith
    have hcost' := (abs_add_le _ _).trans (add_le_add herr hcost)
    rw [← hid] at hcost'
    simpa using hcost'
  · have hpos : 0 < (b ∩ e).card := card_pos.mpr
      (nonempty_iff_ne_empty.mpr (mt disjoint_iff_inter_eq_empty.mpr hit))
    have hle := lin.2 b hb e he pivot
    rw [if_neg pivot, add_zero, show (b ∩ e).card = 1 by omega, Nat.cast_one]
    rw [show 0 - p^2 - p^2 * (2 * along w b - 1) = -(p^2 * (2 * along w b)) by ring]
    exact herr

/-- The survivor error is charged against all parent mass, the loss error only
against deleted mass, and the extra self-intersections against one pivot. -/
theorem square_bound {S : Board ι} {e : Finset ι} {p : Finset ι → ℝ}
    {h w : ι → ℝ} {ρ r D m : ℝ}
    (lin : LinearBoard S) (he : e ∈ S) (hp : ∀ b ∈ S, 0 ≤ p b ∧ p b ≤ ρ)
    (norm : ∑ b ∈ S, p b = m) (loss : ∑ b ∈ lost S e, p b ≤ 4)
    (hr : 0 ≤ r) (small : 8*r ≤ 1) (hD : 0 ≤ D)
    (hmov : ∀ i ∉ e, |h i| ≤ r ∧ |h i - w i| ≤ D) (hw : ∀ i, |w i| ≤ r) :
    |(∑ b ∈ kept S e, (update p h b)^2) - (∑ b ∈ S, (p b)^2)
      - (∑ b ∈ S, (p b)^2 * (2 * along w b - ((b ∩ e).card : ℝ)))|
      ≤ m*ρ*(64*r^2 + 8*D) + 32*r*ρ + 3*ρ^2 := by
  let f (b : Finset ι) := (if Disjoint b e then (update p h b)^2 else 0)
    - (p b)^2 - (p b)^2 * (2 * along w b - ((b ∩ e).card : ℝ))
  have hρ := (hp e he).1.trans (hp e he).2
  have bound (b : Finset ι) (hb : b ∈ S) :
      |f b| ≤ p b * ρ * (64*r^2 + 8*D)
        + (if ¬ Disjoint b e then p b * ρ * (8*r) else 0)
        + (if b = e then 3 * ρ^2 else 0) := by
    have pb := (hp b hb).1
    unfold f
    by_cases hbe : Disjoint b e
    · rw [if_pos hbe, if_neg (not_not.mpr hbe), add_zero,
        disjoint_iff_inter_eq_empty.mp hbe, card_empty, Nat.cast_zero, sub_zero]
      apply (survivor_bound (h := h) (w := w) (lin.1 b hb) (hp b hb) small
        (fun i hi => hmov i (disjoint_left.mp hbe hi))).trans
      exact le_add_of_nonneg_right (by split <;> positivity)
    · rw [if_neg hbe, if_pos hbe, add_assoc]
      apply (deleted_bound lin he hb hbe (hp b hb) hw).trans
      exact le_add_of_nonneg_left (by positivity)
  have heq : ∑ b ∈ S, f b = (∑ b ∈ kept S e, (update p h b)^2) - (∑ b ∈ S, (p b)^2)
      - (∑ b ∈ S, (p b)^2 * (2 * along w b - ((b ∩ e).card : ℝ))) := by
    unfold f kept
    rw [sum_sub_distrib, sum_sub_distrib, sum_filter]
  rw [← heq]
  apply ((abs_sum_le_sum_abs f S).trans (sum_le_sum bound)).trans
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_ite_eq', if_pos he,
    ← sum_mul, ← sum_mul, norm, ← sum_mul, ← sum_mul]
  have hl := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right loss hρ) (show (0:ℝ) ≤ 8*r by positivity)
  unfold lost at hl
  linarith only [hl]

/-- The displayed error has size constant / m² when ρ=C/m, r=8Kρ
and the pointwise linearization error D is Lρ². -/
theorem square_scale (C K L m : ℝ) (hm : 0 < m) :
    m*(C/m)*(64*(8*K*(C/m))^2 + 8*(L*(C/m)^2)) +
      32*(8*K*(C/m))*(C/m) + 3*(C/m)^2 =
    ((4096*K^2 + 8*L)*C^3 + (256*K+3)*C^2) / m^2 := by
  field_simp
  ring

end QD
end
end PartSquare

-- Estimates.lean
section PartEstimates
/-! Explicit bounds on rebalancing and square mass. No count of labels
occurs in the constants. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h w : ι → ℝ} {m ρ r K C γ D : ℝ}

def workTerm (S : Board ι) (p : Finset ι → ℝ) (e : Finset ι) (w : ι → ℝ) :=
  ∑ i, source S p e i * w i

/-- Only the surviving labels are interpreted as log increments. -/
theorem Step.on_survivors (H : Step S p s g e m r D h w) :
    ∀ i ∉ e, s i * exp (h i) + load (kept S e) (update p h) i = 1 :=
  fun i hi => by simpa [nextSlack,hi] using H.balanced i

omit [Fintype ι] in
lemma Parent.loss (A : Parent S p s g m ρ) (he : e ∈ S) :
    ∑ b ∈ lost S e, p b ≤ 4 :=
  lost_total he (A.lin.1 _ he) (fun _ hb => (A.weights _ hb).1)
    (fun i => (A.load_bounds i).2)

lemma Parent.surviving_load (A : Parent S p s g m ρ) (he : e ∈ S) :
    ∑ i ∈ univ.filter (fun i => i ∉ e), load (lost S e) p i ≤ 16 := by
  have H := movement_incidence (p:=p) (S:=lost S e)
    (fun b hb => A.lin.1 b (mem_filter.mp hb).1)
  apply le_trans _ (show ∑ i, load (lost S e) p i ≤ 16 by linarith [A.loss he])
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  exact fun _ _ _ => sum_nonneg fun b hb => (A.weights b (mem_filter.mp (mem_filter.mp hb).1).1).1

lemma Step.work_error (H : Step S p s g e m r D h w)
    (A : Parent S p s g m ρ) (he : e ∈ S) (_hr : 0 ≤ r) (hd : 0 ≤ D) :
    |workTerm S p e w -
      (∑ i ∈ univ.filter (fun i => i ∉ e), load (lost S e) p i * h i)| ≤
        16*D + 12*ρ*r := by
  have hρ := (A.weights _ he).1.trans (A.weights _ he).2
  have h1 : |∑ i ∈ univ.filter (fun i => i ∉ e), load (lost S e) p i * (w i - h i)| ≤
      16*D := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (A.surviving_load he) hd)
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    have hl : 0 ≤ load (lost S e) p i :=
      sum_nonneg fun b hb => (A.weights _ (mem_filter.mp (mem_filter.mp hb).1).1).1
    rw [abs_mul,abs_of_nonneg hl,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (H.error i) hl
  have h2 : |∑ i ∈ e, 3*p e*w i| ≤ 12*ρ*r := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (sum_le_card_nsmul _ _ (3*ρ*r) ?_)
    · rw [A.lin.1 _ he,nsmul_eq_mul,Nat.cast_ofNat]; linarith
    · intro i _
      rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) (A.weights _ he).1)]
      exact mul_le_mul (by linarith [(A.weights _ he).2]) (H.linear i)
        (abs_nonneg _) (by positivity)
  have heq : workTerm S p e w = (∑ i ∈ e, 3*p e*w i) +
      (∑ i ∈ univ.filter (fun i => i ∉ e), load (lost S e) p i * w i) := by
    unfold workTerm
    rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ e)]
    congr 1
    · rw [show univ.filter (fun i => i ∈ e) = e by ext; simp]
      exact sum_congr rfl fun i hi => by rw [source,if_pos hi]
    · exact sum_congr rfl fun i hi => by rw [source,if_neg (mem_filter.mp hi).2]
  rw [heq]
  simp only [mul_sub,sum_sub_distrib] at h1
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1,h2]

def potError (m ρ r D : ℝ) := 2*r^2*(32+128*m*r) + 16*D + 12*ρ*r

theorem Step.cost (H : Step S p s g e m r D h w) (A : Parent S p s g m ρ)
    (he : e ∈ S) (hr : 0 ≤ r) (hs : 8*r ≤ 1) (hd : 0 ≤ D) :
    |2*potentialDelta S p s e h + workTerm S p e w| ≤ potError m ρ r D := by
  have h1 := H.work_error A he hr hd
  have h2 := potential_bound A (A.loss he) hr hs (fun i _ => H.small i) H.on_survivors
  unfold potError
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1,h2]

def sqMass (S : Board ι) (p : Finset ι → ℝ) := ∑ b ∈ S, (p b)^2
def sqLead (S : Board ι) (p : Finset ι → ℝ) (e : Finset ι) (w : ι → ℝ) :=
  ∑ b ∈ S, (p b)^2 * (2 * along w b - ((b ∩ e).card : ℝ))

def sqConstant (C K : ℝ) :=
  (4096*K^2 + 8*errorCoeff K)*C^3 + (256*K+3)*C^2
def potConstant (C K : ℝ) :=
  2*(8*K*C)^2*(32+128*(8*K*C)) + 16*errorCoeff K*C^2 + 12*C*(8*K*C)

def UniformStep (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (e : Finset ι)
    (m C K : ℝ) (h w : ι → ℝ) :=
  Step S p s g e m (8*K*(C/m)) (errorCoeff K*(C/m)^2) h w

theorem uniform_errors (A : Parent S p s g m (C/m)) (he : e ∈ S)
    (hm : 0 < m) (hc : 0 < C) (hk : 0 < K) (small : 8*K*(C/m) ≤ 1/8)
    (H : UniformStep S p s g e m C K h w) :
    (∑ i ∈ univ.filter (fun i => i ∉ e), |h i| ≤ 32 + 68*(8*K*C)) ∧
    |2*potentialDelta S p s e h + workTerm S p e w| ≤ potConstant C K / m^2 ∧
    |sqMass (kept S e) (update p h) - sqMass S p - sqLead S p e w| ≤ sqConstant C K / m^2 := by
  unfold UniformStep at H
  have hr : 0 ≤ 8*K*(C/m) := by positivity
  have hs : 8*(8*K*(C/m)) ≤ 1 := by linarith
  have hd : 0 ≤ errorCoeff K * (C/m)^2 := by unfold errorCoeff; positivity
  refine ⟨?_,?_,?_⟩
  · apply (movement_one A (A.loss he) hr hs (fun i _ => H.small i) H.on_survivors).trans
    apply le_of_eq
    field_simp
  · apply (H.cost A he hr hs hd).trans
    apply le_of_eq
    unfold potError potConstant
    field_simp
  · exact (square_bound A.lin he A.weights A.total (A.loss he) hr hs hd
      (fun i _ => ⟨H.small i,H.error i⟩) H.linear).trans
        (le_of_eq (square_scale C K (errorCoeff K) m hm))

end QD
end
end PartEstimates

-- Response.lean
section PartResponse
/-! Exact centering for a family of actual linear responses. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h w : ι → ℝ} {m ρ r K C γ : ℝ}

theorem Parent.chi_shift (A : Parent S p s g m ρ) (he : e ∈ S) :
    shiftMap S p s g m (chi e) = source S p e + chi e := by
  have dot : ∑ i, g i * chi e i = 0 := by
    simpa [chi, mul_ite,along] using (show along g e = 0 from A.axes e he)
  ext i
  simp only [shiftMap_apply, shifted, dot,zero_div,mul_zero,add_zero,Pi.add_apply]
  linarith only [source_action A.lin A.bal he i]

theorem Regular.injective (A : Regular S p s g m C γ) :
    Function.Injective (shiftMap S p s g m) := by
  intro x y he
  have hz : shiftMap S p s g m (x-y) = 0 := by rw [map_sub,he,sub_self]
  have h := A.gap (x-y)
  change γ * _ ≤ ∑ i, (x-y) i * shiftMap S p s g m (x-y) i at h
  simp only [hz, Pi.zero_apply,mul_zero,sum_const_zero] at h
  have hu : ∑ i, ((x-y) i)^2 ≤ 0 := nonpos_of_mul_nonpos_right h A.margin
  ext i
  have hi := single_le_sum (f:=fun i => ((x-y) i)^2) (fun i _ => sq_nonneg _) (mem_univ i)
  simp only [Pi.sub_apply] at hi hu
  nlinarith only [hi,hu]

def axisHalf (g : ι → ℝ) (i : ι) := |g i|/2

theorem Regular.unit (A : Regular S p s g m C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) :
    shiftMap S p s g m (axisHalf g) = load S p := by
  have ge (i : ι) : g i * axisHalf g i = g i / 2 := by
    rcases sgn i with h | h <;> simp [axisHalf,h,div_eq_mul_inv]
  have gn : ∑ i, g i * axisHalf g i = 0 := by
    simp_rw [ge]
    simp only [div_eq_mul_inv,←sum_mul]
    rw [A.toParent.gauge_sum,zero_mul]
  have H (b : Finset ι) (hb : b ∈ S) : along (axisHalf g) b = 1 := by
    unfold along axisHalf
    simp only [div_eq_mul_inv,←sum_mul]
    rw [show (∑ i ∈ b, |g i|) = 2 from A.axesCount _ hb]
    norm_num
  ext i
  have zg : s i * axisHalf g i = 0 := by
    rcases mul_eq_zero.mp (A.gauge i) with h | h <;> simp [axisHalf,h]
  simp only [shiftMap_apply,shifted,action,zg,gn,zero_div,mul_zero,add_zero,zero_add]
  exact sum_congr rfl fun b hb => by rw [H _ (mem_filter.mp hb).1,mul_one]

/-- Every solution of the shifted parent equation for source(e) gives the
same contraction. The proof does not assume a cancellation identity. -/
theorem Regular.response_sum (A : Regular S p s g m C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) (W : Finset ι → ι → ℝ)
    (resp : ∀ e ∈ S, shifted S p s g m (W e) = source S p e) :
    ∑ e ∈ S, p e • (chi e - W e) = axisHalf g := by
  apply A.injective
  rw [map_sum,A.unit sgn]
  have h (e : Finset ι) (he : e ∈ S) :
      shiftMap S p s g m (p e • (chi e - W e)) = p e • chi e := by
    have hr : shiftMap S p s g m (W e) = source S p e := resp e he
    rw [map_smul,map_sub,A.toParent.chi_shift he,hr,add_sub_cancel_left]
  rw [sum_congr rfl h]
  ext i
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,chi,mul_ite,load,star,sum_filter]

def responseCoeff (W : Finset ι → ι → ℝ) (b e : Finset ι) :=
  ((b ∩ e).card : ℝ) - along (W e) b

theorem Regular.response_one (A : Regular S p s g m C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) (W : Finset ι → ι → ℝ)
    (resp : ∀ e ∈ S, shifted S p s g m (W e) = source S p e)
    (b : Finset ι) (hb : b ∈ S) :
    ∑ e ∈ S, p e * responseCoeff W b e = 1 := by
  have h := congrArg (fun x => along x b) (A.response_sum sgn W resp)
  have he (e : Finset ι) : responseCoeff W b e = along (chi e - W e) b := by
    rw [responseCoeff,← chi_along]
    simp only [along,Pi.sub_apply,sum_sub_distrib]
  simp only [along,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  rw [sum_comm] at h
  simp only [he,along,mul_sum]
  rw [h]
  unfold axisHalf
  simp only [div_eq_mul_inv,←sum_mul]
  rw [show (∑ i ∈ b, |g i|) = 2 from A.axesCount _ hb]
  norm_num

def centeredTerm (S : Board ι) (p B : Finset ι → ℝ)
    (W : Finset ι → ι → ℝ) (e : Finset ι) :=
  (∑ b ∈ S, p b * B b * responseCoeff W b e) - B e

theorem Regular.centered (A : Regular S p s g m C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) (W : Finset ι → ι → ℝ)
    (resp : ∀ e ∈ S, shifted S p s g m (W e) = source S p e) (B : Finset ι → ℝ) :
    ∑ e ∈ S, p e * centeredTerm S p B W e = 0 := by
  simp only [centeredTerm,mul_sub,sum_sub_distrib,mul_sum]
  rw [sum_comm,sub_eq_zero]
  refine sum_congr rfl fun b hb => ?_
  calc
    _ = p b * B b * ∑ e ∈ S, p e * responseCoeff W b e := by
      rw [mul_sum]
      exact sum_congr rfl fun e _ => by ring
    _ = _ := by rw [A.response_one sgn W resp b hb,mul_one]
end QD
end
end PartResponse

-- LogT.lean
section PartLogT
/-!
The exact change in log T for deletion of a four-label cell.
Deleted coordinates in the child have slack one and log zero.
-/

noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h z : ι → ℝ} {m ρ : ℝ} {N : ℕ}

private lemma axis_total (bal : balance S p s) (zero : ∀ i, g i * s i = 0)
    (cnt : ∀ b ∈ S, along g b = 2) :
    ∑ i, g i = 2 * ∑ b ∈ S, p b := by
  have H (i : ι) : g i = g i * load S p i := by
    linarith only [zero i, congrArg (fun y : ℝ => g i * y) (bal i)]
  rw [sum_congr rfl (fun i _ => H i), dot_load, mul_sum]
  exact sum_congr rfl fun b hb => by rw [cnt b hb, mul_comm]

theorem childMass (A : Parent S p s g m ρ) (he : e ∈ S)
    (axesCount : ∀ b ∈ S, along (fun i => |g i|) b = 2)
    (child : balance (kept S e) (update p h) (nextSlack s e h)) :
    ∑ b ∈ kept S e, update p h b = m-1 := by
  let v : ι → ℝ := fun i => |g i|
  have hz (i : ι) : v i * s i = 0 := by
    unfold v
    rcases mul_eq_zero.mp (A.gauge i) with h₀ | h₀ <;> simp [h₀]
  have hz' (i : ι) : trim v e i * nextSlack s e h i = 0 := by
    by_cases hi : i ∈ e
    · simp [trim, hi]
    · simp only [trim, nextSlack, if_neg hi, ← mul_assoc, hz, zero_mul]
  have hc : ∀ b ∈ kept S e, along (trim v e) b = 2 := by
    intro b hb
    rw [trimmed_along v hb]
    exact axesCount b (mem_filter.mp hb).1
  have hp := axis_total A.bal hz axesCount
  have hq := axis_total child hz' hc
  rw [trim_sum, show along v e = 2 from axesCount e he, hp, A.total] at hq
  linarith

/-- All hits are counted once except the pivot, which contributes four times. -/
theorem lost_identity (lin : LinearBoard S) (he : e ∈ S) (p : Finset ι → ℝ) :
    ∑ i ∈ e, load S p i = (∑ b ∈ lost S e, p b) + 3*p e := by
  have hleft : ∑ i ∈ e, load S p i = ∑ i, chi e i * load S p i := by
    simp [chi, ite_mul]
  rw [hleft, dot_load]
  have heq : ∀ b ∈ S, p b * along (chi e) b =
      (if ¬ Disjoint b e then p b else 0) + (if b = e then 3*p e else 0) := by
    intro b hb
    rw [chi_along]
    by_cases hd : Disjoint b e
    · have hne : b ≠ e := by
        intro h
        subst b
        have h₀ := disjoint_iff_inter_eq_empty.mp hd
        rw [inter_self] at h₀
        have h₄ := lin.1 e he
        simp [h₀] at h₄
      simp [disjoint_iff_inter_eq_empty.mp hd, hd, hne]
    · rw [if_pos hd]
      by_cases hbe : b = e
      · subst b
        rw [inter_self, lin.1 e he, if_pos rfl, Nat.cast_ofNat]
        ring
      · rw [meet_one lin he hb hbe hd, if_neg hbe, Nat.cast_one, mul_one, add_zero]
  rw [sum_congr rfl heq, sum_add_distrib, ← sum_filter, sum_ite_eq', if_pos he]
  rfl

private lemma slack_total {s : ι → ℝ} (bal : balance S p s) (hcard : ∀ b ∈ S, b.card = 4) :
    (∑ i, s i) + 4 * (∑ b ∈ S, p b) = ∑ _i : ι, (1:ℝ) := by
  rw [← movement_incidence hcard, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => bal i

private lemma survival_sum (h : ι → ℝ) (e : Finset ι) :
    ∑ i ∈ univ.filter (fun i => i ∉ e), h i = ∑ i, h i - along h e := by
  rw [sum_filter, ← trim_sum]
  exact sum_congr rfl fun i _ => by by_cases hi : i ∈ e <;> simp [hi,trim]

theorem potential_rewrite (A : Parent S p s g m ρ) (he : e ∈ S)
    (axesCount : ∀ b ∈ S, along (fun i => |g i|) b = 2)
    (child : balance (kept S e) (update p h) (nextSlack s e h)) :
    potentialDelta S p s e h = 3 - 3*p e - ((∑ i, h i) - along h e) := by
  have hh := childMass A he axesCount child
  have h₁ := slack_total A.bal A.lin.1
  have h₂ := slack_total child (fun b hb => A.lin.1 b (mem_filter.mp hb).1)
  rw [A.total] at h₁
  rw [hh] at h₂
  have hd : (∑ i, nextSlack s e h i) - ∑ i, s i =
      (∑ i ∈ e, load S p i) +
      (∑ i ∈ univ.filter (fun i => i ∉ e), s i * (exp (h i) - 1)) := by
    have hu : ∑ i ∈ e, load S p i =
        ∑ i ∈ univ.filter (fun i => i ∈ e), load S p i := by simp
    rw [hu, sum_filter, sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ e
    · simp [nextSlack, hi]
      linarith only [A.bal i]
    · simp [nextSlack, hi, mul_sub]
  rw [lost_identity A.lin he] at hd
  have h₃ : (∑ b ∈ kept S e, p b) + (∑ b ∈ lost S e, p b) = m := by
    rw [kept, lost, sum_filter_add_sum_filter_not, A.total]
  rw [potentialDelta, sum_sub_distrib, sum_sub_distrib, survival_sum h e, hh]
  linarith only [h₁,h₂,hd,h₃]

def logT (N : ℕ) (z : ι → ℝ) :=
  log ((N.factorial : ℝ) / (N : ℝ)^N) - 2*N - ∑ i, z i

omit [Fintype ι] in
/-- The same child coordinates used in logT give the actual updated
weights, with deleted coordinates padded by zero. -/
theorem logT_child_weights (hz : ∀ b ∈ S, p b = exp (along z b))
    (h : ι → ℝ) (e : Finset ι) :
    ∀ b ∈ kept S e, update p h b = exp (along (trim (z+h) e) b) := by
  intro b hb
  rw [trimmed_along _ hb, update, hz _ (mem_filter.mp hb).1, ← exp_add]
  simp only [along, Pi.add_apply, sum_add_distrib]

omit [Fintype ι] in
/-- At each live diagonal, the updated slack is still the exponential
of its log. At deleted labels the slack is one, with corresponding log zero. -/
theorem logT_child_slacks (hz : ∀ i, s i = 0 ∨ s i = exp (z i))
    (h : ι → ℝ) (e : Finset ι) :
    ∀ i, nextSlack s e h i = 0 ∨ nextSlack s e h i = exp (trim (z+h) e i) := by
  intro i
  by_cases hi : i ∈ e
  · simp [nextSlack, trim, hi]
  · rcases hz i with hs | hs
    · simp [nextSlack, hi, hs]
    · simp [nextSlack, trim, hi, hs, exp_add]

private theorem factor_diff (hN : 2 ≤ N) :
    log (((N-1).factorial : ℝ) / ((N-1 : ℕ) : ℝ)^(N-1)) -
      log ((N.factorial : ℝ) / (N:ℝ)^N) =
      ((N:ℝ)-1) * log ((N:ℝ) / (N-1 : ℝ)) := by
  have hm : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hk : 0 < ((N-1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm' : 0 < (N:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast (show 1 < N by omega))
  have hf : (N.factorial : ℝ) = (N:ℝ) * ((N-1).factorial : ℝ) := by
    have hf' : N.factorial = N * (N-1).factorial := by
      cases N with
      | zero => omega
      | succ n => simp [Nat.factorial_succ]
    exact_mod_cast hf'
  rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_div hm.ne' hm'.ne', hf, log_mul hm.ne' (by positivity), log_pow, log_pow,
    Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
  ring

theorem logT_exact (A : Parent S p s g (N:ℝ) ρ) (hN : 2 ≤ N) (he : e ∈ S)
    (axesCount : ∀ b ∈ S, along (fun i => |g i|) b = 2)
    (hz : ∀ b ∈ S, p b = exp (along z b))
    (child : balance (kept S e) (update p h) (nextSlack s e h)) :
    logT (N-1) (trim (z+h) e) - logT N z - log (p e) =
      3*p e + potentialDelta S p s e h + (((N:ℝ)-1)*log ((N:ℝ) / ((N:ℝ)-1)) - 1) := by
  have hs : ∑ i, trim (z+h) e i = (∑ i, z i) + (∑ i, h i) - (along z e + along h e) := by
    rw [trim_sum]
    simp only [Pi.add_apply, along, sum_add_distrib]
  have hc : ((N-1 : ℕ) : ℝ) = (N:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hf := factor_diff hN
  rw [hc] at hf
  unfold logT
  rw [hs, hc, potential_rewrite A he axesCount child, hz e he, log_exp]
  linarith only [hf]

/-- The factor left by the ratio of successive factorial normalizations.
The bounds are obtained using a lower bound for log and three terms
of the positive exponential series. -/
theorem logT_scalar {m : ℝ} (hm : 2 ≤ m) :
    |((m-1)*log (m/(m-1)) - 1) + 1/(2*m)| ≤ 1/(2 * m^2) := by
  have hm₀ : 0 < m := by linarith
  have hm₁ : 0 < m-1 := by linarith
  have hm₂ : 0 < 2*m-1 := by linarith
  have hpos : 0 < m/(m-1) := by positivity
  have hlo : 2 / (2*m-1) ≤ log (m/(m-1)) := by
    have H := le_log_one_add_of_nonneg (show 0 ≤ 1 / (m-1) by positivity)
    rw [show 1 + 1 / (m-1) = m / (m-1) by field_simp; ring] at H
    have hp : 0 < 1 / (m-1) + 2 := by positivity
    apply le_trans _ H
    apply le_of_eq
    field_simp
    ring
  have hlo' : 1/m ≤ log (m/(m-1)) := by
    apply le_trans _ hlo
    rw [div_le_div_iff₀ hm₀ hm₂]
    linarith
  have hu : 0 ≤ log (m/(m-1)) := le_trans (by positivity) hlo'
  have hex := sum_le_exp_of_nonneg hu 3
  rw [exp_log hpos] at hex
  norm_num [Finset.sum_range_succ, Nat.factorial] at hex
  have hsq := pow_le_pow_left₀ (show 0 ≤ 1/m by positivity) hlo' 2
  have hhi : log (m/(m-1)) ≤ 1/(m-1) - 1/(2*m^2) := by
    have h₀ : m/(m-1) = 1 + 1/(m-1) := by field_simp; ring
    have h₁ : (1/m)^2 = 2 * (1/(2*m^2)) := by field_simp
    linarith only [hsq, hex, h₀, h₁]
  apply abs_le.mpr
  constructor
  · have h := mul_le_mul_of_nonneg_left hlo hm₁.le
    have he : -(1/(2*m^2)) ≤ (m-1)*(2/(2*m-1)) - 1 + 1/(2*m) := by
      field_simp
      linarith
    linarith only [h,he]
  · have h := mul_le_mul_of_nonneg_left hhi hm₁.le
    have he : (m-1)*(1/(m-1)-1/(2*m^2)) - 1 + 1/(2*m) = 1/(2*m^2) := by
      field_simp
      ring
    linarith only [h,he]
end QD
end
end PartLogT

-- Energy.lean
section PartEnergy
/-! Quadratic form of the shifted parent. Positive slack transfers
coercivity on the axes to coercivity on all labels. -/
noncomputable section
namespace QD
open Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {S : Board ι} {p : Finset ι → ℝ} {s g : ι → ℝ} {m ρ : ℝ}

theorem parentEnergy (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m : ℝ) (x : ι → ℝ) :
    (∑ i, x i * shiftMap S p s g m x i) =
      (∑ i, s i * (x i)^2) + (∑ b ∈ S, p b * (along x b)^2) +
      (∑ i, g i*x i)^2/(2*m) := by
  have E : (∑ i, x i * ∑ b ∈ star S i, p b * along x b) =
      ∑ b ∈ S, p b * (along x b)^2 := by
    simp only [star,sum_filter,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    simp only [mul_ite,mul_zero,sum_ite_mem,univ_inter,← sum_mul]
    unfold along
    ring
  have G : (∑ i, x i * (g i * ((∑ j, g j * x j)/(2*m)))) =
      (∑ i, g i*x i)^2/(2*m) := by
    simp_rw [←mul_assoc]
    rw [←sum_mul]
    conv_lhs => arg 1; arg 2; ext i; rw [mul_comm]
    ring
  simp only [shiftMap_apply,shifted,action,mul_add,sum_add_distrib]
  rw [E,G]
  congr 2
  apply sum_congr rfl
  intro i _
  ring


structure Core (S : Board ι) (p : Finset ι → ℝ) (R C : Finset ι) (P : ι → ι → ℝ) : Prop where
  disj : Disjoint R C
  row : ∀ b ∈ S, (b ∩ R).card = 1
  col : ∀ b ∈ S, (b ∩ C).card = 1
  entries : ∀ i ∈ R, ∀ j ∈ C, P i j = ∑ b ∈ S, if i ∈ b ∧ j ∈ b then p b else 0


variable {R C : Finset ι} {P : ι → ι → ℝ}

omit [Fintype ι] in
lemma coreRow (K : Core S p R C P) (i : ι) (hi : i ∈ R) :
    (∑ j ∈ C, P i j) = load S p i := by
  calc
    _ = ∑ j ∈ C, ∑ b ∈ S, if i ∈ b ∧ j ∈ b then p b else 0 :=
      sum_congr rfl fun j hj => K.entries i hi j hj
    _ = _ := by
      rw [sum_comm,load,star,sum_filter]
      apply sum_congr rfl
      intro b hb
      by_cases h : i ∈ b
      · simp only [h,true_and,if_true,sum_ite_mem,inter_comm C b,sum_const,K.col b hb,one_smul]
      · simp [h]

omit [Fintype ι] in
theorem axisMass (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ)
    (m ρ : ℝ) (R C : Finset ι) (P : ι → ι → ℝ) (A : Parent S p s g m ρ)
    (K : Core S p R C P)
    (hg : ∀ i, g i = (if i ∈ R then 1 else 0) - (if i ∈ C then 1 else 0)) :
    (∀ i ∈ R, ∀ j ∈ C, 0 ≤ P i j) ∧ (∀ i ∈ R, ∑ j ∈ C, P i j = 1) ∧
    (∀ j ∈ C, ∑ i ∈ R, P i j = 1) := by
  have K' : Core S p C R (fun j i => P i j) := by
    refine ⟨K.disj.symm,K.col,K.row,?_⟩
    intro j hj i hi
    rw [K.entries i hi j hj]
    simp only [and_comm]
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj
    rw [K.entries i hi j hj]
    exact sum_nonneg fun b hb => ite_nonneg (A.weights b hb).1 le_rfl
  · intro i hi
    rw [coreRow K i hi]
    have h := A.gauge i
    rw [hg,if_pos hi,if_neg (disjoint_left.mp K.disj hi)] at h
    linarith only [A.bal i,h]
  · intro j hj
    rw [coreRow K' j hj]
    have h := A.gauge j
    rw [hg,if_neg (disjoint_right.mp K.disj hj),if_pos hj] at h
    linarith only [A.bal j,h]

omit [Fintype ι] in
lemma coreExpand (K : Core S p R C P) (f : ι → ι → ℝ) :
    (∑ i ∈ R, ∑ j ∈ C, P i j * f i j) =
    ∑ b ∈ S, p b * ∑ i ∈ b ∩ R, ∑ j ∈ b ∩ C, f i j := by
  have byRow (i : ι) (hi : i ∈ R) :
      (∑ j ∈ C, P i j * f i j) = ∑ b ∈ S, if i ∈ b then
        p b * ∑ j ∈ b ∩ C, f i j else 0 := by
    calc
      _ = ∑ j ∈ C, ∑ b ∈ S, (if i ∈ b ∧ j ∈ b then p b else 0) * f i j := by
        apply sum_congr rfl
        intro j hj
        rw [K.entries i hi j hj,sum_mul]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        by_cases h : i ∈ b
        · simp only [h,true_and,if_true,ite_mul,zero_mul,sum_ite_mem,inter_comm C b,mul_sum]
        · simp [h]
  rw [sum_congr rfl byRow,sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_ite_mem,inter_comm R b,mul_sum]


omit [Fintype ι] in
lemma coreCell (K : Core S p R C P) (x : ι → ℝ) (b : Finset ι) (hb : b ∈ S)
    (hc : b.card = 4) :
    (∑ i ∈ b ∩ R, ∑ j ∈ b ∩ C, (x i + x j)^2) ≤
    2*(along x b)^2 + 4*(∑ i ∈ b \ (R ∪ C), (x i)^2) := by
  obtain ⟨i,hi⟩ := card_eq_one.mp (K.row b hb)
  obtain ⟨j,hj⟩ := card_eq_one.mp (K.col b hb)
  have ir : i ∈ R := (mem_inter.mp (hi.symm ▸ mem_singleton_self i : i ∈ b ∩ R)).2
  have jc : j ∈ C := (mem_inter.mp (hj.symm ▸ mem_singleton_self j : j ∈ b ∩ C)).2
  have ne : i ≠ j := by rintro rfl; exact disjoint_left.mp K.disj ir jc
  have base : b ∩ (R ∪ C) = {i,j} := by rw [inter_union_distrib_left,hi,hj]; simp
  have count := card_inter_add_card_sdiff b (R ∪ C)
  rw [hc,base,card_pair ne] at count
  have two : (b \ (R ∪ C)).card = 2 := by omega
  have Y := sum_inter_add_sum_sdiff b (R ∪ C) x
  rw [base,sum_pair ne] at Y
  have Z := Finset.sum_mul_sq_le_sq_mul_sq (b \ (R ∪ C)) (fun _ => (1:ℝ)) x
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,two,Nat.cast_ofNat] at Z
  rw [hi,hj,sum_singleton,sum_singleton,along,←Y]
  linarith only [Z,sq_nonneg (x i+x j+2*(∑ k ∈ b \ (R ∪ C), x k))]

lemma diagCost (A : Parent S p s g m ρ) (x : ι → ℝ) (T : Finset ι) :
    (∑ b ∈ S, p b * ∑ i ∈ b \ T, (x i)^2) ≤ ∑ i ∈ Tᶜ, (x i)^2 := by
  calc
    _ = ∑ i ∈ Tᶜ, load S p i * (x i)^2 := by
      simp only [load,star,sum_filter,sum_mul]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro b _
      have h : Tᶜ ∩ b = b \ T := by ext i; simp [and_comm]
      simp only [ite_mul,zero_mul,sum_ite_mem,h,mul_sum]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have h : load S p i ≤ 1 := by linarith only [A.bal i,A.slack i]
      exact mul_le_of_le_one_left (sq_nonneg _) h

theorem axisCost (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m ρ : ℝ)
    (R C : Finset ι) (P : ι → ι → ℝ) (x : ι → ℝ)
    (A : Parent S p s g m ρ) (K : Core S p R C P) :
    (∑ i ∈ R, ∑ j ∈ C, P i j * (x i+x j)^2) ≤
      2*(∑ b ∈ S, p b * (along x b)^2) + 4*(∑ i ∈ ((R ∪ C)ᶜ), (x i)^2) := by
  rw [coreExpand K (fun i j => (x i+x j)^2)]
  calc
    _ ≤ ∑ b ∈ S, p b * (2*(along x b)^2 + 4*(∑ i ∈ b \ (R ∪ C), (x i)^2)) :=
      sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (coreCell K x b hb (A.lin.1 b hb))
        (A.weights b hb).1
    _ = 2*(∑ b ∈ S, p b * (along x b)^2) +
        4*(∑ b ∈ S, p b * ∑ i ∈ b \ (R ∪ C), (x i)^2) := by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro b _
      ring
    _ ≤ _ := by linarith only [diagCost A x (R ∪ C)]

end QD
end
end PartEnergy

-- Mask.lean
section PartMask
/-! A support of ordinary squares with explicit masks for the active axes.
The fixed universe still contains all original labels. The row-column
matrix uses zero for a missing square. -/
noncomputable section
namespace QD.Queens
open Finset
variable {n : ℕ} {T : Finset (Square n)} {R C : Finset (Fin n)}
variable {p : Finset (Label n) → ℝ} {s : Label n → ℝ} {ρ : ℝ}

def Masked (T : Finset (Square n)) (R C : Finset (Fin n)) : Prop :=
  ∀ x ∈ T, x.1 ∈ R ∧ x.2 ∈ C

def rowTag (i : Fin n) : Label n := .inl (.inl i)
def colTag (j : Fin n) : Label n := .inl (.inr j)
def rows (R : Finset (Fin n)) := R.image rowTag
def cols (C : Finset (Fin n)) := C.image colTag

def signed (R C : Finset (Fin n)) (i : Label n) : ℝ :=
  (if i ∈ rows R then 1 else 0) - (if i ∈ cols C then 1 else 0)

def matrix (T : Finset (Square n)) (p : Finset (Label n) → ℝ) :
    Label n → Label n → ℝ
  | .inl (.inl i), .inl (.inr j) => if (i,j) ∈ T then p (labels (i,j)) else 0
  | _, _ => 0

@[simp] lemma rowsCard (R : Finset (Fin n)) : (rows R).card = R.card := by
  apply card_image_of_injective
  intro i j h
  simpa [rowTag] using h

@[simp] lemma colsCard (C : Finset (Fin n)) : (cols C).card = C.card := by
  apply card_image_of_injective
  intro i j h
  simpa [colTag] using h

lemma axisDisjoint (R C : Finset (Fin n)) : Disjoint (rows R) (cols C) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  simp [cols,rowTag,colTag] at hj

lemma tagInters (h : Masked T R C) (x : Square n) (hx : x ∈ T) :
    labels x ∩ rows R = {rowTag x.1} ∧ labels x ∩ cols C = {colTag x.2} := by
  obtain ⟨hr,hc⟩ := h x hx
  constructor <;> ext l <;> rcases l with (l|l)|(l|l) <;>
    simp [labels,rows,cols,rowTag,colTag,hr,hc]

lemma axesCount (h : Masked T R C) :
    ∀ b ∈ support T, along (fun i => |signed R C i|) b = 2 := by
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  obtain ⟨hr,hc⟩ := h x hx
  simp [along,labels,signed,rows,cols,rowTag,colTag,hr,hc]
  norm_num

lemma axisCancellation (h : Masked T R C) :
    ∀ b ∈ support T, along (signed R C) b = 0 := by
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  obtain ⟨hr,hc⟩ := tagInters h x hx
  simp only [along,signed,sum_sub_distrib,sum_ite_mem,hr,hc,sum_singleton,sub_self]

lemma matrixExpansion (T : Finset (Square n)) (p : Finset (Label n) → ℝ)
    (i j : Fin n) :
    matrix T p (rowTag i) (colTag j) =
    ∑ b ∈ support T, if rowTag i ∈ b ∧ colTag j ∈ b then p b else 0 := by
  unfold support
  rw [sum_image labelsInjective.injOn]
  have z (x : Square n) (hne : x ≠ (i,j)) :
      ¬(rowTag i ∈ labels x ∧ colTag j ∈ labels x) := by
    simp only [rowTag,colTag,labels,mem_insert,Sum.inl.injEq,Sum.inr.injEq,
      mem_singleton]
    intro H
    rcases x with ⟨a,b⟩
    simp at H
    exact hne (Prod.ext H.1.symm H.2.symm)
  by_cases hx : (i,j) ∈ T
  · rw [sum_eq_single (i,j)]
    · simp [matrix,rowTag,colTag,hx,labels]
    · intro x _ hne; exact if_neg (z x hne)
    · exact fun h => False.elim (h hx)
  · rw [sum_eq_zero]
    · simp [matrix,rowTag,colTag,hx]
    · intro x h
      exact if_neg (z x (fun e => hx (e ▸ h)))

theorem core (h : Masked T R C) (p : Finset (Label n) → ℝ) :
    Core (support T) p (rows R) (cols C) (matrix T p) := by
  refine ⟨axisDisjoint R C,?_,?_,?_⟩
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    rw [(tagInters h x hx).1,card_singleton]
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    rw [(tagInters h x hx).2,card_singleton]
  · intro i hi j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    exact matrixExpansion T p a b


theorem trimSigned (R C : Finset (Fin n)) (x : Square n) :
    trim (signed R C) (labels x) = signed (R.erase x.1) (C.erase x.2) := by
  ext i
  rcases i with (i|i)|(i|i)
  · by_cases hi : i = x.1 <;> simp [trim,signed,labels,rows,cols,rowTag,colTag,hi]
  · by_cases hi : i = x.2 <;> simp [trim,signed,labels,rows,cols,rowTag,colTag,hi]
  · simp [trim,signed,labels,rows,cols,rowTag,colTag]
  · simp [trim,signed,labels,rows,cols,rowTag,colTag]

theorem removeMasked (h : Masked T R C) (x : Square n) :
    Masked (remove T x) (R.erase x.1) (C.erase x.2) := by
  intro y hy
  obtain ⟨hy,h1,h2,_⟩ := mem_filter.mp hy
  exact ⟨mem_erase.mpr ⟨h1,(h y hy).1⟩,mem_erase.mpr ⟨h2,(h y hy).2⟩⟩

theorem removeSizes (h : Masked T R C) {x : Square n} (hx : x ∈ T) :
    (R.erase x.1).card = R.card - 1 ∧ (C.erase x.2).card = C.card - 1 :=
  ⟨card_erase_of_mem (h x hx).1,card_erase_of_mem (h x hx).2⟩

theorem removedCore (h : Masked T R C) (x : Square n) (p' : Finset (Label n) → ℝ) :
    Core (kept (support T) (labels x)) p'
      (rows (R.erase x.1)) (cols (C.erase x.2)) (matrix (remove T x) p') := by
  rw [delete]
  exact core (removeMasked h x) p'

theorem parent (h : Masked T R C)
    (bal : balance (support T) p s)
    (slack : ∀ i, 0 ≤ s i)
    (zero : ∀ i ∈ rows R ∪ cols C, s i = 0)
    (wt : ∀ x ∈ T, 0 ≤ p (labels x) ∧ p (labels x) ≤ ρ) :
    Parent (support T) p s (signed R C) R.card ρ := by
  have K := core h p
  refine ⟨linear T,bal,slack,?_,?_,axisCancellation h,?_⟩
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact wt x hx
  · have all (i : Label n) (hi : i ∈ rows R) : load (support T) p i = 1 := by
      have z := zero i (mem_union.mpr (Or.inl hi))
      simpa only [z,zero_add] using bal i
    calc
      _ = ∑ i ∈ rows R, load (support T) p i := by
        simp only [load,star,sum_filter]
        conv_rhs => rw [sum_comm]
        apply sum_congr rfl
        intro b hb
        rw [sum_ite_mem,inter_comm,sum_const,K.row b hb,one_smul]
      _ = _ := by rw [sum_congr rfl all,sum_const,rowsCard,nsmul_eq_mul,mul_one]
  · intro i
    by_cases h0 : i ∈ rows R ∪ cols C
    · rw [zero i h0,zero_mul]
    · simp only [mem_union,not_or] at h0
      simp [signed,h0.1,h0.2]


/-- Counting common columns in the original coordinates supplies the
    two cell witnesses for the common-mass bound on the label matrix. -/
theorem witnesses {d : ℝ} (overlap : ∀ i ∈ R, ∀ l ∈ R, ∃ U : Finset (Fin n),
    U ⊆ C ∧ d ≤ (U.card : ℝ) ∧ ∀ j ∈ U, (i,j) ∈ T ∧ (l,j) ∈ T) :
    ∀ a ∈ rows R, ∀ a' ∈ rows R, ∃ V : Finset (Label n), V ⊆ cols C ∧
      d ≤ (V.card : ℝ) ∧ ∀ c ∈ V,
      (∃ b ∈ support T, a ∈ b ∧ c ∈ b) ∧ (∃ b ∈ support T, a' ∈ b ∧ c ∈ b) := by
  intro a ha a' ha'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨l,hl,rfl⟩ := mem_image.mp ha'
  obtain ⟨U,sub,sz,w⟩ := overlap i hi l hl
  refine ⟨cols U,image_subset_image sub,by rw [colsCard]; exact sz,?_⟩
  intro c hc
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
  refine ⟨⟨labels (i,j),mem_image_of_mem _ (w j hj).1,?_⟩,
          ⟨labels (l,j),mem_image_of_mem _ (w j hj).2,?_⟩⟩ <;>
    simp [labels,rowTag,colTag]

end QD.Queens
end
end PartMask

-- Overlap.lean
section PartOverlap
/-! Quantitative spectral gap for a balanced bipartite core. R and C
    are the currently active finite sets, with zeros allowed in P. -/

namespace QD
open Finset
variable {ι : Type}

/-- If two rows have a common set of at least κ*m columns, with each
    weight at least c/m there, they share at least κ*c mass. -/
theorem commonMass (C T : Finset ι) (u v : ι → ℝ) (m κ c : ℝ)
    (hm : 0 < m) (hc : 0 ≤ c) (hT : T ⊆ C) (size : κ*m ≤ (T.card : ℝ))
    (hu : ∀ j ∈ C, 0 ≤ u j) (hv : ∀ j ∈ C, 0 ≤ v j)
    (lo : ∀ j ∈ T, c/m ≤ u j ∧ c/m ≤ v j) :
    κ*c ≤ ∑ j ∈ C, min (u j) (v j) := by
  calc
    _ = (κ*m)*(c/m) := by field_simp
    _ ≤ (T.card : ℝ)*(c/m) := mul_le_mul_of_nonneg_right size (by positivity)
    _ = ∑ _j ∈ T, c/m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ T, min (u j) (v j) :=
      sum_le_sum fun j hj => le_min (lo j hj).1 (lo j hj).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hT fun j hj _ => le_min (hu j hj) (hv j hj)

/-- Weighted summation on the active row and column supports. -/
theorem marginals (R C : Finset ι) (P : ι → ι → ℝ) (u v : ι → ℝ)
    (row : ∀ i ∈ R, ∑ j ∈ C, P i j = 1)
    (col : ∀ j ∈ C, ∑ i ∈ R, P i j = 1) :
    (∑ i ∈ R, ∑ j ∈ C, P i j * (u i + v j)) =
      (∑ i ∈ R, u i) + (∑ j ∈ C, v j) := by
  simp only [mul_add, sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [← sum_mul, row i hi, one_mul]
  · rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← sum_mul, col j hj, one_mul]

private theorem meanEnergy (R C : Finset ι) (P : ι → ι → ℝ) (x : ι → ℝ) (m : ℝ)
    (rc : (R.card : ℝ) = m)
    (pos : ∀ i ∈ R, ∀ j ∈ C, 0 ≤ P i j)
    (row : ∀ i ∈ R, ∑ j ∈ C, P i j = 1)
    (col : ∀ j ∈ C, ∑ i ∈ R, P i j = 1) :
    ((∑ i ∈ R, x i) + (∑ j ∈ C, x j))^2 ≤
      m * (∑ i ∈ R, ∑ j ∈ C, P i j * (x i+x j)^2) := by
  rw [← marginals R C P x x row col]
  have hc : (∑ _i ∈ R, (1:ℝ)) = m := by rw [sum_const, nsmul_eq_mul, mul_one, rc]
  rw [← hc]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intros; norm_num
  · intro i hi
    exact sum_nonneg fun j hj => mul_nonneg (pos i hi j hj) (sq_nonneg _)
  · intro i hi
    rw [← row i hi]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact pos i hi
    · exact fun j hj => mul_nonneg (pos i hi j hj) (sq_nonneg _)
    · intro j _
      exact le_of_eq (by ring)

private theorem pairEnergy (C : Finset ι) (P : ι → ι → ℝ) (x : ι → ℝ) (θ : ℝ)
    (i l : ι) (pi : ∀ j ∈ C, 0 ≤ P i j) (pl : ∀ j ∈ C, 0 ≤ P l j)
    (common : θ ≤ ∑ j ∈ C, min (P i j) (P l j)) :
    θ * (x i - x l)^2 ≤
      2 * (∑ j ∈ C, P i j * (x i+x j)^2) + 2 * (∑ j ∈ C, P l j * (x l+x j)^2) := by
  refine (mul_le_mul_of_nonneg_right common (sq_nonneg _)).trans ?_
  rw [sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  let z := min (P i j) (P l j)
  have hz : 0 ≤ z := le_min (pi j hj) (pl j hj)
  have h : (x i - x l)^2 ≤ 2*(x i+x j)^2 + 2*(x l+x j)^2 := by
    nlinarith [sq_nonneg ((x i+x j)+(x l+x j))]
  calc
    _ ≤ z * (2*(x i+x j)^2 + 2*(x l+x j)^2) := mul_le_mul_of_nonneg_left h hz
    _ = 2*(z * (x i+x j)^2) + 2*(z * (x l+x j)^2) := by ring
    _ ≤ _ := by
      have h₁ : z ≤ P i j := min_le_left _ _
      have h₂ : z ≤ P l j := min_le_right _ _
      gcongr

private theorem pairVariance (R : Finset ι) (x : ι → ℝ) (m : ℝ)
    (rc : (R.card : ℝ) = m) :
    (∑ i ∈ R, ∑ l ∈ R, (x i - x l)^2) =
      2 * m * (∑ i ∈ R, (x i)^2) - 2 * (∑ i ∈ R, x i)^2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, rc,
    ← mul_sum, ← sum_mul]
  ring

private theorem varianceEnergy (R C : Finset ι) (P : ι → ι → ℝ) (x : ι → ℝ) (m θ : ℝ)
    (rc : (R.card : ℝ) = m)
    (pos : ∀ i ∈ R, ∀ j ∈ C, 0 ≤ P i j)
    (common : ∀ i ∈ R, ∀ l ∈ R, θ ≤ ∑ j ∈ C, min (P i j) (P l j)) :
    θ * (2*m*(∑ i ∈ R, (x i)^2) - 2*(∑ i ∈ R, x i)^2) ≤
      4*m*(∑ i ∈ R, ∑ j ∈ C, P i j * (x i+x j)^2) := by
  let e (i : ι) := ∑ j ∈ C, P i j * (x i+x j)^2
  rw [← pairVariance R x m rc]
  calc
    _ ≤ ∑ i ∈ R, ∑ l ∈ R, (2 * e i + 2 * e l) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [mul_sum]
      exact sum_le_sum fun l hl => pairEnergy C P x θ i l (pos i hi) (pos l hl) (common i hi l hl)
    _ = _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, rc, ← mul_sum]
      unfold e
      ring

private theorem columnEnergy (R C : Finset ι) (P : ι → ι → ℝ) (x : ι → ℝ)
    (pos : ∀ i ∈ R, ∀ j ∈ C, 0 ≤ P i j)
    (row : ∀ i ∈ R, ∑ j ∈ C, P i j = 1)
    (col : ∀ j ∈ C, ∑ i ∈ R, P i j = 1) :
    (∑ j ∈ C, (x j)^2) ≤
      2*(∑ i ∈ R, ∑ j ∈ C, P i j * (x i+x j)^2) + 2*(∑ i ∈ R, (x i)^2) := by
  have ha := marginals R C P (fun i => (-2)*(x i)^2) (fun j => (x j)^2) row col
  have hb : (∑ i ∈ R, ∑ j ∈ C, P i j * ((-2)*(x i)^2+(x j)^2)) ≤
      2*(∑ i ∈ R, ∑ j ∈ C, P i j * (x i+x j)^2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [mul_left_comm 2 (P i j)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (2*x i + x j)]) (pos i hi j hj)
  rw [ha, ← mul_sum] at hb
  linarith

/-- A common positive mass in every pair of active rows gives a lower
    bound after penalizing the constant signed axis direction. The two
    marginal hypotheses automatically force matching total masses. -/
theorem axisGap (R C : Finset ι) (P : ι → ι → ℝ) (x : ι → ℝ) (m θ : ℝ)
    (hm : 0 < m) (ht : 0 < θ) (rc : (R.card : ℝ) = m)
    (pos : ∀ i ∈ R, ∀ j ∈ C, 0 ≤ P i j)
    (row : ∀ i ∈ R, ∑ j ∈ C, P i j = 1)
    (col : ∀ j ∈ C, ∑ i ∈ R, P i j = 1)
    (common : ∀ i ∈ R, ∀ l ∈ R, θ ≤ ∑ j ∈ C, min (P i j) (P l j)) :
    (∑ i ∈ R, (x i)^2) + (∑ j ∈ C, (x j)^2) ≤
      (6/θ+4) * (∑ i ∈ R, ∑ j ∈ C, P i j * (x i+x j)^2) +
      3 * ((∑ i ∈ R, x i) - (∑ j ∈ C, x j))^2 / (2*m) := by
  let E := ∑ i ∈ R, ∑ j ∈ C, P i j * (x i+x j)^2
  let u := ∑ i ∈ R, x i
  let v := ∑ j ∈ C, x j
  let U := ∑ i ∈ R, (x i)^2
  let V := ∑ j ∈ C, (x j)^2
  have h₁ : θ * (2*m*U - 2*u^2) ≤ 4*m*E := varianceEnergy R C P x m θ rc pos common
  have h₂ : (u+v)^2 ≤ m*E := meanEnergy R C P x m rc pos row col
  have h₃ : V ≤ 2*E + 2*U := columnEnergy R C P x pos row col
  have h₄ : 2*u^2 ≤ m*E + (u-v)^2 := by nlinarith [sq_nonneg v]
  have h₅ : U ≤ (2/θ + 1/2) * E + (u-v)^2 / (2*m) := by
    field_simp
    linarith [mul_le_mul_of_nonneg_left h₄ ht.le]
  have hE : 0 ≤ E := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h₂) hm
  change U + V ≤ (6/θ+4) * E + 3 * (u-v)^2/(2*m)
  simp only [div_eq_mul_inv] at h₅ ⊢
  linarith
end QD
end PartOverlap

-- Spectral.lean
section PartSpectral
/-! An explicit gap on active supports from common column mass
    and a positive lower bound on diagonal slack. -/

noncomputable section
namespace QD
open Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {S : Board ι} {p : Finset ι → ℝ} {s g : ι → ℝ} {m ρ θ δ : ℝ}
variable {R C : Finset ι} {P : ι → ι → ℝ}

def gapConstant (θ δ : ℝ) : ℝ := 1 / ((6/θ+4)*(2+4/δ) + 3 + 1/δ)

theorem gapConstant_pos (ht : 0 < θ) (hd : 0 < δ) :
    0 < gapConstant θ δ := by unfold gapConstant; positivity

omit [Fintype ι] in
private theorem axisCount {T : Finset ι} (A : Parent S p s g m ρ)
    (ht : ∀ b ∈ S, (b ∩ T).card = 1) (hg : ∀ i ∈ T, g i ≠ 0) :
    (T.card : ℝ) = m := by
  have hload (i : ι) (hi : i ∈ T) : load S p i = 1 := by
    have hs := (mul_eq_zero.mp (A.gauge i)).resolve_right (hg i hi)
    simpa [hs] using A.bal i
  calc
    _ = ∑ i ∈ T, load S p i := by
      simp only [sum_congr rfl hload, sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ b ∈ S, p b := by
      simp only [load, star, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      rw [sum_ite_mem, inter_comm, sum_const, ht b hb]
      simp
    _ = m := A.total

omit [Fintype ι] in
theorem axisCards (A : Parent S p s g m ρ) (K : Core S p R C P)
    (hg : ∀ i, g i = (if i ∈ R then 1 else 0) - (if i ∈ C then 1 else 0)) :
    (R.card : ℝ) = m ∧ (C.card : ℝ) = m := by
  constructor
  · apply axisCount A K.row
    intro i hi
    simp [hg i, hi, disjoint_left.mp K.disj hi]
  · apply axisCount A K.col
    intro i hi
    simp [hg i, hi, disjoint_left.mp K.disj.symm hi]

theorem gaugeBounds (A : Parent S p s g m ρ) (K : Core S p R C P)
    (hg : ∀ i, g i = (if i ∈ R then 1 else 0) - (if i ∈ C then 1 else 0)) :
    (∑ i, |g i| = 2*m) ∧ (∀ i, |g i| ≤ 1) := by
  have ha (i : ι) : |g i| = (if i ∈ R ∪ C then 1 else 0) := by
    by_cases h : i ∈ R
    · simp [hg i,h,disjoint_left.mp K.disj h]
    · by_cases hc : i ∈ C <;> simp [hg i,h,hc]
  obtain ⟨hr,hc⟩ := axisCards A K hg
  constructor
  · simp only [ha, sum_ite_mem, univ_inter, sum_const, card_union_of_disjoint K.disj,
      nsmul_eq_mul, Nat.cast_add, hr,hc]
    ring
  · intro i
    rw [ha]
    split <;> norm_num

private theorem signedSum (x : ι → ℝ)
    (hg : ∀ i, g i = (if i ∈ R then 1 else 0) - (if i ∈ C then 1 else 0)) :
    (∑ i, g i*x i) = (∑ i ∈ R, x i) - (∑ i ∈ C, x i) := by
  simp only [hg, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
    sum_ite_mem, univ_inter]

private theorem combine (ht : 0 < θ) (hd : 0 < δ)
    {U V A D H G : ℝ} (hd0 : 0 ≤ D) (hh0 : 0 ≤ H) (hg0 : 0 ≤ G)
    (dslack : δ*V ≤ D) (cost : A ≤ 2*H + 4*V) (core : U ≤ (6/θ+4)*A + 3*G) :
    gapConstant θ δ * (U+V) ≤ D+H+G := by
  let E := D + H + G
  have hV : V ≤ 1/δ*E := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hd]
    unfold E
    linarith
  have hA : A ≤ (2+4/δ)*E := by
    have hH : H ≤ E := by unfold E; linarith
    simp only [div_eq_mul_inv] at hV ⊢
    linarith
  have hG : G ≤ E := by unfold E; linarith
  have hu : U ≤ (6/θ+4)*((2+4/δ)*E) + 3*E := by
    refine core.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left hA (by positivity)
    · exact mul_le_mul_of_nonneg_left hG (by norm_num)
  change gapConstant θ δ * (U+V) ≤ E
  unfold gapConstant
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith only [hu, hV]

/-- Positive slack controls every nonaxis coordinate. Common column mass
    controls the axes after the signed direction is penalized. -/
theorem parentGap (A : Parent S p s g m ρ) (K : Core S p R C P)
    (hm : 0 < m) (ht : 0 < θ) (hd : 0 < δ)
    (hg : ∀ i, g i = (if i ∈ R then 1 else 0) - (if i ∈ C then 1 else 0))
    (slack : ∀ i ∈ (R ∪ C)ᶜ, δ ≤ s i)
    (common : ∀ i ∈ R, ∀ l ∈ R, θ ≤ ∑ j ∈ C, min (P i j) (P l j))
    (x : ι → ℝ)
    : gapConstant θ δ * (∑ i, (x i)^2) ≤ ∑ i, x i * shiftMap S p s g m x i := by
  obtain ⟨pos,row,col⟩ := axisMass S p s g m ρ R C P A K hg
  have cost := axisCost S p s g m ρ R C P x A K
  have he := axisGap R C P x m θ hm ht (axisCards A K hg).1 pos row col common
  rw [← signedSum x hg, mul_div_assoc] at he
  have hs : δ * (∑ i ∈ (R ∪ C)ᶜ, (x i)^2) ≤ ∑ i, s i * (x i)^2 := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ ((R ∪ C)ᶜ))
      (fun i _ _ => mul_nonneg (A.slack i) (sq_nonneg _)))
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (slack i hi) (sq_nonneg _)
  rw [parentEnergy, ← sum_add_sum_compl (R ∪ C) (fun i => (x i)^2), sum_union K.disj]
  exact combine ht hd (sum_nonneg fun i _ => mul_nonneg (A.slack i) (sq_nonneg _))
    (sum_nonneg fun b hb => mul_nonneg (A.weights b hb).1 (sq_nonneg _))
    (by positivity) hs cost he

end QD
end
end PartSpectral

-- Corollaries.lean
section PartCorollaries
/-! Eliminating the gauge-scale assumption and obtaining overlap mass
    directly from nonempty cell intersections. -/

noncomputable section
namespace QD
open Finset
variable {ι : Type} [DecidableEq ι]
variable {S : Board ι} {p : Finset ι → ℝ} {s g : ι → ℝ} {m ρ κ c : ℝ}
variable {R C : Finset ι} {P : ι → ι → ℝ}


theorem coreNeighbour (K : Core S p R C P) {i j : ι} (hi : i ∈ R) (hj : j ∈ C) :
    P i j = neighbour S p i j := by
  have hn : j ≠ i := fun h => disjoint_left.mp K.disj hi (h ▸ hj)
  rw [K.entries i hi j hj, neighbour, star, sum_filter]
  apply sum_congr rfl
  intro b _
  simp [mem_erase, hn, ite_and]

private theorem capAtScale (A : Parent S p s g m ρ) (K : Core S p R C P)
    (hm : 0 < m)
    (hg : ∀ i, g i = (if i ∈ R then 1 else 0) - (if i ∈ C then 1 else 0)) :
    1 ≤ ρ*m := by
  obtain ⟨hr,hc⟩ := axisCards A K hg
  have hp : (0:ℝ) < R.card := hr.symm ▸ hm
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  have hρ : 0 ≤ ρ := by
    by_contra! h
    have hh : (∑ b ∈ S, p b) ≤ 0 :=
      sum_nonpos fun b hb => (A.weights b hb).2.trans h.le
    exact (not_le_of_gt hm) (A.total ▸ hh)
  have row := (axisMass S p s g m ρ R C P A K hg).2.1
  calc
    _ = ∑ j ∈ C, P i j := (row i hi).symm
    _ ≤ ∑ _j ∈ C, ρ := by
      apply sum_le_sum
      intro j hj
      rw [coreNeighbour K hi hj]
      exact (neighbourCap A hρ i j).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, hc, mul_comm]

theorem capFloor (A : Parent S p s g m ρ) (K : Core S p R C P)
    (hm : 0 < m)
    (hg : ∀ i, g i = (if i ∈ R then 1 else 0) - (if i ∈ C then 1 else 0)) :
    1/(2*m) ≤ ρ := by
  have h := capAtScale A K hm hg
  rw [div_le_iff₀ (by positivity)]
  linarith


private theorem cellWeight (A : Parent S p s g m ρ) (K : Core S p R C P)
    {i j : ι} (hi : i ∈ R) (hj : j ∈ C) {b : Finset ι} (hb : b ∈ S)
    (h : i ∈ b ∧ j ∈ b) : p b ≤ P i j := by
  rw [K.entries i hi j hj]
  let w (e : Finset ι) := if i ∈ e ∧ j ∈ e then p e else 0
  have hn : ∀ e ∈ S, 0 ≤ w e := by
    intro e he
    unfold w
    split
    · exact (A.weights e he).1
    · exact le_rfl
  have ht := single_le_sum hn hb
  have he : w b = p b := if_pos h
  exact he.symm.le.trans ht

theorem commonColumns (A : Parent S p s g m ρ) (K : Core S p R C P)
    (hm : 0 < m)
    (hg : ∀ i, g i = (if i ∈ R then 1 else 0) - (if i ∈ C then 1 else 0))
    (hc : 0 ≤ c) (lower : ∀ b ∈ S, c/m ≤ p b)
    (overlap : ∀ i ∈ R, ∀ l ∈ R, ∃ T : Finset ι, T ⊆ C ∧ κ*m ≤ (T.card : ℝ) ∧
      ∀ j ∈ T, (∃ b ∈ S, i ∈ b ∧ j ∈ b) ∧ (∃ b ∈ S, l ∈ b ∧ j ∈ b)) :
    ∀ i ∈ R, ∀ l ∈ R, κ*c ≤ ∑ j ∈ C, min (P i j) (P l j) := by
  have pos := (axisMass S p s g m ρ R C P A K hg).1
  intro i hi l hl
  obtain ⟨T,sub,size,pairs⟩ := overlap i hi l hl
  apply commonMass C T (P i) (P l) m κ c hm hc sub size (pos i hi) (pos l hl)
  intro j hj
  obtain ⟨⟨b,hb,hb'⟩,⟨e,he,he'⟩⟩ := pairs j hj
  exact ⟨(lower b hb).trans (cellWeight A K hi (sub hj) hb hb'),
         (lower e he).trans (cellWeight A K hl (sub hj) he he')⟩

end QD
end
end PartCorollaries

-- OneQueen.lean
section PartOneQueen
/-! A one-step theorem for any ordinary residual board. Only pre-deletion
regularity is required. Coordinates indexed by the original labels remain
in the ambient type, and deleted labels carry zero logs and unit slack. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g z h w : ι → ℝ} {N : ℕ} {K C γ : ℝ}

def tChange (N : ℕ) (z : ι → ℝ) (p : Finset ι → ℝ) (e : Finset ι) (h : ι → ℝ) :=
  logT (N-1) (trim (z+h) e) - logT N z - log (p e)

def tLead (S : Board ι) (p : Finset ι → ℝ) (m : ℝ) (e : Finset ι) (w : ι → ℝ) :=
  6*p e - workTerm S p e w - 1/m

def sChange (S : Board ι) (p : Finset ι → ℝ) (e : Finset ι) (h : ι → ℝ) :=
  sqMass (kept S e) (update p h) - sqMass S p

structure Outcome (S : Board ι) (p : Finset ι → ℝ) (s g z : ι → ℝ) (e : Finset ι)
    (N : ℕ) (C K : ℝ) (h w : ι → ℝ) : Prop where
  step : UniformStep S p s g e N C K h w
  mass : ∑ b ∈ kept S e, update p h b = (N:ℝ)-1
  weights : ∀ b ∈ kept S e, update p h b = exp (along (trim (z+h) e) b)
  slacks : ∀ i, nextSlack s e h i = 0 ∨ nextSlack s e h i = exp (trim (z+h) e i)
  one : ∑ i ∈ univ.filter (fun i => i ∉ e), |h i| ≤ 32 + 68*(8*K*C)
  terr : |2*tChange N z p e h - tLead S p N e w| ≤ (potConstant C K + 1)/(N:ℝ)^2
  serr : |sChange S p e h - sqLead S p e w| ≤ sqConstant C K/(N:ℝ)^2

theorem Regular.outcome (A : Regular S p s g N C γ)
    (hz : ∀ b ∈ S, p b = exp (along z b))
    (hsl : ∀ i, s i = 0 ∨ s i = exp (z i))
    (large : threshold C (invConstant C γ) ≤ N)
    (he : e ∈ S) :
    ∃ h w, Outcome S p s g z e N C (invConstant C γ) h w := by
  obtain ⟨h,w,H⟩ := A.step he large
  obtain ⟨hk,_,box,_⟩ := A.parameters large rfl
  have hm : 0 < (N:ℝ) := by linarith [A.size]
  have hN : 2 ≤ N := by
    have hh : 1 < N := by exact_mod_cast A.size
    omega
  have hc : 0 < C := by linarith [A.cap]
  obtain ⟨one,cost,sq⟩ := uniform_errors A.toParent he hm hc hk box H
  refine ⟨h,w,H,childMass A.toParent he A.axesCount H.balanced,logT_child_weights hz h e,
    logT_child_slacks hsl h e,one,?_,sq⟩
  have scalar := logT_scalar (m:=(N:ℝ)) (by exact_mod_cast hN)
  have heq : (potConstant C (invConstant C γ) + 1)/(N:ℝ)^2 =
      potConstant C (invConstant C γ)/(N:ℝ)^2 + 2*(1/(2*(N:ℝ)^2)) := by field_simp
  rw [heq,tChange,logT_exact A.toParent hN he A.axesCount hz H.balanced,tLead]
  rw [abs_le] at scalar cost ⊢
  rw [show 1/(N:ℝ) = 2*(1/(2*(N:ℝ))) by field_simp]
  constructor <;> linarith only [cost,scalar]

namespace Queens
variable {n : ℕ} {T : Finset (Square n)} {R U : Finset (Fin n)}
    {P : Finset (Label n) → ℝ} {s₀ z₀ : Label n → ℝ} {c δ κ : ℝ}

/-- The bounds concern active rows/columns of the original ordinary board.
Weights off the support have no effect. -/
structure Margins (T : Finset (Square n)) (R U : Finset (Fin n))
    (P : Finset (Label n) → ℝ) (s₀ z₀ : Label n → ℝ) (C c δ κ : ℝ) : Prop where
  mask : Masked T R U
  size : 2 ≤ R.card
  caps : 1 ≤ C
  lo : 0 < c
  floor : 0 < δ
  overlap : 0 < κ
  bal : balance (support T) P s₀
  axis : ∀ i ∈ rows R ∪ cols U, s₀ i = 0
  diag : ∀ i ∈ (rows R ∪ cols U)ᶜ, δ ≤ s₀ i ∧ s₀ i = exp (z₀ i)
  logs : ∀ x ∈ T, P (labels x) = exp (along z₀ (labels x))
  weights : ∀ x ∈ T, c/R.card ≤ P (labels x) ∧ P (labels x) ≤ C/R.card
  pairs : ∀ i ∈ R, ∀ l ∈ R, ∃ V : Finset (Fin n), V ⊆ U ∧
    κ*(R.card:ℝ) ≤ (V.card:ℝ) ∧ ∀ j ∈ V, (i,j) ∈ T ∧ (l,j) ∈ T

theorem Margins.regular (A : Margins T R U P s₀ z₀ C c δ κ) :
    Regular (support T) P s₀ (signed R U) R.card C (gapConstant (κ*c) δ) := by
  have hm : 1 < (R.card:ℝ) := by exact_mod_cast (show 1 < R.card from A.size)
  have hm0 : 0 < (R.card:ℝ) := by linarith
  have nn (i : Label n) : 0 ≤ s₀ i := by
    by_cases hi : i ∈ rows R ∪ cols U
    · exact (A.axis _ hi).ge
    · exact A.floor.le.trans (A.diag i (mem_compl.mpr hi)).1
  have B := parent A.mask A.bal nn A.axis (ρ:=C/R.card) (fun x hx =>
    ⟨(A.logs x hx).symm ▸ (exp_pos _).le,(A.weights _ hx).2⟩)
  have J := core A.mask P
  have bg := gaugeBounds B J (fun _ => rfl)
  have hlo : ∀ b ∈ support T, c/R.card ≤ P b := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact (A.weights _ hx).1
  have common := commonColumns B J hm0 (fun _ => rfl) A.lo.le hlo (κ:=κ) (witnesses A.pairs)
  exact ⟨B,hm,A.caps,gapConstant_pos (mul_pos A.overlap A.lo) A.floor,
    bg.1,bg.2,axesCount A.mask,
    parentGap B J hm0 (mul_pos A.overlap A.lo) A.floor (fun _ => rfl)
      (fun i hi => (A.diag i hi).1) common⟩

def boardK (C c δ κ : ℝ) := invConstant C (gapConstant (κ*c) δ)

/-- Executing the actual geometric deletion, at every pivot. -/
theorem oneQueen (A : Margins T R U P s₀ z₀ C c δ κ)
    (large : threshold C (boardK C c δ κ) ≤ R.card)
    (x : Square n) (hx : x ∈ T) :
    ∃ h w, Outcome (support T) P s₀ (signed R U) z₀ (labels x)
      R.card C (boardK C c δ κ) h w ∧
      balance (support (remove T x)) (update P h) (nextSlack s₀ (labels x) h) ∧
      (∑ b ∈ support (remove T x), update P h b) = (R.card:ℝ)-1 ∧
      Masked (remove T x) (R.erase x.1) (U.erase x.2) := by
  have hl : ∀ b ∈ support T, P b = exp (along z₀ b) := by
    intro b hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact A.logs _ hy
  have hs : ∀ i, s₀ i = 0 ∨ s₀ i = exp (z₀ i) := by
    intro i
    by_cases hi : i ∈ rows R ∪ cols U
    · exact Or.inl (A.axis i hi)
    · exact Or.inr (A.diag _ (mem_compl.mpr hi)).2
  obtain ⟨h,w,H⟩ := A.regular.outcome hl hs large (e:=labels x) (mem_image_of_mem _ hx)
  rw [← delete]
  exact ⟨h,w,H,H.step.balanced,H.mass,removeMasked A.mask x⟩
end Queens
end QD
end
end PartOneQueen

-- Drift.lean
section PartDrift
/-! Conditional mean of the actual predictor. The determinant comparison
is a separate mathematical obligation. All logarithms are natural. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g z h w : ι → ℝ} {N : ℕ} {m C γ K : ℝ}

def gammaDet (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m : ℝ) :=
  Matrix.det (LinearMap.toMatrix' (shiftMap S p s g m))

theorem Regular.det_ne (A : Regular S p s g m C γ) : gammaDet S p s g m ≠ 0 := by
  let M := LinearMap.toMatrix' (shiftMap S p s g m)
  have hi : Function.Injective M.mulVec := by
    intro x y heq
    unfold M at heq
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at heq
    exact A.injective heq
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero

def logF (S : Board ι) (p : Finset ι → ℝ) (s g z : ι → ℝ) (N : ℕ) :=
  logT N z + (Real.log 2 - Real.log (gammaDet S p s g N))/2 - 3*sqMass S p/2

def drift (S : Board ι) (p : Finset ι → ℝ) (s g z : ι → ℝ) (N : ℕ)
    (e : Finset ι) (h : ι → ℝ) :=
  logF (kept S e) (update p h) (nextSlack s e h) (trim g e) (trim (z+h) e) (N-1)
   - logF S p s g z N - Real.log (p e)

def gammaChange (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (N : ℕ)
    (e : Finset ι) (h : ι → ℝ) :=
  Real.log (gammaDet (kept S e) (update p h) (nextSlack s e h) (trim g e) (N-1 : ℕ))
    - Real.log (gammaDet S p s g N)

def targetChange (S : Board ι) (p : Finset ι → ℝ) (m : ℝ) (e : Finset ι) (w : ι → ℝ) :=
  tLead S p m e w - 3*sqLead S p e w

def remainderConstant (C K : ℝ) := potConstant C K + 1 + 3*sqConstant C K

/-- All of the single-deletion error except the change of log determinant. -/
theorem Outcome.predictor (H : Outcome S p s g z e N C K h w) :
    |2*drift S p s g z N e h + (gammaChange S p s g N e h - targetChange S p N e w)| ≤
      remainderConstant C K/(N:ℝ)^2 := by
  have ht := H.terr
  have hs := H.serr
  rw [abs_le] at ht hs ⊢
  unfold remainderConstant
  rw [add_div, mul_div_assoc]
  unfold drift logF gammaChange targetChange
  unfold tChange at ht
  unfold sChange at hs
  constructor <;> linarith only [ht,hs]

def mean (S : Board ι) (p : Finset ι → ℝ) (m : ℝ) (F : Finset ι → ℝ) :=
  (∑ e ∈ S, p e * F e) / m

omit [DecidableEq ι] [Fintype ι] in
lemma avg_bound {F : Finset ι → ℝ} {L : ℝ}
    (hm : 0 < m) (total : ∑ b ∈ S, p b = m) (pos : ∀ b ∈ S, 0 ≤ p b)
    (bound : ∀ b ∈ S, |F b| ≤ L) : |mean S p m F| ≤ L := by
  rw [mean,abs_div,abs_of_pos hm, div_le_iff₀ hm, mul_comm L, ← total]
  exact bound_block pos bound

variable {X W : Finset ι → ι → ℝ}

def discrepancy (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (N : ℕ)
    (X W : Finset ι → ι → ℝ) (e : Finset ι) :=
  gammaChange S p s g N e (X e) - targetChange S p N e (W e)

/-- The weighted signed discrepancy, rather than its absolute first moment,
is the remaining input. This theorem assumes no determinant approximation. -/
theorem Regular.isolate (A : Regular S p s g N C γ)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e)) :
    |2 * mean S p N (fun e => drift S p s g z N e (X e)) +
      mean S p N (discrepancy S p s g N X W)| ≤ remainderConstant C K/(N:ℝ)^2 := by
  have H := avg_bound (m:=(N:ℝ)) (F:= fun e => 2 * drift S p s g z N e (X e) +
    discrepancy S p s g N X W e) (by linarith [A.size]) A.total
      (fun b hb => (A.weights b hb).1) (fun e he => (out e he).predictor)
  have eq (e) : p e * (2 * drift S p s g z N e (X e)) =
      2 * (p e * drift S p s g z N e (X e)) := by ring
  simp only [mean,mul_add,eq,sum_add_distrib,← mul_sum,add_div,mul_div_assoc] at H ⊢
  exact H

theorem Regular.mean_lower (A : Regular S p s g N C γ)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    {G : ℝ} (det : mean S p N (discrepancy S p s g N X W) ≤ G/(N:ℝ)^2) :
    -(remainderConstant C K + G) / (2*(N:ℝ)^2) ≤
      mean S p N (fun e => drift S p s g z N e (X e)) := by
  have H := (abs_le.mp (A.isolate out)).1
  rw [show -(remainderConstant C K + G) / (2*(N:ℝ)^2) =
    -(remainderConstant C K/(N:ℝ)^2 + G/(N:ℝ)^2)/2 by ring]
  linarith only [H,det]

theorem Regular.mean_abs (A : Regular S p s g N C γ)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    {G : ℝ} (det : |mean S p N (discrepancy S p s g N X W)| ≤ G/(N:ℝ)^2) :
    |mean S p N (fun e => drift S p s g z N e (X e))| ≤
      (remainderConstant C K + G) / (2*(N:ℝ)^2) := by
  have H := A.isolate out
  rw [abs_le] at H det ⊢
  rw [show (remainderConstant C K + G) / (2*(N:ℝ)^2) =
    (remainderConstant C K/(N:ℝ)^2 + G/(N:ℝ)^2)/2 by ring]
  constructor <;> linarith only [H,det]

/-- A stronger, pointwise determinant comparison implies the required signed estimate.
B can be any single family shared by all pivots. -/
theorem Regular.centeredComparison (A : Regular S p s g N C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    (B : Finset ι → ℝ) {G : ℝ}
    (det : ∀ e ∈ S, |discrepancy S p s g N X W e + centeredTerm S p B W e| ≤ G/(N:ℝ)^2) :
    |mean S p N (discrepancy S p s g N X W)| ≤ G/(N:ℝ)^2 := by
  have hc := A.centered sgn W (fun e he => (out e he).step.response) B
  have H := avg_bound (m:=(N:ℝ)) (F:=fun e => discrepancy S p s g N X W e +
      centeredTerm S p B W e) (by linarith [A.size]) A.total
        (fun b hb => (A.weights b hb).1) det
  simpa only [mean,mul_add,sum_add_distrib,hc,add_zero] using H

end QD
end
end PartDrift

-- InverseEntries.lean
section PartInverseEntries
/-! The inverse is the actual nonsingular inverse of the finite matrix.
We obtain the absolute row norm by testing against signs and then use
H * D = I to identify H - I = - H * (D - I). -/
noncomputable section
namespace QD
open Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι}
    {p : Finset ι → ℝ} {s g : ι → ℝ} {m C γ K ρ : ℝ}

def shiftedMat (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m : ℝ) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' (shiftMap S p s g m)

@[simp] theorem shiftedMat_mulVec (x : ι → ℝ) :
    (shiftedMat S p s g m).mulVec x = shifted S p s g m x := by
  rw [shiftedMat,LinearMap.toMatrix'_mulVec,shiftMap_apply]

lemma shiftedMat_entry (A : Parent S p s g m ρ) (i j : ι) :
    shiftedMat S p s g m i j = (1 : Matrix ι ι ℝ) i j + offMatrix S p g m i j := by
  rw [shiftedMat,LinearMap.toMatrix'_apply,offForm A,Matrix.one_apply]
  simp [Pi.single_apply, mul_ite]

theorem shiftedMat_symm (A : Parent S p s g m ρ) :
    (shiftedMat S p s g m).transpose = shiftedMat S p s g m := by
  apply Matrix.ext
  intro i j
  have E : neighbour S p j i = neighbour S p i j := by
    simp only [neighbour,star,sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases h : i ∈ b <;> by_cases k : j ∈ b <;> simp [h,k,mem_erase,ne_comm]
  rw [Matrix.transpose_apply,shiftedMat_entry A,shiftedMat_entry A]
  rw [offMatrix,offMatrix,E,mul_comm (g j),Matrix.one_apply,Matrix.one_apply]
  simp only [eq_comm]

theorem Regular.inverseSymm (A : Regular S p s g m C γ) :
    ((shiftedMat S p s g m)⁻¹).transpose = (shiftedMat S p s g m)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv,shiftedMat_symm A.toParent]

theorem Solver.detUnit (V : Solver S p s g m K) :
    IsUnit (shiftedMat S p s g m).det := by
  have hs : Function.Surjective (shiftedMat S p s g m).mulVec := by
    intro x
    exact ⟨V.V x,by rw [shiftedMat_mulVec,V.solve]⟩
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_surjective_iff_isUnit.mp hs)

theorem Solver.inverseApply (V : Solver S p s g m K) (y : ι → ℝ) :
    ((shiftedMat S p s g m)⁻¹).mulVec y = V.V y := by
  let D := shiftedMat S p s g m
  have h : D.mulVec (V.V y) = y := by rw [show D = shiftedMat S p s g m from rfl,
    shiftedMat_mulVec,V.solve]
  calc
    _ = D⁻¹.mulVec (D.mulVec (V.V y)) := congrArg D⁻¹.mulVec h.symm
    _ = _ := by rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul D V.detUnit,Matrix.one_mulVec]

theorem Solver.inverseRow (V : Solver S p s g m K) (i : ι) :
    (∑ j, |(shiftedMat S p s g m)⁻¹ i j|) ≤ K := by
  let H := (shiftedMat S p s g m)⁻¹
  let y (j : ι) : ℝ := if 0 ≤ H i j then 1 else -1
  have bound (j : ι) : |y j - (0 : ι → ℝ) j| ≤ 1 := by
    unfold y
    split <;> simp
  have b := V.lip y 0 1 zero_le_one bound i
  rw [V.zero,Pi.zero_apply,sub_zero,mul_one,←V.inverseApply] at b
  calc
    _ = H.mulVec y i := by
      change _ = ∑ j, H i j * y j
      refine sum_congr rfl fun j _ => ?_
      change |H i j| = H i j * y j
      by_cases h : 0 ≤ H i j
      · simp [y,h,abs_of_nonneg h]
      · simp [y,h,abs_of_neg (not_le.mp h)]
    _ ≤ _ := (le_abs_self _).trans b


theorem Solver.inverseEntry (V : Solver S p s g m K) (A : Parent S p s g m ρ)
    (hρ : 0 ≤ ρ) (cap : ∀ i j, |offMatrix S p g m i j| ≤ 2*ρ) (i j : ι) :
    |(shiftedMat S p s g m)⁻¹ i j - (1 : Matrix ι ι ℝ) i j| ≤ K*2*ρ := by
  let H := (shiftedMat S p s g m)⁻¹
  have hb : (∑ k, H i k * offMatrix S p g m k j) =
      (1 : Matrix ι ι ℝ) i j - H i j := by
    have h : (H * shiftedMat S p s g m) i j = (1 : Matrix ι ι ℝ) i j := by
      rw [show H = (shiftedMat S p s g m)⁻¹ from rfl,Matrix.nonsing_inv_mul _ V.detUnit]
    rw [Matrix.mul_apply] at h
    simp only [shiftedMat_entry A,mul_add,sum_add_distrib] at h
    have left : (∑ k, H i k * (1 : Matrix ι ι ℝ) k j) = H i j := by
      rw [←Matrix.mul_apply,Matrix.mul_one]
    rw [left] at h
    linarith only [h]
  change |H i j - (1 : Matrix ι ι ℝ) i j| ≤ _
  rw [abs_sub_comm,←hb]
  calc
    _ ≤ ∑ k, |H i k * offMatrix S p g m k j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |H i k| * (2*ρ) := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (cap k j) (abs_nonneg _)
    _ ≤ _ := by
      rw [←sum_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (V.inverseRow i) (by positivity)

/-- Bounds for the inverse of the shifted parent Hessian.
    The same row bound applies to each column by symmetry. -/
theorem Regular.inverseBounds (A : Regular S p s g m C γ) :
    (∀ i j, |(shiftedMat S p s g m)⁻¹ i j - (1 : Matrix ι ι ℝ) i j| ≤
      invConstant C γ * 2 * (C/m)) ∧
    (∀ i, (∑ j, |(shiftedMat S p s g m)⁻¹ i j|) ≤ invConstant C γ) ∧
    (∀ j, (∑ i, |(shiftedMat S p s g m)⁻¹ i j|) ≤ invConstant C γ) := by
  have hm : 0 < m := by linarith only [A.size]
  have hC : 0 < C := by linarith only [A.cap]
  have ht : 1/(2*m) ≤ C/m := by
    field_simp
    linarith only [A.cap]
  have cap := (offBounds A.toParent hm ht A.axesTotal A.axesBound).2.1
  obtain ⟨V⟩ := A.hasSolver
  refine ⟨V.inverseEntry A.toParent (by positivity) cap,V.inverseRow,?_⟩
  intro j
  have col (i : ι) : (shiftedMat S p s g m)⁻¹ i j = (shiftedMat S p s g m)⁻¹ j i := by
    exact congrArg (fun M : Matrix ι ι ℝ => M j i) A.inverseSymm
  simp only [col]
  exact V.inverseRow j

end QD
end
end PartInverseEntries

-- Perturb.lean
section PartPerturb
/-!
The actual off-diagonal change of the balanced Hessian on surviving labels.
The difference is extended by zero at removed labels. The gauge projector
is not part of this matrix.
-/

noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h w : ι → ℝ} {m ρ r D : ℝ}

def perturb (S : Board ι) (p : Finset ι → ℝ) (e : Finset ι) (h : ι → ℝ) (i j : ι) :=
  if i ∉ e ∧ j ∉ e then
    neighbour (kept S e) (update p h) i j - neighbour S p i j
  else 0

lemma neighbour_symm (S : Board ι) (p : Finset ι → ℝ) (i j : ι) :
    neighbour S p i j = neighbour S p j i := by
  unfold neighbour star
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro b _
  by_cases a : i ∈ b <;> by_cases c : j ∈ b <;>
    simp [a, c, mem_erase, ne_comm]

theorem perturb_symm (S : Board ι) (p : Finset ι → ℝ) (e : Finset ι) (h : ι → ℝ)
    (i j : ι) : perturb S p e h i j = perturb S p e h j i := by
  rw [perturb, perturb, neighbour_symm _ _ i j, neighbour_symm S p i j]
  simp only [and_comm]

theorem perturb_diag (S : Board ι) (p : Finset ι → ℝ) (e : Finset ι) (h : ι → ℝ)
    (i : ι) : perturb S p e h i i = 0 := by
  simp [perturb, neighbour]

variable [Fintype ι]

theorem perturb_entry (A : Parent S p s g m ρ)
    (H : Step S p s g e m r D h w) (small : r ≤ 1/8) (i j : ι) :
    |perturb S p e h i j| ≤ neighbour (lost S e) p i j + 8*r * neighbour S p i j := by
  have hr := (abs_nonneg _).trans (H.small i)
  have hn : 0 ≤ neighbour S p i j :=
    sum_nonneg fun b hb => ite_nonneg (A.weights b (mem_filter.mp hb).1).1 le_rfl
  have hl : 0 ≤ neighbour (lost S e) p i j :=
    sum_nonneg fun b hb =>
      ite_nonneg (A.weights b (mem_filter.mp (mem_filter.mp hb).1).1).1 le_rfl
  unfold perturb
  split
  · have hs : star (kept S e) i = (star S i).filter (fun b => Disjoint b e) := by
      ext b
      simp [kept, star, and_left_comm, and_comm]
    have hk : star (lost S e) i = (star S i).filter (fun b => ¬ Disjoint b e) := by
      ext b
      simp [lost, star, and_left_comm, and_comm]
    unfold neighbour
    rw [hs, hk, sum_filter, sum_filter, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro b hb
    have hb' := (mem_filter.mp hb).1
    have hp := (A.weights b hb').1
    by_cases hj : j ∈ b.erase i
    · by_cases hd : Disjoint b e
      · simp only [if_pos hj, if_pos hd, if_neg (not_not.mpr hd), zero_add]
        have ht := bound_along (A.lin.1 _ hb') H.small
        have h₁ := abs_exp_sub_one_le (show |along h b| ≤ 1 by linarith)
        rw [update, ← mul_sub_one, abs_mul, abs_of_nonneg hp, mul_comm (8*r)]
        exact mul_le_mul_of_nonneg_left (by linarith) hp
      · simp only [if_pos hj, if_neg hd, if_pos hd, zero_sub, abs_neg, abs_of_nonneg hp]
        exact le_add_of_nonneg_right (by positivity)
    · simp [hj]
  · rw [abs_zero]
    positivity

private lemma perturb_sum_majorant (A : Parent S p s g m ρ)
    (H : Step S p s g e m r D h w) (small : r ≤ 1/8) (i : ι) :
    ∑ j, |perturb S p e h i j| ≤ 3 * load (lost S e) p i + 24*r*load S p i := by
  have hL : ∑ j, neighbour (lost S e) p i j = 3 * load (lost S e) p i := by
    have h' := neighbourEval (lost S e) p i (fun _ => 1)
    simp only [mul_one] at h'
    rw [h', load, mul_sum]
    apply sum_congr rfl
    intro b hb
    have hb' := mem_filter.mp hb
    simp [card_erase_of_mem hb'.2, A.lin.1 b (mem_filter.mp hb'.1).1, mul_comm]
  apply (sum_le_sum (s := univ) (fun j _ => perturb_entry A H small i j)).trans
  rw [sum_add_distrib, ← mul_sum, hL, neighbourRow A]
  exact le_of_eq (by ring)

/-- The maximum row sum, total entrywise one-norm and squared Frobenius
norm are controlled by cell mass. The number of unused labels is irrelevant. -/
theorem perturb_bounds (A : Parent S p s g m ρ) (he : e ∈ S)
    (H : Step S p s g e m r D h w) (small : r ≤ 1/8) :
    (∀ i, ∑ j, |perturb S p e h i j| ≤ 12*ρ + 24*r) ∧
    (∑ i, ∑ j, |perturb S p e h i j| ≤ 48 + 96*m*r) ∧
    (∑ i, ∑ j, (perturb S p e h i j)^2 ≤ (12*ρ + 24*r)*(48 + 96*m*r)) := by
  have hρ := (A.weights e he).1.trans (A.weights e he).2
  obtain ⟨i₀,_⟩ := card_pos.mp (show 0 < e.card by rw [A.lin.1 _ he]; decide)
  have hr := (abs_nonneg _).trans (H.small i₀)
  have row (i : ι) : ∑ j, |perturb S p e h i j| ≤ 12*ρ+24*r := by
    by_cases hi : i ∈ e
    · simp [perturb,hi]
      positivity
    · have hL := lost_load A.lin he hρ (fun b hb => (A.weights b hb).2) i hi
      have hR := mul_le_mul_of_nonneg_left (A.load_bounds i).2 hr
      linarith only [perturb_sum_majorant A H small i, hL, hR]
  have tot : ∑ i, ∑ j, |perturb S p e h i j| ≤ 48 + 96*m*r := by
    apply (sum_le_sum (s:=univ) (fun i _ => perturb_sum_majorant A H small i)).trans
    have hL := movement_incidence (p:=p) (S:=lost S e)
      (fun b hb => A.lin.1 b (mem_filter.mp hb).1)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hL, allLoads A]
    linarith only [A.loss he]
  refine ⟨row, tot, ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left tot (show 0 ≤ 12*ρ+24*r by positivity))
  rw [mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  rw [mul_sum]
  refine sum_le_sum (fun j _ => ?_)
  have ent : |perturb S p e h i j| ≤ 12*ρ+24*r :=
    (single_le_sum (f:=fun t => |perturb S p e h i t|)
      (fun t _ => abs_nonneg _) (mem_univ j)).trans (row i)
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right ent (abs_nonneg _)

end QD
end
end PartPerturb

-- GaugeDelta.lean
section PartGaugeDelta
/-! The gauge correction on columns retained after deleting e. -/

noncomputable section
namespace QD
variable {ι : Type} [DecidableEq ι]

def gaugeDelta (g : ι → ℝ) (e : Finset ι) (m : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if j ∈ e then 0 else g i * g j / (2*m*(m-1))

end QD
end
end PartGaugeDelta

-- ZEstimate.lean
section PartZEstimate
/-! Bounds for a perturbation with one term supported on four columns.
    A trace pairs these columns with four rows of the other factor,
    even when no corresponding column bounds are known for that factor. -/

noncomputable section
namespace QD
open Finset Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def cutCols (W : Matrix ι ι ℝ) (e : Finset ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if j ∈ e then W i j else 0

private theorem cutRow (W : Matrix ι ι ℝ) (e : Finset ι) (i : ι) :
    (∑ j, |cutCols W e i j|) = ∑ j ∈ e, |W i j| := by
  simp only [cutCols, Matrix.of_apply, abs_ite, abs_zero, sum_ite_mem, univ_inter]

omit [DecidableEq ι] in
private theorem sumRow (A B : Matrix ι ι ℝ) (i : ι) :
    (∑ j, |(A+B) i j|) ≤ (∑ j, |A i j|) + (∑ j, |B i j|) := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => abs_add_le _ _

omit [DecidableEq ι] in
private theorem sumTotal (A B : Matrix ι ι ℝ) :
    (∑ i, ∑ j, |(A+B) i j|) ≤ (∑ i, ∑ j, |A i j|) + (∑ i, ∑ j, |B i j|) := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => sumRow A B i

omit [DecidableEq ι] in
private theorem productDiag (X W : Matrix ι ι ℝ) (i : ι) (v : ℝ)
    (hw : ∀ j, |W j i| ≤ v) :
    |(X * W) i i| ≤ (∑ j, |X i j|) * v := by
  rw [Matrix.mul_apply, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)

/-- No symmetry assumption on either factor. -/
theorem traceCut (X W : Matrix ι ι ℝ) (e : Finset ι) (r v : ℝ)
    (he : e.card = 4) (hx : ∀ i, ∑ j, |X i j| ≤ r) (hw : ∀ i j, |W i j| ≤ v) :
    |trace (X * cutCols W e)| ≤ 4*r*v := by
  obtain ⟨a,_⟩ := card_pos.mp (show 0 < e.card by omega)
  have hv := (abs_nonneg _).trans (hw a a)
  have diag (i : ι) : (X * cutCols W e) i i = if i ∈ e then (X * W) i i else 0 := by
    by_cases hi : i ∈ e <;> simp [Matrix.mul_apply, cutCols, hi]
  have hid : trace (X * cutCols W e) = ∑ i ∈ e, (X * W) i i := by
    simp only [Matrix.trace, Matrix.diag_apply, diag, sum_ite_mem, univ_inter]
  rw [hid]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_card_nsmul e (fun i => |(X * W) i i|) (r*v)
    fun i _ => (productDiag X W i v (fun j => hw j i)).trans
      (mul_le_mul_of_nonneg_right (hx i) hv)
  rw [nsmul_eq_mul, he, Nat.cast_ofNat, ← mul_assoc] at h
  exact h

omit [DecidableEq ι] in
private theorem traceGlobal (X G : Matrix ι ι ℝ) (L d : ℝ) (hd : 0 ≤ d)
    (htx : ∑ i, ∑ j, |X i j| ≤ L) (hg : ∀ i j, |G i j| ≤ d) :
    |trace (X*G)| ≤ L*d := by
  simp only [Matrix.trace, Matrix.diag_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right htx hd)
  rw [sum_mul]
  exact sum_le_sum fun i _ => productDiag X G i d (fun j => hg j i)

omit [DecidableEq ι] in
private theorem traceAdd (A B : Matrix ι ι ℝ) :
    trace ((A+B)*(A+B)) = trace (A*A) + 2*trace (A*B) + trace (B*B) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_comm B A]
  ring

theorem zEstimate (X W G : Matrix ι ι ℝ) (e : Finset ι) (r v u L K M d : ℝ)
    (he : e.card = 4)
    (hx : ∀ i, ∑ j, |X i j| ≤ r) (htx : ∑ i, ∑ j, |X i j| ≤ L)
    (hw : ∀ i j, |W i j| ≤ v) (hc : ∀ j, ∑ i, |W i j| ≤ K+1)
    (hg : ∀ i, ∑ j, |G i j| ≤ u) (htg : ∑ i, ∑ j, |G i j| ≤ M)
    (hd : ∀ i j, |G i j| ≤ d) :
    (∀ i, ∑ j, |(X+cutCols W e+G) i j| ≤ r+4*v+u) ∧
    (∑ i, ∑ j, |(X+cutCols W e+G) i j| ≤ L+4*(K+1)+M) ∧
    |trace ((X+cutCols W e+G)*(X+cutCols W e+G)) - trace (X*X)| ≤
      8*r*v + 16*v^2 + d*(2*(L+4*(K+1))+M) := by
  obtain ⟨a,_⟩ := card_pos.mp (show 0 < e.card by omega)
  have hd0 := (abs_nonneg _).trans (hd a a)
  let Y := cutCols W e
  have hy (i : ι) : ∑ j, |Y i j| ≤ 4*v := by
    rw [cutRow]
    have h := sum_le_card_nsmul e (fun j => |W i j|) v (fun j _ => hw i j)
    rwa [nsmul_eq_mul, he, Nat.cast_ofNat] at h
  have hty : ∑ i, ∑ j, |Y i j| ≤ 4*(K+1) := by
    simp only [Y,cutRow]
    rw [sum_comm]
    have h := sum_le_card_nsmul e (fun j => ∑ i, |W i j|) (K+1) (fun j _ => hc j)
    rwa [nsmul_eq_mul, he, Nat.cast_ofNat] at h
  have ht := (sumTotal X Y).trans (add_le_add htx hty)
  refine ⟨fun i => (sumRow (X+Y) G i).trans (add_le_add
    ((sumRow X Y i).trans (add_le_add (hx i) (hy i))) (hg i)),
    (sumTotal (X+Y) G).trans (add_le_add ht htg), ?_⟩
  have hxy : |trace (X*Y)| ≤ 4*r*v := traceCut X W e r v he hx hw
  have hyy : |trace (Y*Y)| ≤ 4*(4*v)*v := traceCut Y W e (4*v) v he hy hw
  have hcg := traceGlobal (X+Y) G (L+4*(K+1)) d hd0 ht hd
  have hgg := traceGlobal G G M d hd0 htg hd
  change |trace ((X+Y+G)*(X+Y+G))-trace (X*X)| ≤ _
  rw [traceAdd, traceAdd X Y]
  rw [abs_le] at hxy hyy hcg hgg ⊢
  constructor <;> linarith only [hxy,hyy,hcg,hgg]
end QD
end
end PartZEstimate

-- ZBounds.lean
section PartZBounds
/-! The finite perturbation Z obtained using the actual parent inverse.
    Its absolute row and total mass bounds do not count inactive labels. -/

noncomputable section
namespace QD
open Finset Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {S : Board ι} {p : Finset ι → ℝ} {e : Finset ι}
    {s g h w : ι → ℝ} {m C γ r D : ℝ}

def xMat (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m : ℝ)
    (e : Finset ι) (h : ι → ℝ) : Matrix ι ι ℝ :=
  (shiftedMat S p s g m)⁻¹ * Matrix.of (perturb S p e h)

def zMat (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m : ℝ)
    (e : Finset ι) (h : ι → ℝ) : Matrix ι ι ℝ :=
  xMat S p s g m e h + cutCols ((shiftedMat S p s g m)⁻¹-1) e + gaugeDelta g e m

theorem Regular.gaugeEstimates (A : Regular S p s g m C γ) (e : Finset ι) (hm : 2 ≤ m) :
    (∀ i, ∑ j, |gaugeDelta g e m i j| ≤ 2/m) ∧
    (∑ i, ∑ j, |gaugeDelta g e m i j| ≤ 4) ∧
    (∀ i j, |gaugeDelta g e m i j| ≤ 1/m^2) := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m-1 := by linarith
  have he (i j : ι) : |gaugeDelta g e m i j| ≤ |g i| * |g j| / m^2 := by
    unfold gaugeDelta
    rw [Matrix.of_apply]
    split
    · rw [abs_zero]
      positivity
    · rw [abs_div, abs_of_pos (by positivity : 0 < 2*m*(m-1)), abs_mul]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hr (i : ι) : (∑ j, |gaugeDelta g e m i j|) ≤ |g i| * (2/m) := by
    refine (sum_le_sum (s:=univ) (fun j _ => he i j)).trans (le_of_eq ?_)
    simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, A.axesTotal]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact (hr i).trans (mul_le_of_le_one_left (by positivity) (A.axesBound i))
  · refine (sum_le_sum (s:=univ) (fun i _ => hr i)).trans (le_of_eq ?_)
    rw [← sum_mul, A.axesTotal]
    field_simp
    ring
  · intro i j
    refine (he i j).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    exact (mul_le_mul (A.axesBound i) (A.axesBound j) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)

private theorem traceColumns (W : Matrix ι ι ℝ) (e : Finset ι) :
    trace (cutCols W e) = ∑ i ∈ e, W i i := by
  simp only [Matrix.trace, Matrix.diag_apply, cutCols, Matrix.of_apply, sum_ite_mem, univ_inter]

theorem Regular.gaugeTrace (A : Regular S p s g m C γ) (he : e ∈ S)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) : trace (gaugeDelta g e m) = 1/m := by
  have hm : 0 < m := by linarith only [A.size]
  have hm' : 0 < m-1 := by linarith only [A.size]
  have hdiag (i : ι) : gaugeDelta g e m i i = |trim g e i| / (2*m*(m-1)) := by
    by_cases hi : i ∈ e
    · simp [gaugeDelta,trim,hi]
    · have hsq : g i * g i = |g i| := by
        rcases sgn i with hz|ho
        · simp [hz]
        · rw [← sq, ← sq_abs, ho, one_pow]
      simp only [gaugeDelta, Matrix.of_apply, trim, if_neg hi, hsq]
  simp only [Matrix.trace, Matrix.diag_apply, hdiag, div_eq_mul_inv, ← sum_mul,
    A.residualAxes he]
  field_simp

theorem Regular.zTrace (A : Regular S p s g m C γ) (he : e ∈ S)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) (h : ι → ℝ) :
    trace (zMat S p s g m e h) = trace (xMat S p s g m e h) +
      (∑ i ∈ e, ((shiftedMat S p s g m)⁻¹ - 1) i i) + 1/m := by
  rw [zMat, trace_add, trace_add, traceColumns, A.gaugeTrace he sgn]

omit [DecidableEq ι] in
private theorem productRow (H P : Matrix ι ι ℝ) (i : ι) :
    ∑ j, |(H*P) i j| ≤ ∑ k, |H i k| * (∑ j, |P k j|) := by
  simp only [Matrix.mul_apply, mul_sum]
  rw [sum_comm (f:=fun k j => |H i k| * |P k j|)]
  apply sum_le_sum
  intro j _
  simpa only [abs_mul] using abs_sum_le_sum_abs (fun k => H i k * P k j) univ

omit [DecidableEq ι] in
private theorem productBounds (H P : Matrix ι ι ℝ) (K b L : ℝ)
    (hk : 0 ≤ K) (hb : 0 ≤ b)
    (hrow : ∀ i, ∑ j, |H i j| ≤ K) (hcol : ∀ j, ∑ i, |H i j| ≤ K)
    (prow : ∀ i, ∑ j, |P i j| ≤ b) (ptot : ∑ i, ∑ j, |P i j| ≤ L) :
    (∀ i, ∑ j, |(H*P) i j| ≤ K*b) ∧ (∑ i, ∑ j, |(H*P) i j| ≤ K*L) := by
  constructor
  · intro i
    refine (productRow H P i).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hrow i) hb))
    rw [sum_mul]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (prow k) (abs_nonneg _)
  · refine (sum_le_sum (s:=univ) (fun i _ => productRow H P i)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ptot hk)
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro k _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol k) (sum_nonneg fun _ _ => abs_nonneg _)

private theorem subtractOne (H : Matrix ι ι ℝ) (K : ℝ) (h : ∀ j, ∑ i, |H i j| ≤ K)
    (j : ι) : ∑ i, |(H-1) i j| ≤ K+1 := by
  calc
    _ ≤ ∑ i, (|H i j| + |(1 : Matrix ι ι ℝ) i j|) := by
      apply sum_le_sum
      intro i _
      rw [Matrix.sub_apply]
      exact abs_sub _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine add_le_add (h j) (le_of_eq ?_)
      simp [Matrix.one_apply,abs_ite]

theorem Regular.zBounds (A : Regular S p s g m C γ) (he : e ∈ S)
    (H : Step S p s g e m r D h w) (small : r ≤ 1/8) (hm : 2 ≤ m) :
    let K := invConstant C γ
    let rx := K*(12*(C/m)+24*r)
    let Lx := K*(48+96*m*r)
    let v := K*2*(C/m)
    let Z := zMat S p s g m e h
    let X := xMat S p s g m e h
    (∀ i, ∑ j, |Z i j| ≤ rx+4*v+2/m) ∧
    (∑ i, ∑ j, |Z i j| ≤ Lx+4*(K+1)+4) ∧
    |trace (Z*Z)-trace (X*X)| ≤ 8*rx*v + 16*v^2 + (1/m^2)*(2*(Lx+4*(K+1))+4) := by
  obtain ⟨entry,hrow,hcol⟩ := A.inverseBounds
  obtain ⟨row,tot,_⟩ := perturb_bounds A.toParent he H small
  obtain ⟨gRow,gTot,gEntry⟩ := A.gaugeEstimates e hm
  obtain ⟨a,_⟩ := card_pos.mp (show 0 < e.card by rw [A.lin.1 _ he]; decide)
  have hk : 0 ≤ invConstant C γ :=
    (sum_nonneg fun _ _ => abs_nonneg _).trans (hrow a)
  have hb : 0 ≤ 12*(C/m)+24*r := (sum_nonneg fun _ _ => abs_nonneg _).trans (row a)
  obtain ⟨rx,lx⟩ := productBounds (shiftedMat S p s g m)⁻¹ (Matrix.of (perturb S p e h))
    (invConstant C γ) (12*(C/m)+24*r) (48+96*m*r) hk hb hrow hcol row tot
  exact zEstimate (xMat S p s g m e h) ((shiftedMat S p s g m)⁻¹-1)
    (gaugeDelta g e m) e _ _ _ _ _ _ _ (A.lin.1 _ he) rx lx entry
    (subtractOne _ _ hcol) gRow gTot gEntry

end QD
end
end PartZBounds

-- Ratio.lean
section PartRatio
/-! Exact finite determinant reduction. Deleted coordinates remain in the
ambient type with unit diagonal. A single column restriction before
Sylvester's identity accounts for all interactions with the deleted block.
No inverse, spectral gap, or determinant sign is assumed for the child. -/
noncomputable section
namespace QD
open Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h : ι → ℝ} {m C γ : ℝ}

theorem Regular.gaugeEigen (A : Regular S p s g m C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) :
    (shiftedMat S p s g m).mulVec g = g := by
  have hm : 0 < m := by linarith only [A.size]
  have gg : (∑ j, g j * g j) = 2*m := by
    refine Eq.trans ?_ A.axesTotal
    apply sum_congr rfl
    intro j _
    rw [←sq,←sq_abs]
    rcases sgn j with h|h <;> simp [h]
  rw [shiftedMat_mulVec]
  funext i
  have z : (∑ b ∈ star S i, p b * along g b) = 0 := by
    apply sum_eq_zero
    intro b hb
    rw [A.axes b (mem_filter.mp hb).1,mul_zero]
  rw [shifted,action,A.gauge,z,gg,div_self (by positivity : 2*m ≠ 0)]
  ring

theorem Regular.gaugeMul (A : Regular S p s g m C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) (e : Finset ι) :
    shiftedMat S p s g m * gaugeDelta g e m = gaugeDelta g e m := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ e
  · simp [gaugeDelta,hj]
  have eigen : (∑ k, shiftedMat S p s g m i k * g k) = g i :=
    congrFun (A.gaugeEigen sgn) i
  simp only [gaugeDelta,Matrix.of_apply,if_neg hj,div_eq_mul_inv,←mul_assoc,
    ←sum_mul,eigen]

/-- Entry decomposition using the balance equations alone. -/
lemma balance.matrixEntry (bal : balance S p s) (g : ι → ℝ) (m : ℝ) (i j : ι) :
    shiftedMat S p s g m i j = (1 : Matrix ι ι ℝ) i j + offMatrix S p g m i j := by
  have split : (∑ b ∈ star S i, p b * along (Pi.single j (1:ℝ)) b) =
      load S p i * (if i=j then 1 else 0) + neighbour S p i j := by
    rw [load,sum_mul,neighbour,←sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    rw [along,←add_sum_erase b _ (mem_filter.mp hb).2]
    simp [Pi.single_apply,mul_add,mul_ite]
  rw [shiftedMat,LinearMap.toMatrix'_apply,shiftMap_apply,shifted,action,split]
  simp only [Pi.single_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,
    if_true,Matrix.one_apply,offMatrix]
  by_cases hij : i=j
  · simp only [if_pos hij]
    rw [←mul_div_assoc]
    linarith only [bal i]
  · simp only [if_neg hij,zero_add]
    ring

private lemma mulCut (D V : Matrix ι ι ℝ) (e : Finset ι) :
    D * cutCols V e = cutCols (D*V) e := by
  apply Matrix.ext
  intro i j
  by_cases hj : j ∈ e <;> simp [cutCols,Matrix.mul_apply,hj]

private def padded (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m : ℝ)
    (e : Finset ι) (h : ι → ℝ) :=
  shiftedMat S p s g m * (1 + zMat S p s g m e h) - 1

private lemma paddedEntry (A : Regular S p s g m C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) (e : Finset ι) (h : ι → ℝ) (i j : ι) :
    padded S p s g m e h i j =
      if j ∈ e then 0 else
        offMatrix S p g m i j + perturb S p e h i j + gaugeDelta g e m i j := by
  obtain ⟨V⟩ := A.hasSolver
  have inv := Matrix.mul_nonsing_inv _ V.detUnit
  rw [padded,zMat,xMat,Matrix.mul_add,Matrix.mul_one,Matrix.mul_add,Matrix.mul_add,
    ←Matrix.mul_assoc,inv,Matrix.one_mul,mulCut,Matrix.mul_sub,inv,Matrix.mul_one,
    A.gaugeMul sgn]
  simp only [Matrix.sub_apply,Matrix.add_apply,cutCols,Matrix.of_apply]
  by_cases hj : j ∈ e
  · simp only [hj,if_true,gaugeDelta,Matrix.of_apply,perturb,not_true_eq_false,
      and_false,if_false]
    ring
  · rw [if_neg hj,if_neg hj,shiftedMat_entry A.toParent]
    ring


private def keepMask (e : Finset ι) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => if i ∈ e then 0 else 1)

omit [Fintype ι] in
private lemma lostNeighbour (S : Board ι) (q : Finset ι → ℝ)
    (e : Finset ι) (i j : ι) (hi : i ∈ e) : neighbour (kept S e) q i j = 0 := by
  apply sum_eq_zero
  intro b hb
  obtain ⟨hb',hib⟩ := mem_filter.mp hb
  exact False.elim (disjoint_left.mp (mem_filter.mp hb').2 hib hi)

private lemma childOff (A : Regular S p s g m C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) (e : Finset ι) (h : ι → ℝ) (i j : ι) :
    offMatrix (kept S e) (update p h) (trim g e) (m-1) i j =
      (keepMask e * padded S p s g m e h) i j := by
  rw [keepMask,Matrix.diagonal_mul,paddedEntry A sgn]
  by_cases hi : i ∈ e
  · rw [if_pos hi,zero_mul,offMatrix,lostNeighbour _ _ _ _ _ hi]
    simp [trim,hi]
  rw [if_neg hi,one_mul]
  by_cases hj : j ∈ e
  · rw [if_pos hj,offMatrix,neighbour_symm,lostNeighbour _ _ _ _ _ hj]
    simp [trim,hj]
  have hm : 0 < m := by linarith only [A.size]
  have hm1 : 0 < m-1 := by linarith only [A.size]
  simp only [offMatrix,trim,perturb,hi,hj,if_neg,not_false_eq_true,
    and_self,if_true,gaugeDelta,Matrix.of_apply]
  field_simp
  ring

/-- Exact determinant comparison. No asymptotic approximation is used.
The ambient matrix includes every removed coordinate as an identity block.
The scalar correction in gaugeDelta is defined at parent size m. -/
theorem Regular.detRatio (A : Regular S p s g m C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (bal : balance (kept S e) (update p h) (nextSlack s e h)) :
    gammaDet (kept S e) (update p h) (nextSlack s e h) (trim g e) (m-1) =
      gammaDet S p s g m * (1 + zMat S p s g m e h).det := by
  let F := padded S p s g m e h
  have right : F * keepMask e = F := by
    apply Matrix.ext
    intro i j
    rw [keepMask,Matrix.mul_diagonal]
    by_cases hj : j ∈ e
    · simp [F,paddedEntry A sgn,hj]
    · simp [hj]
  have child : shiftedMat (kept S e) (update p h) (nextSlack s e h) (trim g e) (m-1) =
      1 + keepMask e * F := by
    apply Matrix.ext
    intro i j
    rw [bal.matrixEntry,childOff A sgn,Matrix.add_apply]
  have parent : 1 + F = shiftedMat S p s g m * (1 + zMat S p s g m e h) := by
    unfold F padded
    rw [add_comm,sub_add_cancel]
  change (shiftedMat (kept S e) (update p h) (nextSlack s e h) (trim g e) (m-1)).det =
    (shiftedMat S p s g m).det * (1 + zMat S p s g m e h).det
  rw [child,Matrix.det_one_add_mul_comm,right,parent,Matrix.det_mul]

end QD
end
end PartRatio

-- Jacobi.lean
section PartJacobi
/-! Jacobi's log determinant derivative along a real affine line.
    Only the matrix at the differentiation point must be invertible. -/

namespace QD
open Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem detAtZero (Y : Matrix ι ι ℝ) :
    HasDerivAt (fun x : ℝ => Matrix.det (1 + x • Y)) (Matrix.trace Y) 0 := by
  let p := det (1 + (X : ℝ[X]) • Y.map C)
  have he (x : ℝ) : p.eval x = det (1 + x • Y) := by
    simp [p, eval_det, ← Matrix.smul_eq_mul_diagonal]
  have hp := p.hasDerivAt 0
  have hd : p.derivative.eval 0 = trace Y := Matrix.derivative_det_one_add_X_smul Y
  simpa only [he, hd] using hp

theorem jacobiAffine (A Z : Matrix ι ι ℝ) (t : ℝ) (h : IsUnit (A + t • Z)) :
    HasDerivAt (fun x : ℝ => Real.log (Matrix.det (A + x • Z)))
      (Matrix.trace ((A + t • Z)⁻¹ * Z)) t := by
  let M := A + t • Z
  let Y := M⁻¹ * Z
  have hu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp h
  have he (x : ℝ) : M.det * det (1 + (x-t) • Y) = det (A + x • Z) := by
    rw [← det_mul, mul_add, mul_one, Matrix.mul_smul, show M * Y = Z from
        Matrix.mul_nonsing_inv_cancel_left M Z hu, sub_smul]
    unfold M
    rw [add_assoc, add_comm (t • Z), sub_add_cancel]
  have h₀ := (detAtZero Y).comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  have hp : HasDerivAt (fun x : ℝ => det (A + x • Z)) (M.det * trace Y) t := by
    simpa only [Function.comp_apply, mul_one, he] using h₀.const_mul M.det
  have hlog := hp.log hu.ne_zero
  change HasDerivAt _ (M.det * trace Y / M.det) t at hlog
  rw [mul_div_cancel_left₀ _ hu.ne_zero] at hlog
  exact hlog

theorem jacobi (Z : Matrix ι ι ℝ) (t : ℝ) (h : IsUnit (1 + t • Z)) :
    HasDerivAt (fun x : ℝ => Real.log (Matrix.det (1 + x • Z)))
      (Matrix.trace ((1 + t • Z)⁻¹ * Z)) t :=
  jacobiAffine 1 Z t h

end QD
end PartJacobi

-- Resolvent.lean
section PartResolvent
/-!
Dimension-free derivative estimate for log det(I+tZ).
No diagonalization is required. The maximum absolute row sum controls
the inverse on the whole segment. Total entry mass supplies the trace bound.
-/

noncomputable section
namespace QD
open Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem resolvent_product (Z : Matrix ι ι ℝ) {r d : ℝ}
    (row : ∀ i, ∑ j, |Z i j| ≤ r) (hd : 0 ≤ d)
    (x : ι → ℝ) (hx : ∀ i, |x i| ≤ d) (i : ι) :
    |(Z *ᵥ x) i| ≤ r * d := by
  unfold mulVec dotProduct
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (row i) hd)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)

/-- Applied to d=0 this proves injectivity, and to d=1 the entry bound. -/
theorem resolvent_control (Z : Matrix ι ι ℝ) {r t d : ℝ} (hs : r ≤ 1/2)
    (row : ∀ i, ∑ j, |Z i j| ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (x : ι → ℝ) (hx : ∀ i, |((1 + t • Z) *ᵥ x) i| ≤ d) (i : ι) :
    |x i| ≤ 2*d := by
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun j => |x j|) ⟨i,mem_univ i⟩
  have hz := resolvent_product Z row (abs_nonneg (x k)) x (fun j => hk j (mem_univ j)) k
  have hb : |t * (Z *ᵥ x) k| ≤ (1/2) * |x k| := by
    rw [abs_mul, abs_of_nonneg ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans
      (hz.trans (mul_le_mul_of_nonneg_right hs (abs_nonneg _)))
  have he : x k = ((1 + t • Z) *ᵥ x) k + -(t * (Z *ᵥ x) k) := by
    rw [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have ha := abs_add_le (((1 + t • Z) *ᵥ x) k) (-(t * (Z *ᵥ x) k))
  rw [← he, abs_neg] at ha
  exact (hk i (mem_univ i)).trans (by linarith only [ha,hb,hx k])

theorem resolvent_unit (Z : Matrix ι ι ℝ) {r t : ℝ} (hs : r ≤ 1/2)
    (row : ∀ i, ∑ j, |Z i j| ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsUnit (1 + t • Z) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y he
  have hh : (1 + t • Z) *ᵥ (x-y) = 0 := by rw [mulVec_sub, he, sub_self]
  funext i
  have hi := resolvent_control Z hs row ht ht' (d:=0) (x-y) (by simp [hh]) i
  simpa [sub_eq_zero] using hi

theorem resolvent_entry (Z : Matrix ι ι ℝ) {r t : ℝ} (hs : r ≤ 1/2)
    (row : ∀ i, ∑ j, |Z i j| ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1) (i j : ι) :
    |(1 + t • Z)⁻¹ i j| ≤ 2 := by
  let A := 1 + t • Z
  have hA := (isUnit_iff_isUnit_det A).mp (resolvent_unit Z hs row ht ht')
  have hx (k : ι) : |(A *ᵥ (fun l => A⁻¹ l j)) k| ≤ 1 := by
    change |(A * A⁻¹) k j| ≤ 1
    rw [mul_nonsing_inv A hA, one_apply]
    split <;> norm_num
  simpa only [mul_one] using resolvent_control Z hs row ht ht' _ hx i

/-- Exact quadratic resolvent identity under the trace. -/
theorem resolvent_identity (Z : Matrix ι ι ℝ) (t : ℝ) (un : IsUnit (1 + t • Z)) :
    trace ((1 + t • Z)⁻¹ * Z) - trace Z + t * trace (Z * Z) =
      t^2 * trace (Z * (Z * (Z * (1 + t • Z)⁻¹))) := by
  let A := 1 + t • Z
  have inv : A⁻¹ * (1 + t • Z) = 1 :=
    nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp un)
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at inv
  have h₁ := congrArg (fun M : Matrix ι ι ℝ => M * Z) inv
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h₁
  have h₂ := congrArg (fun M : Matrix ι ι ℝ => M * Z) h₁
  rw [Matrix.add_mul, Matrix.smul_mul] at h₂
  have hs := congrArg Matrix.trace h₁
  have ht := congrArg Matrix.trace h₂
  rw [trace_add, trace_smul, smul_eq_mul] at hs ht
  have hcyc : trace (A⁻¹ * Z * Z * Z) = trace (Z * (Z * (Z * A⁻¹))) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hcyc] at ht
  change trace (A⁻¹ * Z) - trace Z + t * trace (Z * Z) =
      t^2 * trace (Z * (Z * (Z * A⁻¹)))
  linarith only [hs,congrArg (fun y : ℝ => t*y) ht]

omit [DecidableEq ι] in
private theorem resolvent_trace_product (Z W : Matrix ι ι ℝ) {L d : ℝ}
    (total : ∑ i, ∑ j, |Z i j| ≤ L) (hd : 0 ≤ d)
    (bound : ∀ i j, |W i j| ≤ d) :
    |trace (Z * W)| ≤ L*d := by
  unfold Matrix.trace
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right total hd)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bound j i) (abs_nonneg _)

theorem resolvent (Z : Matrix ι ι ℝ) {r L t : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1/2)
    (row : ∀ i, ∑ j, |Z i j| ≤ r) (total : ∑ i, ∑ j, |Z i j| ≤ L)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsUnit (1 + t • Z) ∧
      |trace ((1 + t • Z)⁻¹ * Z) - trace Z + t * trace (Z * Z)| ≤ 2*L*r^2 := by
  have un := resolvent_unit Z hs row ht ht'
  refine ⟨un, ?_⟩
  let A := 1 + t • Z
  have h₁ (i j : ι) : |(Z * A⁻¹) i j| ≤ r * 2 :=
    resolvent_product Z row (by norm_num : (0:ℝ) ≤ 2) (fun k => A⁻¹ k j)
      (fun k => resolvent_entry Z hs row ht ht' k j) i
  have h₂ (i j : ι) : |(Z * (Z * A⁻¹)) i j| ≤ r * (r*2) :=
    resolvent_product Z row (by positivity : 0 ≤ r*2) (fun k => (Z * A⁻¹) k j)
      (fun k => h₁ k j) i
  have h₃ := resolvent_trace_product Z _ total (by positivity : 0 ≤ r * (r*2)) h₂
  rw [resolvent_identity Z t un, abs_mul, abs_sq]
  have ht2 : t^2 ≤ 1 := by nlinarith
  exact (mul_le_of_le_one_left (abs_nonneg _) ht2).trans
    (h₃.trans_eq (by ring))
end QD
end
end PartResolvent

-- LogDet.lean
section PartLogDet
/-! Quadratic log determinant expansion without a factor for the ambient dimension. -/
noncomputable section
namespace QD
open Matrix Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem logDetError (Z : Matrix ι ι ℝ) {r L : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1/2)
    (row : ∀ i, ∑ j, |Z i j| ≤ r) (total : ∑ i, ∑ j, |Z i j| ≤ L) :
    (1+Z).det ≠ 0 ∧
    |Real.log (1+Z).det - trace Z + trace (Z*Z)/2| ≤ 2*L*r^2 := by
  have H {t : ℝ} := resolvent Z (t:=t) hr hs row total
  have hu : IsUnit (1 + Z) := by
    simpa using (H (t:=1) zero_le_one le_rfl).1
  refine ⟨((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero,?_⟩
  let f (t : ℝ) := Real.log (1+t • Z).det - t*trace Z + t^2/2*trace (Z*Z)
  let d (t : ℝ) := trace ((1+t • Z)⁻¹*Z) - trace Z + t*trace (Z*Z)
  have diff (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (d t) t := by
    have I := hasDerivAt_id' t
    have J := jacobi Z t (H ht.1 ht.2).1
    have D := (J.sub (I.mul_const (trace Z))).add
      (((I.pow 2).div_const 2).mul_const (trace (Z*Z)))
    convert! D using 1
    unfold d
    push_cast
    ring
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope f d (show (0:ℝ)<1 by norm_num)
    (fun x hx => (diff x hx).continuousAt.continuousWithinAt)
    (fun x hx => diff x (Set.Ioo_subset_Icc_self hx))
  have b : |d t| ≤ 2*L*r^2 := (H ht.1.le ht.2.le).2
  rw [h] at b
  simp [f] at b
  convert b using 2
  ring
end QD
end
end PartLogDet

-- PerturbLead.lean
section PartPerturbLead
/-! Quadratic perturbation trace. Distinct cells cannot contribute to the
same off-diagonal entry. Pivot, single hit and survivor counts are exact. -/
noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h w : ι → ℝ} {m ρ r D : ℝ}

private def deltaCell (p : Finset ι → ℝ) (e : Finset ι) (h : ι → ℝ) (b : Finset ι) :=
  (if Disjoint b e then update p h b else 0) - p b

private def piece (p : Finset ι → ℝ) (e : Finset ι) (h : ι → ℝ)
    (b : Finset ι) (i j : ι) :=
  if i ∈ b \ e then
    (if j ∈ (b \ e).erase i then deltaCell p e h b else 0)
  else 0

private lemma piece_sum (S : Board ι) (p : Finset ι → ℝ) (e : Finset ι) (h : ι → ℝ)
    (i j : ι) : perturb S p e h i j = ∑ b ∈ S, piece p e h b i j := by
  by_cases live : i ∉ e ∧ j ∉ e
  · rw [perturb, if_pos live, neighbour, neighbour, star, star, kept,
      sum_filter, sum_filter, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    simp only [piece, mem_sdiff, live.1, live.2, not_false_eq_true, and_true, mem_erase, deltaCell]
    split_ifs <;> first | rfl | ring
  · rw [perturb, if_neg live]
    symm
    refine sum_eq_zero fun b _ => ?_
    unfold piece
    split
    · rename_i h₁
      rw [if_neg]
      intro h₂
      exact live ⟨(mem_sdiff.mp h₁).2, (mem_sdiff.mp (mem_erase.mp h₂).2).2⟩
    · rfl

private lemma piece_sq (lin : LinearBoard S) (p : Finset ι → ℝ) (e : Finset ι)
    (h : ι → ℝ) (i j : ι) :
    (perturb S p e h i j)^2 = ∑ b ∈ S, (piece p e h b i j)^2 := by
  rw [piece_sum]
  by_cases H : ∃ b ∈ S, piece p e h b i j ≠ 0
  · obtain ⟨b,hb,hb'⟩ := H
    have mem (a : Finset ι) (ha : piece p e h a i j ≠ 0) : i ∈ a ∧ j ∈ a ∧ j ≠ i := by
      unfold piece at ha
      split at ha
      · rename_i h₁
        split at ha
        · rename_i h₂
          exact ⟨(mem_sdiff.mp h₁).1, (mem_sdiff.mp (mem_erase.mp h₂).2).1,
            (mem_erase.mp h₂).1⟩
        · contradiction
      · contradiction
    have zero (a : Finset ι) (ha : a ∈ S) (hne : a ≠ b) : piece p e h a i j = 0 := by
      by_contra hn
      obtain ⟨hai,haj,hji⟩ := mem a hn
      obtain ⟨hbi,hbj,_⟩ := mem b hb'
      exact hji (card_le_one.mp (lin.2 a ha b hb hne) j (mem_inter.mpr ⟨haj,hbj⟩)
        i (mem_inter.mpr ⟨hai,hbi⟩))
    rw [sum_eq_single_of_mem b hb zero]
    symm
    exact sum_eq_single_of_mem b hb fun a ha hne => by rw [zero a ha hne]; norm_num
  · push Not at H
    rw [sum_eq_zero H, sum_eq_zero (fun b hb => by rw [H b hb]; norm_num)]
    norm_num

variable [Fintype ι]

private lemma piece_total (p : Finset ι → ℝ) (e : Finset ι) (h : ι → ℝ) (b : Finset ι) :
    ∑ i, ∑ j, (piece p e h b i j)^2 =
      ((b \ e).card : ℝ) * (((b \ e).card - 1 : ℕ) : ℝ) * (deltaCell p e h b)^2 := by
  have H (i : ι) : ∑ j, (piece p e h b i j)^2 =
      if i ∈ b \ e then (((b \ e).card - 1 : ℕ) : ℝ) * (deltaCell p e h b)^2 else 0 := by
    by_cases hi : i ∈ b \ e
    · simp only [piece, if_pos hi, ite_pow, zero_pow (by decide : 2 ≠ 0),
        sum_ite_mem, univ_inter, sum_const, card_erase_of_mem hi, nsmul_eq_mul]
    · simp [piece,hi]
  simp only [H, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_assoc]

theorem perturb_exact (lin : LinearBoard S) (he : e ∈ S)
    (p : Finset ι → ℝ) (h : ι → ℝ) :
    (∑ i, ∑ j, (perturb S p e h i j)^2)
      - (∑ b ∈ S, 6*(p b)^2 * ((b ∩ e).card : ℝ)) =
    (∑ b ∈ kept S e, 12*(update p h b - p b)^2) - 24*(p e)^2 := by
  have heq : (∑ i, ∑ j, (perturb S p e h i j)^2) =
      ∑ b ∈ S, ∑ i, ∑ j, (piece p e h b i j)^2 := by
    simp_rw [piece_sq lin]
    rw [sum_comm (s:=S) (t:=univ)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [heq, ← sum_sub_distrib, kept, sum_filter,
    show 24*(p e)^2 = ∑ b ∈ S, if b=e then 24*(p e)^2 else 0 by rw [sum_ite_eq', if_pos he],
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro b hb
  rw [piece_total]
  have hc := card_sdiff_add_card_inter b e
  rw [lin.1 b hb] at hc
  by_cases hbe : b = e
  · subst b
    have nd : ¬ Disjoint e e := by
      intro hd
      have hh := disjoint_iff_inter_eq_empty.mp hd
      rw [inter_self] at hh
      have h₄ := lin.1 e he
      simp [hh] at h₄
    rw [if_neg nd]
    simp [lin.1 e he]
    ring
  · rw [if_neg hbe]
    by_cases hd : Disjoint b e
    · have h₀ : (b ∩ e).card = 0 := by rw [disjoint_iff_inter_eq_empty.mp hd, card_empty]
      rw [show (b \ e).card = 4 by omega, h₀, if_pos hd, deltaCell, if_pos hd]
      norm_num
    · have h₁ := meet_one lin he hb hbe hd
      rw [show (b \ e).card = 3 by omega, h₁, if_neg hd, deltaCell, if_neg hd]
      norm_num

theorem perturb_lead (A : Parent S p s g m ρ) (he : e ∈ S)
    (H : Step S p s g e m r D h w) (small : r ≤ 1/8) :
    |(∑ i, ∑ j, (perturb S p e h i j)^2)
      - (∑ b ∈ S, 6*(p b)^2 * ((b ∩ e).card : ℝ))|
      ≤ 768*m*ρ*r^2 + 24*ρ^2 := by
  rw [perturb_exact A.lin he, sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · have h₀ : ∑ b ∈ kept S e, p b ≤ m := by
      rw [← A.total]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun b hb _ => (A.weights b hb).1)
    have hρ := (A.weights e he).1.trans (A.weights e he).2
    have hu : ∑ b ∈ kept S e, 12*(update p h b - p b)^2 ≤
        ∑ b ∈ kept S e, p b * (768 * ρ * r^2) := by
      refine sum_le_sum fun b hb => ?_
      have hb' := (mem_filter.mp hb).1
      obtain ⟨hp0,hpρ⟩ := A.weights b hb'
      have ht := bound_along (A.lin.1 _ hb') H.small
      have h₁ := abs_exp_sub_one_le (show |along h b| ≤ 1 by linarith)
      have hd : |update p h b - p b| ≤ p b * (8*r) := by
        rw [update, ← mul_sub_one, abs_mul, abs_of_nonneg hp0]
        exact mul_le_mul_of_nonneg_left (by linarith) hp0
      have hq := sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2
      have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpρ hp0) (sq_nonneg r)
      linarith only [hq,hp]
    rw [← sum_mul] at hu
    rw [abs_of_nonneg (sum_nonneg fun b _ => by positivity)]
    apply hu.trans
    linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ 768 * ρ * r^2 by positivity)]
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (A.weights e he).1 (A.weights e he).2 2) (by norm_num)
end QD
end
end PartPerturbLead

-- TraceReplace.lean
section PartTraceReplace
/-! Quadratic trace after multiplying the perturbation by I + W.
This is the replacement estimate of C2, §D, conditional on the entry
bound for W. The identity matrix is absorbed into the first summand. -/
noncomputable section
namespace QD
open Finset
variable {ι : Type} [Fintype ι]

def corrected (A W : ι → ι → ℝ) (i j : ι) :=
  A i j + ∑ k, W i k * A k j

theorem trace_replace (A W : ι → ι → ℝ) {v L ℓ : ℝ} (hv : 0 ≤ v) (hℓ : 0 ≤ ℓ)
    (sym : ∀ i j, A i j = A j i)
    (small : ∀ i j, |W i j| ≤ v)
    (row : ∀ i, ∑ j, |A i j| ≤ ℓ)
    (total : ∑ i, ∑ j, |A i j| ≤ L) :
    |(∑ i, ∑ j, corrected A W i j * corrected A W j i) -
      (∑ i, ∑ j, (A i j)^2)| ≤ 2*v*L*ℓ + v^2*L^2 := by
  let R (i : ι) := ∑ j, |A i j|
  let B (i j : ι) := ∑ k, W i k * A k j
  have hn (i) : 0 ≤ R i := sum_nonneg (fun _ _ => abs_nonneg _)
  have he (i j : ι) : |B i j| ≤ v * R j := by
    unfold B R
    apply (abs_sum_le_sum_abs _ _).trans
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [abs_mul, sym k j]
    exact mul_le_mul_of_nonneg_right (small i k) (abs_nonneg _)
  have h₁ (i j : ι) : |B i j| ≤ v*ℓ :=
    (he i j).trans (mul_le_mul_of_nonneg_left (row j) hv)
  have h₂ (i j : ι) :
      |corrected A W i j * corrected A W j i - (A i j)^2| ≤
        (2*v*ℓ)*|A i j| + v^2*R i*R j := by
    have hid : corrected A W i j * corrected A W j i - (A i j)^2 =
        (B i j + B j i) * A i j + B i j * B j i := by
      change (A i j + B i j) * (A j i + B j i) - (A i j)^2 = _
      rw [sym j i]
      ring
    rw [hid]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) ?_
    · apply (abs_add_le _ _).trans
      linarith only [h₁ i j,h₁ j i]
    · apply (mul_le_mul (he i j) (he j i) (abs_nonneg _) (mul_nonneg hv (hn j))).trans
      exact le_of_eq (by ring)
  have ht : ∑ i, R i ≤ L := total
  have hs : ∑ i, ∑ j, ((2*v*ℓ)*|A i j| + v^2*R i*R j) =
       (2*v*ℓ)*(∑ i, R i) + v^2*(∑ i, R i)^2 := by
    rw [sq (∑ i, R i), ← mul_assoc (v^2), mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have h : v^2 * R i * ∑ j, R j = (v^2 * ∑ j, R j) * R i := by ring
    exact congrArg (fun y => (2*v*ℓ)*R i + y) h
  have hR : 0 ≤ ∑ i, R i := sum_nonneg fun i _ => hn i
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (show (∑ i, ∑ j, ((2*v*ℓ)*|A i j| + v^2*R i*R j))
      ≤ 2*v*L*ℓ + v^2*L^2 from ?_)
  · refine sum_le_sum fun i _ => ?_
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h₂ i j)
  · rw [hs]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*v*ℓ)).trans_eq (by ring))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR ht 2) (sq_nonneg v))
variable [DecidableEq ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h w : ι → ℝ} {m ρ r D v : ℝ}

/-- The complete quadratic trace estimate under an entrywise inverse bound. -/
theorem corrected_lead (A : Parent S p s g m ρ) (he : e ∈ S)
    (H : Step S p s g e m r D h w) (small : r ≤ 1/8)
    (W : ι → ι → ℝ) (hv : 0 ≤ v) (hw : ∀ i j, |W i j| ≤ v) :
    |(∑ i, ∑ j, corrected (perturb S p e h) W i j * corrected (perturb S p e h) W j i)
      - (∑ b ∈ S, 6*(p b)^2 * ((b ∩ e).card : ℝ))|
      ≤ (2*v*(48+96*m*r)*(12*ρ+24*r) + v^2*(48+96*m*r)^2)
        + (768*m*ρ*r^2 + 24*ρ^2) := by
  obtain ⟨row, tot, _⟩ := perturb_bounds A he H small
  obtain ⟨i₀,_⟩ := card_pos.mp (show 0 < e.card by rw [A.lin.1 _ he]; decide)
  have hl := (show 0 ≤ ∑ j, |perturb S p e h i₀ j| from
    sum_nonneg (fun _ _ => abs_nonneg _)).trans (row i₀)
  exact (abs_sub_le _ _ _).trans (add_le_add
    (trace_replace _ W hv hl (perturb_symm S p e h) hw row tot) (perturb_lead A he H small))
end QD
end
end PartTraceReplace

-- TraceLinear.lean
section PartTraceLinear
/-!
Linear trace in the child Hessian expansion, C2 §D. Removing the pivot
coordinates from the parent block adds two identical sums by symmetry.
The double-counted corner consists exactly of the pivot's off-diagonal pairs.
-/

noncomputable section
namespace QD
open Finset Real Matrix
variable {ι : Type} [DecidableEq ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h : ι → ℝ} {m ρ r D v : ℝ}

def crossSum (H : Matrix ι ι ℝ) (b : Finset ι) :=
  ∑ i ∈ b, ∑ j ∈ b.erase i, H i j

theorem crossSum_bound {H : Matrix ι ι ℝ} {b : Finset ι} (hb : b.card = 4)
    (entry : ∀ i j, |H i j - (1:Matrix ι ι ℝ) i j| ≤ v) :
    |crossSum H b| ≤ 12*v := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_card_nsmul _ _ (3*v) ?_)
  · rw [hb, nsmul_eq_mul, Nat.cast_ofNat]; linarith
  · intro i hi
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (sum_le_card_nsmul _ _ v ?_)
    · rw [card_erase_of_mem hi, hb, nsmul_eq_mul]
      norm_num
    · intro j hj
      simpa only [one_apply, if_neg (mem_erase.mp hj).1.symm, sub_zero] using entry i j

private lemma kept_neighbour_zero (S : Board ι) (e : Finset ι)
    (u : Finset ι → ℝ) (i j : ι) (hi : i ∈ e) : neighbour (kept S e) u i j = 0 := by
  apply sum_eq_zero
  intro b hb
  obtain ⟨hb',hib⟩ := mem_filter.mp hb
  exact False.elim (disjoint_left.mp (mem_filter.mp hb').2 hib hi)

private lemma corner_neighbour (lin : LinearBoard S) (he : e ∈ S)
    (p : Finset ι → ℝ) (i j : ι) (hi : i ∈ e) (hj : j ∈ e) :
    neighbour S p i j = if j ∈ e.erase i then p e else 0 := by
  apply sum_eq_single_of_mem e (mem_filter.mpr ⟨he,hi⟩)
  intro b hb hne
  apply if_neg
  intro hj'
  obtain ⟨hb',hib⟩ := mem_filter.mp hb
  obtain ⟨hji,hjb⟩ := mem_erase.mp hj'
  exact hji (card_le_one.mp (lin.2 b hb' e he hne)
    j (mem_inter.mpr ⟨hjb,hj⟩) i (mem_inter.mpr ⟨hib,hi⟩))

variable [Fintype ι]

theorem neighbour_pairing (S : Board ι) (p : Finset ι → ℝ) (H : Matrix ι ι ℝ) :
    ∑ i, ∑ j, neighbour S p i j * H i j = ∑ b ∈ S, p b * crossSum H b := by
  have he (i : ι) : ∑ j, neighbour S p i j * H i j =
      ∑ b ∈ S, if i ∈ b then p b * ∑ j ∈ b.erase i, H i j else 0 := by
    rw [← sum_filter]
    exact neighbourEval S p i (H i)
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_ite_mem, univ_inter, crossSum, mul_sum]

omit [Fintype ι] in
private lemma corner_pairing (lin : LinearBoard S) (he : e ∈ S)
    (p : Finset ι → ℝ) (H : Matrix ι ι ℝ) :
    ∑ i ∈ e, ∑ j ∈ e, neighbour S p i j * H i j = p e * crossSum H e := by
  rw [crossSum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [mul_sum]
  calc
    _ = ∑ j ∈ e, if j ∈ e.erase i then p e * H i j else 0 := by
      refine sum_congr rfl fun j hj => ?_
      rw [corner_neighbour lin he p i j hi hj, ite_mul, zero_mul]
    _ = _ := by rw [sum_ite_mem, inter_eq_right.mpr (erase_subset _ _)]

/-- Exact correction for padding the child matrix by zero at removed labels. -/
theorem trace_mask (lin : LinearBoard S) (he : e ∈ S) (p : Finset ι → ℝ)
    (h : ι → ℝ) (H : Matrix ι ι ℝ) (sym : H.transpose = H) :
    trace (H * Matrix.of (perturb S p e h)) =
      (∑ b ∈ kept S e, update p h b * crossSum H b)
      - (∑ b ∈ S, p b * crossSum H b)
      + 2*(∑ i ∈ e, ∑ j, neighbour S p i j * H i j)
      - p e * crossSum H e := by
  let f (i j : ι) := neighbour S p i j * H i j
  let f' (i j : ι) := neighbour (kept S e) (update p h) i j * H i j
  have fs (i j : ι) : f i j = f j i := by
    have hs : H i j = H j i := congrArg (fun M : Matrix ι ι ℝ => M j i) sym
    unfold f
    rw [neighbour_symm S p i j, hs]
  have h₁ : ∑ i, ∑ j, (if i ∈ e then f i j else 0) = ∑ i ∈ e, ∑ j, f i j := by
    rw [sum_comm]
    simp only [sum_ite_mem, univ_inter]
    rw [sum_comm]
  have h₂ : ∑ i, ∑ j, (if j ∈ e then f i j else 0) = ∑ i ∈ e, ∑ j, f i j := by
    rw [← h₁, sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [fs i j]
  have h₃ : ∑ i, ∑ j, (if i ∈ e then (if j ∈ e then f i j else 0) else 0) =
      ∑ i ∈ e, ∑ j ∈ e, f i j := by
    rw [sum_comm]
    simp only [sum_ite_mem, univ_inter]
    rw [sum_comm]
    simp only [sum_ite_mem, univ_inter]
  have pt (i j : ι) :
      H i j * (Matrix.of (perturb S p e h)) j i =
        f' i j - f i j +
        (if i ∈ e then f i j else 0) + (if j ∈ e then f i j else 0) -
        (if i ∈ e then (if j ∈ e then f i j else 0) else 0) := by
    rw [Matrix.of_apply, perturb_symm S p e h j i]
    unfold perturb f f'
    by_cases hi : i ∈ e
    · by_cases hj : j ∈ e <;> simp [hi,hj,kept_neighbour_zero _ _ _ i j hi]
    · by_cases hj : j ∈ e
      · have hk := (neighbour_symm (kept S e) (update p h) i j).trans
          (kept_neighbour_zero S e _ j i hj)
        simp [hi,hj,hk]
      · simp [hi,hj]
        ring
  have ht : trace (H * Matrix.of (perturb S p e h)) =
      ∑ i, ∑ j, H i j * (Matrix.of (perturb S p e h)) j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [ht]
  simp only [pt, sum_sub_distrib, sum_add_distrib, h₁, h₂, h₃]
  unfold f f'
  rw [neighbour_pairing, neighbour_pairing, corner_pairing lin he]
  ring

omit [Fintype ι] in
private lemma weighted_hits (lin : LinearBoard S) (he : e ∈ S)
    (u : Finset ι → ℝ) :
    ∑ b ∈ S, u b * ((b ∩ e).card : ℝ) = (∑ b ∈ lost S e, u b) + 3 * u e := by
  rw [lost, sum_filter,
    show 3 * u e = ∑ b ∈ S, if b=e then 3 * u e else 0 by rw [sum_ite_eq', if_pos he],
    ← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  by_cases hit : ¬ Disjoint b e
  · rw [if_pos hit]
    by_cases hbe : b = e
    · subst b
      rw [inter_self, lin.1 e he, if_pos rfl, Nat.cast_ofNat]
      ring
    · rw [meet_one lin he hb hbe hit, if_neg hbe, Nat.cast_one, mul_one, add_zero]
  · have hd := not_not.mp hit
    have hne : b ≠ e := by
      intro hbe
      subst b
      have hh := disjoint_iff_inter_eq_empty.mp hd
      rw [inter_self] at hh
      have h₄ := lin.1 e he
      simp [hh] at h₄
    rw [if_neg hit, if_neg hne, disjoint_iff_inter_eq_empty.mp hd, card_empty, Nat.cast_zero]
    ring

/-- Linear trace residual with the exact pivot correction. -/
theorem trace_linear_exact (lin : LinearBoard S) (he : e ∈ S)
    (p : Finset ι → ℝ) (h : ι → ℝ) (W : Finset ι → ι → ℝ)
    (H : Matrix ι ι ℝ) (sym : H.transpose = H) :
    trace (H * Matrix.of (perturb S p e h)) -
      (2*(∑ i ∈ e, ∑ j, neighbour S p i j * H i j)
       - ∑ b ∈ S, p b * crossSum H b * responseCoeff W b e) =
      (∑ b ∈ kept S e, p b * crossSum H b *
        (exp (along h b) - 1 - along (W e) b)) -
      (∑ b ∈ lost S e, p b * crossSum H b * along (W e) b) +
      2 * p e * crossSum H e := by
  have split (u : Finset ι → ℝ) :
      ∑ b ∈ S, u b = (∑ b ∈ kept S e, u b) + ∑ b ∈ lost S e, u b :=
    (sum_filter_add_sum_filter_not S (fun b => Disjoint b e) u).symm
  have hk : ∑ b ∈ kept S e, p b * crossSum H b *
        (exp (along h b) - 1 - along (W e) b) =
       (∑ b ∈ kept S e, update p h b * crossSum H b)
       - (∑ b ∈ kept S e, p b * crossSum H b) -
         ∑ b ∈ kept S e, p b * crossSum H b * along (W e) b := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    unfold update
    ring
  have ha : ∑ b ∈ S, p b * crossSum H b * responseCoeff W b e =
      (∑ b ∈ lost S e, p b * crossSum H b) + 3 * (p e * crossSum H e) -
       ∑ b ∈ S, p b * crossSum H b * along (W e) b := by
    simp only [responseCoeff, mul_sub, sum_sub_distrib]
    exact congrArg (fun y : ℝ => y - ∑ b ∈ S, p b * crossSum H b * along (W e) b)
      (weighted_hits lin he (fun b => p b * crossSum H b))
  rw [trace_mask lin he p h H sym, ha, hk,
    split (fun b => p b * crossSum H b),
    split (fun b => p b * crossSum H b * along (W e) b)]
  ring

theorem trace_linear (A : Parent S p s g m ρ) (he : e ∈ S)
    (W : Finset ι → ι → ℝ) (step : Step S p s g e m r D h (W e)) (small : r ≤ 1/8)
    (H : Matrix ι ι ℝ) (sym : H.transpose = H) {v : ℝ} (hv : 0 ≤ v)
    (entry : ∀ i j, |H i j - (1:Matrix ι ι ℝ) i j| ≤ v) :
    |trace (H * Matrix.of (perturb S p e h)) -
      (2*(∑ i ∈ e, ∑ j, neighbour S p i j * H i j)
       - ∑ b ∈ S, p b * crossSum H b * responseCoeff W b e)|
      ≤ 12*v*(m*(16*r^2 + 4*D) + 16*r + 2*ρ) := by
  obtain ⟨i₀,_⟩ := card_pos.mp (show 0 < e.card by rw [A.lin.1 _ he]; decide)
  have hr := (abs_nonneg _).trans (step.small i₀)
  have hD := (abs_nonneg _).trans (step.error i₀)
  have rem (b : Finset ι) (hb : b ∈ S) :
      |exp (along h b) - 1 - along (W e) b| ≤ 16*r^2 + 4*D := by
    have hu := bound_along (A.lin.1 b hb) step.small
    have hu' := sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2
    have ht := abs_exp_sub_one_sub_id_le (show |along h b| ≤ 1 by linarith)
    have hw : |along h b - along (W e) b| ≤ 4*D := by
      simpa only [along, sum_sub_distrib] using
        bound_along (x:=fun i => h i - W e i) (A.lin.1 b hb) step.error
    apply (abs_sub_le _ (along h b) _).trans
    linarith only [hu',ht,hw]
  have pay {T : Board ι} (sub : T ⊆ S) {f : Finset ι → ℝ} {a M : ℝ}
      (bound : ∀ b ∈ S, |f b| ≤ a) (ha : 0 ≤ a) (mass : ∑ b ∈ T, p b ≤ M) :
      |∑ b ∈ T, p b * crossSum H b * f b| ≤ 12*v*(M*a) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ b ∈ T, p b * (12*v*a) := by
        refine sum_le_sum fun b hb => ?_
        have h₀ := (A.weights b (sub hb)).1
        rw [mul_assoc, abs_mul, abs_of_nonneg h₀, abs_mul]
        apply mul_le_mul_of_nonneg_left _ h₀
        exact mul_le_mul (crossSum_bound (A.lin.1 _ (sub hb)) entry)
          (bound b (sub hb)) (abs_nonneg _) (by positivity)
      _ ≤ M * (12*v*a) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right mass (by positivity)
      _ = _ := by ring
  have keptmass : ∑ b ∈ kept S e, p b ≤ m := by
    rw [← A.total]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun b hb _ => (A.weights b hb).1)
  have keep := pay (T:=kept S e) (filter_subset _ _)
    (f:=fun b => exp (along h b) - 1 - along (W e) b) rem (by positivity) keptmass
  have hit := pay (T:=lost S e) (filter_subset _ _) (f:=along (W e)) (a:=4*r)
    (fun b hb => bound_along (A.lin.1 b hb) step.linear) (by positivity) (A.loss he)
  have pivot : |2 * p e * crossSum H e| ≤ 12*v*(2*ρ) := by
    obtain ⟨hp0,hp⟩ := A.weights e he
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*p e)]
    have he' := mul_le_mul_of_nonneg_left (crossSum_bound (A.lin.1 e he) entry)
      (show 0 ≤ 2*p e by positivity)
    linarith only [he',mul_le_mul_of_nonneg_right hp hv]
  rw [trace_linear_exact A.lin he p h W H sym, sub_eq_add_neg]
  apply (abs_add_three _ _ _).trans
  rw [abs_neg]
  linarith only [keep,hit,pivot]
end QD
end
end PartTraceLinear

-- Work.lean
section PartWork
/-! Exact identities converting the two traces to the centered edge observable. -/
noncomputable section
namespace QD
open Finset Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g w : ι → ℝ} {m C γ : ℝ}

theorem Regular.work (A : Regular S p s g m C γ) (he : e ∈ S)
    (hw : shifted S p s g m w = source S p e) :
    workTerm S p e w = 12*p e + (∑ i ∈ e, ((shiftedMat S p s g m)⁻¹-1) i i)
      + crossSum (shiftedMat S p s g m)⁻¹ e := by
  let D := shiftedMat S p s g m
  have du : IsUnit D.det := isUnit_iff_ne_zero.mpr A.det_ne
  have dc : D *ᵥ chi e = source S p e + chi e := by
    rw [show D = shiftedMat S p s g m from rfl, shiftedMat_mulVec]
    exact A.toParent.chi_shift he
  have dw : D *ᵥ w = source S p e := by rw [show D = shiftedMat S p s g m from rfl, shiftedMat_mulVec,hw]
  have hw' : chi e - w = D⁻¹ *ᵥ chi e := by
    have hu : D *ᵥ (chi e-w) = chi e := by rw [mulVec_sub,dc,dw,add_sub_cancel_left]
    have hn := congrArg (D⁻¹.mulVec) hu
    rwa [mulVec_mulVec,nonsing_inv_mul _ du,one_mulVec] at hn
  have lhs : workTerm S p e w + chi e ⬝ᵥ w = chi e ⬝ᵥ source S p e := by
    have sh : Dᵀ = D := shiftedMat_symm A.toParent
    have u := dotProduct_mulVec (chi e) D w
    rw [dw,← mulVec_transpose,sh,dc,add_dotProduct] at u
    exact u.symm
  have a : chi e ⬝ᵥ source S p e = 12*p e := by
    have q : chi e ⬝ᵥ source S p e = ∑ i ∈ e, source S p e i := by
      simp [dotProduct,chi,ite_mul]
    rw [q,sum_congr rfl (fun i (hi : i ∈ e) => show source S p e i = 3*p e by
      rw [source,if_pos hi]),sum_const,nsmul_eq_mul,A.lin.1 _ he]
    push_cast
    ring
  have q (i) (hi : i ∈ e) : -w i = (D⁻¹-1) i i + ∑ j ∈ e.erase i, D⁻¹ i j := by
    have t := congrFun hw' i
    simp [Matrix.mulVec,dotProduct,chi,hi,mul_ite] at t
    rw [← add_sum_erase e _ hi] at t
    simp only [Matrix.sub_apply,Matrix.one_apply_eq]
    linarith only [t]
  have b : -(chi e ⬝ᵥ w) = (∑ i ∈ e, (D⁻¹-1) i i) + crossSum D⁻¹ e := by
    have u := sum_congr (s₁:=e) rfl q
    rw [sum_neg_distrib,sum_add_distrib] at u
    simpa [dotProduct,chi,ite_mul,crossSum] using u
  change _ = 12*p e + (∑ i ∈ e,(D⁻¹-1) i i) + crossSum D⁻¹ e
  linarith only [a,b,lhs]

theorem Regular.beta (A : Regular S p s g m C γ) (he : e ∈ S)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1) (hg : (shiftedMat S p s g m).mulVec g = g) :
    (∑ i ∈ e, ∑ j, neighbour S p i j * (shiftedMat S p s g m)⁻¹ i j) =
       -(∑ i ∈ e, ((shiftedMat S p s g m)⁻¹-1) i i) - 1/m := by
  let D := shiftedMat S p s g m
  have du : IsUnit D.det := isUnit_iff_ne_zero.mpr A.det_ne
  have hg' : D⁻¹ *ᵥ g = g := by
    have u := congrArg (D⁻¹).mulVec (show D *ᵥ g = g from hg)
    rw [mulVec_mulVec,nonsing_inv_mul _ du,one_mulVec] at u
    exact u.symm
  have hi (i : ι) : (∑ j, neighbour S p i j * D⁻¹ i j) =
      -(D⁻¹-1) i i - |g i| * (1/(2*m)) := by
    have t : ∑ j, D i j * D⁻¹ i j = 1 := by
      have sym : (D⁻¹)ᵀ = D⁻¹ := A.inverseSymm
      change (D * (D⁻¹)ᵀ) i i = 1
      rw [sym,mul_nonsing_inv _ du,Matrix.one_apply_eq]
    have u (j) : D i j * D⁻¹ i j = (1:Matrix ι ι ℝ) i j * D⁻¹ i j +
        neighbour S p i j * D⁻¹ i j + (D⁻¹ i j*g j) * (g i/(2*m)) := by
      rw [show D i j = _ from shiftedMat_entry A.toParent i j,offMatrix]
      ring
    simp only [u,sum_add_distrib,← sum_mul] at t
    have diag : ∑ j, (1:Matrix ι ι ℝ) i j * D⁻¹ i j = D⁻¹ i i := by
      change ((1:Matrix ι ι ℝ) * (D⁻¹)ᵀ) i i = _
      rw [one_mul,Matrix.transpose_apply]
    have gg : g i * (g i/(2*m)) = |g i| * (1/(2*m)) := by
      have eq : g i ^ 2 = |g i| := by
        rcases sgn i with a | a
        · simp [a]
        · rw [← sq_abs,a,one_pow]
      rw [← mul_div_assoc,← sq,eq,← mul_div_assoc,mul_one]
    rw [diag,show ∑ j, D⁻¹ i j * g j = g i from congrFun hg' i,gg] at t
    simp only [Matrix.sub_apply,Matrix.one_apply_eq]
    linarith only [t]
  change (∑ i ∈ e, ∑ j, neighbour S p i j * D⁻¹ i j) = _
  simp only [hi,sum_sub_distrib,sum_neg_distrib,← sum_mul]
  rw [show ∑ i ∈ e, |g i| = 2 from A.axesCount _ he]
  unfold D
  ring
end QD
end
end PartWork

-- Expand.lean
section PartExpand
/-! Scale the trace and logarithm estimates before combining them.
The threshold and constants depend only on C and K. -/
noncomputable section
namespace QD
open Matrix Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h w : ι → ℝ} {m C γ K : ℝ} {N : ℕ}

def rowX (C K : ℝ) := K*(12*C+24*(8*K*C))
def massX (C K : ℝ) := K*(48+96*(8*K*C))
def rowZ (C K : ℝ) := rowX C K + 4*(K*2*C)+2
def massZ (C K : ℝ) := massX C K + 4*(K+1)+4
def cutErr (C K : ℝ) := 8*rowX C K*(K*2*C) + 16*(K*2*C)^2 + (2*(massX C K+4*(K+1))+4)
def quadErr (C K : ℝ) :=
  (2*(K*2*C)*(48+96*(8*K*C))*(12*C+24*(8*K*C)) + (K*2*C)^2*(48+96*(8*K*C))^2)
  + (768*C*(8*K*C)^2 + 24*C^2)
def detErr (C K : ℝ) := 2*massZ C K*(rowZ C K)^2 + (cutErr C K+quadErr C K)/2
def big (C K : ℝ) := max (threshold C K) (2*rowZ C K)
def hitSum (S : Board ι) (p : Finset ι → ℝ) (e : Finset ι) :=
  ∑ b ∈ S, 6*(p b)^2 * ((b ∩ e).card : ℝ)

lemma corrected_trace (P W : ι → ι → ℝ) (H : Matrix ι ι ℝ)
    (hw : ∀ i j, W i j = (H-1) i j) :
    trace (H * Matrix.of P * (H * Matrix.of P)) =
    ∑ i, ∑ j, corrected P W i j * corrected P W j i := by
  have E (i j) : corrected P W i j = (H * Matrix.of P) i j := by
    have eq : ((H-1)* Matrix.of P) i j = (H* Matrix.of P) i j - P i j := by
      rw [sub_mul,one_mul,Matrix.sub_apply,Matrix.of_apply]
    rw [corrected]
    simp only [hw]
    change P i j + ((H-1) * Matrix.of P) i j = _
    rw [eq,add_sub_cancel]
  simp only [E,Matrix.trace,Matrix.diag_apply]
  exact sum_congr rfl fun i _ => Matrix.mul_apply

theorem Regular.quad (A : Regular S p s g m C γ) (he : e ∈ S)
    (hk : K = invConstant C γ) (large : threshold C K ≤ m)
    (H : UniformStep S p s g e m C K h w) :
    |trace (xMat S p s g m e h * xMat S p s g m e h) - hitSum S p e| ≤
      quadErr C K / m^2 := by
  obtain ⟨k,c,hr,_⟩ := A.parameters large hk
  let W := (shiftedMat S p s g m)⁻¹-1
  have entry (i j) : |W i j| ≤ K*2*(C/m) := by
    rw [hk]
    exact A.inverseBounds.1 i j
  have q := corrected_lead A.toParent he H hr (fun i j => W i j)
    (by positivity : 0 ≤ K*2*(C/m)) entry
  rw [xMat, corrected_trace _ (fun i j => W i j) _ (fun _ _ => rfl)]
  refine q.trans_eq ?_
  have hm : 0 < m := by linarith only [A.size]
  rw [show 96*m*(8*K*(C/m)) = 96*(8*K*C) by field_simp]
  unfold quadErr
  field_simp

theorem Regular.logExpansion (A : Regular S p s g N C γ) (he : e ∈ S)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (hk : K = invConstant C γ) (large : big C K ≤ N)
    (H : UniformStep S p s g e N C K h w) :
    |gammaChange S p s g N e h - (trace (xMat S p s g N e h)
      + (∑ i ∈ e, ((shiftedMat S p s g N)⁻¹-1) i i) + 1/(N:ℝ) - hitSum S p e/2)| ≤
        detErr C K / (N:ℝ)^2 := by
  obtain ⟨l,u⟩ := max_le_iff.mp large
  obtain ⟨k,c,hr,_⟩ := A.parameters l hk
  have hm : 0 < (N:ℝ) := by linarith only [A.size]
  have hn : 1 < N := by exact_mod_cast A.size
  have hm2 : 2 ≤ (N:ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hc : 0 < C := by linarith only [A.cap]
  have bounds := A.zBounds he H hr hm2
  rw [← hk] at bounds
  dsimp only at bounds
  rw [show 96*(N:ℝ)*(8*K*(C/N)) = 96*(8*K*C) by field_simp,
    show K*(12*(C/N)+24*(8*K*(C/N))) = rowX C K/N by unfold rowX;ring,
    show K*2*(C/N) = K*2*C/N by ring,
    show rowX C K/N + 4*(K*2*C/N) + 2/N = rowZ C K/N by unfold rowZ;ring] at bounds
  obtain ⟨row,tot,qc⟩ := bounds
  have cut : |trace (zMat S p s g N e h * zMat S p s g N e h) -
          trace (xMat S p s g N e h * xMat S p s g N e h)| ≤ cutErr C K/(N:ℝ)^2 := by
    refine qc.trans_eq ?_
    unfold cutErr massX
    ring
  have hs : rowZ C K/N ≤ 1/2 := by rw [div_le_iff₀ hm]; linarith only [u]
  have rz : 0 ≤ rowZ C K/N := by unfold rowZ rowX; positivity
  obtain ⟨ne,taylor⟩ := logDetError (zMat S p s g N e h) (L:=massZ C K) rz hs row tot
  rw [gammaChange,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one,
    A.detRatio sgn H.balanced,Real.log_mul A.det_ne ne,add_sub_cancel_left]
  rw [A.zTrace he sgn] at taylor
  have quad := A.quad he hk l H
  rw [abs_le] at cut quad taylor ⊢
  rw [show detErr C K / (N:ℝ)^2 = 2*massZ C K*(rowZ C K/N)^2 +
    (cutErr C K/(N:ℝ)^2 + quadErr C K/(N:ℝ)^2)/2 by unfold detErr;ring]
  constructor <;> linarith only [taylor,quad,cut]

end QD
end
end PartExpand

-- Centered.lean
section PartCentered
/-! The leading term depends on the chosen pivot. It vanishes under the
parent deletion law. The error after subtracting it is uniform in the pivot. -/
noncomputable section
namespace QD
open Matrix Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g z h : ι → ℝ} {m C γ K : ℝ} {N : ℕ}
    {X W : Finset ι → ι → ℝ}

def score (S : Board ι) (p : Finset ι → ℝ) (s g : ι → ℝ) (m : ℝ) (b : Finset ι) :=
  6*p b + crossSum (shiftedMat S p s g m)⁻¹ b

def linearErr (C K : ℝ) :=
  12*(K*2*C)*((16*(8*K*C)^2+4*errorCoeff K*C^2) + 16*(8*K*C) + 2*C)
def detConstant (C K : ℝ) := detErr C K + linearErr C K
def uniformConstant (C K : ℝ) := remainderConstant C K + detConstant C K

omit [Fintype ι] in
theorem score_eq (S : Board ι) (p : Finset ι → ℝ) (W : Finset ι → ι → ℝ)
    (e : Finset ι) (t : Finset ι → ℝ) :
    centeredTerm S p (fun b => 6*p b+t b) W e + 3*sqLead S p e (W e) =
      (∑ b ∈ S, p b*t b*responseCoeff W b e) + hitSum S p e/2 - (6*p e + t e) := by
  rw [centeredTerm,sqLead,hitSum,sub_add_eq_add_sub,mul_sum,div_eq_mul_inv,sum_mul,
     ← sum_add_distrib,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro b _
  unfold responseCoeff
  ring

theorem Regular.detCentered (A : Regular S p s g N C γ) (he : e ∈ S)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (hk : K = invConstant C γ) (large : big C K ≤ N)
    (H : UniformStep S p s g e N C K (X e) (W e)) :
    |discrepancy S p s g N X W e + centeredTerm S p (score S p s g N) W e| ≤
      detConstant C K/(N:ℝ)^2 := by
  have lg := (max_le_iff.mp large).1
  obtain ⟨k,c,hr,_⟩ := A.parameters lg hk
  have hm : 0 < (N:ℝ) := by linarith only [A.size]
  let M := (shiftedMat S p s g N)⁻¹
  have entry (i j) : |M i j - (1:Matrix ι ι ℝ) i j| ≤ K*2*(C/(N:ℝ)) := by
    rw [hk]
    exact A.inverseBounds.1 i j
  have lin := trace_linear A.toParent he W H hr M A.inverseSymm
    (by positivity : 0 ≤ K*2*(C/(N:ℝ))) entry
  rw [show 12*(K*2*(C/(N:ℝ)))*((N:ℝ)*(16*(8*K*(C/(N:ℝ)))^2 +
    4*(errorCoeff K*(C/(N:ℝ))^2))+16*(8*K*(C/(N:ℝ)))+2*(C/(N:ℝ))) =
    linearErr C K/(N:ℝ)^2 by unfold linearErr; field_simp] at lin
  have beta := A.beta he sgn (A.gaugeEigen sgn)
  have work := A.work he H.response
  have logerr := A.logExpansion he sgn hk large H
  have sc := score_eq S p W e (crossSum M)
  unfold M at lin sc
  unfold discrepancy targetChange tLead score
  unfold xMat at logerr
  rw [abs_le] at lin logerr ⊢
  rw [detConstant,add_div]
  constructor <;> linarith only [beta,work,logerr,lin,sc]

theorem Regular.pointwise (A : Regular S p s g N C γ) (he : e ∈ S)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (hk : K = invConstant C γ) (large : big C K ≤ N)
    (H : Outcome S p s g z e N C K (X e) (W e)) :
    |2*drift S p s g z N e (X e) - centeredTerm S p (score S p s g N) W e| ≤
      uniformConstant C K/(N:ℝ)^2 := by
  have a := A.detCentered he sgn hk large (X:=X) (W:=W) H.step
  have b := H.predictor
  unfold discrepancy at a
  rw [abs_le] at a b ⊢
  rw [uniformConstant,add_div]
  constructor <;> linarith only [a,b]

theorem Regular.meanDrift (A : Regular S p s g N C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (hk : K = invConstant C γ) (large : big C K ≤ N)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e)) :
    |mean S p N (fun e => drift S p s g z N e (X e))| ≤
      uniformConstant C K/(2*(N:ℝ)^2) := by
  exact A.mean_abs out (A.centeredComparison sgn out (score S p s g N)
    (fun e he => A.detCentered he sgn hk large (X:=X) (W:=W) (out e he).step))

end QD
end
end PartCentered

-- Bias.lean
section PartBias
/-! A bound on the leading centered term for every pivot, including the
crossing step when the next board ceases to be regular. -/
noncomputable section
namespace QD
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Board ι} {e : Finset ι}
    {p : Finset ι → ℝ} {s g h : ι → ℝ} {m C γ : ℝ}

def biasConstant (C K : ℝ) := (6 + 24*K)*C*(5 + 32*K*C)

theorem Regular.hit_sum (A : Regular S p s g m C γ) (he : e ∈ S) :
    ∑ b ∈ S, p b * ((b ∩ e).card : ℝ) ≤ 4 := by
  simp_rw [← chi_along]
  rw [← dot_load]
  have hid : (∑ i, chi e i * load S p i) = ∑ i ∈ e, load S p i := by
    simp [chi, ite_mul]
  rw [hid]
  have ht := sum_le_card_nsmul e (load S p) 1 (fun i _ => (A.toParent.load_bounds i).2)
  simpa [A.lin.1 e he] using ht

theorem Regular.bias (A : Regular S p s g m C γ) (he : e ∈ S)
    (W : Finset ι → ι → ℝ)
    (H : UniformStep S p s g e m C (invConstant C γ) h (W e)) :
    |centeredTerm S p (fun b => 6*p b + crossSum (shiftedMat S p s g m)⁻¹ b) W e|
      ≤ biasConstant C (invConstant C γ) / m := by
  let K := invConstant C γ
  let M := (6 + 24*K)*C/m
  let r := 8*K*(C/m)
  let B (b : Finset ι) := 6*p b + crossSum (shiftedMat S p s g m)⁻¹ b
  have hm : 0 < m := by linarith only [A.size]
  have hc : 0 < C := by linarith only [A.cap]
  have hg := A.margin
  have hk : 0 < K := by unfold K invConstant; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hB (b : Finset ι) (hb : b ∈ S) : |B b| ≤ M := by
    obtain ⟨hb0,hbp⟩ := A.weights b hb
    have hu := crossSum_bound (A.lin.1 b hb) A.inverseBounds.1
    unfold B M K
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ 6*p b)]
    rw [mul_div_assoc]
    linarith only [hu,hbp]
  have hab (b : Finset ι) (hb : b ∈ S) :
      |responseCoeff W b e| ≤ ((b ∩ e).card : ℝ) + 4*r := by
    have hl : ∀ i, |W e i| ≤ r := H.linear
    rw [responseCoeff, sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
    exact add_le_add le_rfl (bound_along (A.lin.1 _ hb) hl)
  have hc₁ : ∑ b ∈ S, p b * |responseCoeff W b e| ≤ 4 + 32*K*C := by
    apply (sum_le_sum (s:=S) (fun b hb =>
      mul_le_mul_of_nonneg_left (hab b hb) (A.weights b hb).1)).trans
    simp only [mul_add, sum_add_distrib, ← sum_mul, A.total]
    have hr : m*(4*r) = 32*K*C := by unfold r; field_simp; norm_num
    rw [hr]
    exact add_le_add (A.hit_sum he) le_rfl
  have hc₂ : |∑ b ∈ S, p b * B b * responseCoeff W b e| ≤ M*(4 + 32*K*C) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hc₁ hM)
    rw [mul_sum]
    refine sum_le_sum fun b hb => ?_
    have hb0 := (A.weights b hb).1
    rw [abs_mul, abs_mul, abs_of_nonneg hb0]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB b hb) hb0) (abs_nonneg _))
    exact le_of_eq (by ring)
  change |(∑ b ∈ S, p b * B b * responseCoeff W b e) - B e| ≤ biasConstant C K / m
  rw [sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  apply (add_le_add hc₂ (hB e he)).trans
  unfold M biasConstant
  exact le_of_eq (by ring)
end QD
end
end PartBias

-- Stability.lean
section PartStability
/-! Common columns under a single deletion on any masked ordinary board.
The budget is one pivot column plus two diagonals through each of the
tested rows. No probabilistic induction is claimed. -/
namespace QD.Queens
open Finset
variable {n : ℕ} {T : Finset (Square n)} {R C : Finset (Fin n)}

private def diagHits (x : Square n) (i : Fin n) (U : Finset (Fin n)) :=
  U.filter (fun j => diff (i,j) = diff x) ∪ U.filter (fun j => plus (i,j) = plus x)

private lemma atMostTwo (x : Square n) (i : Fin n) (U : Finset (Fin n)) :
    (diagHits x i U).card ≤ 2 := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (show (U.filter (fun j => diff (i,j) = diff x)).card ≤ 1 from ?_)
    (show (U.filter (fun j => plus (i,j) = plus x)).card ≤ 1 from ?_)
  · apply card_le_one.mpr
    intro j hj l hl
    have h := (diff_eq_iff (i,j) (i,l)).mp
      ((mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm)
    apply Fin.ext
    simp only at h
    omega
  · apply card_le_one.mpr
    intro j hj l hl
    have h := (plus_eq_iff (i,j) (i,l)).mp
      ((mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm)
    apply Fin.ext
    simp only at h
    omega

private lemma survives {x : Square n} {U : Finset (Fin n)} {i j : Fin n}
    (hi : i ≠ x.1) (hj : j ≠ x.2) (hu : j ∈ U) (ha : j ∉ diagHits x i U)
    (ht : (i,j) ∈ T) : (i,j) ∈ remove T x := by
  apply mem_filter.mpr
  refine ⟨ht,hi,hj,?_,?_⟩
  · exact fun h => ha (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hu,h⟩)))
  · exact fun h => ha (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hu,h⟩)))

/-- The two rows need not be distinct. The pivot need not be in the support. -/
theorem overlapAfter {d : ℝ} (x : Square n) (overlap : ∀ i ∈ R, ∀ l ∈ R,
    ∃ U : Finset (Fin n), U ⊆ C ∧ d ≤ (U.card : ℝ) ∧ ∀ j ∈ U, (i,j) ∈ T ∧ (l,j) ∈ T) :
    ∀ i ∈ R.erase x.1, ∀ l ∈ R.erase x.1,
      ∃ V : Finset (Fin n), V ⊆ C.erase x.2 ∧ d-5 ≤ (V.card : ℝ) ∧
        ∀ j ∈ V, (i,j) ∈ remove T x ∧ (l,j) ∈ remove T x := by
  intro i hi l hl
  obtain ⟨hin,hir⟩ := mem_erase.mp hi
  obtain ⟨hln,hlr⟩ := mem_erase.mp hl
  obtain ⟨U,sub,size,pairs⟩ := overlap i hir l hlr
  let B := insert x.2 (diagHits x i U ∪ diagHits x l U)
  have small : B.card ≤ 5 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add (atMostTwo x i U) (atMostTwo x l U))) 1)
  have live (j : Fin n) (h : j ∈ U \ B) :
      j ∈ U ∧ j ≠ x.2 ∧ j ∉ diagHits x i U ∧ j ∉ diagHits x l U := by
    simpa only [B,mem_sdiff,mem_insert,not_or,mem_union] using h
  refine ⟨U \ B,?_,?_,?_⟩
  · intro j hj
    exact mem_erase.mpr ⟨(live j hj).2.1,sub (live j hj).1⟩
  · have sz : U.card ≤ (U \ B).card + 5 :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_left small _)
    have sz' : (U.card : ℝ) ≤ ((U \ B).card : ℝ) + 5 := by exact_mod_cast sz
    linarith only [size,sz']
  · intro j hj
    obtain ⟨hu,hj',ha,hb⟩ := live j hj
    exact ⟨survives hin hj' hu ha (pairs j hu).1,survives hln hj' hu hb (pairs j hu).2⟩

theorem overlapHalf {κ m : ℝ} (x : Square n) (hk : 0 ≤ κ) (large : 10 ≤ κ*m)
    (overlap : ∀ i ∈ R, ∀ l ∈ R, ∃ U : Finset (Fin n), U ⊆ C ∧
      κ*m ≤ (U.card : ℝ) ∧ ∀ j ∈ U, (i,j) ∈ T ∧ (l,j) ∈ T) :
    ∀ i ∈ R.erase x.1, ∀ l ∈ R.erase x.1,
      ∃ V : Finset (Fin n), V ⊆ C.erase x.2 ∧ (κ/2)*(m-1) ≤ (V.card : ℝ) ∧
        ∀ j ∈ V, (i,j) ∈ remove T x ∧ (l,j) ∈ remove T x := by
  intro i hi l hl
  obtain ⟨V,sub,sz,pairs⟩ := overlapAfter x overlap i hi l hl
  exact ⟨V,sub,by linarith only [sz,hk,large],pairs⟩

end QD.Queens
end PartStability

-- Child.lean
section PartChild
/-! Preservation of relaxed margins for one step. The constants change,
so the same asymptotic threshold is not asserted for a second step. -/
noncomputable section
namespace QD.Queens
open Finset Real
variable {n : ℕ} {T : Finset (Square n)} {R U : Finset (Fin n)}
    {P : Finset (Label n) → ℝ} {s z h w : Label n → ℝ} {C c δ κ : ℝ}

private lemma expHalf {u : ℝ} (hu : |u| ≤ 1/2) :
    1/2 ≤ exp u ∧ exp u ≤ 2 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  constructor
  · linarith only [hl,add_one_le_exp u]
  · have H := Real.exp_bound_div_one_sub_of_interval
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    exact (Real.exp_le_exp.mpr hr).trans (H.trans (by norm_num))

private lemma activeAxes (x : Square n) (i : Label n) :
    i ∈ rows (R.erase x.1) ∪ cols (U.erase x.2) ↔
      i ∉ labels x ∧ i ∈ rows R ∪ cols U := by
  rcases i with (i|i)|(i|i) <;>
    simp [rows,cols,rowTag,colTag,labels]

private lemma shiftedWeight {m p u : ℝ} (hm : 3 ≤ m) (hc : 0 < c)
    (hC : 1 ≤ C) (hp : c/m ≤ p ∧ p ≤ C/m) (hu : |u| ≤ 1/2) :
    (c/4)/(m-1) ≤ p*exp u ∧ p*exp u ≤ (2*C)/(m-1) := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m-1 := by linarith
  have hp0 : 0 ≤ p := le_trans (by positivity) hp.1
  obtain ⟨hl,hr⟩ := expHalf hu
  constructor
  · refine le_trans ?_ (mul_le_mul hp.1 hl (by norm_num) hp0)
    field_simp
    nlinarith
  · refine le_trans (mul_le_mul hp.2 hr (exp_pos _).le (by positivity)) ?_
    field_simp
    linarith

private lemma cellChange (bounds : ∀ i, |h i| ≤ 1/8) (y : Square n) :
    |along h (labels y)| ≤ 1/2 := by
  refine (abs_sum_le_sum_abs h (labels y)).trans ?_
  have hi := sum_le_card_nsmul (labels y) (fun i => |h i|) (1/8) (fun i _ => bounds i)
  rw [labelCard,nsmul_eq_mul] at hi
  exact hi.trans (by norm_num)

theorem Margins.child (A : Margins T R U P s z C c δ κ)
    (large : threshold C (boardK C c δ κ) ≤ R.card)
    (size : 3 ≤ R.card) (many : 10 ≤ κ*(R.card:ℝ))
    (x : Square n) (hx : x ∈ T)
    (H : Outcome (support T) P s (signed R U) z (labels x)
      R.card C (boardK C c δ κ) h w) :
    Margins (remove T x) (R.erase x.1) (U.erase x.2)
      (update P h) (nextSlack s (labels x) h) (trim (z+h) (labels x))
      (2*C) (c/4) (min 1 (δ/2)) (κ/2) := by
  have hm : 3 ≤ (R.card:ℝ) := by exact_mod_cast size
  have sz := (removeSizes A.mask hx).1
  have sz' : ((R.erase x.1).card:ℝ) = (R.card:ℝ)-1 := by
    rw [sz,Nat.cast_sub (show 1 ≤ R.card by omega),Nat.cast_one]
  have box := (A.regular.parameters large rfl).2.2.1
  have bounds (i : Label n) : |h i| ≤ 1/8 := (H.step.small i).trans box
  refine ⟨removeMasked A.mask x,by omega,by linarith [A.caps],
    div_pos A.lo (by norm_num),lt_min zero_lt_one (div_pos A.floor (by norm_num)),
    div_pos A.overlap (by norm_num),?_,?_,?_,?_,?_,?_⟩
  · rw [←delete]
    exact H.step.balanced
  · intro i hi
    obtain ⟨hne,old⟩ := (activeAxes x i).mp hi
    rw [nextSlack,if_neg hne,A.axis i old,zero_mul]
  · intro i hi
    by_cases hit : i ∈ labels x
    · simp [nextSlack,trim,hit]
    · have off : i ∉ rows R ∪ cols U :=
        fun h0 => mem_compl.mp hi ((activeAxes x i).mpr ⟨hit,h0⟩)
      have hd := (A.diag i (mem_compl.mpr off)).1
      have hh := (expHalf (show |h i| ≤ 1/2 by linarith only [bounds i])).1
      have ht : δ/2 ≤ nextSlack s (labels x) h i := by
        rw [nextSlack,if_neg hit]
        have := mul_le_mul hd hh (by norm_num) (A.floor.le.trans hd)
        linarith only [this]
      refine ⟨(min_le_right _ _).trans ht,?_⟩
      rcases H.slacks i with h0 | h0
      · linarith only [ht,h0,A.floor]
      · exact h0
  · intro y hy
    apply H.weights
    rw [delete]
    exact mem_image_of_mem _ hy
  · intro y hy
    rw [sz']
    exact shiftedWeight hm A.lo A.caps (A.weights y (mem_filter.mp hy).1) (cellChange bounds y)
  · rw [sz']
    exact overlapHalf x A.overlap.le many A.pairs


/-- The deletion produced by oneQueen simultaneously obeys its error
    estimates and the relaxed margins on the actual residual support. -/
theorem oneQueenChild (A : Margins T R U P s z C c δ κ)
    (large : threshold C (boardK C c δ κ) ≤ R.card)
    (size : 3 ≤ R.card) (many : 10 ≤ κ*(R.card:ℝ))
    (x : Square n) (hx : x ∈ T) :
    ∃ h w, Outcome (support T) P s (signed R U) z (labels x)
      R.card C (boardK C c δ κ) h w ∧
    Margins (remove T x) (R.erase x.1) (U.erase x.2)
      (update P h) (nextSlack s (labels x) h) (trim (z+h) (labels x))
      (2*C) (c/4) (min 1 (δ/2)) (κ/2) := by
  obtain ⟨h,w,H,_⟩ := oneQueen A large x hx
  exact ⟨h,w,H,A.child large size many x hx H⟩

end QD.Queens
end
end PartChild

-- Deletion.lean
section PartDeletion
/-! Simultaneous one-step certificate for an ordinary board. The mean is
taken over the actual allowed squares, including any pivot that leaves
the original class of margins. No regularity is assumed of a child. -/
noncomputable section
namespace QD.Queens
open Finset
variable {n : ℕ} {T : Finset (Square n)} {R U : Finset (Fin n)}
    {P : Finset (Label n) → ℝ} {s z : Label n → ℝ} {C c δ κ : ℝ}

abbrev Family (n : ℕ) := Finset (Label n) → Label n → ℝ

def change (T : Finset (Square n)) (R U : Finset (Fin n))
    (P : Finset (Label n) → ℝ) (s z : Label n → ℝ) (X : Family n) (x : Square n) :=
  logF (support (remove T x)) (update P (X (labels x)))
    (nextSlack s (labels x) (X (labels x))) (signed (R.erase x.1) (U.erase x.2))
    (trim (z+X (labels x)) (labels x)) (R.erase x.1).card -
    logF (support T) P s (signed R U) z R.card - Real.log (P (labels x))

def leading (T : Finset (Square n)) (R U : Finset (Fin n))
    (P : Finset (Label n) → ℝ) (s : Label n → ℝ) (W : Family n) (x : Square n) :=
  centeredTerm (support T) P (score (support T) P s (signed R U) R.card) W (labels x)

lemma change_eq (A : Masked T R U) (x : Square n) (hx : x ∈ T)
    (P : Finset (Label n) → ℝ) (s z : Label n → ℝ) (X : Family n) :
    change T R U P s z X x =
    drift (support T) P s (signed R U) z R.card (labels x) (X (labels x)) := by
  rw [change,drift,trimSigned,delete,(removeSizes A hx).1]

lemma signedValues (R U : Finset (Fin n)) (i : Label n) :
    signed R U i = 0 ∨ |signed R U i| = 1 := by
  by_cases a : i ∈ rows R <;> by_cases b : i ∈ cols U <;> simp [signed,a,b]

lemma sumOver (T : Finset (Square n)) (f : Finset (Label n) → ℝ) :
    ∑ e ∈ support T, f e = ∑ x ∈ T, f (labels x) :=
  sum_image labelsInjective.injOn

structure Deletion (T : Finset (Square n)) (R U : Finset (Fin n))
    (P : Finset (Label n) → ℝ) (s z : Label n → ℝ) (C c δ κ : ℝ) (X W : Family n) : Prop where
  law : ∑ x ∈ T, P (labels x) / R.card = 1
  positive : ∀ x ∈ T, 0 < P (labels x) / R.card
  outcome : ∀ x ∈ T, Outcome (support T) P s (signed R U) z (labels x) R.card
    C (boardK C c δ κ) (X (labels x)) (W (labels x))
  child : ∀ x ∈ T, Margins (remove T x) (R.erase x.1) (U.erase x.2)
    (update P (X (labels x))) (nextSlack s (labels x) (X (labels x)))
    (trim (z+X (labels x)) (labels x)) (2*C) (c/4) (min 1 (δ/2)) (κ/2)
  localError : ∀ x ∈ T, |2*change T R U P s z X x - leading T R U P s W x| ≤
    uniformConstant C (boardK C c δ κ)/(R.card:ℝ)^2
  localSize : ∀ x ∈ T, |leading T R U P s W x| ≤ biasConstant C (boardK C c δ κ)/R.card
  centered : ∑ x ∈ T, P (labels x)/R.card * leading T R U P s W x = 0
  expected : |∑ x ∈ T, P (labels x)/R.card * change T R U P s z X x| ≤
    uniformConstant C (boardK C c δ κ)/(2*(R.card:ℝ)^2)

theorem oneQueenDeletion (A : Margins T R U P s z C c δ κ)
    (large : big C (boardK C c δ κ) ≤ R.card)
    (size : 3 ≤ R.card) (many : 10 ≤ κ*(R.card:ℝ)) :
    ∃ X W, Deletion T R U P s z C c δ κ X W := by
  have B := A.regular
  have L := (max_le_iff.mp large).1
  have hm : 0 < (R.card:ℝ) := by linarith only [B.size]
  have E (e : Finset (Label n)) : ∃ h w, e ∈ support T →
      Outcome (support T) P s (signed R U) z e R.card C (boardK C c δ κ) h w := by
    by_cases he : e ∈ support T
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      obtain ⟨h,w,H,_⟩ := oneQueen A L x hx
      exact ⟨h,w,fun _ => H⟩
    exact ⟨0,0,fun h => False.elim (he h)⟩
  choose X W H using E
  have HH (x) (hx : x ∈ T) := H (labels x) (mem_image_of_mem _ hx)
  have sgn := signedValues R U
  refine ⟨X,W,?_,?_,HH,fun x hx => A.child L size many x hx (HH x hx),?_,?_,?_,?_⟩
  · have total := B.total
    rw [sumOver] at total
    simp only [div_eq_mul_inv,←sum_mul,total,mul_inv_cancel₀ hm.ne']
  · intro x hx
    rw [A.logs x hx]
    exact div_pos (Real.exp_pos _) hm
  · intro x hx
    rw [change_eq A.mask x hx]
    exact B.pointwise (mem_image_of_mem _ hx) sgn rfl large (X:=X) (W:=W) (HH x hx)
  · intro x hx
    exact B.bias (mem_image_of_mem _ hx) W (HH x hx).step
  · have c0 := B.centered sgn W (fun e he => (H e he).step.response)
      (score (support T) P s (signed R U) R.card)
    rw [sumOver] at c0
    simp only [leading,div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,←sum_mul,c0,zero_mul]
  · have u := B.meanDrift sgn rfl large (X:=X) (W:=W) H
    rw [mean,sumOver] at u
    refine le_trans (le_of_eq (congrArg (fun a : ℝ => |a|) ?_)) u
    simp only [div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun x hx => by rw [change_eq A.mask x hx]; ring

end QD.Queens
end
end PartDeletion

-- Track.lean
section PartTrack
/-! Conditional motion of one tracked log label. On the deletion step that
kills the label, freeze both the log and its reference at their old values. -/
noncomputable section
namespace QD
open Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι}
    {p : Finset ι → ℝ} {s g z : ι → ℝ} {C γ K a D : ℝ} {N : ℕ}
    {X W : Finset ι → ι → ℝ}

def frozen (X : Finset ι → ι → ℝ) (i : ι) (a : ℝ) (e : Finset ι) :=
  if i ∈ e then 0 else X e i - a

theorem Regular.frozenMean (A : Regular S p s g N C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    (hk : K = invConstant C γ) (large : threshold C K ≤ N)
    (i : ι) (ha : |a| ≤ D/N) :
    (∀ e ∈ S, |frozen X i a e| ≤ (8*K*C+D)/N) ∧
    |mean S p N (frozen X i a) - ((1-s i-axisHalf g i)/N-a)| ≤
      (errorCoeff K*C^2+8*K*C+D)/(N:ℝ)^2 := by
  have hm : 0 < (N:ℝ) := by linarith only [A.size]
  have hr := (A.parameters large hk).1
  have hc : 0 < C := by linarith only [A.cap]
  have r : 0 ≤ (8*K*C+D)/N := by
    rw [add_div]
    exact add_nonneg (by positivity) ((abs_nonneg _).trans ha)
  have size (e) (he : e ∈ S) : |X e i - a| ≤ (8*K*C+D)/N := by
    refine (abs_sub _ _).trans ?_
    rw [add_div,show 8*K*C/N = 8*K*(C/N) by ring]
    exact add_le_add ((out e he).step.small i) ha
  refine ⟨fun e he => by unfold frozen; split; exact (abs_zero).trans_le r; exact size e he,?_⟩
  have skip : |mean S p N (fun e => chi e i * (X e i-a))| ≤ (8*K*C+D)/(N:ℝ)^2 := by
    have eq : (∑ e ∈ S, p e * (chi e i * (X e i-a))) =
        ∑ e ∈ star S i, p e * (X e i-a) := by
      simp [star,sum_filter,chi,ite_mul,mul_ite]
    rw [mean,eq,abs_div,abs_of_pos hm,show (8*K*C+D)/(N:ℝ)^2 = ((8*K*C+D)/N)/N by ring]
    apply div_le_div_of_nonneg_right _ hm.le
    have t := bound_block (A:=star S i) (p:=p) (f:=fun b => X b i-a) (fun b hb => (A.weights b (mem_filter.mp hb).1).1)
      (fun b hb => size b (mem_filter.mp hb).1)
    exact t.trans (mul_le_of_le_one_left r (A.toParent.load_bounds i).2)
  have diff := avg_bound (m:=(N:ℝ)) (F:=fun b => X b i-W b i) hm A.total
    (fun b hb => (A.weights b hb).1) (fun b hb => (out b hb).step.error i)
  have resp := congrFun (A.response_sum sgn W (fun b hb => (out b hb).step.response)) i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mul_sub,sum_sub_distrib] at resp
  have eq : ∑ b ∈ S, p b * chi b i = load S p i := by
    simp [load,star,sum_filter,chi,mul_ite]
  rw [eq] at resp
  have resp' : ∑ b ∈ S, p b * W b i = 1-s i-axisHalf g i := by linarith only [resp,A.bal i]
  have expa (b) : p b * frozen X i a b =
      p b * (X b i-W b i) + p b * W b i - p b * a - p b*(chi b i*(X b i-a)) := by
    by_cases h : i ∈ b <;> simp [h,chi,frozen] <;> ring
  rw [mean,sum_congr rfl (fun b (_ : b ∈ S) => expa b),sum_sub_distrib,sum_sub_distrib,
    sum_add_distrib,resp',← sum_mul,A.total,sub_div,sub_div,add_div,mul_div_cancel_left₀ _ hm.ne']
  unfold mean at diff skip
  rw [abs_le] at diff skip ⊢
  rw [show (errorCoeff K*C^2+8*K*C+D)/(N:ℝ)^2 =
    errorCoeff K*(C/N)^2+(8*K*C+D)/(N:ℝ)^2 by ring]
  constructor <;> linarith only [diff,skip]
end QD
end
end PartTrack

-- Count.lean
section PartCount
/-! Exact counting on every residual board. Packed cells form a set,
so choosing the next queen distinguishes one of its m elements. -/

noncomputable section
namespace QD.Queens
open Finset
variable {n : ℕ}

def packings (T : Finset (Square n)) (m : ℕ) : Finset (Finset (Square n)) :=
  (T.powersetCard m).filter fun V =>
    ∀ x ∈ V, ∀ y ∈ V, x ≠ y → Disjoint (labels x) (labels y)

def count (T : Finset (Square n)) (m : ℕ) : ℝ := ((packings T m).card : ℝ)

theorem mem_packings {V T : Finset (Square n)} {m : ℕ} :
    V ∈ packings T m ↔ V ⊆ T ∧ V.card = m ∧
      ∀ x ∈ V, ∀ y ∈ V, x ≠ y → Disjoint (labels x) (labels y) := by
  simp only [packings,mem_filter,mem_powersetCard,and_assoc]

theorem mem_remove {x y : Square n} {T : Finset (Square n)} :
    y ∈ remove T x ↔ y ∈ T ∧ Disjoint (labels y) (labels x) := by
  simp only [remove,mem_filter,disjoint_iff]

@[simp] theorem count_zero (T : Finset (Square n)) : count T 0 = 1 := by
  have he : packings T 0 = {∅} := by
    ext V
    rw [mem_packings,mem_singleton,card_eq_zero]
    exact ⟨fun h => h.2.1,by rintro rfl; simp⟩
  simp [count,he]

theorem count_nonneg (T : Finset (Square n)) (m : ℕ) : 0 ≤ count T m :=
  Nat.cast_nonneg _

theorem packed_at {T : Finset (Square n)} (x : Square n) (hx : x ∈ T)
    (m : ℕ) (hm : 0 < m) :
    (packings (remove T x) (m-1)).card = ((packings T m).filter (x ∈ ·)).card := by
  have no (V : Finset (Square n)) (h : V ∈ packings (remove T x) (m-1)) : x ∉ V :=
    fun h' => (disjoint_iff.mp (mem_remove.mp ((mem_packings.mp h).1 h')).2).1 rfl
  refine card_bij' (fun V _ => insert x V) (fun V _ => V.erase x) ?_ ?_ ?_ ?_
  · intro V h
    obtain ⟨sub,sz,good⟩ := mem_packings.mp h
    have comp (y : Square n) (hy : y ∈ V) := mem_remove.mp (sub hy)
    refine mem_filter.mpr ⟨mem_packings.mpr ⟨insert_subset hx (fun y hy => (comp y hy).1),
      by rw [card_insert_of_notMem (no V h),sz]; omega,?_⟩,mem_insert_self _ _⟩
    intro a ha b hb ne
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · exact (ne rfl).elim
    · exact (comp b hb').2.symm
    · exact (comp a ha').2
    · exact good a ha' b hb' ne
  · intro V h
    obtain ⟨h,hx'⟩ := mem_filter.mp h
    obtain ⟨sub,sz,good⟩ := mem_packings.mp h
    refine mem_packings.mpr ⟨?_,by rw [card_erase_of_mem hx',sz],?_⟩
    · intro a ha
      obtain ⟨hne,ha⟩ := mem_erase.mp ha
      exact mem_remove.mpr ⟨sub ha,good a ha x hx' hne⟩
    · exact fun a ha b hb => good a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
  · exact fun V h => erase_insert (no V h)
  · exact fun _ h => insert_erase (mem_filter.mp h).2

theorem count_step (T : Finset (Square n)) (m : ℕ) (hm : 0 < m) :
    ∑ x ∈ T, count (remove T x) (m-1) = m * count T m := by
  have h : ∑ x ∈ T, (packings (remove T x) (m-1)).card = m * (packings T m).card := by
    calc
      _ = ∑ x ∈ T, ∑ V ∈ packings T m, if x ∈ V then 1 else 0 := by
        exact sum_congr rfl fun x hx => (packed_at x hx m hm).trans (card_filter _ _)
      _ = ∑ _V ∈ packings T m, m := by
        rw [sum_comm]
        apply sum_congr rfl
        intro V hV
        obtain ⟨sub,sz,_⟩ := mem_packings.mp hV
        rw [← card_filter]
        have he : T.filter (· ∈ V) = V := by ext x; exact mem_filter.trans (and_iff_right_of_imp fun h => sub h)
        rw [he,sz]
      _ = _ := by simp [mul_comm]
  unfold count
  exact_mod_cast h

/-- The diagonal predicate in the Left to Solve A000170 target. -/
abbrev Solutions (n : ℕ) :=
  {σ : Equiv.Perm (Fin n) // ∀ i j : Fin n, i ≠ j →
    |((σ i : ℕ) : ℤ) - (σ j : ℕ)| ≠ |((i : ℕ) : ℤ) - (j : ℕ)|}

def graph (σ : Solutions n) : ↥(packings (univ : Finset (Square n)) n) :=
  ⟨univ.image (fun i => (i,σ.val i)),by
    refine mem_packings.mpr ⟨subset_univ _,?_,?_⟩
    · rw [card_image_of_injective _ (fun i j h => congrArg Prod.fst h)]
      simp
    · intro a ha b hb ne
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact (permutationTest σ.val).mpr σ.property i j (fun h => ne (by rw [h]))⟩

theorem mem_graph (σ : Solutions n) (x : Square n) :
    x ∈ (graph σ).val ↔ σ.val x.1 = x.2 := by
  rcases x with ⟨i,j⟩; simp [graph]

theorem graph_bijective (n : ℕ) : Function.Bijective (graph (n := n)) := by
  constructor
  · intro σ τ he
    apply Subtype.ext
    apply Equiv.ext; intro i
    have h : (i,σ.val i) ∈ (graph σ).val := (mem_graph _ _).mpr rfl
    rw [he] at h
    exact ((mem_graph _ _).mp h).symm
  · intro V
    obtain ⟨_,sz,good⟩ := mem_packings.mp V.property
    have size : Fintype.card ↥V.val = Fintype.card (Fin n) := by simp [sz]
    let r : ↥V.val → Fin n := fun x => x.val.1
    let c : ↥V.val → Fin n := fun x => x.val.2
    have hr : Function.Bijective r := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,size⟩
      intro x y he
      apply Subtype.ext
      by_contra ne
      exact (disjoint_iff.mp (good _ x.property _ y.property ne)).1 he
    have hc : Function.Bijective c := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,size⟩
      intro x y he
      apply Subtype.ext
      by_contra ne
      exact (disjoint_iff.mp (good _ x.property _ y.property ne)).2.1 he
    let row := Equiv.ofBijective r hr
    let σ := row.symm.trans (Equiv.ofBijective c hc)
    have hmem (i : Fin n) : (i,σ i) ∈ V.val := by
      have hrow : (row.symm i).val.1 = i := row.apply_symm_apply _
      have hcell : (i,σ i) = (row.symm i).val := Prod.ext hrow.symm rfl
      rw [hcell]
      exact (row.symm i).property
    let τ : Solutions n := ⟨σ,(permutationTest σ).mp (by
      intro i j hne
      exact good _ (hmem i) _ (hmem j) (fun he => hne (congrArg Prod.fst he)))⟩
    refine ⟨τ,Subtype.ext (eq_of_subset_of_card_le ?_ ?_)⟩
    · intro x hx
      have he : x = (x.1,σ x.1) := Prod.ext rfl ((mem_graph τ x).mp hx).symm
      rw [he]
      exact hmem _
    · rw [(mem_packings.mp (graph τ).property).2.1,sz]

theorem count_univ (n : ℕ) :
    count (univ : Finset (Square n)) n =
      (Nat.card {σ : Equiv.Perm (Fin n) // ∀ i j : Fin n, i ≠ j →
        |((σ i : ℕ) : ℤ) - (σ j : ℕ)| ≠ |((i : ℕ) : ℤ) - (j : ℕ)|} : ℝ) := by
  have he := Nat.card_congr (Equiv.ofBijective _ (graph_bijective n))
  rw [Nat.card_eq_fintype_card (α := ↥(packings (univ : Finset (Square n)) n)),
    Fintype.card_coe] at he
  exact congrArg Nat.cast he.symm

end QD.Queens
end
end PartCount

-- Bellman.lean
section PartBellman
/-! A finite Bellman inequality with a multiplicative loss budget. -/
noncomputable section
namespace QD
open Finset Real
variable {α : Type} {T : Finset α} {p d Y : α → ℝ} {a b m t₀ : ℝ}

def allowance (L U m : ℝ) := U*(1/L-1/m)

theorem allowance_step {U L : ℝ} (hu : 0 ≤ U) (hm : 1 < m) :
    U/m^2 ≤ allowance L U m - allowance L U (m-1) := by
  have hp : 0 < m := by linarith
  have hp' : 0 < m-1 := by linarith
  unfold allowance
  rw [← mul_sub, sub_sub_sub_cancel_left]
  field_simp
  linarith only [hu]

structure UpperStep (T : Finset α) (p Y : α → ℝ) (m a b : ℝ) : Prop where
  size : ∀ i ∈ T, |Y i| ≤ b/m
  drift : (∑ i ∈ T, p i * Y i) ≤ a/m^2

theorem UpperStep.mgf (S : UpperStep T p Y m a b) (prob : ∀ i ∈ T, 0 ≤ p i)
    (norm : ∑ i ∈ T, p i = 1) (hm : 0 < m) (hl : 0 ≤ t₀) (small : t₀*b ≤ m) :
    (∑ i ∈ T, p i * exp (t₀*Y i)) ≤ exp ((t₀*a+(t₀*b)^2)/m^2) := by
  have h (i) (hi : i ∈ T) : exp (t₀*Y i) ≤ (1+(t₀*b/m)^2) + t₀*Y i := by
    have hu : |t₀*Y i| ≤ t₀*b/m := by
      rw [abs_mul,abs_of_nonneg hl,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (S.size i hi) hl
    have hh := Real.abs_exp_sub_one_sub_id_le (hu.trans ((div_le_one hm).mpr small))
    have hh' := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at hh'
    linarith only [(abs_le.mp hh).2,hh']
  refine le_trans (sum_le_sum (s:=T) fun i hi => mul_le_mul_of_nonneg_left (h i hi) (prob i hi)) ?_
  simp only [mul_add,sum_add_distrib,←sum_mul,norm,one_mul,mul_left_comm (p _) t₀,←mul_sum]
  have z := mul_le_mul_of_nonneg_left S.drift hl
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [show (t₀*a+(t₀*b)^2)/m^2 = t₀*(a/m^2)+(t₀*b/m)^2 by ring]
  linarith only [z]

def charge (L U m x : ℝ) := exp (allowance L U m + x)

theorem UpperStep.charge_le (S : UpperStep T p Y m a b) (prob : ∀ i ∈ T, 0 ≤ p i)
    (norm : ∑ i ∈ T, p i = 1) (hm : 1 < m) (hl : 0 ≤ t₀) (small : t₀*b ≤ m)
    {U L x : ℝ} (hu : 0 ≤ U) (hU : t₀*a+(t₀*b)^2 ≤ U) :
    ∑ i ∈ T, p i * charge L U (m-1) (x+t₀*Y i) ≤ charge L U m x := by
  have hx (i : α) : p i * charge L U (m-1) (x+t₀*Y i) =
      charge L U (m-1) x * (p i * exp (t₀*Y i)) := by
    rw [charge, ← add_assoc, Real.exp_add, charge]
    ring
  simp_rw [hx]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (S.mgf prob norm (by linarith) hl small)
    (exp_pos _).le).trans ?_
  simp only [charge,← Real.exp_add,Real.exp_le_exp]
  linarith only [allowance_step (L:=L) hu hm, div_le_div_of_nonneg_right hU (sq_nonneg m)]

def reward (W P : ℝ) := exp (-W) * (max (1-P) 0)^2

lemma tangent (u t d : ℝ) (ht : 0 ≤ t) :
    2*t*(1-u)-t^2*exp (-d) ≤ exp d * (max (1-u) 0)^2 := by
  have h := sq_nonneg (exp d * max (1-u) 0 - t)
  have he := mul_le_mul_of_nonneg_left (le_max_left (1-u) (0:ℝ)) ht
  apply le_of_mul_le_mul_left _ (exp_pos d)
  rw [mul_sub,mul_left_comm (exp d) (t^2),← exp_add,add_neg_cancel,exp_zero]
  linarith only [h,mul_le_mul_of_nonneg_left he (exp_pos d).le]

/-- At each vertex the cost P can exceed one. This includes failed children.
No independence between the cost and log increments is needed. -/
theorem bellman {cost F : α → ℝ} {P W V : ℝ}
    (prob : ∀ i ∈ T, 0 ≤ p i) (norm : ∑ i ∈ T, p i = 1)
    (loss : ∑ i ∈ T, p i * exp (-d i) ≤ exp (W-V))
    (super : ∑ i ∈ T, p i * cost i ≤ P)
    (children : ∀ i ∈ T, reward V (cost i) ≤ F i) :
    reward W P ≤ ∑ i ∈ T, p i * (exp (d i) * F i) := by
  by_cases hp : 1 ≤ P
  · rw [reward,max_eq_right (by linarith : 1-P ≤ 0),zero_pow (by decide : 2 ≠ 0),mul_zero]
    apply sum_nonneg
    intro i hi
    have h : 0 ≤ reward V (cost i) := mul_nonneg (exp_pos _).le (sq_nonneg _)
    exact mul_nonneg (prob i hi) (mul_nonneg (exp_pos _).le (h.trans (children i hi)))
  let t := 1-P
  have ht : 0 ≤ t := by unfold t; linarith
  have y (i : α) (hi : i ∈ T) :
      exp (-W) * (2*t*p i - 2*t*(p i*cost i) - t^2*exp (V-W)*(p i * exp (-d i))) ≤
        p i * (exp (d i)*F i) := by
    have h := tangent (cost i) t (d i + (W-V)) ht
    rw [neg_add,neg_sub,exp_add (-d i),exp_add (d i)] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (children i hi) (exp_pos _).le) (prob i hi))
    have b := mul_le_mul_of_nonneg_left h (mul_nonneg (exp_pos (-W)).le (prob i hi))
    rw [reward,show exp (-V) = exp (-W)*exp (W-V) by rw [←exp_add];congr 1;ring]
    linarith only [b]
  refine le_trans ?_ (sum_le_sum y)
  simp only [← mul_sum, sum_sub_distrib,norm]
  have h := mul_le_mul_of_nonneg_left loss (show 0 ≤ exp (V-W) from (exp_pos _).le)
  rw [← exp_add,show V-W+(W-V) = 0 by ring, exp_zero] at h
  rw [reward,max_eq_left (show 0 ≤ 1-P from ht)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have ht' : P = 1-t := by unfold t; ring
  rw [ht']
  rw [ht'] at super
  linarith only [mul_le_mul_of_nonneg_left super ht,mul_le_mul_of_nonneg_left h (sq_nonneg t)]
end QD
end
end PartBellman

-- Coordinates.lean
section PartCoordinates
/-! One-step control of the scaled axis logs in both directions and
    the diagonal log slacks in the downward direction. A label that
    dies on this step contributes zero, not the reset value of its log. -/

noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Board ι}
    {p : Finset ι → ℝ} {s g z : ι → ℝ} {C γ K : ℝ} {N : ℕ}
    {X W : Finset ι → ι → ℝ}

def coordDrift (C K : ℝ) : ℝ := errorCoeff K*C^2+8*K*C+3

def coord (g z : ι → ℝ) (N : ℕ) (i : ι) := z i + axisHalf g i * Real.log (N:ℝ)

def coordStep (g : ι → ℝ) (X : Finset ι → ι → ℝ) (N : ℕ) (i : ι) (σ : ℝ) (e : Finset ι) :=
  σ * frozen X i (axisHalf g i * Real.log ((N:ℝ)/(N-1:ℝ))) e

private theorem scaleLog {m : ℝ} (hm : 2 ≤ m) :
    |Real.log (m/(m-1))/2| ≤ 2/m ∧
    |1/(2*m) - Real.log (m/(m-1))/2| ≤ 1/m^2 := by
  have hp : 0 < m := by linarith
  have hq : 0 < m-1 := by linarith
  have ht := Real.log_le_sub_one_of_pos (show 0 < m/(m-1) by positivity)
  have hl := Real.log_le_sub_one_of_pos (show 0 < (m/(m-1))⁻¹ by positivity)
  rw [Real.log_inv, inv_div] at hl
  have h₁ : 1/m ≤ Real.log (m/(m-1)) := by
    have hu : (m-1)/m - 1 = -(1/m) := by field_simp; ring
    linarith
  have h₂ : Real.log (m/(m-1)) ≤ 1/(m-1) := by
    have hu : m/(m-1) - 1 = 1/(m-1) := by field_simp; ring
    linarith
  have h₃ : 1/(m-1) ≤ 2/m := by field_simp; linarith
  have h₄ : 1/(m-1) ≤ 1/m + 2/m^2 := by field_simp; nlinarith
  have hz : 0 < 1/m := by positivity
  have hz' : 0 < 1/m^2 := by positivity
  have hh : 1/(2*m) = (1/m)/2 := by ring
  rw [show 2/m^2 = 2*(1/m^2) by ring] at h₄
  rw [abs_le, abs_le]
  constructor <;> constructor <;> linarith

theorem Regular.axisMean (A : Regular S p s g N C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    (hk : K = invConstant C γ) (large : threshold C K ≤ N)
    (i : ι) (active : |g i| = 1) :
    (∀ e ∈ S, |frozen X i (Real.log ((N:ℝ)/(N-1:ℝ))/2) e| ≤ (8*K*C+2)/N) ∧
    |mean S p N (frozen X i (Real.log ((N:ℝ)/(N-1:ℝ))/2))| ≤
      coordDrift C K/(N:ℝ)^2 := by
  have hn : 1 < N := by exact_mod_cast A.size
  have hb := scaleLog (m := (N:ℝ)) (by exact_mod_cast (show 2 ≤ N by omega))
  have hg : g i ≠ 0 := by intro h; simp [h] at active
  have hs : s i = 0 := (mul_eq_zero.mp (A.gauge i)).resolve_right hg
  obtain ⟨step,bias⟩ := A.frozenMean sgn out hk large i hb.1
  refine ⟨step,?_⟩
  rw [axisHalf,active,hs,show (1-0-1/2 : ℝ)/N = 1/(2*N:ℝ) by ring] at bias
  have h := (abs_sub_le _ _ 0).trans (add_le_add bias (by simpa using hb.2))
  rw [sub_zero] at h
  refine h.trans (le_of_eq ?_)
  unfold coordDrift
  ring

theorem Regular.diagonalMean (A : Regular S p s g N C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    (hk : K = invConstant C γ) (large : threshold C K ≤ N)
    (i : ι) (diag : g i = 0) :
    (∀ e ∈ S, |frozen X i 0 e| ≤ (8*K*C+2)/N) ∧
    -(coordDrift C K/(N:ℝ)^2) ≤ mean S p N (frozen X i 0) := by
  obtain ⟨step,bias⟩ := A.frozenMean sgn out hk large i
    (show |(0:ℝ)| ≤ 2/N by rw [abs_zero]; positivity)
  refine ⟨step,?_⟩
  have hs : 0 ≤ 1-s i := by linarith only [A.bal i, (A.toParent.load_bounds i).1]
  have ht : 0 ≤ (1-s i)/N := div_nonneg hs (Nat.cast_nonneg _)
  have hb : (errorCoeff K*C^2+8*K*C+2)/(N:ℝ)^2 ≤ coordDrift C K/(N:ℝ)^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    unfold coordDrift
    linarith
  simp only [axisHalf,diag,abs_zero,zero_div,sub_zero] at bias
  linarith only [hb,ht,(abs_le.mp bias).1]

/-- The signed observable has an upper drift bound. Taking σ = -1
    bounds the lower tail of the original coordinate. Only active axes
    also allow σ = 1. -/
theorem Regular.coordBound (A : Regular S p s g N C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    (hk : K = invConstant C γ) (large : threshold C K ≤ N)
    (i : ι) (σ : ℝ) (sign : σ = -1 ∨ (σ = 1 ∧ |g i| = 1)) :
    (∀ e ∈ S, |coordStep g X N i σ e| ≤ (8*K*C+2)/N) ∧
    mean S p N (coordStep g X N i σ) ≤ coordDrift C K/(N:ℝ)^2 := by
  rcases sgn i with diag|active
  · have hs : σ = -1 := sign.resolve_right (by simp [diag])
    obtain ⟨step,bias⟩ := A.diagonalMean sgn out hk large i diag
    have he : coordStep g X N i σ = fun e => -(frozen X i 0 e) := by
      ext e
      simp [coordStep,axisHalf,diag,hs]
    rw [he]
    constructor
    · simpa only [abs_neg] using step
    · simpa only [mean,mul_neg,sum_neg_distrib,neg_div,neg_neg] using neg_le_neg bias
  · obtain ⟨step,bias⟩ := A.axisMean sgn out hk large i active
    have he : coordStep g X N i σ =
        fun e => σ * frozen X i (Real.log ((N:ℝ)/(N-1:ℝ))/2) e := by
      ext e
      rw [coordStep,axisHalf,active,one_div, inv_mul_eq_div]
    rw [he]
    rcases sign with rfl|⟨rfl,_⟩
    · constructor
      · simpa only [neg_one_mul, abs_neg] using step
      · simp only [mean,neg_one_mul,mul_neg,sum_neg_distrib,neg_div]
        exact neg_le.mpr (abs_le.mp bias).1
    · simpa only [one_mul] using And.intro step (abs_le.mp bias).2

/- On surviving labels take the genuine difference of scaled log
    coordinates. A death contributes zero instead of the log reset. -/
omit [Fintype ι] in
theorem coordStep_eq (g z : ι → ℝ) (X : Finset ι → ι → ℝ) (N : ℕ) (hn : 2 ≤ N)
    (i : ι) (σ : ℝ) (e : Finset ι) :
    coordStep g X N i σ e =
      if i ∈ e then 0 else
        σ * (coord (trim g e) (trim (z+X e) e) (N-1) i - coord g z N i) := by
  by_cases hi : i ∈ e
  · simp [coordStep,frozen,hi]
  · have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
    have hq : 0 < (N:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < N by omega))
    simp only [coordStep,coord,frozen,trim,axisHalf,if_neg hi,Pi.add_apply,Real.log_div hp.ne' hq.ne',
      Nat.cast_sub (show 1 ≤ N by omega),Nat.cast_one]
    ring

/- For a live diagonal, the unscaled log is precisely the log slack. -/
omit [Fintype ι] in
theorem slackStep_eq (g s : ι → ℝ) (X : Finset ι → ι → ℝ) (N : ℕ) (i : ι)
    (diag : g i = 0) (pos : 0 < s i) (σ : ℝ) (e : Finset ι) :
    coordStep g X N i σ e =
      if i ∈ e then 0 else
        σ * (Real.log (nextSlack s e (X e) i) - Real.log (s i)) := by
  by_cases hi : i ∈ e
  · simp [coordStep,frozen,hi]
  · simp [coordStep,frozen,nextSlack,axisHalf,diag,hi,Real.log_mul pos.ne' (Real.exp_pos _).ne']

end QD
end
end PartCoordinates

-- Columns.lean
section PartColumns
/-! Common columns of an ordinary queen support. For each column we
track the column label and four diagonal labels. A tracked object's
weight is the product of the current four diagonal slacks. -/

noncomputable section
namespace QD
open Finset Real

def dWeight {ι : Type} (s : ι → ℝ) (D : Finset ι) := ∏ i ∈ D, s i

theorem Parent.dWeight_bounds {ι : Type} [DecidableEq ι] {S : Board ι}
    {p : Finset ι → ℝ} {s g : ι → ℝ} {m ρ : ℝ} (A : Parent S p s g m ρ)
    (D : Finset ι) : 0 ≤ dWeight s D ∧ dWeight s D ≤ 1 := by
  refine ⟨prod_nonneg (fun i _ => A.slack i),prod_le_one (fun i _ => A.slack i) ?_⟩
  intro i _
  linarith only [A.bal i,(A.load_bounds i).1]

theorem dWeight_next {ι : Type} [DecidableEq ι] (s h : ι → ℝ) {D e : Finset ι}
    (hd : Disjoint D e) :
    dWeight (nextSlack s e h) D = dWeight s D * exp (along h D) := by
  rw [dWeight,dWeight,along,Real.exp_sum,←prod_mul_distrib]
  exact prod_congr rfl fun i hi => if_neg (disjoint_left.mp hd hi)

namespace Queens
variable {n : ℕ} {a b : Fin n} {T : Finset (Square n)} {R U : Finset (Fin n)}
    {P : Finset (Label n) → ℝ} {s z : Label n → ℝ} {C c δ κ : ℝ}

def diags (a b j : Fin n) : Finset (Label n) :=
  {Sum.inr (.inl (diff (a,j))), Sum.inr (.inr (plus (a,j))),
   Sum.inr (.inl (diff (b,j))), Sum.inr (.inr (plus (b,j)))}

def commons (T : Finset (Square n)) (a b : Fin n) : Finset (Fin n) :=
  univ.filter fun j => (a,j) ∈ T ∧ (b,j) ∈ T

@[simp] theorem mem_commons {j : Fin n} :
    j ∈ commons T a b ↔ (a,j) ∈ T ∧ (b,j) ∈ T := by simp [commons]

theorem diags_card (hab : a ≠ b) (j : Fin n) : (diags a b j).card = 4 := by
  have hd : diff (a,j) ≠ diff (b,j) := by
    intro h
    have e := (diff_eq_iff _ _).mp h
    simp only at e
    omega
  have hs : plus (a,j) ≠ plus (b,j) := by
    intro h
    have e := (plus_eq_iff _ _).mp h
    simp only at e
    omega
  simp [diags,hd,hs]

theorem diags_off (R U : Finset (Fin n)) (a b j : Fin n) :
    ∀ i ∈ diags a b j, i ∈ (rows R ∪ cols U)ᶜ := by
  intro i hi
  simp only [diags,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> simp [rows,cols,rowTag,colTag]

theorem diags_signed (R U : Finset (Fin n)) (a b j : Fin n) :
    ∀ i ∈ diags a b j, signed R U i = 0 := by
  intro i hi
  have ho := mem_compl.mp (diags_off R U a b j i hi)
  simp only [mem_union,not_or] at ho
  simp [signed,ho.1,ho.2]

theorem col_not_diag (a b j : Fin n) : colTag j ∉ diags a b j := by
  simp [diags,colTag]

theorem col_active {j : Fin n} (hj : j ∈ U) (R : Finset (Fin n)) :
    signed R U (colTag j) = -1 := by
  simp [signed,colTag,rows,cols,rowTag,hj]

theorem Margins.commons_card (A : Margins T R U P s z C c δ κ) (a b : Fin n) :
    (commons T a b).card ≤ R.card := by
  have hu : commons T a b ⊆ U := fun _ hj => (A.mask _ (mem_commons.mp hj).1).2
  have hc := (axisCards A.regular.toParent (core A.mask P) (fun _ => rfl)).2
  rw [colsCard] at hc
  exact (card_le_card hu).trans_eq (by exact_mod_cast hc)

theorem Margins.dWeight_lower (A : Margins T R U P s z C c δ κ) (hab : a ≠ b) (j : Fin n) :
    δ^4 ≤ dWeight s (diags a b j) := by
  have hl : ∀ i ∈ diags a b j, δ ≤ s i :=
    fun i hi => (A.diag i (diags_off R U a b j i hi)).1
  have ht := prod_le_prod (fun _ _ => A.floor.le) hl
  rw [prod_const,diags_card hab] at ht
  exact ht

lemma jointDisjoint (a b j : Fin n) (x : Square n) :
    Disjoint (insert (colTag j) (diags a b j)) (labels x) ↔
      j ≠ x.2 ∧ diff (a,j) ≠ diff x ∧ plus (a,j) ≠ plus x ∧
        diff (b,j) ≠ diff x ∧ plus (b,j) ≠ plus x := by
  simp [labels,diags,colTag,eq_comm]
  tauto

theorem commons_remove (T : Finset (Square n)) (x : Square n)
    (ha : a ≠ x.1) (hb : b ≠ x.1) :
    commons (remove T x) a b =
    (commons T a b).filter (fun j => Disjoint (insert (colTag j) (diags a b j)) (labels x)) := by
  ext j
  simp only [mem_filter,mem_commons,jointDisjoint,remove]
  tauto


private def diagStrike (V : Finset (Fin n)) (a : Fin n) (x : Square n) :=
  V.filter (fun j => diff (a,j) = diff x) ∪ V.filter (fun j => plus (a,j) = plus x)

private lemma twoStrikes (V : Finset (Fin n)) (a : Fin n) (x : Square n) :
    (diagStrike V a x).card ≤ 2 := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (show (V.filter (fun j => diff (a,j) = diff x)).card ≤ 1 from ?_)
    (show (V.filter (fun j => plus (a,j) = plus x)).card ≤ 1 from ?_)
  · apply card_le_one.mpr
    intro j hj l hl
    have h := (diff_eq_iff (a,j) (a,l)).mp
      ((mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm)
    apply Fin.ext
    simp only at h
    omega
  · apply card_le_one.mpr
    intro j hj l hl
    have h := (plus_eq_iff (a,j) (a,l)).mp
      ((mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm)
    apply Fin.ext
    simp only at h
    omega

/-- This counts losses from a column label or one of four diagonals.
It ignores the deaths of the two test rows, even when either is the pivot. -/
theorem lostFive (V : Finset (Fin n)) (a b : Fin n) (x : Square n) :
    (V.filter (fun j => ¬ Disjoint (insert (colTag j) (diags a b j)) (labels x))).card ≤ 5 := by
  let B := insert x.2 (diagStrike V a x ∪ diagStrike V b x)
  have size : B.card ≤ 5 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add (twoStrikes V a x) (twoStrikes V b x))) 1)
  apply le_trans _ size
  apply card_le_card
  intro j hj
  simp only [mem_filter,jointDisjoint] at hj
  simp only [B,mem_insert,diagStrike,mem_union,mem_filter]
  tauto

end Queens
end QD
end
end PartColumns

-- Frame.lean
section PartFrame
/-! A residual position keeps its actual support and fitted data. -/
noncomputable section
namespace QD.Queens
open Finset Real
structure Frame (n : ℕ) where
  T : Finset (Square n)
  R : Finset (Fin n)
  U : Finset (Fin n)
  P : Finset (Label n) → ℝ
  s : Label n → ℝ
  z : Label n → ℝ

namespace Frame
variable {n : ℕ}
def m (f : Frame n) := f.R.card
def g (f : Frame n) := signed f.R f.U
def law (f : Frame n) (x : Square n) := f.P (labels x)/f.m
def fit (f : Frame n) := logF (support f.T) f.P f.s f.g f.z f.m
def child (f : Frame n) (X : Family n) (x : Square n) : Frame n :=
  ⟨remove f.T x,f.R.erase x.1,f.U.erase x.2,update f.P (X (labels x)),
    nextSlack f.s (labels x) (X (labels x)),trim (f.z+X (labels x)) (labels x)⟩
def atLevel (f : Frame n) (C c δ κ : ℝ) := Margins f.T f.R f.U f.P f.s f.z C c δ κ
def valid (f : Frame n) := ∃ C c δ κ, f.atLevel C c δ κ
def transition (f : Frame n) (C c δ κ : ℝ) (X W : Family n) :=
  Deletion f.T f.R f.U f.P f.s f.z C c δ κ X W
def delta (f : Frame n) (X : Family n) (x : Square n) := change f.T f.R f.U f.P f.s f.z X x

variable {f : Frame n} {C c δ κ : ℝ} {X W : Family n} {x : Square n}
theorem child_m (A : f.valid) (hx : x ∈ f.T) (X : Family n) : (f.child X x).m = f.m-1 := by
  obtain ⟨_,_,_,_,a⟩ := A
  exact (removeSizes (Margins.mask a) hx).1

theorem child_g (f : Frame n) (X : Family n) (x : Square n) :
    (f.child X x).g = trim f.g (labels x) := (trimSigned _ _ _).symm

theorem child_valid (D : f.transition C c δ κ X W) (hx : x ∈ f.T) :
    (f.child X x).valid :=
  ⟨2*C,c/4,min 1 (δ/2),κ/2,Deletion.child D x hx⟩

theorem parent_out (D : f.transition C c δ κ X W) :
    ∀ e ∈ support f.T, Outcome (support f.T) f.P f.s f.g f.z e f.m C (boardK C c δ κ)
      (X e) (W e) := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact Deletion.outcome D x hx

theorem prob (D : f.transition C c δ κ X W) : ∀ i ∈ f.T, 0 ≤ f.law i :=
  fun i hi => (Deletion.positive D i hi).le

theorem norm (D : f.transition C c δ κ X W) : ∑ i ∈ f.T, f.law i = 1 :=
  Deletion.law D

theorem sum_support (f : Frame n) (F : Finset (Label n) → ℝ) :
    ∑ x ∈ f.T, f.law x * F (labels x) = mean (support f.T) f.P f.m F := by
  rw [mean,sumOver]
  simp only [law, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul]
end Frame
end QD.Queens
end
end PartFrame

-- Comparison.lean
section PartComparison
/-! The exact counting law and a local comparison for the ratio of
the true residual count to its balanced predictor. -/
noncomputable section
namespace QD.Queens.Frame
open Finset Real
variable {n : ℕ} {f : Frame n} {C c δ κ : ℝ} {X W : Family n}

def ratio (f : Frame n) := Queens.count f.T f.m / exp f.fit

theorem ratio_nonneg (f : Frame n) : 0 ≤ f.ratio :=
  div_nonneg (count_nonneg _ _) (exp_pos _).le

theorem mass_identity (A : f.valid) (X : Family n) :
    ∑ x ∈ f.T, f.law x * (exp (f.delta X x) * (f.child X x).ratio) = f.ratio := by
  obtain ⟨C,c,δ,κ,h⟩ := A
  have B : Margins f.T f.R f.U f.P f.s f.z C c δ κ := h
  have hn : 0 < f.m := lt_of_lt_of_le (by decide : 0 < 2) B.size
  have hm : 0 < (f.m:ℝ) := by exact_mod_cast hn
  have step (x : Square n) (hx : x ∈ f.T) :
      f.law x * (exp (f.delta X x) * (f.child X x).ratio) =
        Queens.count (remove f.T x) (f.m-1) * (1/((f.m:ℝ)*exp f.fit)) := by
    have pe : 0 < f.P (labels x) := by rw [B.logs x hx]; exact exp_pos _
    change f.law x * (exp ((f.child X x).fit-f.fit-log (f.P (labels x))) *
      (Queens.count (remove f.T x) (f.child X x).m / exp (f.child X x).fit)) = _
    rw [child_m ⟨C,c,δ,κ,h⟩ hx,law,exp_sub,exp_log pe,exp_sub]
    field_simp
  rw [sum_congr rfl step,←sum_mul,count_step _ _ hn,ratio]
  field_simp

def jumpD (C K : ℝ) := |uniformConstant C K| + |biasConstant C K|
def budgetD (C K : ℝ) := |uniformConstant C K| + (jumpD C K)^2

theorem deltaUpper (A : f.atLevel C c δ κ) (D : f.transition C c δ κ X W) :
    UpperStep f.T f.law (fun x => -f.delta X x) f.m
      |uniformConstant C (boardK C c δ κ)| (jumpD C (boardK C c δ κ)) := by
  let K := boardK C c δ κ
  have hm : 1 < (f.m:ℝ) := (Margins.regular A).size
  have hp : 0 < (f.m:ℝ) := by linarith
  constructor
  · intro x hx
    rw [abs_neg]
    have h := (abs_le.mp (Deletion.localError D x hx))
    have y := abs_le.mp (Deletion.localSize D x hx)
    let U := uniformConstant C K
    have u : U/(f.m:ℝ)^2 ≤ |U|/f.m := by
      exact (div_le_div_of_nonneg_right (le_abs_self U) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) hp (by nlinarith only [hm]))
    have v := div_le_div_of_nonneg_right (le_abs_self (biasConstant C K)) hp.le
    unfold delta
    have a1 := div_nonneg (abs_nonneg U) hp.le
    have a2 := div_nonneg (abs_nonneg (biasConstant C K)) hp.le
    rw [jumpD,add_div,abs_le]
    unfold U at u a1
    unfold K at u v a1 a2
    unfold m at u v a1 a2 ⊢
    constructor <;> linarith only [h,y,u,v,a1,a2]
  · have h : |∑ x ∈ f.T, f.law x * f.delta X x| ≤ uniformConstant C K/(2*(f.m:ℝ)^2) :=
      Deletion.expected D
    simp only [mul_neg,sum_neg_distrib]
    refine (neg_le_abs _).trans (h.trans ?_)
    exact (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith [sq_nonneg (f.m:ℝ)]))

theorem compare (A : f.atLevel C c δ κ) (D : f.transition C c δ κ X W)
    (small : jumpD C (boardK C c δ κ) ≤ f.m)
    (L τ : ℝ) (cost : Frame n → ℝ)
    (super : ∑ x ∈ f.T, f.law x * cost (f.child X x) ≤ cost f)
    (children : ∀ x ∈ f.T, reward (τ+allowance L (budgetD C (boardK C c δ κ)) ((f.m:ℝ)-1))
      (cost (f.child X x)) ≤ (f.child X x).ratio) :
    reward (τ+allowance L (budgetD C (boardK C c δ κ)) f.m) (cost f) ≤ f.ratio := by
  have hm : 1 < (f.m:ℝ) := (Margins.regular A).size
  have h := (deltaUpper A D).mgf (prob D) (norm D) (by linarith only [hm]) zero_le_one
    (by simpa only [one_mul] using small)
  simp only [one_mul] at h
  rw [← mass_identity ⟨C,c,δ,κ,A⟩ X]
  refine bellman (prob D) (norm D) ?_ super children
  refine h.trans (Real.exp_le_exp.mpr ?_)
  rw [add_sub_add_left_eq_sub]
  exact allowance_step (show 0 ≤ budgetD C (boardK C c δ κ) by unfold budgetD; positivity) hm

end QD.Queens.Frame
end
end PartComparison

-- Witness.lean
section PartWitness
/-!
One-sided control of a common column. A witness has one column and four
distinct diagonals. Its multiplier is zero on a hit, and on survival is the
product of the four diagonal slack ratios. The loss is bounded using the
number of hits, so a union bound suffices even for multiple hits.
-/

noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] {S : Board ι} {p : Finset ι → ℝ}
    {s g z : ι → ℝ} {C γ K : ℝ} {N : ℕ} {X W : Finset ι → ι → ℝ}

def survFactor (D : Finset ι) (j : ι) (X : Finset ι → ι → ℝ) (e : Finset ι) :=
  if Disjoint (insert j D) e then exp (along (X e) D) else 0

def witnessConstant (C K : ℝ) := 4 * errorCoeff K * C^2 + 160*K*C

/-- The expected hit count before division by the mass of the parent. -/
theorem witness_hits (S : Board ι) (p : Finset ι → ℝ) (F : Finset ι) :
    ∑ e ∈ S, p e * along (chi e) F = ∑ i ∈ F, load S p i := by
  simp only [along, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [load, star, sum_filter, chi, mul_ite]

private theorem factor_point {D e : Finset ι} {j : ι} {r δ : ℝ}
    (hd : D.card = 4) (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hw : ∀ i, |W e i| ≤ r) (he : ∀ i, |X e i - W e i| ≤ δ) :
    1 + along (W e) D ≤
      survFactor D j X e + 4*δ + (1+4*r) * along (chi e) (insert j D) := by
  rw [chi_along]
  by_cases live : Disjoint (insert j D) e
  · have hdiff : |along (X e) D - along (W e) D| ≤ 4*δ := by
      simpa only [along, sum_sub_distrib] using
        bound_along (x:=fun i => X e i - W e i) hd he
    rw [survFactor, if_pos live, disjoint_iff_inter_eq_empty.mp live, card_empty, Nat.cast_zero]
    linarith only [(abs_le.mp hdiff).1, add_one_le_exp (along (X e) D)]
  · have hcnt : (1:ℝ) ≤ ((insert j D ∩ e).card : ℝ) := by
      exact_mod_cast (show 1 ≤ (insert j D ∩ e).card from
        card_pos.mpr (not_disjoint_iff_nonempty_inter.mp live))
    rw [survFactor, if_neg live]
    have hmul := mul_le_mul_of_nonneg_left hcnt (show 0 ≤ 1 + 4*r by positivity)
    linarith only [hmul, hδ, (abs_le.mp (bound_along hd hw)).2]

variable [Fintype ι]

theorem Regular.survStep (A : Regular S p s g N C γ)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    (hk : K = invConstant C γ) (large : threshold C K ≤ N)
    (D : Finset ι) (j : ι) (hd : D.card = 4) (e : Finset ι) (he : e ∈ S) :
    (Disjoint (insert j D) e → |survFactor D j X e - 1| ≤ 8*(8*K*(C/N))) ∧
    (¬ Disjoint (insert j D) e → survFactor D j X e = 0) := by
  refine ⟨fun live => ?_, fun hit => if_neg hit⟩
  have hb := (A.parameters large hk).2.2.1
  have ht := bound_along hd (out e he).step.small
  rw [survFactor, if_pos live]
  exact (abs_exp_sub_one_le (by linarith : |along (X e) D| ≤ 1)).trans
    (by linarith only [ht])

theorem Regular.witness_response (A : Regular S p s g N C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    (D : Finset ι) (hgD : ∀ i ∈ D, g i = 0) :
    ∑ e ∈ S, p e * along (W e) D = ∑ i ∈ D, load S p i := by
  simp only [along, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have resp := congrFun (A.response_sum sgn W (fun b hb => (out b hb).step.response)) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mul_sub,
    sum_sub_distrib, axisHalf, hgD i hi, abs_zero, zero_div] at resp
  have heq : ∑ b ∈ S, p b * chi b i = load S p i := by
    simp [load, star, sum_filter, chi, mul_ite]
  linarith only [resp, heq]

/-- The diagonal contribution cancels to first order. Only the column
loss 1/N remains, up to a dimension-free O(1/N²) one-sided error. -/
theorem Regular.survMean (A : Regular S p s g N C γ)
    (sgn : ∀ i, g i = 0 ∨ |g i| = 1)
    (out : ∀ e ∈ S, Outcome S p s g z e N C K (X e) (W e))
    (hk : K = invConstant C γ) (large : threshold C K ≤ N)
    (D : Finset ι) (j : ι) (hd : D.card = 4) (hj : j ∉ D)
    (hgj : g j ≠ 0) (hgD : ∀ i ∈ D, g i = 0) :
    1 - 1/(N:ℝ) - witnessConstant C K/(N:ℝ)^2 ≤ mean S p N (survFactor D j X) := by
  let r := 8*K*(C/N)
  let δ := errorCoeff K * (C/N)^2
  have hm : 0 < (N:ℝ) := by linarith only [A.size]
  have hc : 0 < C := by linarith only [A.cap]
  have hK := (A.parameters large hk).1
  have hr : 0 ≤ r := by unfold r; positivity
  have hδ : 0 ≤ δ := by unfold δ errorCoeff; positivity
  have hj1 : load S p j = 1 := by
    have h₀ := (mul_eq_zero.mp (A.gauge j)).resolve_right hgj
    linarith only [h₀, A.bal j]
  have sumD : ∑ i ∈ D, load S p i ≤ 4 := by
    have ht := sum_le_card_nsmul D (load S p) 1 (fun i _ => (A.toParent.load_bounds i).2)
    simpa [hd] using ht
  have point (e : Finset ι) (he : e ∈ S) :
      p e + p e * along (W e) D ≤
      p e * survFactor D j X e + p e * (4*δ) +
      (1+4*r) * (p e * along (chi e) (insert j D)) := by
    have H := factor_point (X:=X) (W:=W) (j:=j) hd hr hδ
      (out e he).step.linear (out e he).step.error
    linarith only [mul_le_mul_of_nonneg_left H (A.weights e he).1]
  have HH := sum_le_sum point
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum,
    A.total, A.witness_response sgn out D hgD, witness_hits, sum_insert hj, hj1] at HH
  have hl : (N:ℝ) - 1 - (4*N*δ + 20*r) ≤ ∑ e ∈ S, p e * survFactor D j X e := by
    linarith only [HH, mul_le_mul_of_nonneg_left sumD hr]
  rw [mean, le_div_iff₀ hm]
  apply le_trans _ hl
  apply le_of_eq
  unfold witnessConstant δ r
  field_simp
  ring
end QD
end
end PartWitness

-- Aggregate.lean
section PartAggregate
/-! Common-column weight on a residual ordinary chessboard. The proxy post
uses the original test rows also when they die on the next step. For two
surviving test rows it is exactly the overlap on the child. -/
noncomputable section
namespace QD.Queens
open Finset Real
variable {n : ℕ} {a b : Fin n} {T : Finset (Square n)} {R U : Finset (Fin n)}
    {P : Finset (Label n) → ℝ} {s z : Label n → ℝ} {C c δ κ : ℝ} {X W : Family n}

def overlap (T : Finset (Square n)) (s : Label n → ℝ) (N : ℕ) (a b : Fin n) :=
  (∑ j ∈ commons T a b, dWeight s (diags a b j)) / (N : ℝ)

def post (T : Finset (Square n)) (s : Label n → ℝ) (N : ℕ) (a b : Fin n)
    (X : Family n) (x : Square n) :=
  (∑ j ∈ commons T a b, dWeight s (diags a b j) *
    survFactor (diags a b j) (colTag j) X (labels x)) / ((N:ℝ)-1)

def overlapDrift (C K : ℝ) := 2*witnessConstant C K
def overlapJump (C K : ℝ) := 12 + 128*K*C

theorem post_eq (T : Finset (Square n)) (s : Label n → ℝ) (N : ℕ)
    (X : Family n) (x : Square n) (ha : a ≠ x.1) (hb : b ≠ x.1) (hN : 1 ≤ N) :
    post T s N a b X x =
      overlap (remove T x) (nextSlack s (labels x) (X (labels x))) (N-1) a b := by
  rw [overlap, post, commons_remove _ _ ha hb, Nat.cast_sub hN, Nat.cast_one, sum_filter]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases hd : Disjoint (insert (colTag j) (diags a b j)) (labels x)
  · rw [survFactor, if_pos hd, if_pos hd]
    exact (dWeight_next s (X (labels x)) (disjoint_left.mpr
      fun _ hi => disjoint_left.mp hd (mem_insert_of_mem hi))).symm
  · rw [survFactor, if_neg hd, if_neg hd, mul_zero]

theorem Margins.overlap_bounds (A : Margins T R U P s z C c δ κ) (hab : a ≠ b) :
    0 ≤ QD.Queens.overlap T s R.card a b ∧
    QD.Queens.overlap T s R.card a b ≤ (commons T a b).card / (R.card:ℝ) ∧
    δ^4 * ((commons T a b).card / (R.card:ℝ)) ≤ QD.Queens.overlap T s R.card a b := by
  have B := A.regular.toParent
  have hm : 0 ≤ (R.card:ℝ) := Nat.cast_nonneg _
  unfold QD.Queens.overlap
  refine ⟨div_nonneg (sum_nonneg fun j _ => (B.dWeight_bounds _).1) hm, ?_, ?_⟩
  · apply div_le_div_of_nonneg_right _ hm
    simpa using sum_le_card_nsmul (commons T a b) (fun j => dWeight s (diags a b j))
      1 (fun j _ => (B.dWeight_bounds _).2)
  · rw [← mul_div_assoc, mul_comm (δ^4)]
    apply div_le_div_of_nonneg_right _ hm
    simpa using sum_le_sum (s:=commons T a b) (fun j _ => A.dWeight_lower hab j)

private lemma aggregate_outcomes (L : Deletion T R U P s z C c δ κ X W) :
    ∀ e ∈ support T, Outcome (support T) P s (signed R U) z e R.card
      C (boardK C c δ κ) (X e) (W e) := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact L.outcome x hx

private lemma aggregate_jump {m y z k : ℝ} (hm : 2 ≤ m)
    (h₁ : 0 ≤ y/m) (h₂ : y/m ≤ 1) (h₃ : |y-z| ≤ k) :
    |y/m - z/(m-1)| ≤ (2+2*k)/m := by
  have hp : 0 < m := by linarith
  have hq : 0 < m-1 := by linarith
  have hk : 0 ≤ k := (abs_nonneg _).trans h₃
  have eq : y/m - z/(m-1) = ((y-z) - y/m)/(m-1) := by field_simp; ring
  rw [eq, abs_div, abs_of_pos hq]
  calc
    _ ≤ (k + 1)/(m-1) := div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add h₃ ((abs_of_nonneg h₁).trans_le h₂))) hq.le
    _ ≤ _ := by
      field_simp
      nlinarith

theorem Margins.overlap_jump (A : Margins T R U P s z C c δ κ)
    (large : big C (boardK C c δ κ) ≤ R.card)
    (L : Deletion T R U P s z C c δ κ X W) (hab : a ≠ b) (x : Square n) (hx : x ∈ T) :
    |QD.Queens.overlap T s R.card a b - post T s R.card a b X x| ≤
      overlapJump C (boardK C c δ κ) / R.card := by
  let K := boardK C c δ κ
  let m := (R.card:ℝ)
  let r := 8*K*(C/m)
  let J := commons T a b
  let wt := fun j => dWeight s (diags a b j)
  let live := fun j => Disjoint (insert (colTag j) (diags a b j)) (labels x)
  let Z := fun j => survFactor (diags a b j) (colTag j) X (labels x)
  have size : 2 ≤ m := by unfold m; exact_mod_cast A.size
  have hm : 0 < m := by linarith
  have B := A.regular
  have big₁ := (max_le_iff.mp large).1
  have hk : 0 < K := (B.parameters big₁ rfl).1
  have hc : 0 < C := by linarith [A.caps]
  have hr : 0 ≤ r := by unfold r; positivity
  have hcard : (J.card:ℝ) ≤ m := by unfold J m; exact_mod_cast A.commons_card a b
  have pt (j) (_ : j ∈ J) :
      |wt j - wt j * Z j| ≤ 8*r + (if ¬ live j then (1:ℝ) else 0) := by
    have H := B.survStep (aggregate_outcomes L) rfl big₁ (diags a b j) (colTag j)
      (diags_card hab j) (labels x) (mem_image_of_mem _ hx)
    have hw : 0 ≤ wt j ∧ wt j ≤ 1 := B.toParent.dWeight_bounds _
    by_cases hj : live j
    · rw [if_neg (not_not.mpr hj), add_zero, abs_sub_comm, ← mul_sub_one, abs_mul,
        abs_of_nonneg hw.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans (H.1 hj)
    · rw [if_pos hj, show Z j = 0 from H.2 hj, mul_zero, sub_zero, abs_of_nonneg hw.1]
      linarith only [hr,hw.2]
  have jump : |(∑ j ∈ J, wt j) - ∑ j ∈ J, wt j * Z j| ≤ 5 + 64*K*C := by
    rw [← sum_sub_distrib]
    apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum pt)).trans
    have lost : ((J.filter (fun j => ¬ live j)).card:ℝ) ≤ 5 := by
      unfold live
      exact_mod_cast lostFive J a b x
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have eq : m * (8*r) = 64*K*C := by unfold r; field_simp; norm_num
    linarith only [lost,eq,mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 8*r)]
  obtain ⟨hl,hu,_⟩ := A.overlap_bounds hab
  have hu' := hu.trans ((div_le_iff₀ hm).mpr (by rw [one_mul]; exact hcard) : (J.card:ℝ)/m ≤ 1)
  apply (aggregate_jump size hl hu' jump).trans
  unfold overlapJump K m
  exact le_of_eq (by ring)

private lemma aggregate_mean {m y z k : ℝ} (hm : 2 ≤ m)
    (hy : y ≤ m) (hk : 0 ≤ k) (h : (1-1/m-k/m^2)*y ≤ z) :
    y/m - z/(m-1) ≤ (2*k)/m^2 := by
  have hp : 0 < m := by linarith
  have hq : 0 < m-1 := by linarith
  have eq : y/m*(m-1) = (1-1/m)*y := by field_simp
  have hc : k/m^2*y ≤ (2*k)/m^2*(m-1) := by
    rw [show (2*k)/m^2*(m-1) = k/m^2*(2*(m-1)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [sub_le_comm, le_div_iff₀ hq]
  linarith only [h,eq,hc]

theorem Margins.overlap_step (A : Margins T R U P s z C c δ κ)
    (large : big C (boardK C c δ κ) ≤ R.card)
    (L : Deletion T R U P s z C c δ κ X W) (hab : a ≠ b) :
    UpperStep T (fun x => P (labels x)/R.card)
      (fun x => QD.Queens.overlap T s R.card a b - post T s R.card a b X x) R.card
      (overlapDrift C (boardK C c δ κ)) (overlapJump C (boardK C c δ κ)) := by
  refine ⟨A.overlap_jump large L hab, ?_⟩
  let K := boardK C c δ κ
  let m := (R.card:ℝ)
  let J := commons T a b
  let wt := fun j => dWeight s (diags a b j)
  let Z := fun j => survFactor (diags a b j) (colTag j) X
  let prob := fun x => P (labels x) / m
  let k := witnessConstant C K
  let base := 1 - 1/m - k/m^2
  have size : 2 ≤ m := by unfold m; exact_mod_cast A.size
  have hm : 0 < m := by linarith
  have B := A.regular
  have big₁ := (max_le_iff.mp large).1
  have hk : 0 < K := (B.parameters big₁ rfl).1
  have hc : 0 < C := by linarith [A.caps]
  have hk₀ : 0 ≤ k := by unfold k witnessConstant errorCoeff; positivity
  have hcard : (J.card:ℝ) ≤ m := by unfold J m; exact_mod_cast A.commons_card a b
  have hwt : ∑ j ∈ J, wt j ≤ m := by
    apply le_trans _ hcard
    simpa using sum_le_card_nsmul J wt 1 (fun j _ => (B.toParent.dWeight_bounds _).2)
  have col (j : Fin n) (hj : j ∈ J) : base ≤ ∑ x ∈ T, prob x * Z j (labels x) := by
    have hu := (A.mask _ (mem_commons.mp hj).1).2
    have hg : signed R U (colTag j) ≠ 0 := by rw [col_active hu R]; norm_num
    have aux := B.survMean (signedValues R U) (aggregate_outcomes L) rfl big₁
      (diags a b j) (colTag j) (diags_card hab j) (col_not_diag a b j) hg
      (diags_signed R U a b j)
    apply aux.trans_eq
    rw [mean, sumOver]
    unfold prob m Z
    simp only [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun x _ => by ring
  have raw : base * (∑ j ∈ J, wt j) ≤
      ∑ x ∈ T, prob x * ∑ j ∈ J, wt j * Z j (labels x) := by
    simp only [mul_sum]
    rw [sum_comm (s:=T)]
    apply sum_le_sum
    intro j hj
    have hw : 0 ≤ wt j := (B.toParent.dWeight_bounds _).1
    rw [mul_comm base]
    apply (mul_le_mul_of_nonneg_left (col j hj) hw).trans_eq
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have law : ∑ x ∈ T, prob x = 1 := L.law
  change (∑ x ∈ T, prob x * ((∑ j ∈ J, wt j) / m -
    (∑ j ∈ J, wt j * Z j (labels x))/(m-1))) ≤ (2*k)/m^2
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, law, one_mul]
  simp only [← mul_div_assoc]
  have hsum (f : Square n → ℝ) :
      ∑ x ∈ T, f x / (m-1) = (∑ x ∈ T, f x)/(m-1) := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [hsum]
  exact aggregate_mean size hwt hk₀ raw

theorem Margins.overlap_charge (A : Margins T R U P s z C c δ κ)
    (large : big C (boardK C c δ κ) ≤ R.card)
    (L : Deletion T R U P s z C c δ κ X W) (hab : a ≠ b)
    (floor : ℝ) {lam budget cutoff : ℝ} (hl : 0 ≤ lam)
    (small : lam * overlapJump C (boardK C c δ κ) ≤ R.card)
    (hu : 0 ≤ budget)
    (hU : lam * overlapDrift C (boardK C c δ κ) +
      (lam * overlapJump C (boardK C c δ κ))^2 ≤ budget) :
    (∑ x ∈ T, P (labels x)/R.card *
       charge cutoff budget ((R.card:ℝ)-1) (lam * (floor - post T s R.card a b X x))) ≤
      charge cutoff budget R.card (lam * (floor - QD.Queens.overlap T s R.card a b)) := by
  have H := (A.overlap_step large L hab).charge_le
    (L:=cutoff) (x:=lam * (floor - QD.Queens.overlap T s R.card a b))
    (fun x hx => (L.positive x hx).le) L.law A.regular.size hl small hu hU
  refine le_trans (le_of_eq ?_) H
  refine sum_congr rfl fun x _ => ?_
  congr 2
  ring

end QD.Queens
end
end PartAggregate

-- PairCosts.lean
section PartPairCosts
/-! Exponential charges for the common columns of distinct active rows.
The charge disappears once either row has been deleted. -/
noncomputable section
namespace QD.Queens.Frame
open Finset Real
variable {n : ℕ} {f : Frame n} {C c δ κ L b V : ℝ} {X W : Family n}

def pairCost (f : Frame n) (L κ b V : ℝ) (i j : Fin n) :=
  if i ∈ f.R ∧ j ∈ f.R ∧ i ≠ j then
    charge L V f.m (b*(κ - overlap f.T f.s f.m i j))
  else 0

def pairsCost (f : Frame n) (L κ b V : ℝ) := ∑ i, ∑ j, f.pairCost L κ b V i j

lemma pair_nn (f : Frame n) (i j : Fin n) : 0 ≤ f.pairCost L κ b V i j := by
  unfold pairCost
  split
  · exact (exp_pos _).le
  · exact le_rfl

lemma pairs_nn (f : Frame n) : 0 ≤ f.pairsCost L κ b V :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => pair_nn f i j

theorem pair_step (A : f.atLevel C c δ κ) (D : f.transition C c δ κ X W)
    (large : big C (boardK C c δ κ) ≤ f.m)
    (hb : 0 ≤ b) (small : b * overlapJump C (boardK C c δ κ) ≤ f.m) (hv : 0 ≤ V)
    (budget : b * overlapDrift C (boardK C c δ κ) + (b * overlapJump C (boardK C c δ κ))^2 ≤ V)
    (L : ℝ) (i j : Fin n) :
    ∑ x ∈ f.T, f.law x * (f.child X x).pairCost L κ b V i j ≤ f.pairCost L κ b V i j := by
  by_cases active : i ∈ f.R ∧ j ∈ f.R ∧ i ≠ j
  · rw [pairCost, if_pos active]
    have H := Margins.overlap_charge A large D active.2.2 κ (cutoff:=L) hb small hv budget
    refine le_trans (sum_le_sum ?_) H
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (prob D x hx)
    rw [pairCost]
    split
    next hc =>
      have hi : i ≠ x.1 := (mem_erase.mp hc.1).1
      have hj : j ≠ x.1 := (mem_erase.mp hc.2.1).1
      have hn : 2 ≤ f.m := Margins.size A
      have hm : 1 ≤ f.m := by omega
      change charge L V (f.child X x).m
        (b*(κ - overlap (f.child X x).T (f.child X x).s (f.child X x).m i j)) ≤
        charge L V ((f.m:ℝ)-1) (b*(κ - post f.T f.s f.m i j X x))
      rw [child_m ⟨C,c,δ,κ,A⟩ hx, Nat.cast_sub hm, Nat.cast_one, post_eq _ _ _ _ _ hi hj hm]
      exact le_rfl
    next => exact (exp_pos _).le
  · rw [pairCost, if_neg active]
    apply sum_nonpos
    intro x _
    have dead : ¬ (i ∈ (f.child X x).R ∧ j ∈ (f.child X x).R ∧ i ≠ j) := by
      intro h
      exact active ⟨(mem_erase.mp h.1).2,(mem_erase.mp h.2.1).2,h.2.2⟩
    rw [pairCost, if_neg dead, mul_zero]

theorem pairs_step (A : f.atLevel C c δ κ) (D : f.transition C c δ κ X W)
    (large : big C (boardK C c δ κ) ≤ f.m)
    (hb : 0 ≤ b) (small : b * overlapJump C (boardK C c δ κ) ≤ f.m) (hv : 0 ≤ V)
    (budget : b * overlapDrift C (boardK C c δ κ) + (b * overlapJump C (boardK C c δ κ))^2 ≤ V)
    (L : ℝ) :
    ∑ x ∈ f.T, f.law x * (f.child X x).pairsCost L κ b V ≤ f.pairsCost L κ b V := by
  simp only [pairsCost,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  exact sum_le_sum fun j _ => pair_step A D large hb small hv budget L i j

theorem pairs_of_cost (A : f.valid) (htL : 0 < L) (hl : L ≤ f.m)
    (hb : 0 ≤ b) (hv : 0 ≤ V) (h : f.pairsCost L κ b V < 1) :
    ∀ i ∈ f.R, ∀ j ∈ f.R, i ≠ j → κ * f.m ≤ ((commons f.T i j).card : ℝ) := by
  intro i hi j hj hij
  have hp : f.pairCost L κ b V i j < 1 := by
    apply lt_of_le_of_lt _ h
    apply le_trans (single_le_sum (f:=fun a => f.pairCost L κ b V i a)
      (fun a _ => pair_nn f i a) (mem_univ j))
    exact single_le_sum (f:=fun a => ∑ y, f.pairCost L κ b V a y)
      (fun a _ => sum_nonneg fun y _ => pair_nn f a y) (mem_univ i)
  rw [pairCost, if_pos ⟨hi,hj,hij⟩, charge, exp_lt_one_iff] at hp
  have hall : 0 ≤ allowance L V f.m :=
    mul_nonneg hv (sub_nonneg.mpr (one_div_le_one_div_of_le htL hl))
  have hk : κ ≤ overlap f.T f.s f.m i j := by
    by_contra! hgt
    have hn := mul_nonneg hb (sub_nonneg.mpr hgt.le)
    linarith only [hp,hn,hall]
  obtain ⟨_,_,_,_,a⟩ := A
  have hm := htL.trans_le hl
  apply (le_div_iff₀ hm).mp
  exact hk.trans (Margins.overlap_bounds a hij).2.1

theorem pairs_initial {C₀ c₀ δ₀ κ₀ : ℝ} (A : f.atLevel C₀ c₀ δ₀ κ₀)
    (full : f.T = univ) (size : f.m = n) (hb : 0 ≤ b) (hv : 0 ≤ V) :
    f.pairsCost L κ b V ≤ (n:ℝ)^2 * exp (V/L + b*(κ-δ₀^4)) := by
  have hm : 0 < (f.m:ℝ) := by
    have hh : 1 < (f.m:ℝ) := (Margins.regular A).size
    linarith
  have hallow : allowance L V f.m ≤ V/L := by
    have h₀ : 0 ≤ V*(1/(f.m:ℝ)) := by positivity
    rw [allowance, mul_sub, ← mul_div_assoc, mul_one]
    exact sub_le_self _ h₀
  have point (i j : Fin n) :
      f.pairCost L κ b V i j ≤ exp (V/L + b*(κ-δ₀^4)) := by
    unfold pairCost
    split
    next hc =>
      have he : (commons f.T i j).card = f.R.card := by
        change _ = f.m
        rw [size, full]
        simp [commons]
      have h₀ : δ₀^4 ≤ overlap f.T f.s f.m i j := by
        have h₁ := (Margins.overlap_bounds A hc.2.2).2.2
        rw [he, div_self (show (f.R.card:ℝ) ≠ 0 from hm.ne'), mul_one] at h₁
        exact h₁
      rw [charge, exp_le_exp]
      exact add_le_add hallow (mul_le_mul_of_nonneg_left (sub_le_sub_left h₀ κ) hb)
    next => exact (exp_pos _).le
  have hs := sum_le_sum (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun j _ => point i j))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [sq, mul_assoc]
  exact hs
end QD.Queens.Frame
end
end PartPairCosts

-- Shape.lean
section PartShape
/-! Recover usable regularity from log coordinates and distinct-row
overlap. The complement includes all inactive labels as well as diagonals. -/

noncomputable section
namespace QD.Queens.Frame
open Finset Real
variable {n : ℕ} {f : Frame n} {t κ : ℝ}

def bounds (f : Frame n) (t : ℝ) :=
  ∀ i, |coord f.g f.z f.m i| ≤ t

theorem off_axes (f : Frame n) (i : Label n) :
    f.g i = 0 ↔ i ∈ (rows f.R ∪ cols f.U)ᶜ := by
  by_cases hr : i ∈ rows f.R
  · have hc : i ∉ cols f.U := disjoint_left.mp (axisDisjoint _ _) hr
    simp [g,signed,hr,hc]
  · by_cases hc : i ∈ cols f.U <;> simp [g,signed,hr,hc]

theorem coord_nonpos (A : f.valid) (i : Label n) (hi : f.g i = 0) :
    coord f.g f.z f.m i ≤ 0 := by
  obtain ⟨_,_,_,_,a⟩ := A
  unfold atLevel at a
  simp only [coord,axisHalf,hi,abs_zero,zero_div,zero_mul,add_zero]
  rw [← Real.exp_le_one_iff,← (a.diag i ((f.off_axes i).mp hi)).2]
  linarith only [a.bal i,(a.regular.toParent.load_bounds i).1]

theorem along_coord (A : f.valid) (x : Square n) (hx : x ∈ f.T) :
    along (coord f.g f.z f.m) (labels x) = along f.z (labels x) + log (f.m : ℝ) := by
  obtain ⟨_,_,_,_,a⟩ := A
  have hc : ∑ i ∈ labels x, |f.g i| = 2 :=
    axesCount (Margins.mask a) _ (mem_image_of_mem labels hx)
  simp only [along,coord,axisHalf,div_eq_mul_inv,sum_add_distrib,← sum_mul,hc]
  ring

theorem bounded_weights (A : f.valid) (B : f.bounds t) (x : Square n) (hx : x ∈ f.T) :
    exp (-(4*t))/f.m ≤ f.P (labels x) ∧ f.P (labels x) ≤ exp (4*t)/f.m := by
  have h : |along (coord f.g f.z f.m) (labels x)| ≤ 4*t := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ labels x, t := sum_le_sum (fun i _ => B i)
      _ = 4*t := by simp
  rw [along_coord A x hx,abs_le] at h
  obtain ⟨_,_,_,_,a⟩ := A
  unfold atLevel at a
  have hm : 0 < (f.m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) a.size)
  rw [a.logs x hx,← exp_log hm,← exp_sub,← exp_sub,exp_le_exp,exp_le_exp]
  constructor <;> linarith only [h]

theorem atLevel_of_bounds (A : f.valid) (B : f.bounds t) (ht : 0 < t)
    (pairs : ∀ i ∈ f.R, ∀ j ∈ f.R, i ≠ j → κ * f.m ≤ ((commons f.T i j).card:ℝ))
    (hk : 0 < κ) :
    f.atLevel (Real.exp (4*t)) (Real.exp (-(4*t))) (Real.exp (-t)) κ := by
  have hw := bounded_weights A B
  obtain ⟨_,_,_,_,a⟩ := A
  unfold atLevel at a
  refine ⟨a.mask,a.size,one_le_exp_iff.mpr (by positivity),exp_pos _,exp_pos _,hk,
    a.bal,a.axis,?_,a.logs,hw,?_⟩
  · intro i hi
    have hs := (a.diag i hi).2
    have hg := (f.off_axes i).mpr hi
    refine ⟨?_,hs⟩
    rw [hs,exp_le_exp]
    simpa [coord,axisHalf,hg] using (abs_le.mp (B i)).1
  · intro i hi j hj
    have sz : κ * f.m ≤ ((commons f.T i j).card:ℝ) := by
      by_cases he : i = j
      · subst j
        have other : ∃ k ∈ f.R, i ≠ k := by
          obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp a.size
          by_cases h : i = x
          · exact ⟨y,hy,h.symm ▸ ne⟩
          · exact ⟨x,hx,h⟩
        obtain ⟨k,hk',ne⟩ := other
        have sub : commons f.T i k ⊆ commons f.T i i := by
          intro c hc
          exact mem_commons.mpr ⟨(mem_commons.mp hc).1,(mem_commons.mp hc).1⟩
        exact (pairs i hi k hk' ne).trans (Nat.cast_le.mpr (card_le_card sub))
      · exact pairs i hi j hj he
    exact ⟨commons f.T i j,fun _ h => (a.mask _ (mem_commons.mp h).1).2,
      sz,fun _ h => mem_commons.mp h⟩

end QD.Queens.Frame
end
end PartShape

-- Level.lean
section PartLevel
/-! A coordinate disappears from the sum when its last incident square
disappears. Both tails are needed on the axes, only the lower tail elsewhere. -/
noncomputable section
namespace QD.Queens.Frame
open Finset Real
variable {n : ℕ} {f : Frame n} {C c δ κ L t b V : ℝ} {X W : Family n}

def watch (f : Frame n) (i : Label n) (σ : ℝ) :=
  (∃ x ∈ f.T, i ∈ labels x) ∧ (σ = -1 ∨ (σ = 1 ∧ |f.g i| = 1))

open scoped Classical in
def levelCost (f : Frame n) (L t b V : ℝ) (i : Label n) (σ : ℝ) :=
  if f.watch i σ then charge L V f.m (b*(σ*coord f.g f.z f.m i-t)) else 0

def levels (f : Frame n) (L t b V : ℝ) :=
  ∑ i, (f.levelCost L t b V i (-1) + f.levelCost L t b V i 1)

lemma level_nn (f : Frame n) (i : Label n) (σ : ℝ) : 0 ≤ f.levelCost L t b V i σ := by
  unfold levelCost
  split
  · exact (exp_pos _).le
  · exact le_rfl

lemma levels_nn (f : Frame n) : 0 ≤ f.levels L t b V :=
  sum_nonneg fun i _ => add_nonneg (level_nn f i _) (level_nn f i _)

lemma watch_child (f : Frame n) (X : Family n) (x : Square n) (i : Label n) (σ : ℝ)
    (h : (f.child X x).watch i σ) : f.watch i σ ∧ i ∉ labels x := by
  obtain ⟨⟨y,hy,hi⟩,hσ⟩ := h
  have hh : labels y ∈ kept (support f.T) (labels x) := by
    rw [delete]
    exact mem_image_of_mem _ hy
  have ne := disjoint_left.mp (mem_filter.mp hh).2 hi
  rw [child_g,trim,if_neg ne] at hσ
  exact ⟨⟨⟨y,(mem_filter.mp hy).1,hi⟩,hσ⟩,ne⟩

theorem level_step (A : f.atLevel C c δ κ) (D : f.transition C c δ κ X W)
    (large : big C (boardK C c δ κ) ≤ f.m)
    (hb : 0 ≤ b) (small : b*(8*boardK C c δ κ*C+2) ≤ f.m) (hv : 0 ≤ V)
    (budget : b*coordDrift C (boardK C c δ κ) + (b*(8*boardK C c δ κ*C+2))^2 ≤ V)
    (L t : ℝ) (i : Label n) (σ : ℝ) :
    ∑ x ∈ f.T, f.law x * (f.child X x).levelCost L t b V i σ ≤ f.levelCost L t b V i σ := by
  classical
  by_cases hw : f.watch i σ
  · have R := Margins.regular A
    have hm : 1 < (f.m:ℝ) := R.size
    let Y := fun x => coordStep f.g X f.m i σ (labels x)
    have S : UpperStep f.T f.law Y f.m (coordDrift C (boardK C c δ κ))
        (8*boardK C c δ κ*C+2) := by
      obtain ⟨hs,hd⟩ := R.coordBound (signedValues _ _) (parent_out D) rfl
        (max_le_iff.mp large).1 i σ hw.2
      refine ⟨fun x hx => hs _ (mem_image_of_mem _ hx),?_⟩
      rw [show (∑ x ∈ f.T, f.law x*Y x) = _ from f.sum_support (coordStep f.g X f.m i σ)]
      exact hd
    rw [levelCost,if_pos hw]
    refine le_trans (sum_le_sum ?_) (S.charge_le (prob D) (norm D) hm hb small hv budget)
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (prob D x hx)
    rw [levelCost]
    split
    next hc =>
      have ne := (watch_child f X x i σ hc).2
      have hn : 2 ≤ f.m := Margins.size A
      unfold Y
      rw [coordStep_eq _ _ _ _ hn,if_neg ne,child_g,child_m ⟨C,c,δ,κ,A⟩ hx,Nat.cast_sub (by omega : 1 ≤ f.m),Nat.cast_one]
      change charge L V _ (b*(σ*coord (trim f.g (labels x)) (trim (f.z+X (labels x)) (labels x))
        (f.m-1) i-t)) ≤ _
      exact le_of_eq (congrArg (charge L V ((f.m:ℝ)-1)) (by ring))
    next => exact (exp_pos _).le
  · rw [levelCost,if_neg hw]
    exact sum_nonpos fun x _ => by
      rw [levelCost,if_neg (fun h => hw (watch_child f X x i σ h).1),mul_zero]

theorem levels_step (A : f.atLevel C c δ κ) (D : f.transition C c δ κ X W)
    (large : big C (boardK C c δ κ) ≤ f.m)
    (hb : 0 ≤ b) (small : b*(8*boardK C c δ κ*C+2) ≤ f.m) (hv : 0 ≤ V)
    (budget : b*coordDrift C (boardK C c δ κ) + (b*(8*boardK C c δ κ*C+2))^2 ≤ V)
    (L t : ℝ) :
    ∑ x ∈ f.T, f.law x * (f.child X x).levels L t b V ≤ f.levels L t b V := by
  simp only [levels,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  simp only [mul_add,sum_add_distrib]
  exact add_le_add (level_step A D large hb small hv budget L t i (-1))
    (level_step A D large hb small hv budget L t i 1)
end QD.Queens.Frame
end
end PartLevel

-- Barrier.lean
section PartBarrier
/-! Initial and stopping estimates for the coordinate cost. -/

noncomputable section
namespace QD.Queens.Frame
open Finset Real
variable {n : ℕ} {f : Frame n} {L t t₀ b V : ℝ}

theorem inactive (A : f.valid) (i : Label n) (absent : ¬∃ x ∈ f.T, i ∈ labels x) :
    f.s i = 1 ∧ f.g i = 0 ∧ f.z i = 0 := by
  obtain ⟨_,_,_,_,a⟩ := A
  unfold atLevel at a
  have hh : load (support f.T) f.P i = 0 := by
    apply sum_eq_zero
    intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact (absent ⟨x,hx,h⟩).elim
  have hs : f.s i = 1 := by simpa [hh] using a.bal i
  have hp : i ∈ (rows f.R ∪ cols f.U)ᶜ := by
    apply mem_compl.mpr
    intro hi
    exact one_ne_zero (hs.symm.trans (a.axis i hi))
  exact ⟨hs,(f.off_axes i).mpr hp,(exp_eq_one_iff _).mp ((a.diag i hp).2.symm.trans hs)⟩

theorem bounds_of_levels (A : f.valid) (ht : 0 < t) (hL : 0 < L)
    (hl : L ≤ (f.m:ℝ)) (hb : 0 ≤ b) (hv : 0 ≤ V) (h : f.levels L t b V < 1) :
    f.bounds t := by
  classical
  intro i
  by_cases live : ∃ x ∈ f.T, i ∈ labels x
  · have hs : f.levelCost L t b V i (-1) + f.levelCost L t b V i 1 < 1 :=
      lt_of_le_of_lt (single_le_sum (f := fun j =>
        f.levelCost L t b V j (-1) + f.levelCost L t b V j 1)
        (fun j _ => add_nonneg (f.level_nn j _) (f.level_nn j _)) (mem_univ i)) h
    have est (σ : ℝ) (hw : f.watch i σ) (low : f.levelCost L t b V i σ < 1) :
        σ*coord f.g f.z f.m i ≤ t := by
      rw [levelCost,if_pos hw,charge,exp_lt_one_iff] at low
      have ha : 0 ≤ allowance L V f.m :=
        mul_nonneg hv (sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one hL hl))
      by_contra! hgt
      exact low.not_ge (add_nonneg ha (mul_nonneg hb (sub_nonneg.mpr hgt.le)))
    apply abs_le.mpr
    constructor
    · have h₁ := est (-1) ⟨live,Or.inl rfl⟩ (lt_of_le_of_lt
        (le_add_of_nonneg_right (f.level_nn i _)) hs)
      linarith only [h₁]
    · rcases signedValues f.R f.U i with hz|ho
      · exact (coord_nonpos A i hz).trans ht.le
      · simpa only [one_mul] using est 1 ⟨live,Or.inr ⟨rfl,ho⟩⟩ (lt_of_le_of_lt
          (le_add_of_nonneg_left (f.level_nn i _)) hs)
  · obtain ⟨_,hg,hz⟩ := inactive A i live
    simpa [coord,axisHalf,hg,hz] using ht.le

theorem levels_start (hs : f.bounds t₀) (hb : 0 ≤ b) (hv : 0 ≤ V) :
    f.levels L t b V ≤ (Fintype.card (Label n):ℝ)*2*exp (V/L + b*(t₀-t)) := by
  have ha : allowance L V f.m ≤ V/L := by
    have hm : 0 ≤ V/(f.m:ℝ) := div_nonneg hv (Nat.cast_nonneg _)
    rw [allowance,mul_sub,← mul_div_assoc,← mul_div_assoc,mul_one]
    exact sub_le_self _ hm
  let W := exp (V/L + b*(t₀-t))
  have est (i : Label n) (σ : ℝ) (hu : σ*coord f.g f.z f.m i ≤ t₀) :
      f.levelCost L t b V i σ ≤ W := by
    unfold levelCost
    split
    · exact exp_le_exp.mpr (add_le_add ha (mul_le_mul_of_nonneg_left
        (sub_le_sub hu le_rfl) hb))
    · exact (exp_pos _).le
  calc
    _ ≤ ∑ _i : Label n, (W + W) := by
      apply sum_le_sum
      intro i _
      obtain ⟨lo,hi⟩ := abs_le.mp (hs i)
      exact add_le_add (est i _ (by linarith only [lo])) (est i _ (by rwa [one_mul]))
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; unfold W; ring

end QD.Queens.Frame
end
end PartBarrier

-- Conflict.lean
section PartConflict
/-! Conditional survival of four unit-load labels.
The test for a pair of squares lower-bounds the number of hit axes
with the first two inclusion-exclusion terms. -/

noncomputable section
namespace QD
open Finset Real
variable {ι : Type} [DecidableEq ι] {S : Board ι} {p : Finset ι → ℝ}
    {s g : ι → ℝ} {m C ρ : ℝ}

omit [DecidableEq ι] in
private lemma natPair (k : ℕ) :
    (if k = 0 then (1:ℝ) else 0) ≤ 1 - (k:ℝ) + k*(k-1:ℝ) := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk]
    linarith only [sq_nonneg ((k:ℝ)-1)]

private lemma pairsInCell (B e : Finset ι) (v : ℝ) :
    v * along (chi e) B * (along (chi e) B - 1) =
      ∑ i ∈ B, ∑ j ∈ B.erase i, v * chi e i * chi e j := by
  unfold along
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [←mul_sum]
  by_cases h : i ∈ e
  · rw [←add_sum_erase B _ hi]
    have h1 : chi e i = 1 := if_pos h
    rw [h1,add_sub_cancel_left]
  · have h0 : chi e i = 0 := if_neg h
    rw [h0,mul_zero,zero_mul,zero_mul]

private lemma pairExpectation (A : Parent S p s g m ρ)
    (B : Finset ι) (hB : B.card = 4) (hρ : 0 ≤ ρ) :
    (∑ e ∈ S, p e * along (chi e) B * (along (chi e) B - 1)) ≤ 12*ρ := by
  simp only [pairsInCell]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ B, 3*ρ := by
      apply sum_le_sum
      intro i hi
      rw [sum_comm]
      calc
        _ ≤ ∑ _j ∈ B.erase i, ρ := by
          apply sum_le_sum
          intro j hj
          refine le_trans (le_of_eq ?_) (neighbourCap A hρ i j).2
          rw [neighbour,star,sum_filter]
          apply sum_congr rfl
          intro e _
          by_cases h : i ∈ e <;> by_cases k : j ∈ e <;>
            simp [chi,h,k,mem_erase,(mem_erase.mp hj).1]
        _ = _ := by rw [sum_const,card_erase_of_mem hi,hB,nsmul_eq_mul]; norm_num
    _ = _ := by rw [sum_const,hB,nsmul_eq_mul]; push_cast; ring

theorem Parent.fourSurvive (A : Parent S p s g m (C/m)) (hm : 2 ≤ m)
    (hc : 0 ≤ C) (B : Finset ι) (hB : B.card = 4)
    (hd : ∀ i ∈ B, load S p i = 1) :
    (∑ e ∈ S, p e * (if Disjoint B e then (1:ℝ) else 0))/m ≤ 1 - 4/m + 12*C/m^2 := by
  have hm0 : 0 < m := by linarith
  have step (e : Finset ι) (he : e ∈ S) :
      p e * (if Disjoint B e then (1:ℝ) else 0) ≤
      p e - p e * along (chi e) B + p e * along (chi e) B * (along (chi e) B - 1) := by
    have H := natPair (B ∩ e).card
    simp only [card_eq_zero,←disjoint_iff_inter_eq_empty] at H
    rw [chi_along]
    linarith only [mul_le_mul_of_nonneg_left H (A.weights e he).1]
  have upper := sum_le_sum step
  rw [sum_add_distrib,sum_sub_distrib,A.total,witness_hits,
      sum_congr rfl hd,sum_const,hB,nsmul_eq_mul,Nat.cast_ofNat] at upper
  have pairs := pairExpectation A B hB (by positivity)
  have H : (∑ e ∈ S, p e * (if Disjoint B e then (1:ℝ) else 0)) ≤
      m-4+12*(C/m) := by linarith only [upper,pairs]
  apply (div_le_div_of_nonneg_right H hm0.le).trans
  apply le_of_eq
  field_simp

def conflictCost (C : ℝ) := 192*C


theorem conflictStep {q : ℝ} (L : ℝ) (hm : 2 ≤ m) (hc : 0 ≤ C)
    (hs : q ≤ 1 - 4/m + 12*C/m^2) :
    (L/(m-1))^4*q ≤ (L/m)^4*exp (conflictCost C/m^2) := by
  let y := (m-1)/m
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m-1 := by linarith
  have hy : 1/2 ≤ y := (le_div_iff₀ hm0).mpr (by linarith)
  have hy0 : 0 ≤ y := by linarith
  have hy4 : (1/2:ℝ)^4 ≤ y^4 := pow_le_pow_left₀ (by norm_num) hy 4
  have bern : 1-4/m ≤ y^4 := by
    have pos := mul_nonneg (sq_nonneg (y-1)) (show 0 ≤ y^2+2*y+3 by positivity)
    have eq : 1-4/m = 4*y-3 := by unfold y; field_simp; ring
    rw [eq]
    linarith only [pos]
  have rhs : 12*C/m^2 ≤ y^4*(conflictCost C/m^2) := by
    have h := mul_le_mul_of_nonneg_right hy4 (show 0 ≤ 192*C/m^2 by positivity)
    unfold conflictCost
    exact le_trans (le_of_eq (by ring)) h
  have H : q ≤ y^4*exp (conflictCost C/m^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity : 0 ≤ y^4))
    linarith only [hs,bern,rhs]
  refine (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (L/(m-1))^4)).trans_eq ?_
  rw [←mul_assoc,←mul_pow]
  congr 2
  unfold y
  field_simp

namespace Queens
variable {n : ℕ} {T : Finset (Square n)} {R U : Finset (Fin n)}
    {P : Finset (Label n) → ℝ} {s z : Label n → ℝ} {c δ κ : ℝ}
    {x y : Square n}

def fourAxes (x y : Square n) : Finset (Label n) :=
  {rowTag x.1,colTag x.2,rowTag y.1,colTag y.2}

lemma fourAxes_card (hne : x ≠ y) (hd : diff x=diff y ∨ plus x=plus y) :
    (fourAxes x y).card = 4 := by
  rw [diff_eq_iff,plus_eq_iff] at hd
  have hr : x.1 ≠ y.1 := by
    intro eq
    exact hne (Prod.ext eq (Fin.ext (by omega)))
  have hc : x.2 ≠ y.2 := by
    intro eq
    exact hne (Prod.ext (Fin.ext (by omega)) eq)
  simp [fourAxes,rowTag,colTag,hr,hc]

lemma Margins.axisLoad (A : Margins T R U P s z C c δ κ)
    (hx : x ∈ T) (hy : y ∈ T) :
    ∀ i ∈ fourAxes x y, load (support T) P i = 1 := by
  intro i hi
  have act : i ∈ rows R ∪ cols U := by
    simp only [fourAxes,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact mem_union_left _ (mem_image_of_mem _ (A.mask x hx).1)
    · exact mem_union_right _ (mem_image_of_mem _ (A.mask x hx).2)
    · exact mem_union_left _ (mem_image_of_mem _ (A.mask y hy).1)
    · exact mem_union_right _ (mem_image_of_mem _ (A.mask y hy).2)
  linarith only [A.bal i,A.axis i act]

lemma surviveAxes {u : Square n} (hx : x ∈ remove T u) (hy : y ∈ remove T u) :
    Disjoint (fourAxes x y) (labels u) := by
  obtain ⟨_,h1,h2,_⟩ := mem_filter.mp hx
  obtain ⟨_,k1,k2,_⟩ := mem_filter.mp hy
  simp [fourAxes,labels,rowTag,colTag,eq_comm]; grind

theorem Margins.conflict (A : Margins T R U P s z C c δ κ) (L : ℝ)
    (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) (hd : diff x=diff y ∨ plus x=plus y) :
    (L/((R.card:ℝ)-1))^4 *
      (∑ u ∈ T, (P (labels u)/R.card) * (if x ∈ remove T u ∧ y ∈ remove T u then (1:ℝ) else 0))
    ≤ (L/(R.card:ℝ))^4 * exp (conflictCost C/(R.card:ℝ)^2) := by
  have hm : 2 ≤ (R.card:ℝ) := by exact_mod_cast A.size
  have hc : 0 ≤ C := by linarith only [A.caps]
  apply conflictStep L hm hc
  have h := A.regular.toParent.fourSurvive hm hc (fourAxes x y)
    (fourAxes_card hne hd) (A.axisLoad hx hy)
  rw [sumOver,div_eq_mul_inv,sum_mul] at h
  apply le_trans _ h
  apply sum_le_sum
  intro u hu
  rw [div_eq_mul_inv,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hpos : 0 ≤ P (labels u) := (exp_pos _).le.trans_eq (A.logs u hu).symm
  by_cases ok : x ∈ remove T u ∧ y ∈ remove T u
  · rw [if_pos ok,if_pos (surviveAxes ok.1 ok.2)]
  · rw [if_neg ok,mul_zero]
    split <;> simp [hpos]


def conflicts (T : Finset (Square n)) :=
  (T ×ˢ T).filter fun z => z.1 ≠ z.2 ∧ (diff z.1 = diff z.2 ∨ plus z.1 = plus z.2)

def conflictPenalty (L C : ℝ) (T : Finset (Square n)) (m : ℝ) :=
  exp (allowance L (conflictCost C) m) * (L/m)^4 * (conflicts T).card

lemma childConflictCount (T : Finset (Square n)) (u : Square n) :
    ((conflicts (remove T u)).card : ℝ) =
    ∑ y ∈ conflicts T, if y.1 ∈ remove T u ∧ y.2 ∈ remove T u then (1:ℝ) else 0 := by
  rw [sum_boole]
  congr 2
  ext y
  simp only [conflicts,mem_filter,mem_product,remove]
  tauto

theorem Margins.conflictPenalty_step (A : Margins T R U P s z C c δ κ) (L : ℝ) :
    ∑ u ∈ T, (P (labels u)/R.card) *
        conflictPenalty L C (remove T u) (R.erase u.1).card ≤
      conflictPenalty L C T R.card := by
  let m := (R.card:ℝ)
  let V := allowance L (conflictCost C) (m-1)
  let W := allowance L (conflictCost C) m
  let B (y : Square n × Square n) (u : Square n) :=
    P (labels u)/m * (if y.1 ∈ remove T u ∧ y.2 ∈ remove T u then (1:ℝ) else 0)
  have hm : 2 ≤ m := by unfold m; exact_mod_cast A.size
  have hstep : exp V * exp (conflictCost C/m^2) ≤ exp W := by
    rw [←Real.exp_add,Real.exp_le_exp]
    have hc : 0 ≤ conflictCost C := by unfold conflictCost; linarith only [A.caps]
    unfold V W
    linarith only [allowance_step (L:=L) hc (show 1 < m by linarith)]
  have paid (y : Square n × Square n) (hy : y ∈ conflicts T) :
      exp V * ((L/(m-1))^4 * ∑ u ∈ T, B y u) ≤ exp W * (L/m)^4 := by
    obtain ⟨mem,ne,hd⟩ := mem_filter.mp hy
    obtain ⟨h1,h2⟩ := mem_product.mp mem
    refine le_trans (mul_le_mul_of_nonneg_left (A.conflict L h1 h2 ne hd) (exp_pos V).le) ?_
    change exp V * ((L/m)^4 * exp (conflictCost C/m^2)) ≤ _
    rw [mul_comm ((L/m)^4),←mul_assoc]
    exact mul_le_mul_of_nonneg_right hstep (by positivity)
  have one (u : Square n) (hu : u ∈ T) :
      (P (labels u)/R.card) * conflictPenalty L C (remove T u) (R.erase u.1).card =
      ∑ y ∈ conflicts T, exp V * ((L/(m-1))^4 * B y u) := by
    have sz : ((R.erase u.1).card:ℝ) = m-1 := by
      rw [(removeSizes A.mask hu).1,Nat.cast_sub (show 1 ≤ R.card by have := A.size; omega),
        Nat.cast_one]
    rw [conflictPenalty,sz,childConflictCount]
    simp only [B,←mul_sum]
    change (P (labels u)/m) * (exp V * (L/(m-1))^4 * _) = _
    ring
  rw [sum_congr rfl one,sum_comm]
  have sum := sum_le_sum paid
  conv_lhs => arg 2; ext y; rw [←mul_sum,←mul_sum]
  apply sum.trans
  rw [sum_const,nsmul_eq_mul,conflictPenalty]
  exact le_of_eq (mul_comm _ _)


/-- Ordered conflicting pairs. Given the first square, the second
row and a diagonal direction, the second column is determined. -/
theorem conflicts_card (T : Finset (Square n)) : (conflicts T).card ≤ 2*n^3 := by
  let code (r : Square n × Square n) : Square n × Fin n × Bool :=
    (r.1,r.2.1,decide (diff r.1 = diff r.2))
  have inj : Set.InjOn code ↑(conflicts T) := by
    intro x hx y hy eq
    obtain ⟨_,_,hd⟩ := mem_filter.mp hx
    obtain ⟨_,_,he⟩ := mem_filter.mp hy
    simp only [code,Prod.mk.injEq] at eq
    obtain ⟨a,b,c⟩ := eq
    refine Prod.ext a (Prod.ext b (Fin.ext ?_))
    have common : diff x.2 = diff y.2 ∨ plus x.2 = plus y.2 := by
      by_cases h : diff x.1 = diff x.2
      · have hy' : diff y.1 = diff y.2 :=
          of_decide_eq_true (c.symm.trans (decide_eq_true h))
        exact Or.inl (h.symm.trans ((congrArg diff a).trans hy'))
      · have hy' : diff y.1 ≠ diff y.2 :=
          of_decide_eq_false (c.symm.trans (decide_eq_false h))
        exact Or.inr ((hd.resolve_left h).symm.trans
          ((congrArg plus a).trans (he.resolve_left hy')))
    rw [diff_eq_iff,plus_eq_iff] at common
    omega
  have H := card_le_card_of_injOn (s:=conflicts T) (t:=univ) code
    (fun x _ => mem_univ _) inj
  refine H.trans_eq ?_
  simp [Square]
  ring

end Queens
end QD
end
end PartConflict

-- Plan.lean
section PartPlan
/-! Three penalties on the current state suffice. The budget scale is
independent of the original board except through the cutoff and tilt. -/
noncomputable section
namespace QD.Queens
open Finset Real QD.Queens.Frame
structure Plan where
  t : ℝ
  k : ℝ
  b : ℝ
  V : ℝ
  L : ℕ

namespace Plan
variable (p : Plan)
def C := exp (4*p.t)
def c := exp (-(4*p.t))
def δ := exp (-p.t)
def K := boardK p.C p.c p.δ p.k
def B := 8*p.K*p.C+2
def J := overlapJump p.C p.K
def A := coordDrift p.C p.K
def H := overlapDrift p.C p.K
def D := budgetD p.C p.K

structure Ready : Prop where
  ht : 0 < p.t
  hk : 0 < p.k
  hb : 0 ≤ p.b
  hv : 0 ≤ p.V
  size : 3 ≤ p.L
  many : 10 ≤ p.k * p.L
  bigEnough : big p.C p.K ≤ p.L
  dSmall : jumpD p.C p.K ≤ p.L
  cSmall : p.b * p.B ≤ p.L
  oSmall : p.b * p.J ≤ p.L
  cBudget : p.b*p.A + (p.b*p.B)^2 ≤ p.V
  oBudget : p.b*p.H + (p.b*p.J)^2 ≤ p.V

variable {n : ℕ}
def cost (f : Frame n) :=
  f.levels p.L p.t p.b p.V + f.pairsCost p.L p.k p.b p.V + conflictPenalty p.L p.C f.T f.m
def terminal (n : ℕ) (τ : ℝ) :=
  ∀ f : Frame n, f.atLevel p.C p.c p.δ p.k → f.m = p.L → conflicts f.T = ∅ →
    exp (-τ) ≤ f.ratio

def bill (τ : ℝ) (m : ℕ) := τ + allowance p.L p.D m
end Plan
end QD.Queens
end
end PartPlan

-- Induct.lean
section PartInduct
/-! A deterministic backward comparison. The only assumed estimate for
smaller boards is on conflict-free terminal supports at exactly L. -/
noncomputable section
namespace QD.Queens.Plan
open Finset Real QD.Queens.Frame
variable {n : ℕ} {p : Plan} {f : Frame n} {τ : ℝ} {X W : Family n}

theorem conflict_nn (p : Plan) (f : Frame n) :
    0 ≤ conflictPenalty p.L p.C f.T f.m := by
  unfold conflictPenalty
  positivity

theorem cost_nn (p : Plan) (f : Frame n) : 0 ≤ p.cost f :=
  add_nonneg (add_nonneg (levels_nn f) (pairs_nn f)) (conflict_nn p f)

theorem Ready.strict (r : p.Ready) (a : f.valid) (hl : p.L ≤ f.m) (hc : p.cost f < 1) :
    f.atLevel p.C p.c p.δ p.k := by
  have hp : 0 < (p.L:ℝ) := by exact_mod_cast (show 0 < p.L by have := r.size; omega)
  have he : (p.L:ℝ) ≤ f.m := by exact_mod_cast hl
  have ch := lt_of_le_of_lt (le_add_of_nonneg_right (conflict_nn p f)) hc
  apply atLevel_of_bounds a _ r.ht _ r.hk
  · exact bounds_of_levels a r.ht hp he r.hb r.hv
      (lt_of_le_of_lt (le_add_of_nonneg_right (pairs_nn f)) ch)
  · exact pairs_of_cost a hp he r.hb r.hv
      (lt_of_le_of_lt (le_add_of_nonneg_left (levels_nn f)) ch)

theorem Ready.clear (r : p.Ready) (hl : f.m = p.L) (hc : p.cost f < 1) :
    conflicts f.T = ∅ := by
  have hp : 0 < (p.L:ℝ) := by exact_mod_cast (show 0 < p.L by have := r.size; omega)
  have q : conflictPenalty p.L p.C f.T f.m < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_left (add_nonneg (levels_nn f) (pairs_nn f))) hc
  rw [hl,conflictPenalty,allowance,sub_self,mul_zero,exp_zero,div_self hp.ne',one_pow,
    one_mul,one_mul] at q
  exact card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
    (by exact_mod_cast q : (conflicts f.T).card < 1)))

theorem Ready.step (r : p.Ready) (hl : p.L ≤ f.m) (A : f.atLevel p.C p.c p.δ p.k)
    (D' : f.transition p.C p.c p.δ p.k X W) :
    ∑ x ∈ f.T, f.law x * p.cost (f.child X x) ≤ p.cost f := by
  have he : (p.L:ℝ) ≤ f.m := by exact_mod_cast hl
  have cr := levels_step A D' (r.bigEnough.trans he) r.hb (r.cSmall.trans he) r.hv
    r.cBudget p.L p.t
  have ov := pairs_step A D' (r.bigEnough.trans he) r.hb (r.oSmall.trans he) r.hv
    r.oBudget p.L
  simp only [cost,mul_add,sum_add_distrib]
  exact add_le_add (add_le_add cr ov) (Margins.conflictPenalty_step A p.L)

theorem lower {f : Frame n} (r : p.Ready) (endgame : p.terminal n τ) (a : f.valid) (hl : p.L ≤ f.m) :
    reward (p.bill τ f.m) (p.cost f) ≤ f.ratio := by
  by_cases hc : 1 ≤ p.cost f
  · rw [reward,max_eq_right (by linarith : 1-p.cost f ≤ 0),zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact f.ratio_nonneg
  have sm := lt_of_not_ge hc
  have A := r.strict a hl sm
  by_cases eq : f.m = p.L
  · have term := endgame f A eq (r.clear eq sm)
    rw [reward,bill,eq,allowance,sub_self,mul_zero,add_zero]
    refine le_trans (mul_le_of_le_one_right (exp_pos _).le ?_) term
    apply pow_le_one₀ (le_max_right _ _)
    exact max_le (sub_le_self _ (cost_nn p f)) zero_le_one
  have he : (p.L:ℝ) ≤ f.m := by exact_mod_cast hl
  have sz := r.size.trans hl
  obtain ⟨X,W,D'⟩ := oneQueenDeletion A (r.bigEnough.trans he) sz
    (r.many.trans (mul_le_mul_of_nonneg_left he r.hk.le))
  refine compare A D' (r.dSmall.trans he) p.L τ p.cost (r.step hl A D') ?_
  intro x hx
  have childSize := child_m a hx X
  have sub : p.L ≤ (f.child X x).m := by omega
  have h := lower r endgame (child_valid D' hx) sub
  rw [bill,childSize,Nat.cast_sub (by omega : 1 ≤ f.m),Nat.cast_one] at h
  exact h
termination_by f.m
decreasing_by
  rw [childSize]
  omega

end QD.Queens.Plan
end
end PartInduct

-- Scale.lean
section PartScale
/-! Decay of the finite comparison costs at n = r^12 and L = r².
The estimates apply along every sequence of integer r tending to infinity. -/

noncomputable section
namespace QD.Queens
open Filter Real
open scoped Topology

theorem polyExpDecay (k : ℕ) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r : ℕ => (r:ℝ)^k * exp (A - (r:ℝ)*ε)) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one k (exp_pos (-ε)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hε))
  have g := h.const_mul (exp A)
  rw [mul_zero] at g
  apply g.congr'
  exact Eventually.of_forall fun r => by
    dsimp only
    rw [←Real.exp_nat_mul,sub_eq_add_neg,Real.exp_add,mul_neg]
    ring

theorem scaleDecay (A B G H : ℝ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    Tendsto (fun r : ℕ =>
      12*(r:ℝ)^12*exp (A - (r:ℝ)*ε) + (r:ℝ)^24*exp (B - (r:ℝ)*η) +
      2*exp G/(r:ℝ)^4 + H/(r:ℝ)^2) atTop (𝓝 0) := by
  have h1 := (polyExpDecay 12 A hε).const_mul 12
  have h2 := polyExpDecay 24 B hη
  have h3 : Tendsto (fun r : ℕ => 2*exp G/(r:ℝ)^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (n:=4) (by decide)).comp tendsto_natCast_atTop_atTop)
  have h4 : Tendsto (fun r : ℕ => H/(r:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (n:=2) (by decide)).comp tendsto_natCast_atTop_atTop)
  simpa only [mul_zero,add_zero,←mul_assoc] using (((h1.add h2).add h3).add h4)

theorem conflictScale {G r : ℝ} (hG : 0 ≤ G) (hr : 1 ≤ r) :
    2*(r^12)^3 * exp (G/r^2) * (r^2/r^12)^4 ≤ 2*exp G / r^4 := by
  have hr0 : 0 < r := by linarith
  have eh : exp (G/r^2) ≤ exp G :=
    exp_le_exp.mpr (div_le_self hG (one_le_pow₀ hr))
  calc
    _ ≤ 2*(r^12)^3 * exp G * (r^2/r^12)^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eh (by positivity)) (by positivity)
    _ = _ := by field_simp

end QD.Queens
end
end PartScale

-- Start.lean
section PartStart
/-! Initial cost on the full board of side r^12, cutoff r² and tilt r.
All inputs are finite regularity conditions on the fitted initial board. -/

noncomputable section
namespace QD.Queens.Plan
open Finset Real

theorem initialCost {p : Plan} (ready : p.Ready)
    {n r : ℕ} (size : n = r^12) (hr : 1 ≤ r)
    (low : p.L = r^2) (tilt : p.b = (r:ℝ)) {v : ℝ} (rate : p.V = v*(r:ℝ)^2)
    {f : Frame n} {C₀ c₀ δ₀ κ₀ t₀ : ℝ}
    (A : f.atLevel C₀ c₀ δ₀ κ₀) (full : f.T = univ) (m : f.m = n)
    (hs : f.bounds t₀) :
    p.cost f + p.D/(r:ℝ)^2 ≤
      12*(r:ℝ)^12*exp (v-(r:ℝ)*(p.t-t₀)) +
      (r:ℝ)^24*exp (v-(r:ℝ)*(δ₀^4-p.k)) +
      2*exp (conflictCost p.C)/(r:ℝ)^4 + p.D/(r:ℝ)^2 := by
  have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr0 : 0 < (r:ℝ) := by linarith
  have ns : (n:ℝ) = (r:ℝ)^12 := by exact_mod_cast size
  have ls : (p.L:ℝ) = (r:ℝ)^2 := by exact_mod_cast low
  have vs : p.V/(p.L:ℝ) = v := by rw [rate,ls]; field_simp
  have card : (Fintype.card (Label n):ℝ) * 2 ≤ 12*(r:ℝ)^12 := by
    rw [←ns]
    have hn : Fintype.card (Label n) * 2 ≤ 12*n := by
      simp only [Label,Fintype.card_sum,Fintype.card_fin]
      omega
    exact_mod_cast hn
  unfold cost
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
  · have st := Frame.levels_start (L:=(p.L:ℝ)) (t:=p.t) hs ready.hb ready.hv
    rw [vs,tilt,show v+(r:ℝ)*(t₀-p.t) = v-(r:ℝ)*(p.t-t₀) by ring] at st
    rw [tilt]
    exact st.trans (mul_le_mul_of_nonneg_right card (exp_pos _).le)
  · have st := Frame.pairs_initial (L:=(p.L:ℝ)) (κ:=p.k) A full m ready.hb ready.hv
    rw [vs,tilt,ns,show ((r:ℝ)^12)^2 = (r:ℝ)^24 by ring,
      show v+(r:ℝ)*(p.k-δ₀^4) = v-(r:ℝ)*(δ₀^4-p.k) by ring] at st
    rw [tilt]
    exact st
  · have hg : 0 ≤ conflictCost p.C := by unfold conflictCost C; positivity
    have cnt : ((conflicts f.T).card:ℝ) ≤ 2*((r:ℝ)^12)^3 := by
      rw [←ns]
      exact_mod_cast conflicts_card f.T
    have al : allowance (p.L:ℝ) (conflictCost p.C) f.m ≤ conflictCost p.C/(r:ℝ)^2 := by
      rw [allowance,ls,mul_sub,←mul_div_assoc,←mul_div_assoc,mul_one]
      exact sub_le_self _ (by positivity)
    have hpos := exp_pos (allowance (p.L:ℝ) (conflictCost p.C) f.m)
    unfold conflictPenalty
    rw [mul_comm _ ((conflicts f.T).card:ℝ),← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul cnt (Real.exp_le_exp.mpr al) hpos.le (by positivity)) (by positivity)) ?_
    rw [ls,m,ns]
    exact conflictScale hg hr1

end QD.Queens.Plan
end
end PartStart

-- Schedule.lean
section PartSchedule
/-! A quadratic stopping size permits a linear tilt. The required rates
depend only on the two margin parameters. -/

noncomputable section
namespace QD.Queens.Plan
open Filter

def base (t k : ℝ) : Plan := ⟨t,k,0,0,0⟩

def rate (t k : ℝ) : ℝ :=
  |(base t k).A| + |(base t k).H| + (base t k).B^2 + (base t k).J^2

def schedule (t k : ℝ) (r : ℕ) : Plan := ⟨t,k,r,rate t k * (r:ℝ)^2,r^2⟩

theorem rate_nonneg (t k : ℝ) : 0 ≤ rate t k := by
  unfold rate
  positivity

private theorem cover {r a b R : ℝ} (hr : 1 ≤ r) (ha : |a| + b^2 ≤ R) :
    r*a + (r*b)^2 ≤ R*r^2 := by
  have hn : 0 ≤ r := zero_le_one.trans hr
  calc
    _ ≤ r^2*|a| + (r*b)^2 := by
      have h₂ : r ≤ r^2 := by rw [sq]; exact le_mul_of_one_le_right hn hr
      have h₃ := (mul_le_mul_of_nonneg_left (le_abs_self a) hn).trans
        (mul_le_mul_of_nonneg_right h₂ (abs_nonneg a))
      exact add_le_add h₃ le_rfl
    _ = (|a|+b^2)*r^2 := by ring
    _ ≤ R*r^2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)

theorem scheduled {t k : ℝ} (ht : 0 < t) (hk : 0 < k) :
    ∀ᶠ r : ℕ in Filter.atTop, (schedule t k r).Ready := by
  let p := base t k
  have ev (x : ℝ) : ∀ᶠ r : ℕ in Filter.atTop, x ≤ (r:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)
  filter_upwards [ev 3,ev (10/k),ev (big p.C p.K),ev (Frame.jumpD p.C p.K),ev p.B,ev p.J]
    with r h3 h10 hbig hjump hb hj
  have h1 : 1 ≤ (r:ℝ) := by linarith only [h3]
  have h0 := Nat.cast_nonneg (α := ℝ) r
  have hl : (r:ℝ) ≤ ((r^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,sq]
    exact le_mul_of_one_le_right h0 h1
  have small (y : ℝ) (hy : y ≤ r) : (r:ℝ)*y ≤ ((r^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,sq]
    exact mul_le_mul_of_nonneg_left hy h0
  refine ⟨ht,hk,h0,mul_nonneg (rate_nonneg t k) (sq_nonneg _),
    ?_,(div_le_iff₀' hk).mp (h10.trans hl),hbig.trans hl,hjump.trans hl,
    small _ hb,small _ hj,?_,?_⟩
  · exact_mod_cast h3.trans hl
  · apply cover (a := p.A) (b := p.B) (R := rate t k) h1
    change |p.A| + p.B^2 ≤ |p.A| + |p.H| + p.B^2 + p.J^2
    linarith only [abs_nonneg p.H,sq_nonneg p.J]
  · apply cover (a := p.H) (b := p.J) (R := rate t k) h1
    change |p.H| + p.J^2 ≤ |p.A| + |p.H| + p.B^2 + p.J^2
    linarith only [abs_nonneg p.A,sq_nonneg p.B]

end QD.Queens.Plan
end
end PartSchedule

-- Dyadic.lean
section PartDyadic
/-!
Only the powers of two enter the estimates. The upper and lower subsequences
can be disjoint. The result is conditional.
-/
open OMA.S_oeis_a000170 Filter Topology
noncomputable section
namespace Cloitre

def u (n : ℕ) := Real.log ((a n : ℝ) / (n.factorial : ℝ))
def size (j : ℕ) : ℕ := 2 ^ j
def w (j : ℕ) : ℝ := size j
def U (j : ℕ) := u (size j)
def gap (j : ℕ) := 2 * U j - U (j + 1)

lemma size_step (j : ℕ) : size (j+1) = 2 * size j := by
  simp [size, pow_succ, Nat.mul_comm]
lemma w_step (j : ℕ) : w (j+1) = 2 * w j := by
  simp [w, size_step]
lemma w_pos (j : ℕ) : 0 < w j := by
  unfold w size
  positivity
lemma size_top : Tendsto size atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)
lemma w_top : Tendsto w atTop atTop :=
  tendsto_natCast_atTop_atTop.comp size_top

/-- A one-sided, subsequential sublinear bound. -/
def Small (r : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, r j ≤ ε * w j

/-- One step of the reference can have an error tending to zero from above. -/
def Lift (b : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, b (j+1) - 2 * b j ≤ ε

/-- If the normalized surplus above a level never decreases past a cutoff,
a single strict crossing beyond it contradicts arbitrarily late small values. -/
theorem barrier {r : ℕ → ℝ} {h : ℝ} (small : Small r)
    (step : ∀ᶠ j in atTop, 2 * r j - r (j+1) ≤ h) (hh : 0 ≤ h) :
    ∀ᶠ j in atTop, r j ≤ h := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 step
  filter_upwards [eventually_ge_atTop J] with j hj
  by_contra! hbig
  let ε := (r j - h) / (2 * w j)
  have he : 0 < ε := div_pos (sub_pos.mpr hbig) (mul_pos (by norm_num) (w_pos j))
  have start : ε * w j < r j - h := by
    have hw := w_pos j
    dsimp [ε]
    field_simp
    linarith
  have prop : ∀ i ≥ j, ε * w i < r i - h := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact start
    | succ i hi ih =>
      rw [w_step]
      linarith only [ih, hJ i (hj.trans hi)]
  obtain ⟨i, hi, hij⟩ := ((small ε he).and_eventually (eventually_ge_atTop j)).exists
  linarith only [prop i hij, hi, hh]

/-- Quantitative lower obstruction to the fitted ratio. -/
theorem spikes {b : ℕ → ℝ} {d t : ℝ} (lift : Lift b)
    (upper : Small (U - b)) (lower : ∃ᶠ j in atTop, d ≤ U j - b j)
    (ht : 0 < t) (htd : t < d) :
    ∃ᶠ j in atTop, t < gap j := by
  by_contra h
  have flat : ∀ᶠ j in atTop, gap j ≤ t := by
    simpa only [not_frequently, not_lt] using h
  have step : ∀ᶠ j in atTop, 2 * (U - b) j - (U - b) (j+1) ≤ (d+t)/2 := by
    filter_upwards [flat, lift ((d-t)/2) (by linarith)] with j hj hb
    simp only [Pi.sub_apply]
    unfold gap at hj
    linarith
  obtain ⟨j, hj, hj'⟩ := (lower.and_eventually (barrier upper step (by linarith))).exists
  simp only [Pi.sub_apply] at hj'
  linarith

/-- The actual OMA ratio forces a linear log fit on the dyadic sequence.
Only eventual positivity is used. In particular, n = 2 and n = 3 cause no issue. -/
theorem fit (hs : Strong) : ∃ L : ℝ, Tendsto (fun j => U j + w j * L) atTop (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := hs
  have hh := (h.log (by norm_num : (1 : ℝ) ≠ 0)).comp size_top
  rw [Real.log_one] at hh
  refine ⟨Real.log c, hh.congr' ?_⟩
  have pos := (h.comp size_top).eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [pos] with j hj
  simp only [Function.comp_apply] at hj ⊢
  have ha : (a (size j) : ℝ) ≠ 0 := by
    intro he
    rw [he, zero_div] at hj
    exact (lt_irrefl _ hj)
  have hf : ((size j).factorial : ℝ) ≠ 0 := by positivity
  unfold U u w
  rw [Real.log_div ha (div_ne_zero hf (pow_ne_zero _ hc.ne')),
    Real.log_div hf (pow_ne_zero _ hc.ne'), Real.log_pow, Real.log_div ha hf]
  ring

theorem flat_of_strong (hs : Strong) : Tendsto gap atTop (𝓝 0) := by
  obtain ⟨L, h⟩ := fit hs
  have t := (h.const_mul 2).sub (h.comp (tendsto_add_atTop_nat 1))
  rw [mul_zero, sub_zero] at t
  refine t.congr fun j => ?_
  simp only [Function.comp_apply, gap, w_step]
  ring

/-- A conditional refutation at exactly the catalogue proposition. -/
theorem exclude {b : ℕ → ℝ} {d : ℝ} (hd : 0 < d) (lift : Lift b)
    (upper : Small (U - b)) (lower : ∃ᶠ j in atTop, d ≤ U j - b j) :
    ¬ Strong := by
  intro hs
  have hp := spikes (t := d/2) lift upper lower (by linarith) (by linarith)
  have hq := (flat_of_strong hs).eventually_le_const (by linarith : 0 < d/2)
  obtain ⟨j, h1, h2⟩ := (hp.and_eventually hq).exists
  exact (not_lt_of_ge h2) h1

end Cloitre
end
end PartDyadic

-- Transfer.lean
section PartTransfer
/-! Scale the comparison on the sparse sequence n = r^12. Input data at
the full board and private-endpoint bounds are still required. -/
noncomputable section
namespace QD.Queens.Plan
open Finset Real QD.Queens.Frame Filter OMA.S_oeis_a000170
open scoped Topology

variable {n : ℕ} {p : Plan} {f : Frame n} {t₀ t k τ ε : ℝ}

structure Full (f : Frame n) (t₀ : ℝ) : Prop where
  valid : f.valid
  full : f.T = univ
  size : f.m = n
  bounds : f.bounds t₀

theorem Full.start (h : Full f t₀) (h₀ : 0 < t₀) :
    f.atLevel (exp (4*t₀)) (exp (-(4*t₀))) (exp (-t₀)) 1 := by
  refine atLevel_of_bounds h.valid h.bounds h₀ ?_ zero_lt_one
  intro i _ j _ _
  have hx : commons f.T i j = univ := by ext; simp [h.full]
  rw [h.size,hx,card_univ,Fintype.card_fin,one_mul]

theorem costSmall (h₀ : 0 < t₀) (ht : t₀ < t) (hk : 0 < k) (hm : k < exp (-t₀)^4)
    (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, (schedule t k r).Ready ∧
      ∀ f : Frame (r^12), Full f t₀ →
        (schedule t k r).cost f + (schedule t k r).D/(r:ℝ)^2 ≤ ε := by
  have H := scaleDecay (rate t k) (rate t k) (conflictCost (base t k).C) (base t k).D
    (sub_pos.mpr ht) (sub_pos.mpr hm)
  filter_upwards [scheduled (h₀.trans ht) hk, eventually_ge_atTop 1,H.eventually_le_const he]
    with r hr h1 hsmall
  refine ⟨hr,fun f hf => ?_⟩
  exact (initialCost hr rfl h1 rfl rfl (v:=rate t k) rfl
    (hf.start h₀) hf.full hf.size hf.bounds).trans hsmall

theorem reward_bound (h : 0 ≤ ε) (hs : ε ≤ 1/2) {P W : ℝ}
    (hc : P ≤ ε) (hw : W ≤ τ+ε) : exp (-(τ+5*ε)) ≤ reward W P := by
  have ht : exp (-(2*ε)) ≤ 1-ε := by
    rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    have j := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*ε)) (show 0 ≤ 1-ε by linarith)
    nlinarith only [j,mul_nonneg h (sub_nonneg.mpr hs)]
  rw [show -(τ+5*ε) = -(τ+ε) + 2*(-(2*ε)) by ring,exp_add,
    show (2:ℝ)*(-(2*ε)) = -(2*ε)+ -(2*ε) by ring,exp_add,←sq]
  exact mul_le_mul (exp_le_exp.mpr (neg_le_neg hw))
    (pow_le_pow_left₀ (exp_pos _).le (ht.trans
      ((sub_le_sub_left hc 1).trans (le_max_left _ _))) 2) (sq_nonneg _) (exp_pos _).le

theorem ratioLower (r : p.Ready) (endgame : p.terminal n τ) (a : f.valid)
    (hl : p.L ≤ f.m) (hs : ε ≤ 1/2)
    (small : p.cost f + p.D/p.L ≤ ε) :
    exp (-(τ+5*ε)) ≤ f.ratio := by
  have hd : 0 ≤ p.D := by unfold D budgetD; positivity
  have hp := div_nonneg hd (Nat.cast_nonneg p.L)
  have hc := cost_nn p f
  refine le_trans (reward_bound ((add_nonneg hc hp).trans small) hs
    (by linarith only [hp,small]) ?_) (lower r endgame a hl)
  unfold bill allowance
  rw [mul_sub,←mul_div_assoc,mul_one]
  linarith only [hc,small,mul_nonneg hd (show 0 ≤ 1/(f.m:ℝ) by positivity)]

theorem fullLower (h₀ : 0 < t₀) (ht : t₀ < t) (hk : 0 < k) (hm : k < exp (-t₀)^4)
    (he : 0 < ε) (hs : ε ≤ 1/2) (τ : ℝ) :
    ∀ᶠ r : ℕ in atTop, (schedule t k r).terminal (r^12) τ →
      ∀ f : Frame (r^12), Full f t₀ →
        0 < a (r^12) ∧ f.fit - (τ+5*ε) - log (Nat.factorial (r^12)) ≤ Cloitre.u (r^12) := by
  filter_upwards [costSmall h₀ ht hk hm he,eventually_ge_atTop 1] with r rr hr
  intro endgame f hf
  have hl : (schedule t k r).L ≤ f.m := by
    rw [hf.size]
    exact Nat.pow_le_pow_right hr (by decide : 2 ≤ 12)
  have hh : (schedule t k r).cost f + (schedule t k r).D/(schedule t k r).L ≤ ε := by
    rw [show (schedule t k r).L = r^2 from rfl, Nat.cast_pow]
    exact rr.2 f hf
  have H := ratioLower rr.1 endgame hf.valid hl hs hh
  rw [Frame.ratio,hf.full,hf.size,count_univ,le_div_iff₀ (exp_pos _)] at H
  change exp (-(τ+5*ε)) * exp f.fit ≤ (a (r^12) : ℝ) at H
  rw [←exp_add] at H
  have pos := (exp_pos _).trans_le H
  refine ⟨Nat.cast_pos.mp pos,?_⟩
  have hh' := log_le_log (exp_pos _) H
  rw [log_exp] at hh'
  rw [Cloitre.u,log_div pos.ne' (by positivity)]
  linarith only [hh']

end QD.Queens.Plan
end
end PartTransfer

-- Positive.lean
section PartPositive
/-! Classical even-columns-first construction at n = 6m+4.
It supplies a positive-count dyadic subsequence for the upper estimate. -/
namespace Cloitre
open OMA.S_oeis_a000170 Filter

def alternating (m : ℕ) (i : Fin (6*m+4)) : Fin (6*m+4) :=
  if _h : i.val < 3*m+2 then ⟨2*i.val+1, by omega⟩
  else ⟨2*(i.val-(3*m+2)), by omega⟩

lemma alt_inj (m : ℕ) : Function.Injective (alternating m) := by
  intro i j h
  have v := congrArg Fin.val h
  simp only [alternating] at v
  split_ifs at v <;> simp only at v <;> exact Fin.ext (by omega)

lemma alt_clear (m : ℕ) (i j : Fin (6*m+4)) (ne : i ≠ j) :
    |((alternating m i : ℕ) : ℤ) - (alternating m j : ℕ)| ≠
      |((i : ℕ) : ℤ) - (j : ℕ)| := by
  have h : i.val ≠ j.val := fun e => ne (Fin.ext e)
  intro e
  rcases abs_eq_abs.mp e with e | e <;>
    simp only [alternating] at e <;> split_ifs at e <;> simp only at e <;> omega

theorem positive6 (m : ℕ) : 0 < a (6*m+4) := by
  let σ : Equiv.Perm (Fin (6*m+4)) :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (alt_inj m))
  unfold a
  apply Nat.card_pos_iff.mpr
  exact ⟨⟨⟨σ, alt_clear m⟩⟩, inferInstance⟩

lemma evenSize (k : ℕ) : ∃ m, size (2*(k+1)) = 6*m+4 := by
  induction k with
  | zero => exact ⟨0, by decide⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨4*m+2, ?_⟩
    rw [show 2*(k+1+1) = 2*(k+1)+1+1 by omega, size_step, size_step, hm]
    omega

theorem cofinalPositive : ∃ᶠ j in atTop, 0 < a (size j) := by
  apply frequently_atTop.2
  intro k
  obtain ⟨m, hm⟩ := evenSize k
  exact ⟨2*(k+1), by omega, hm.symm ▸ positive6 m⟩

end Cloitre
end PartPositive

-- Sharp.lean
section PartSharp
/-!
Scalar bound for the truncated projection in C2, p. 3.
Use reflection on the shorter half of the board and a single square.
-/

noncomputable section
namespace CloitreSharp
open Finset

def x (n i : ℕ) : ℝ := (i : ℝ) - ((n : ℝ) - 1) / 2

def sqSum (h : ℕ) : ℝ := ∑ j ∈ range h, ((j : ℝ) + 1)^2

def d (n i : ℕ) := sqSum (max i (n - 1 - i))

theorem sqSum_eval (h : ℕ) :
    6 * sqSum h = (h : ℝ) * (h + 1) * (2 * h + 1) := by
  induction h with
  | zero => simp [sqSum]
  | succ h ih =>
    unfold sqSum at ih ⊢
    rw [sum_range_succ, Nat.cast_succ]
    linarith

theorem sqSum_total (n : ℕ) :
    12 * ∑ i ∈ range n, sqSum i = (n : ℝ)^2 * (n^2 - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linarith [sqSum_eval n]

theorem d_pos {n : ℕ} (hn : 2 ≤ n) (i : ℕ) : 0 < d n i := by
  let h := max i (n - 1 - i)
  have hh : 0 < h := by unfold h; omega
  have hp : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hp' : 0 < (h : ℝ) * (h + 1) * (2 * h + 1) := by positivity
  change 0 < sqSum h
  linarith [sqSum_eval h]

theorem x_prefix (n k : ℕ) :
    2 * ∑ i ∈ range k, x n i = (k : ℝ) * (k - (n : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.cast_succ]
    unfold x at ih ⊢
    linarith

/-- The first k costs telescope after reflecting the index. -/
theorem d_half_eval {n k : ℕ} (hk : k ≤ n/2) :
    12 * ∑ i ∈ range k, d n i =
      (n : ℝ)^2 * (n^2 - 1) - (n - (k : ℝ))^2 * ((n - (k : ℝ))^2 - 1) := by
  have he : ∑ i ∈ range k, d n i = ∑ i ∈ range k, sqSum (n-1-i) := by
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [d, max_eq_right (by omega : i ≤ n-1-i)]
  have he' : ∑ i ∈ range k, sqSum (n-1-i) = ∑ i ∈ range k, sqSum (n-k+i) := by
    rw [← sum_range_reflect (fun i => sqSum (n-k+i)) k]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [show n-k+(k-1-i) = n-1-i by omega]
  rw [he, he']
  have ht := sum_range_add sqSum (n-k) k
  rw [Nat.sub_add_cancel (by omega : k ≤ n)] at ht
  have hm := sqSum_total (n-k)
  rw [Nat.cast_sub (by omega : k ≤ n)] at hm
  linarith [sqSum_total n]

theorem d_half (n : ℕ) :
    4 * ∑ i ∈ range (n/2), d n i ≤
      5 * (((n/2 : ℕ) : ℝ) * (n-((n/2 : ℕ) : ℝ)))^2 := by
  have h := d_half_eval (n := n) (k := n/2) le_rfl
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · have hh : (n : ℝ) = 2 * ((n/2 : ℕ) : ℝ) := by
      exact_mod_cast (show n = 2 * (n / 2) by omega)
    rw [hh] at h ⊢
    linarith [sq_nonneg ((n/2 : ℕ) : ℝ)]
  · have hh : (n : ℝ) = 2 * ((n/2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show n = 2 * (n / 2) + 1 by omega)
    have hc : ((n/2 : ℕ) : ℝ) ≤ ((n/2 : ℕ) : ℝ)^3 := by
      by_cases h₀ : n/2 = 0
      · simp [h₀]
      have h₁ : (1 : ℝ) ≤ ((n/2 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ n / 2 by omega)
      have h₂ : (1 : ℝ) ≤ ((n/2 : ℕ) : ℝ)^2 := by nlinarith
      nlinarith
    rw [hh] at h ⊢
    linarith

theorem square_bound (N X D : ℝ) (hD : 0 < D) :
    -(20 * N * X) ≤ 25 * N^2 * (X^2 / D) + 4 * D := by
  have hs := sq_nonneg (5 * N * X + 2 * D)
  field_simp
  linarith

theorem half_projection {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / 5 ≤ ∑ i ∈ range (n/2), (x n i)^2 / d n i := by
  let k := n/2
  let m := (k : ℝ) * (n - (k : ℝ))
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (by unfold k; omega)
  have hk' : (k : ℝ) < n := Nat.cast_lt.mpr (by unfold k; omega)
  have hm : 0 < m := mul_pos hk (sub_pos.mpr hk')
  have h := sum_le_sum (s := range k)
    (fun i _ => square_bound m (x n i) (d n i) (d_pos hn i))
  rw [sum_add_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h
  have hx : 2 * ∑ i ∈ range k, x n i = -m := by
    rw [x_prefix]
    unfold m
    ring
  have hd : 4 * ∑ i ∈ range k, d n i ≤ 5 * m^2 := d_half n
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 25 * m^2 by positivity)
  change 25 * m^2 * (1/5) ≤ 25 * m^2 * ∑ i ∈ range k, (x n i)^2 / d n i
  linarith [congrArg (fun y : ℝ => y * m) hx]
/-- Extend from the first half, dropping the middle summand for odd n. -/
theorem projection {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) / 5 ≤ ∑ i ∈ range n, (x n i)^2 / d n i := by
  let k := n/2
  let f := fun i => (x n i)^2 / d n i
  have hreflect : ∑ i ∈ range k, f (n-k+i) = ∑ i ∈ range k, f i := by
    rw [← sum_range_reflect (fun i => f (n-k+i)) k]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have hi'' : i < n/2 := hi'
    rw [show n-k+(k-1-i) = n-1-i by unfold k; omega]
    have h₁ : x n (n-1-i) = -x n i := by
      unfold x
      rw [Nat.cast_sub (by omega : i ≤ n-1), Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      ring
    have h₂ : d n (n-1-i) = d n i := by
      unfold d
      rw [show n-1-(n-1-i) = i by omega, max_comm]
    unfold f
    rw [h₁, h₂, neg_sq]
  have hmore : ∑ i ∈ range k, f i ≤ ∑ i ∈ range (n-k), f i := by
    refine sum_le_sum_of_subset_of_nonneg (range_mono (by unfold k; omega)) ?_
    exact fun i _ _ => div_nonneg (sq_nonneg _) (d_pos hn i).le
  have hill := sum_range_add f (n-k) k
  rw [Nat.sub_add_cancel (by unfold k; omega : k ≤ n), hreflect] at hill
  have hh : (1 : ℝ)/5 ≤ ∑ i ∈ range k, f i := half_projection hn
  change (2 : ℝ)/5 ≤ ∑ i ∈ range n, f i
  linarith

/-- The two remaining hypotheses here are the global Schur trace bound
and the projected test-vector bound. No matrix inequalities are assumed proved. -/
theorem gain {n : ℕ} (hn : 2 ≤ n) {S trX logΓ : ℝ}
    (schur : logΓ ≤ -S + 1 - trX)
    (test : 2 * S + ∑ i ∈ range n, (x n i)^2 / d n i ≤ trX) :
    (1 : ℝ) / 30 ≤ (Real.log 2 - logΓ) / 2 - 3 * S / 2 := by
  have h : (2 : ℝ) / 3 ≤ Real.log 2 := by
    convert Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
  linarith [projection hn]

end CloitreSharp
end
end PartSharp

-- MatrixGain.lean
section PartMatrixGain
/-!
Projected lower bound, C2 p. 3. This uses a pair of finite quadratic forms.
The solve D w = b is given as an equation to avoid choosing an inverse.
-/

noncomputable section
namespace CloitreSharp
open Matrix Finset

variable {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}

theorem projected_bound (sym : Dᵀ = D)
    (lo : ∀ z, 0 ≤ z ⬝ᵥ (D *ᵥ z)) (hi : ∀ z, z ⬝ᵥ (D *ᵥ z) ≤ 2 * (z ⬝ᵥ z))
    {b w v : ι → ℝ} (solve : D *ᵥ w = b) (fixed : D *ᵥ v = v)
    (c : ℝ) :
    b ⬝ᵥ b + 2 * c * (b ⬝ᵥ v) - c^2 * (v ⬝ᵥ v) ≤ 2 * (b ⬝ᵥ w) := by
  have swap (u t : ι → ℝ) : u ⬝ᵥ (D *ᵥ t) = (D *ᵥ u) ⬝ᵥ t := by
    rw [dotProduct_mulVec, ← mulVec_transpose, sym]
  have hwv : w ⬝ᵥ v = b ⬝ᵥ v := by
    simpa only [fixed, solve] using swap w v
  have a := lo ((2 : ℝ) • w - b - c • v)
  have e := hi (b - c • v)
  simp only [mulVec_sub, mulVec_smul, solve, fixed, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at a e
  rw [swap w b, swap v b, solve, fixed, hwv, dotProduct_comm w b, dotProduct_comm v b] at a
  rw [swap v b, fixed, dotProduct_comm v b] at e
  linarith

theorem projected_index {n i : ℕ} (hn : 2 ≤ n) (sym : Dᵀ = D)
    (lo : ∀ z, 0 ≤ z ⬝ᵥ (D *ᵥ z)) (hi : ∀ z, z ⬝ᵥ (D *ᵥ z) ≤ 2 * (z ⬝ᵥ z))
    {b w v : ι → ℝ} (solve : D *ᵥ w = b) (fixed : D *ᵥ v = v)
    (moment : b ⬝ᵥ v = 2 * x n i) (length : v ⬝ᵥ v = 4 * d n i) :
    b ⬝ᵥ b + (x n i)^2 / d n i ≤ 2 * (b ⬝ᵥ w) := by
  have h := projected_bound sym lo hi solve fixed (x n i / (2 * d n i))
  rw [moment, length] at h
  have hp := d_pos hn i
  field_simp at h ⊢
  linarith

/-- Data from a single family of axes. Each b i is the row of the axis-to-diagonal
incidence block. Only coordinates i < n are used. -/
structure AxisData (D : Matrix ι ι ℝ) (n : ℕ) where
  b : ℕ → ι → ℝ
  w : ℕ → ι → ℝ
  v : ℕ → ι → ℝ
  solve : ∀ i < n, D *ᵥ w i = b i
  fixed : ∀ i < n, D *ᵥ v i = v i
  moment : ∀ i < n, b i ⬝ᵥ v i = 2 * x n i
  length : ∀ i < n, v i ⬝ᵥ v i = 4 * d n i

variable {n : ℕ}

def AxisData.cost (A : AxisData D n) := ∑ i ∈ range n, A.b i ⬝ᵥ A.b i

def AxisData.response (A : AxisData D n) := ∑ i ∈ range n, A.b i ⬝ᵥ A.w i

theorem axis_test (hn : 2 ≤ n) (sym : Dᵀ = D)
    (lo : ∀ z, 0 ≤ z ⬝ᵥ (D *ᵥ z)) (hi : ∀ z, z ⬝ᵥ (D *ᵥ z) ≤ 2 * (z ⬝ᵥ z))
    (A : AxisData D n) :
    A.cost + ∑ i ∈ range n, (x n i)^2 / d n i ≤ 2 * A.response := by
  unfold AxisData.cost AxisData.response
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun i hi' =>
    projected_index hn sym lo hi (A.solve i (mem_range.mp hi')) (A.fixed i (mem_range.mp hi'))
      (A.moment i (mem_range.mp hi')) (A.length i (mem_range.mp hi'))

theorem matrix_gain (hn : 2 ≤ n) (sym : Dᵀ = D)
    (lo : ∀ z, 0 ≤ z ⬝ᵥ (D *ᵥ z)) (hi : ∀ z, z ⬝ᵥ (D *ᵥ z) ≤ 2 * (z ⬝ᵥ z))
    (rows cols : AxisData D n) {S logΓ : ℝ}
    (mass : rows.cost + cols.cost = 4 * S)
    (schur : logΓ ≤ -S + 1 - (rows.response + cols.response)) :
    (1 : ℝ) / 30 ≤ (Real.log 2 - logΓ) / 2 - 3 * S / 2 := by
  apply gain hn schur
  linarith [axis_test hn sym lo hi rows, axis_test hn sym lo hi cols]

/-- The diagonal block has the form D = I + R, where the diagonal-family
interaction R is symmetric, nonnegative and has row sums at most one. -/
theorem signed_row_bound {R : Matrix ι ι ℝ} (sym : Rᵀ = R)
    (nn : ∀ i j, 0 ≤ R i j) (sub : ∀ i, ∑ j, R i j ≤ 1) (z : ι → ℝ)
    (a : ℝ) (ha : a^2 = 1) :
    a * (z ⬝ᵥ (R *ᵥ z)) ≤ z ⬝ᵥ z := by
  have he : ∑ i, ∑ j, R i j * (z i)^2 ≤ z ⬝ᵥ z := by
    refine sum_le_sum (fun i _ => ?_)
    rw [← sum_mul, ← sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (sub i)
  have he' : ∑ i, ∑ j, R i j * (z j)^2 ≤ z ⬝ᵥ z := by
    rw [sum_comm]
    refine le_trans (sum_le_sum (fun j _ => sum_le_sum (fun i _ => ?_))) he
    have hh : R i j = R j i := congrArg (fun M : Matrix ι ι ℝ => M j i) sym
    rw [hh]
  have h : 2 * (a * (z ⬝ᵥ (R *ᵥ z))) ≤
      (∑ i, ∑ j, R i j * (z i)^2) + (∑ i, ∑ j, R i j * (z j)^2) := by
    unfold dotProduct
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simp only [mulVec, dotProduct, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have ht : 2 * (a * (z i * z j)) ≤ z i ^ 2 + z j ^ 2 := by
      have hh := congrArg (fun y : ℝ => y * (z j)^2) ha
      linarith [sq_nonneg (z i - a * z j)]
    linarith [mul_le_mul_of_nonneg_left ht (nn i j)]
  linarith

theorem gain_of_rows [DecidableEq ι] (hn : 2 ≤ n) {R : Matrix ι ι ℝ}
    (sym : Rᵀ = R) (nn : ∀ i j, 0 ≤ R i j) (sub : ∀ i, ∑ j, R i j ≤ 1)
    (rows cols : AxisData (1 + R) n) {S logΓ : ℝ}
    (mass : rows.cost + cols.cost = 4 * S)
    (schur : logΓ ≤ -S + 1 - (rows.response + cols.response)) :
    (1 : ℝ) / 30 ≤ (Real.log 2 - logΓ) / 2 - 3 * S / 2 := by
  apply matrix_gain hn (by rw [transpose_add, transpose_one, sym]) _ _ rows cols mass schur
  · intro z
    rw [add_mulVec, one_mulVec, dotProduct_add]
    linarith [signed_row_bound sym nn sub z (-1) (by norm_num)]
  · intro z
    rw [add_mulVec, one_mulVec, dotProduct_add]
    linarith [signed_row_bound sym nn sub z 1 (by norm_num)]
end CloitreSharp
end
end PartMatrixGain

-- Roughness.lean
section PartRoughness
/-! Adjacent-row roughness for the ordinary-board lift, using natural logs.
The board size is n+1. Both diagonal indices are shifted into [1,2n+1].
Index 0 and index 2n+2 are ghost labels with no incident cells. -/
namespace C2Lift
noncomputable section
open Real Finset

lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have t := mul_le_mul_of_nonneg_left h hx.le
  calc
    _ ≤ _ := t
    _ = _ := by field_simp

lemma oneWay {x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hxy : x ≤ y) (e : ℝ) :
    c^2 * ((y-x)^2/(x*y)) + 2*c*((e-(y-x))*(log y-log x)) ≤ e^2 := by
  have x0 : 0 < x := hc.trans_le hx
  have y0 : 0 < y := x0.trans_le hxy
  have vz : 0 ≤ log y - log x := sub_nonneg.mpr (Real.log_le_log x0 hxy)
  have vc : c*(log y-log x) ≤ y-x :=
    (mul_le_mul_of_nonneg_right hx vz).trans (tangent x0 y0)
  have vx : c*(y-x)/(x*y) ≤ log y-log x := by
    apply (div_le_iff₀ (mul_pos x0 y0)).mpr
    have H : y-x ≤ y*(log y-log x) := by linarith [tangent y0 x0]
    nlinarith only [mul_le_mul_of_nonneg_left H x0.le,
      mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hxy)]
  have t := mul_le_mul_of_nonneg_right vx (mul_nonneg hc.le (sub_nonneg.mpr hxy))
  have u := mul_le_mul_of_nonneg_right vc (mul_nonneg hc.le vz)
  rw [div_eq_mul_inv] at t ⊢
  linarith only [t, u, sq_nonneg (e-c*(log y-log x))]

theorem edge {x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) (e : ℝ) :
    c^2 * ((y-x)^2/(x*y)) + 2*c*((e-(y-x))*(log y-log x)) ≤ e^2 := by
  rcases le_total x y with hxy | hyx
  · exact oneWay hc hx hxy e
  · have h := oneWay hc hy hyx (-e)
    rw [mul_comm y x, ← neg_sub y x, neg_sq] at h
    linarith only [h]

abbrev Board (n : ℕ) := Fin (n+1) → Fin (n+1) → ℝ
abbrev Family (n : ℕ) := Fin (n+1) → Fin (n+1) → ℕ
variable {n : ℕ}

def diff : Family n := fun i j => i.val + (n-j.val) + 1
def plus : Family n := fun i j => i.val + j.val + 1

structure Geometry (f : Family n) : Prop where
  bound : ∀ i j, f i j < 2*n+2
  shift : ∀ (i : Fin n) j, f i.succ j = f i.castSucc j + 1
  inj : ∀ i, Function.Injective (f i)

lemma diffGeom : Geometry (diff (n:=n)) := by
  constructor
  · intro i j; unfold diff; omega
  · intro i j; simp [diff]; omega
  · intro i j k h; unfold diff at h; exact Fin.ext (by omega)

lemma plusGeom : Geometry (plus (n:=n)) := by
  constructor
  · intro i j; unfold plus; omega
  · intro i j; simp [plus]; omega
  · intro i j k h; unfold plus at h; exact Fin.ext (by omega)

def load (P : Board n) (f : Family n) (k : ℕ) (i : Fin (n+1)) :=
  ∑ j, if f i j = k then P i j else 0

def Balanced (P : Board n) (f : Family n) (s : ℕ → ℝ) : Prop :=
  ∀ k ≤ 2*n+2, (∑ i, load P f k i) = 1-s k

def energy (n : ℕ) (s : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (2*n+2), (s (k+1)-s k)^2/(s k*s (k+1))

def dlog (s : ℕ → ℝ) (k : ℕ) := log (s (k+1))-log (s k)
def dp (P : Board n) (i : Fin n) (j : Fin (n+1)) := P i.succ j - P i.castSucc j
def boundary (P : Board n) (f : Family n) (k : ℕ) :=
  load P f k (Fin.last n) - load P f (k+1) 0

lemma loadBound {P : Board n} {f : Family n} {B : ℝ}
    (G : Geometry f) (p : ∀ i j, 0 < P i j) (b : ∀ i j, P i j ≤ B)
    (k : ℕ) (i : Fin (n+1)) : 0 ≤ load P f k i ∧ load P f k i ≤ B := by
  unfold load
  by_cases h : ∃ j, f i j = k
  · obtain ⟨j,h⟩ := h
    rw [sum_eq_single j, if_pos h]
    · exact ⟨(p i j).le,b i j⟩
    · intro a _ ha; exact if_neg (fun h' => ha (G.inj i (h'.trans h.symm)))
    · simp
  · have no : ∀ j, f i j ≠ k := fun j e => h ⟨j,e⟩
    simp [no, (p i 0).le.trans (b i 0)]

lemma splitLoad {P : Board n} {f : Family n} {s : ℕ → ℝ}
    (G : Geometry f) (h : Balanced P f s) (k : ℕ) (hk : k < 2*n+2) :
    (∑ i : Fin n, ∑ j, if f i.castSucc j = k then dp P i j else 0) =
      boundary P f k - (s (k+1)-s k) := by
  have hh (i : Fin n) :
      (∑ j, if f i.castSucc j = k then dp P i j else 0) =
        load P f (k+1) i.succ - load P f k i.castSucc := by
    unfold load
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [G.shift]
    by_cases hj : f i.castSucc j = k <;> simp [dp,hj]
  have h0 := h k hk.le
  have h1 := h (k+1) (by omega)
  rw [Fin.sum_univ_castSucc] at h0
  rw [Fin.sum_univ_succ] at h1
  simp only [hh,sum_sub_distrib,boundary]
  linarith only [h0,h1]

def paired (P : Board n) (f : Family n) (s : ℕ → ℝ) :=
  ∑ i : Fin n, ∑ j, dp P i j * dlog s (f i.castSucc j)

lemma collect {P : Board n} {f : Family n} {s : ℕ → ℝ}
    (G : Geometry f) (h : Balanced P f s) :
    paired P f s = ∑ k ∈ range (2*n+2),
      (boundary P f k - (s (k+1)-s k)) * dlog s k := by
  let t (i : Fin n) (j : Fin (n+1)) (k : ℕ) :=
    (if f i.castSucc j = k then dp P i j else 0) * dlog s k
  have hh (i : Fin n) (j : Fin (n+1)) :
      dp P i j * dlog s (f i.castSucc j) = ∑ k ∈ range (2*n+2), t i j k := by
    simp [t, ite_mul, sum_ite_eq, G.bound]
  have hr (i : Fin n) : (∑ j, dp P i j * dlog s (f i.castSucc j)) =
      ∑ k ∈ range (2*n+2), ∑ j, t i j k := by
    simp only [hh]
    rw [sum_comm]
  unfold paired
  simp only [hr]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [← splitLoad G h k (mem_range.mp hk)]
  simp only [sum_mul,t]

lemma familyBound {P : Board n} {f : Family n} {s : ℕ → ℝ} {B c : ℝ}
    (G : Geometry f) (h : Balanced P f s) (p : ∀ i j, 0 < P i j)
    (b : ∀ i j, P i j ≤ B) (hc : 0 < c) (hs : ∀ k ≤ 2*n+2, c ≤ s k) :
    c^2 * energy n s + 2*c*paired P f s ≤ (2*(n:ℝ)+2)*B^2 := by
  rw [collect G h]
  unfold energy
  rw [mul_sum, mul_sum, ←sum_add_distrib]
  calc
    _ ≤ ∑ _k ∈ range (2*n+2), B^2 := by
      apply sum_le_sum
      intro k hk
      have hk' := mem_range.mp hk
      refine (edge hc (hs k hk'.le) (hs (k+1) (by omega)) (boundary P f k)).trans ?_
      have a := loadBound G p b k (Fin.last n)
      have z := loadBound G p b (k+1) 0
      unfold boundary
      exact sq_le_sq' (by linarith) (by linarith)
    _ = _ := by simp

lemma rowPair {P : Board n} {s t : ℕ → ℝ} {a b : Fin (n+1) → ℝ}
    (p : ∀ i j, 0 < P i j) (r : ∀ i, ∑ j, P i j = 1)
    (h : ∀ i j, log (P i j) = a i + b j + log (s (diff i j)) + log (t (plus i j)))
    (i : Fin n) :
    0 ≤ (∑ j, dp P i j * dlog s (diff i.castSucc j)) +
      (∑ j, dp P i j * dlog t (plus i.castSucc j)) := by
  have H (j : Fin (n+1)) :
      0 ≤ dp P i j * dlog s (diff i.castSucc j) +
          dp P i j * dlog t (plus i.castSucc j) +
          dp P i j * (a i.succ - a i.castSucc) := by
    have nonneg : 0 ≤ dp P i j * (log (P i.succ j) - log (P i.castSucc j)) := by
      unfold dp
      rcases le_total (P i.castSucc j) (P i.succ j) with l | l
      · exact mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (Real.log_le_log (p _ _) l))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l)
          (sub_nonpos.mpr (Real.log_le_log (p _ _) l))
    rw [h, h, diffGeom.shift, plusGeom.shift] at nonneg
    unfold dlog
    linarith only [nonneg]
  have z : ∑ j, dp P i j = 0 := by simp [dp, sum_sub_distrib, r]
  have hs := sum_nonneg (s:=univ) (fun j _ => H j)
  rw [sum_add_distrib, sum_add_distrib, ←sum_mul,z,zero_mul,add_zero] at hs
  exact hs

/-- Adjacent-row roughness. B is a per-cell upper bound.
    Both ghost slacks are 1 by the two balance equations. -/
theorem roughness {P : Board n} {s t : ℕ → ℝ} {a b : Fin (n+1) → ℝ} {B c : ℝ}
    (r : ∀ i, ∑ j, P i j = 1)
    (hs : Balanced P diff s) (ht : Balanced P plus t)
    (h : ∀ i j, P i j = Real.exp (a i + b j) * s (diff i j) * t (plus i j))
    (cap : ∀ i j, P i j ≤ B) (hc : 0 < c)
    (ls : ∀ k ≤ 2*n+2, c ≤ s k) (lt : ∀ k ≤ 2*n+2, c ≤ t k) :
    c^2 * (energy n s + energy n t) ≤ 4*((n:ℝ)+1)*B^2 := by
  have s0 (i j : Fin (n+1)) : 0 < s (diff i j) := hc.trans_le (ls _ (diffGeom.bound i j).le)
  have t0 (i j : Fin (n+1)) : 0 < t (plus i j) := hc.trans_le (lt _ (plusGeom.bound i j).le)
  have p (i j : Fin (n+1)) : 0 < P i j := by
    rw [h]
    exact mul_pos (mul_pos (exp_pos _) (s0 i j)) (t0 i j)
  have l (i j : Fin (n+1)) :
      log (P i j) = a i + b j + log (s (diff i j)) + log (t (plus i j)) := by
    rw [h,Real.log_mul (mul_pos (exp_pos _) (s0 i j)).ne' (t0 i j).ne',
        Real.log_mul (exp_pos _).ne' (s0 i j).ne',Real.log_exp]
  have R : 0 ≤ paired P diff s + paired P plus t := by
    unfold paired
    rw [←sum_add_distrib]
    exact sum_nonneg fun i _ => rowPair p r l i
  have us := familyBound diffGeom hs p cap hc ls
  have ut := familyBound plusGeom ht p cap hc lt
  linarith only [us,ut,mul_nonneg hc.le R]

end
end C2Lift
end PartRoughness

-- LiftCost.lean
section PartLiftCost
/-! The C2 arithmetic lift, in four-child coordinates.
The difference of the trial contributions is expressed in parent coordinates.
No bijection to a separately indexed fine board is assumed or proved here. -/
namespace C2Lift
noncomputable section
open Real Finset
variable {n : ℕ}

def share (p x y : ℝ) := p/2 * (((x+y)/2)/x)

def childExcess (p : ℝ) (s t : ℕ → ℝ) (d a : ℕ) :=
  share p (t a) (t (a-1)) + share p (s d) (s (d-1)) +
  share p (s d) (s (d+1)) + share p (t a) (t (a+1)) - 2*p

def fourMass (P : Board n) (s t : ℕ → ℝ) :=
  ∑ i, ∑ j, childExcess (P i j) s t (diff i j) (plus i j)

def drift (s : ℕ → ℝ) (k : ℕ) :=
  (s (k+1)-s k)/(s k) + (s (k-1)-s k)/(s k)

lemma splitChild (p : ℝ) (s t : ℕ → ℝ) (d a : ℕ) (hd : 0 < s d) (ha : 0 < t a) :
    4 * childExcess p s t d a = p * drift s d + p * drift t a := by
  unfold childExcess share drift
  field_simp
  ring

lemma gather {P : Board n} {f : Family n} {s : ℕ → ℝ} (h : Balanced P f s)
    (o : ℕ) (ho : o ≤ 1) (u : ℕ → ℝ)
    (hf : ∀ i j, o ≤ f i j ∧ f i j < 2*n+2) :
    (∑ i, ∑ j, P i j * u (f i j-o)) =
      ∑ k ∈ range (2*n+2), (1-s (k+o)) * u k := by
  let z (i j : Fin (n+1)) (k : ℕ) :=
    (if f i j = k+o then P i j else 0)*u k
  have hh (i j : Fin (n+1)) :
      P i j * u (f i j-o) = ∑ k ∈ range (2*n+2), z i j k := by
    obtain ⟨hl,hu⟩ := hf i j
    rw [sum_eq_single (f i j-o)]
    · simp [z,Nat.sub_add_cancel hl]
    · intro k _ hne
      have ne : f i j ≠ k+o := by omega
      simp [z,ne]
    · intro no
      exact False.elim (no (mem_range.mpr (by omega)))
  have hr (i : Fin (n+1)) : (∑ j, P i j * u (f i j-o)) =
      ∑ k ∈ range (2*n+2), ∑ j, z i j k := by
    simp only [hh]
    rw [sum_comm]
  simp only [hr]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  rw [← h (k+o) (by omega)]
  simp only [sum_mul,z,load]

lemma familyMass {P : Board n} {f : Family n} {s : ℕ → ℝ} (h : Balanced P f s)
    (hf : ∀ i j, 1 ≤ f i j ∧ f i j < 2*n+2)
    (hs : ∀ k ≤ 2*n+2, 0 < s k) :
    (∑ i, ∑ j, P i j * drift s (f i j)) = energy n s := by
  have R := gather h 0 (by decide) (fun k => (s (k+1)-s k)/(s k))
    (fun i j => ⟨Nat.zero_le _,(hf i j).2⟩)
  have L := gather h 1 (by decide) (fun k => (s k - s (k+1))/(s (k+1))) hf
  have down (i j : Fin (n+1)) : f i j-1+1=f i j := Nat.sub_add_cancel (hf i j).1
  simp only [Nat.sub_zero,Nat.add_zero] at R
  simp only [down] at L
  simp only [drift,mul_add,sum_add_distrib]
  rw [R,L,←sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have h0 := mem_range.mp hk
  have x := hs k h0.le
  have y := hs (k+1) (by omega)
  field_simp
  ring

theorem massIdentity {P : Board n} {s t : ℕ → ℝ}
    (hs : Balanced P diff s) (ht : Balanced P plus t)
    (ls : ∀ k ≤ 2*n+2, 0 < s k) (lt : ∀ k ≤ 2*n+2, 0 < t k) :
    4 * fourMass P s t = energy n s + energy n t := by
  have hd (i j : Fin (n+1)) : 1 ≤ diff i j ∧ diff i j < 2*n+2 :=
    ⟨by unfold diff; omega,diffGeom.bound i j⟩
  have ha (i j : Fin (n+1)) : 1 ≤ plus i j ∧ plus i j < 2*n+2 :=
    ⟨by unfold plus; omega,plusGeom.bound i j⟩
  have hc (i j : Fin (n+1)) := splitChild (P i j) s t (diff i j) (plus i j)
    (ls _ (hd i j).2.le) (lt _ (ha i j).2.le)
  unfold fourMass
  simp only [mul_sum,hc,sum_add_distrib]
  rw [familyMass hs hd ls,familyMass ht ha lt]

def penalty (x : ℝ) := x-1-log x

/-- Even and odd fine terms minus two copies of the parent terms.
    The included first index is a ghost, with zero cost. -/
def slackExcess (n : ℕ) (s : ℕ → ℝ) :=
  (∑ k ∈ range (2*n+2), (penalty (s k) + penalty ((s k + s (k+1))/2))) -
    2 * ∑ k ∈ range (2*n+2), penalty (s k)

lemma midpointPenalty {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    penalty ((x+y)/2) ≤ (penalty x + penalty y)/2 := by
  have hm : 0 < (x+y)/2 := by positivity
  have h := tangent hm hx
  have k := tangent hm hy
  have u : log x + log y - 2*log ((x+y)/2) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hm
    linarith only [h,k]
  unfold penalty
  linarith only [u]

lemma slackBound {P : Board n} {f : Family n} {s : ℕ → ℝ}
    (h : Balanced P f s) (hf : ∀ i j, 1 ≤ f i j ∧ f i j < 2*n+2)
    (hs : ∀ k ≤ 2*n+2, 0 < s k) : slackExcess n s ≤ 0 := by
  have endPt (k : ℕ) (hk : k=0 ∨ k=2*n+2) : s k = 1 := by
    have ne (i j : Fin (n+1)) : f i j ≠ k := by
      obtain ⟨hl,hu⟩ := hf i j
      omega
    have h0 := h k (by omega)
    simp only [load,ne,if_false,sum_const_zero] at h0
    linarith only [h0]
  have z := Finset.sum_range_sub (fun k => penalty (s k)) (2*n+2)
  rw [endPt (2*n+2) (Or.inr rfl),endPt 0 (Or.inl rfl),sub_self] at z
  have H (k : ℕ) (hk : k ∈ range (2*n+2)) :
      2 * (penalty (s k) + penalty ((s k+s (k+1))/2)) ≤
      4 * penalty (s k) + (penalty (s (k+1))-penalty (s k)) := by
    have hu := mem_range.mp hk
    linarith only [midpointPenalty (hs k hu.le) (hs (k+1) (by omega))]
  have Z := sum_le_sum H
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,z] at Z
  unfold slackExcess
  rw [sum_add_distrib]
  linarith only [Z]

def trialExcess (P : Board n) (s t : ℕ → ℝ) :=
  fourMass P s t + slackExcess n s + slackExcess n t

theorem quarterEnergy {P : Board n} {s t : ℕ → ℝ}
    (hs : Balanced P diff s) (ht : Balanced P plus t)
    (ls : ∀ k ≤ 2*n+2, 0 < s k) (lt : ∀ k ≤ 2*n+2, 0 < t k) :
    trialExcess P s t ≤ (energy n s + energy n t)/4 := by
  have hd (i j : Fin (n+1)) : 1 ≤ diff i j ∧ diff i j < 2*n+2 :=
    ⟨by unfold diff; omega,diffGeom.bound i j⟩
  have ha (i j : Fin (n+1)) : 1 ≤ plus i j ∧ plus i j < 2*n+2 :=
    ⟨by unfold plus; omega,plusGeom.bound i j⟩
  unfold trialExcess
  linarith only [massIdentity hs ht ls lt,slackBound hs hd ls,slackBound ht ha lt]

/-- At side length N=n+1, the excess is at most N B²/c².
For B=C/N this equals C²/(N c²). -/
theorem liftBound {P : Board n} {s t : ℕ → ℝ} {a b : Fin (n+1) → ℝ} {B c : ℝ}
    (r : ∀ i, ∑ j, P i j = 1)
    (hs : Balanced P diff s) (ht : Balanced P plus t)
    (h : ∀ i j, P i j = Real.exp (a i + b j) * s (diff i j) * t (plus i j))
    (cap : ∀ i j, P i j ≤ B) (hc : 0 < c)
    (ls : ∀ k ≤ 2*n+2, c ≤ s k) (lt : ∀ k ≤ 2*n+2, c ≤ t k) :
    c^2 * trialExcess P s t ≤ ((n:ℝ)+1)*B^2 := by
  have hq := quarterEnergy hs ht (fun k hk => hc.trans_le (ls k hk))
    (fun k hk => hc.trans_le (lt k hk))
  have hr := roughness r hs ht h cap hc ls lt
  linarith only [hr,mul_le_mul_of_nonneg_left hq (sq_nonneg c)]

end
end C2Lift
end PartLiftCost

-- Bridge.lean
section PartBridge
/-! Conditional bridge from finite inequalities to the exact catalogue proposition.
The three fields of Inputs remain obligations. This file supplies no instance. -/
noncomputable section
namespace Cloitre
open OMA.S_oeis_a000170 Filter Topology C2Lift CloitreSharp

/-- N = n+1. The last inequality is the variational part of board doubling. -/
def Trial (n : ℕ) (C c cost : ℝ) : Prop :=
  ∃ (P : Board n) (s t : ℕ → ℝ) (r z : Fin (n+1) → ℝ),
    (∀ i, ∑ j, P i j = 1) ∧ Balanced P diff s ∧ Balanced P C2Lift.plus t ∧
    (∀ i j, P i j = Real.exp (r i + z j) * s (diff i j) * t (C2Lift.plus i j)) ∧
    (∀ i j, P i j ≤ C / ((n:ℝ)+1)) ∧
    (∀ k ≤ 2*n+2, c ≤ s k) ∧ (∀ k ≤ 2*n+2, c ≤ t k) ∧
    cost ≤ trialExcess P s t

theorem Trial.bound {n : ℕ} {C c cost : ℝ} (h : Trial n C c cost) (hc : 0 < c) :
    cost ≤ (C^2 / c^2) / ((n:ℝ)+1) := by
  obtain ⟨P,s,t,r,z,row,ds,dt,fac,cap,ls,lt,ineq⟩ := h
  have e := liftBound row ds dt fac cap hc ls lt
  have hn : (0:ℝ) < n+1 := by positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  calc
    _ ≤ ((n:ℝ)+1) * (C / ((n:ℝ)+1))^2 := by
      linarith only [e,mul_le_mul_of_nonneg_left ineq (sq_nonneg c)]
    _ = _ := by field_simp

/-- S, g stand for the cell square mass and log Γ. The last inequality
allows a fixed loss 1/60 in log count compared with the predictor. -/
def CountWitness (N : ℕ) (surplus : ℝ) : Prop :=
  ∃ (R : Matrix (Fin (4*N-2)) (Fin (4*N-2)) ℝ)
    (rows cols : AxisData (1 + R) N) (S g : ℝ),
    R.transpose = R ∧ (∀ i j, 0 ≤ R i j) ∧ (∀ i, ∑ j, R i j ≤ 1) ∧
    rows.cost + cols.cost = 4*S ∧
    g ≤ -S + 1 - (rows.response + cols.response) ∧
    (Real.log 2 - g)/2 - 3*S/2 - 1/60 ≤ surplus

theorem CountWitness.bound {N : ℕ} {surplus : ℝ} (h : CountWitness N surplus)
    (hn : 2 ≤ N) : 1/60 ≤ surplus := by
  obtain ⟨R,rows,cols,S,g,sym,nn,sub,mass,schur,ineq⟩ := h
  linarith only [ineq,gain_of_rows hn sym nn sub rows cols mass schur]

/-- Supply these three facts for a single reference b j, intended as
log(T_(2^j)/(2^j)!). No limit of b j / 2^j is required. -/
structure Inputs (b : ℕ → ℝ) : Prop where
  trial : ∃ C c : ℝ, 0 < c ∧ ∀ᶠ j in atTop,
    Trial (size j - 1) C c (b (j+1) - 2*b j)
  upper : ∀ k : ℕ, 1 ≤ k → ∀ᶠ j in atTop,
    0 < a (size j) → U j - b j ≤ 18 * w j / k
  lower : ∃ᶠ j in atTop, 0 < a (size j) ∧ CountWitness (size j) (U j - b j)

variable {b : ℕ → ℝ}
theorem Inputs.lift (h : Inputs b) : Lift b := by
  obtain ⟨C,c,hc,hj⟩ := h.trial
  intro ε he
  filter_upwards [hj, (w_top.const_div_atTop (C^2 / c^2)).eventually_le_const he]
    with j htrial hsmall
  have hs : 1 ≤ size j := Nat.one_le_iff_ne_zero.mpr (by unfold size; positivity)
  have heq : ((size j - 1 : ℕ) : ℝ)+1 = w j := by
    rw [Nat.cast_sub hs, Nat.cast_one, sub_add_cancel]
    rfl
  have hcost := htrial.bound hc
  rw [heq] at hcost
  exact hcost.trans hsmall

theorem Inputs.small (h : Inputs b) : Small (U - b) := by
  intro ε he
  have hc : Tendsto (fun k : ℕ => 18 / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 18
  obtain ⟨k,hk,hε⟩ := ((eventually_ge_atTop 1).and (hc.eventually_le_const he)).exists
  apply ((cofinalPositive.and_eventually (h.upper k hk))).mono
  intro j hj
  rw [Pi.sub_apply]
  apply (hj.2 hj.1).trans
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hε (w_pos j).le

theorem Inputs.wins (h : Inputs b) : ∃ᶠ j in atTop, 1/60 ≤ U j - b j := by
  apply (h.lower.and_eventually (size_top.eventually (eventually_ge_atTop 2))).mono
  exact fun _ e => e.1.2.bound e.2

theorem Inputs.spikes (h : Inputs b) : ∃ᶠ j in atTop, 1/120 < gap j :=
  Cloitre.spikes h.lift h.small h.wins (by norm_num) (by norm_num)

/-- The right side unfolds to the negation of the exact OMA statement. -/
theorem conditional (h : Inputs b) : ¬ Strong :=
  exclude (by norm_num : (0:ℝ) < 1/60) h.lift h.small h.wins

end Cloitre
end
end PartBridge

-- LocalTests.lean
section PartLocalTests
/-! Reduction hypotheses only, after @Zihanbubu, Apache 2.0.
Extracted unchanged from the pinned reduction, with local imports.
No theorem of that reduction is imported or used. -/
namespace OMA.R_oeis_a000170_R1_H2_R1
open OMA.S_oeis_a000170 Filter Topology Real

/-- The normalized count at size 2n+1 is asymptotically multiplicative
at the adjacent sizes n and n+1, in logarithms. -/
def H1 : Prop :=
  let F := fun n : ℕ => log ((a n : ℝ) / (n.factorial : ℝ))
  Tendsto (fun n : ℕ => F (2*n+1) - F (n+1) - F n) atTop (𝓝 0)

/-- The one-step normalized log increments at 2n and n agree to o(1). -/
def H2 : Prop :=
  let F := fun n : ℕ => log ((a n : ℝ) / (n.factorial : ℝ))
  Tendsto (fun n : ℕ => F (2*n+1) - F (2*n) - (F (n+1) - F n)) atTop (𝓝 0)

end OMA.R_oeis_a000170_R1_H2_R1

namespace Cloitre
open OMA.R_oeis_a000170_R1_H2_R1 OMA.S_oeis_a000170 Filter Topology

/-- This conclusion does not identify a particular false premise. -/
theorem incompatible {b : ℕ → ℝ} (h : Inputs b) : ¬ (H1 ∧ H2) := by
  rintro ⟨hl,hr⟩
  have t := (hr.sub hl).comp size_top
  rw [sub_zero] at t
  have hg : Tendsto gap atTop (𝓝 0) := by
    refine t.congr fun j => ?_
    unfold gap U u
    rw [size_step]
    simp only [Function.comp_apply]
    ring
  obtain ⟨j,h₁,h₂⟩ := (h.spikes.and_eventually (hg.eventually_le_const
    (by norm_num : (0:ℝ) < 1/120))).exists
  exact (not_lt_of_ge h₂) h₁

end Cloitre
end PartLocalTests

-- Upper.lean
section PartUpper
/- Ordinary queens, C2 p. 4. Owner separation and finite survival counts.
   Number the ranks so that 0,...,j-1 are the unrevealed ranks. -/

namespace CloitreUpper

inductive Owner (n : Nat) where
  | queen (row : Fin n)
  | minus (d : Int)
  | plus (s : Int)

variable {n : Nat}

def minus (σ : Fin n → Fin n) (i : Fin n) := (i.val : Int) - (σ i).val
def plus (σ : Fin n → Fin n) (i : Fin n) := (i.val : Int) + (σ i).val

/-- An empty diagonal has its own marker. -/
noncomputable def owner (f : Fin n → Int) (mark : Int → Owner n) (d : Int) : Owner n :=
  if h : ∃ r, f r = d then .queen h.choose else mark d

private theorem owner_form (f : Fin n → Int) (mark : Int → Owner n) (d : Int) :
    (∃ r, owner f mark d = .queen r ∧ f r = d) ∨ owner f mark d = mark d := by
  unfold owner
  split
  · rename_i h
    exact .inl ⟨_, rfl, h.choose_spec⟩
  · exact .inr rfl

theorem uniqueDiagonals (σ : Fin n → Fin n)
    (h : ∀ i j : Fin n, i ≠ j →
      |(↑(σ i).val : Int) - (σ j).val| ≠ |(↑i.val : Int) - j.val|) :
    Function.Injective (minus σ) ∧ Function.Injective (plus σ) := by
  constructor <;> intro i j he <;> apply Classical.byContradiction <;>
    intro hn <;> have := h i j hn <;> simp only [minus, plus] at he <;>
    simp only [← Int.natCast_natAbs] at this <;> omega

/-- The queen in row i and the queen in column j, recorded by its row c,
    plus the two diagonal owners. -/
noncomputable def owners (σ : Fin n → Fin n) (i j c : Fin n) : List (Owner n) :=
  [.queen i, .queen c,
   owner (minus σ) .minus ((i.val : Int) - j.val),
   owner (plus σ) .plus ((i.val : Int) + j.val)]

theorem distinctOwners (σ : Fin n → Fin n) (i j c : Fin n)
    (column : σ c = j) (absent : σ i ≠ j) : (owners σ i j c).Nodup := by
  have hic : i ≠ c := fun h => absent ((congrArg σ h).trans column)
  unfold owners
  rcases owner_form (minus σ) .minus ((i.val : Int)-j.val) with ⟨r, hr, h₁⟩ | hr <;>
    rcases owner_form (plus σ) .plus ((i.val : Int)+j.val) with ⟨s, hs, h₂⟩ | hs <;>
    rw [hr, hs] <;> simp [hic] <;> simp only [minus, plus] at * <;>
    repeat' first | constructor | intro h; subst_vars; omega
  intro he
  subst s
  have he : r = i := by omega
  subst r
  omega

open Finset
variable {k a j : ℕ}

private theorem move (x y : Fin k ↪ Fin a) :
    ∃ π : Equiv.Perm (Fin a), ∀ i, π (x i) = y i := by
  let f := Function.extend x y (id : Fin a → Fin a)
  have he (i : Fin k) : f (x i) = y i := x.injective.extend_apply y id i
  have hm : Set.MapsTo f (Set.range x) (↑(univ : Finset (Fin a))) :=
    fun _ _ => mem_univ _
  have hi : Set.InjOn f (Set.range x) := by
    rintro _ ⟨i,rfl⟩ _ ⟨l,rfl⟩ h
    rw [he, he] at h
    exact congrArg x (y.injective h)
  obtain ⟨g,hg⟩ := hm.exists_equiv_extend_of_card_eq (card_univ.symm) hi
  let e : ↥(univ : Finset (Fin a)) ≃ Fin a := ⟨Subtype.val, fun z => ⟨z,mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  refine ⟨g.trans e, ?_⟩
  intro i
  exact (hg (x i) ⟨i,rfl⟩).trans (he i)

def trials (j : ℕ) (x : Fin k ↪ Fin a) : ℕ :=
  ∑ π : Equiv.Perm (Fin a), if ∀ i, (π (x i)).val < j then 1 else 0

private theorem sameTrials (j : ℕ) (x y : Fin k ↪ Fin a) :
    trials j x = trials j y := by
  obtain ⟨ρ,hρ⟩ := move y x
  refine Fintype.sum_equiv (Equiv.mulRight ρ) _ _ ?_
  intro π
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, hρ]

private theorem embedded (hj : j ≤ a) (π : Equiv.Perm (Fin a)) :
    (∑ x : Fin k ↪ Fin a, if ∀ i, (π (x i)).val < j then 1 else 0) =
      j.descFactorial k := by
  rw [← card_filter]
  have hcard : (univ : Finset (Fin k ↪ Fin j)).card = j.descFactorial k := by
    simp
  rw [← hcard]
  symm
  refine Finset.card_bij (fun x _ => (x.trans (Fin.castLEEmb hj)).trans π.symm.toEmbedding)
    ?_ ?_ ?_
  · intro x _
    simp [Fin.castLEEmb]
  · intro x _ y _ h
    apply Function.Embedding.ext
    intro i
    have H := congrArg (fun z : Fin k ↪ Fin a => z i) h
    simpa [Fin.castLEEmb, Fin.ext_iff] using H
  · intro y hy
    have hy' := (mem_filter.mp hy).2
    let x : Fin k ↪ Fin j := ⟨fun i => ⟨(π (y i)).val, hy' i⟩, by
      intro i l h
      exact y.injective (π.injective (Fin.ext (congrArg (@Fin.val j) h)))⟩
    refine ⟨x, mem_univ _, ?_⟩
    apply Function.Embedding.ext
    intro i
    exact π.symm_apply_apply (y i)

/-- Count by ordering first, then by choosing the k distinct objects first. -/
theorem rankCount (hj : j ≤ a) (x : Fin k ↪ Fin a) :
    a.descFactorial k * trials j x = a.factorial * j.descFactorial k := by
  let f (z : Fin k ↪ Fin a) (π : Equiv.Perm (Fin a)) :=
    if ∀ i, (π (z i)).val < j then 1 else 0
  have h₁ : ∑ z, ∑ π, f z π = a.descFactorial k * trials j x := by
    have hc : (univ : Finset (Fin k ↪ Fin a)).card = a.descFactorial k := by simp
    rw [← hc]
    exact sum_const_nat fun z _ => sameTrials j z x
  have h₂ : ∑ π, ∑ z, f z π = a.factorial * j.descFactorial k := by
    have hc : (univ : Finset (Equiv.Perm (Fin a))).card = a.factorial := by
      rw [card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← hc]
    exact sum_const_nat fun π _ => embedded hj π
  rw [← h₁, sum_comm, h₂]

theorem rankRatio (hj : j ≤ a) (k : ℕ) :
    j.descFactorial k * a^k ≤ a.descFactorial k * j^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : (j-k)*a ≤ (a-k)*j := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm j a]
      have := Nat.mul_le_mul_left k hj
      omega
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc
      _ = ((j-k)*a) * (j.descFactorial k * a^k) := by ring
      _ ≤ ((a-k)*j) * (a.descFactorial k * j^k) := Nat.mul_le_mul step ih
      _ = _ := by ring

/-- Uniform survival of k distinct objects, including the case j < k. -/
theorem survival (hj : j ≤ a) (x : Fin k ↪ Fin a) :
    trials j x * a^k ≤ a.factorial * j^k := by
  have hka : k ≤ a := by simpa using Fintype.card_le_of_injective x x.injective
  apply Nat.le_of_mul_le_mul_left _ (Nat.descFactorial_pos.mpr hka)
  rw [← Nat.mul_assoc, rankCount hj x, Nat.mul_assoc, Nat.mul_left_comm (a.descFactorial k)]
  exact Nat.mul_le_mul_left _ (rankRatio hj k)

/-- The nonchosen cell's four owners are indexed by their slots in the
    augmented solution. The hypothesis on "slot" need only hold on these
    owners. No injectivity on unused objects is required. -/
theorem absentCell (σ : Equiv.Perm (Fin n)) (r c : Fin n)
    (absent : σ r ≠ c) (hj : j ≤ a)
    (slot : Owner n → Fin a)
    (faithful : Set.InjOn slot {o | o ∈ owners σ r c (σ.symm c)}) :
    (∑ π : Equiv.Perm (Fin a),
      if ∀ o ∈ owners σ r c (σ.symm c), (π (slot o)).val < j
      then 1 else 0) * a^4 ≤ a.factorial * j^4 := by
  let v := owners σ r c (σ.symm c)
  have hd : v.Nodup := distinctOwners σ r c (σ.symm c) (σ.apply_symm_apply c) absent
  let x : Fin 4 ↪ Fin a := ⟨fun i => slot (v.get i), by
    intro i l h
    exact hd.get_inj_iff.mp (faithful (v.get_mem i) (v.get_mem l) h)⟩
  have he : (∑ π : Equiv.Perm (Fin a),
      if ∀ o ∈ v, (π (slot o)).val < j then 1 else 0) = trials j x := by
    unfold trials
    apply Finset.sum_congr rfl
    intro π _
    simp only [List.forall_mem_iff_get]
    rfl
  rw [← show trials j x = _ from he.symm]
  exact survival hj x

/-- Single-prefix inequality. S indexes possible next objects.
    m counts extensions through each object, M counts all extensions.
    Z can include additional available objects with zero extensions. -/
theorem prefixLog {α : Type*} (S : Finset α) (m w : α → ℝ) (M J Z : ℝ)
    (hm : ∀ o ∈ S, 0 < m o) (hw : ∀ o ∈ S, 0 < w o)
    (hM : 0 < M) (hJ : 0 < J)
    (total : ∑ o ∈ S, m o = M) (available : ∑ o ∈ S, w o ≤ Z) :
    (∑ o ∈ S, m o * Real.log (M * w o / (J * m o))) ≤ M * (Z/J - 1) := by
  calc
    _ ≤ ∑ o ∈ S, (M/J * w o - m o) := by
      apply Finset.sum_le_sum
      intro o ho
      have hm' := hm o ho
      have hw' := hw o ho
      refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
          (show 0 < M * w o / (J * m o) by positivity)) hm'.le).trans ?_
      apply le_of_eq
      field_simp
    _ = M/J * (∑ o ∈ S, w o) - M := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, total]
    _ ≤ M/J * Z - M := by gcongr
    _ = M * (Z/J - 1) := by ring

section Histories
variable {H B : Type*} [Fintype H] [DecidableEq B]

/-- Number of histories with a specified prefix. -/
noncomputable def mult (u : H → B) (b : B) : ℝ :=
  ((univ.filter fun h => u h = b).card : ℝ)

private theorem mult_pos (u : H → B) {b : B} (hb : b ∈ univ.image u) :
    0 < mult u b := by
  obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hb
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨h, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)

private theorem groupHist (u : H → B) (f : B → ℝ) :
    ∑ h, f (u h) = ∑ b ∈ univ.image u, mult u b * f b := by
  have into : ∀ h ∈ (univ : Finset H), u h ∈ univ.image u :=
    fun h hh => mem_image_of_mem u hh
  rw [← sum_fiberwise_of_maps_to into (fun h => f (u h))]
  apply sum_congr rfl
  intro b _
  calc
    _ = ∑ _h ∈ univ.filter (fun h => u h = b), f b := by
      exact sum_congr rfl fun h hh => congrArg f (mem_filter.mp hh).2
    _ = _ := by simp [mult]

private theorem childrenTotal (u v : H → B) (g : B → B) (hg : ∀ h, g (v h) = u h) (b : B) :
    ∑ c ∈ univ.image v with g c = b, mult v c = mult u b := by
  have h := groupHist v (fun c => if g c = b then (1:ℝ) else 0)
  simpa only [hg, mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul,
    mult] using h.symm

/-- Parent u and child v are the two prefixes of a full history at one
    transition. g removes the final revealed object from a child. -/
theorem historyRank (u v : H → B) (g : B → B) (hg : ∀ h, g (v h) = u h)
    (w Z : B → ℝ) (J : ℝ) (hJ : 0 < J)
    (hw : ∀ c ∈ univ.image v, 0 < w c)
    (available : ∀ b ∈ univ.image u, (∑ c ∈ univ.image v with g c = b, w c) ≤ Z b)
    (bound : (∑ h, Z (u h)) ≤ (Fintype.card H : ℝ) * J) :
    (∑ h, Real.log (mult u (u h))) - (∑ h, Real.log (mult v (v h))) +
      (∑ h, Real.log (w (v h))) ≤ (Fintype.card H : ℝ) * Real.log J := by
  let L (c : B) := Real.log (mult u (g c) * w c / (J * mult v c))
  have into : ∀ c ∈ univ.image v, g c ∈ univ.image u := by
    intro c hc
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hc
    rw [hg]
    exact mem_image_of_mem _ hh
  have step : (∑ h, L (v h)) ≤ 0 := by
    calc
      _ = ∑ b ∈ univ.image u, ∑ c ∈ univ.image v with g c = b, mult v c * L c := by
        rw [groupHist v L, sum_fiberwise_of_maps_to into]
      _ ≤ ∑ b ∈ univ.image u, mult u b * (Z b/J - 1) := by
        apply sum_le_sum
        intro b hb
        let S := (univ.image v).filter (fun c => g c = b)
        have h1 : ∀ c ∈ S, 0 < mult v c := fun c hc => mult_pos v (mem_filter.mp hc).1
        have h2 : ∀ c ∈ S, 0 < w c := fun c hc => hw c (mem_filter.mp hc).1
        refine le_trans (le_of_eq ?_) (prefixLog S (mult v) w (mult u b) J (Z b)
          h1 h2 (mult_pos u hb) hJ (childrenTotal u v g hg b) (available b hb))
        apply sum_congr rfl
        intro c hc
        unfold L
        rw [(mem_filter.mp hc).2]
      _ = ∑ h, (Z (u h)/J - 1) := (groupHist u (fun b => Z b/J - 1)).symm
      _ ≤ 0 := by
        simp only [div_eq_mul_inv, sum_sub_distrib, ← sum_mul, sum_const, card_univ,
          nsmul_eq_mul, mul_one]
        rw [← div_eq_mul_inv, sub_nonpos, div_le_iff₀ hJ]
        exact bound
  have expand (h : H) : L (v h) = Real.log (mult u (u h)) - Real.log (mult v (v h)) +
      Real.log (w (v h)) - Real.log J := by
    have hu := mult_pos u (mem_image_of_mem u (mem_univ h))
    have hv := mult_pos v (mem_image_of_mem v (mem_univ h))
    have hw' := hw (v h) (mem_image_of_mem v (mem_univ h))
    unfold L
    rw [hg, Real.log_div (by positivity) (by positivity), Real.log_mul hu.ne' hw'.ne',
      Real.log_mul hJ.ne' hv.ne']
    ring
  simpa only [expand, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, sub_nonpos] using step

private theorem logFac (a : ℕ) :
    (∑ i ∈ range a, Real.log ((i : ℝ) + 1)) = Real.log (a.factorial : ℝ) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hf : 0 < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
    rw [sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.log_mul (by positivity) hf.ne', add_comm]

/-- Prefix p i h leaves i objects unrevealed. Thus p 0 is injective and
    p a is constant. The conclusion bounds log Q times the history count
    without any assumptions on the distribution of true solutions. -/
theorem historyTotal (a Q : ℕ) (hQ : 0 < Q) (count : Fintype.card H = Q * a.factorial)
    (p : ℕ → H → B) (g : ℕ → B → B) (w Z : ℕ → B → ℝ)
    (full : Function.Injective (p 0)) (empty : ∀ h l, p a h = p a l)
    (parent : ∀ i < a, ∀ h, g i (p i h) = p (i+1) h)
    (hw : ∀ i < a, ∀ c ∈ univ.image (p i), 0 < w i c)
    (available : ∀ i < a, ∀ b ∈ univ.image (p (i+1)),
      (∑ c ∈ univ.image (p i) with g i c = b, w i c) ≤ Z i b)
    (bound : ∀ i < a, (∑ h, Z i (p (i+1) h)) ≤ (Fintype.card H : ℝ) * (i+1 : ℝ)) :
    (Fintype.card H : ℝ) * Real.log (Q : ℝ) +
      (∑ i ∈ range a, ∑ h, Real.log (w i (p i h))) ≤ 0 := by
  classical
  let D (i : ℕ) := ∑ h, Real.log (mult (p i) (p i h))
  have start : D a = (Fintype.card H : ℝ) * Real.log (Fintype.card H : ℝ) := by
    have hc (h : H) : mult (p a) (p a h) = (Fintype.card H : ℝ) := by
      unfold mult
      rw [filter_true_of_mem (fun l _ => empty l h), card_univ]
    simp [D, hc]
  have finish : D 0 = 0 := by
    have hc (h : H) : mult (p 0) (p 0 h) = 1 := by
      have hs : univ.filter (fun x => p 0 x = p 0 h) = ({h} : Finset H) := by
        ext x
        simp [full.eq_iff]
      unfold mult
      rw [hs, card_singleton, Nat.cast_one]
    simp [D, hc]
  have ranks : ∑ i ∈ range a, (D (i+1) - D i + ∑ h, Real.log (w i (p i h))) ≤
      ∑ i ∈ range a, (Fintype.card H : ℝ) * Real.log (i+1 : ℝ) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    exact historyRank (p (i+1)) (p i) (g i) (parent i hi') (w i) (Z i) (i+1 : ℝ)
      (by positivity) (hw i hi') (available i hi') (bound i hi')
  have hf : 0 < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
  have hc : Real.log (Fintype.card H : ℝ) =
      Real.log (Q : ℝ) + Real.log (a.factorial : ℝ) := by
    rw [count, Nat.cast_mul, Real.log_mul (by positivity) hf.ne']
  rw [sum_add_distrib, sum_range_sub, start, finish, hc, ← mul_sum, logFac] at ranks
  linarith

end Histories

/-- Aggregate the unmodified label weights and the cell-only adjustment.
    W is the log of the actual transition weight. U is its unmodified log.
    In the ordinary-queens application I takes values zero and one. -/
theorem weightedCount {H : Type*} [Fintype H] [Nonempty H] (a Q : ℕ)
    (L r : ℝ) (cost : ℕ → ℝ) (W U I : ℕ → H → ℝ)
    (total : (Fintype.card H : ℝ) * Real.log (Q : ℝ) +
      (∑ i ∈ range a, ∑ h, W i h) ≤ 0)
    (splitLog : ∀ i < a, ∀ h, W i h = U i h - I i h * cost i)
    (labels : ∀ h, ∑ i ∈ range a, U i h = L)
    (frequency : ∀ i < a, ∑ h, I i h = (Fintype.card H : ℝ) * r) :
    Real.log (Q : ℝ) ≤ -L + r * ∑ i ∈ range a, cost i := by
  have aggregate : (∑ i ∈ range a, ∑ h, W i h) =
      (Fintype.card H : ℝ) * L - (Fintype.card H : ℝ) * r * ∑ i ∈ range a, cost i := by
    calc
      _ = ∑ i ∈ range a, ((∑ h, U i h) - (Fintype.card H : ℝ) * r * cost i) := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        simp only [splitLog i hi', sum_sub_distrib, ← sum_mul, frequency i hi']
      _ = _ := by
        rw [sum_sub_distrib, sum_comm, ← mul_sum]
        simp only [labels, sum_const, card_univ, nsmul_eq_mul]
  rw [aggregate] at total
  have hn : 0 < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hn
  linarith

end CloitreUpper
end PartUpper

-- UpperCost.lean
section PartUpperCost
/- A shifted cubic in place of C2's additive cubic. This changes the
   eventual threshold but is convenient for a finite proof in Lean. -/

namespace CloitreUpper
open Finset Real

noncomputable def A (x : ℝ) := x * Real.log x

private theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    A x - A y ≤ (x-y)*(Real.log x + 1) := by
  unfold A
  rcases hy.eq_or_lt with he|hy
  · rw [← he]
    linarith
  have ht := Real.log_le_sub_one_of_pos (show 0 < x/y by positivity)
  rw [Real.log_div hx.ne' hy.ne'] at ht
  have h := mul_le_mul_of_nonneg_left ht hy.le
  rw [mul_sub y (x/y), mul_div_cancel₀ _ hy.ne'] at h
  linarith

theorem factorialLower (n : ℕ) (hn : 0 < (n : ℝ)) :
    -(n : ℝ) ≤ ∑ i ∈ range n, Real.log (((i:ℝ)+1)/n) := by
  let f (i : ℕ) := (i:ℝ)/n
  have ht : ∑ i ∈ range n, (A (f (i+1)) - A (f i)) ≤
      ∑ i ∈ range n, (1/(n:ℝ)) * (Real.log (((i:ℝ)+1)/n) + 1) := by
    apply sum_le_sum
    intro i _
    have hs : f (i+1) - f i = 1/(n:ℝ) := by simp [f, ← sub_div]
    refine le_trans (tangent (x:=f (i+1)) (y:=f i) (by unfold f; positivity)
        (by unfold f; positivity)) ?_
    rw [hs]
    simp [f]
  rw [sum_range_sub (fun i => A (f i)), ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at ht
  have h0 : A (f 0) = 0 := by simp [f, A]
  have h1 : A (f n) = 0 := by simp [f, A, div_self hn.ne']
  rw [h0,h1, sub_self, mul_one, one_div, inv_mul_eq_div, le_div_iff₀ hn] at ht
  linarith

private theorem endpoint {k d : ℝ} (hk : 1 ≤ k)
    (hd : 1/k^2 ≤ d) (hu : d ≤ 2/k^2) :
    A (1+d) - A d ≤ 6/k := by
  have hk' : 0 < k := by linarith
  have hd' : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hsmall : Real.log (1+d) ≤ d := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1+d by positivity)
    linarith
  have hratio : (1+d)/d ≤ (1+k)^2 := by
    rw [div_le_iff₀ hd']
    have hh := (div_le_iff₀ (by positivity : 0 < k^2)).mp hd
    nlinarith [mul_pos hk' hd']
  have hlarge := Real.log_le_log (by positivity) hratio
  rw [Real.log_div (by positivity) hd'.ne', Real.log_pow] at hlarge
  have hlog : Real.log (1+d) - Real.log d ≤ 2*k := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1+k by positivity)
    norm_num at hlarge
    linarith
  calc
    _ = Real.log (1+d) + d * (Real.log (1+d) - Real.log d) := by unfold A; ring
    _ ≤ d + d * (2*k) := add_le_add hsmall (mul_le_mul_of_nonneg_left hlog hd'.le)
    _ ≤ 2/k^2 + 2/k^2 * (2*k) := by gcongr
    _ ≤ 6/k := by field_simp; linarith

theorem shiftedLog (a : ℕ) (k : ℝ) (hk : 1 ≤ k) (ha : k^2 ≤ (a:ℝ)) :
    (1/(a:ℝ)) * (∑ i ∈ range a, Real.log (((i:ℝ)+1)/a + 1/k^2)) ≤ -1 + 6/k := by
  have hk' : 0 < k := by linarith
  have ha' : 0 < (a:ℝ) := lt_of_lt_of_le (by positivity) ha
  let d : ℝ := 1/(a:ℝ) + 1/k^2
  let f (i : ℕ) := (i:ℝ)/a + d
  have hl : 1/k^2 ≤ d := by unfold d; linarith [one_div_pos.mpr ha']
  have hu : d ≤ 2/k^2 := by
    unfold d
    rw [show (2:ℝ)/k^2 = 1/k^2 + 1/k^2 by ring]
    exact add_le_add_left (one_div_le_one_div_of_le (show 0 < k^2 by positivity) ha) _
  have ht : ∑ i ∈ range a, (1/(a:ℝ)) * (Real.log (((i:ℝ)+1)/a + 1/k^2) + 1) ≤
      ∑ i ∈ range a, (A (f (i+1)) - A (f i)) := by
    apply sum_le_sum
    intro i _
    have hs : f i - f (i+1) = -(1/(a:ℝ)) := by
      unfold f
      rw [Nat.cast_add, Nat.cast_one]
      ring
    have hh := tangent (x:=f i) (y:=f (i+1)) (by unfold f d; positivity)
        (by unfold f d; positivity)
    rw [hs] at hh
    have hfi : ((i:ℝ)+1)/a + 1/k^2 = f i := by unfold f d; ring
    rw [hfi]
    linarith
  rw [sum_range_sub (fun i => A (f i)), ← mul_sum, sum_add_distrib, sum_const,
    card_range, nsmul_eq_mul, mul_one, mul_add, one_div, inv_mul_cancel₀ ha'.ne'] at ht
  have h0 : f 0 = d := by simp [f]
  have h1 : f a = 1+d := by simp [f,div_self ha'.ne']
  rw [h0,h1, ← one_div] at ht
  linarith [endpoint hk hl hu]

noncomputable def adjusted (x k : ℝ) := (x + 1/k^2)^3

theorem admissible {x k n C : ℝ} (hx : 0 ≤ x) (hk : 1 ≤ k)
    (hn : 0 < n) (size : C*k^6 ≤ n) :
    (x*C+x^4*n)/adjusted x k ≤ n*x := by
  have hk' : 0 < k := by linarith
  have hcube : C ≤ n * (1/k^2)^3 := by
    rw [div_pow, one_pow, ← pow_mul, ← mul_div_assoc, mul_one]
    exact (le_div_iff₀ (by positivity)).mpr size
  have hsum : x^3 + (1/k^2)^3 ≤ (x + 1/k^2)^3 := by
    nlinarith [show 0 ≤ x^2 * (1/k^2) by positivity, show 0 ≤ x * (1/k^2)^2 by positivity]
  rw [div_le_iff₀ (show 0 < adjusted x k by unfold adjusted; positivity)]
  unfold adjusted
  calc
    _ ≤ n*x*(x^3+(1/k^2)^3) := by linarith [mul_le_mul_of_nonneg_left hcube hx]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

theorem logFactorialRatio (n : ℕ) (hn : 0 < (n : ℝ)) :
    Real.log ((n.factorial:ℝ)/(n:ℝ)^n) =
      ∑ i ∈ range n, Real.log (((i:ℝ)+1)/n) := by
  have hf : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [Real.log_div hf.ne' (by positivity), Real.log_pow]
  have hs : ∀ i : ℕ, Real.log (((i:ℝ)+1)/n) = Real.log ((i:ℝ)+1) - Real.log n :=
    fun i => Real.log_div (by positivity) hn.ne'
  simp only [hs, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have hp : ∀ i ∈ range n, (i:ℝ) + 1 ≠ 0 := by intros; positivity
  rw [← Real.log_prod hp, ← prod_range_add_one_eq_factorial, Nat.cast_prod]
  simp

/-- Scalar conclusion for shifted-cubic history weights. Obtain "weighted"
    by applying weightedCount with r = n/a, L the sum of all label logs. -/
theorem errorBound (n a : ℕ) (Q L k : ℝ) (hn : 0 < (n:ℝ))
    (hk : 1 ≤ k) (ha : k^2 ≤ (a:ℝ))
    (weighted : Real.log Q ≤ -L + (n:ℝ)/a *
      ∑ i ∈ range a, Real.log (adjusted (((i:ℝ)+1)/a) k)) :
    Real.log Q - (Real.log ((n.factorial:ℝ)/(n:ℝ)^n) - 2*n - L) ≤ 18*n/k := by
  have hc : ∀ i : ℕ, Real.log (adjusted (((i:ℝ)+1)/a) k) =
      3 * Real.log (((i:ℝ)+1)/a + 1/k^2) := by
    intro i
    unfold adjusted
    rw [Real.log_pow]
    norm_num
  simp only [hc, ← mul_sum] at weighted
  rw [logFactorialRatio n hn]
  have hh := mul_le_mul_of_nonneg_left (shiftedLog a k hk ha) hn.le
  have hf := factorialLower n hn
  simp only [div_eq_mul_inv] at weighted hh hf ⊢
  linarith
end CloitreUpper
end PartUpperCost

-- Histories.lean
section PartHistories
/-! Exact count, actual ordered placements, abstract prefix encodings.
Construction of a certificate is still required for the proposed weights. -/
noncomputable section
namespace Cloitre
open OMA.S_oeis_a000170 CloitreUpper Finset Real
open scoped Classical

abbrev Sol (n : ℕ) := {σ : Equiv.Perm (Fin n) //
  ∀ i j : Fin n, i ≠ j → |((σ i : ℕ) : ℤ) - (σ j : ℕ)| ≠ |((i : ℕ) : ℤ) - (j : ℕ)|}
abbrev slots (n : ℕ) := 3*n-2
abbrev Hist (n : ℕ) := Sol n × Equiv.Perm (Fin (slots n))

lemma history_card (n : ℕ) :
    Fintype.card (Hist n) = a n * (slots n).factorial := by
  change Fintype.card (Sol n × Equiv.Perm (Fin (slots n))) =
    Nat.card (Sol n) * (slots n).factorial
  rw [Fintype.card_prod, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

def xrank (n i : ℕ) : ℝ := ((i:ℝ)+1) / slots n

/-- Prefixes are encoded by natural numbers. The fields state what
a marker construction has to establish on all ordered true solutions. -/
structure HistCert (n : ℕ) (b k : ℝ) where
  L : ℝ
  C : ℝ
  size_bound : C*k^6 ≤ (n:ℝ)
  capacity : k^2 ≤ (slots n:ℝ)
  reference : b = Real.log ((n.factorial:ℝ)/(n:ℝ)^n) - 2*n - L - Real.log n.factorial
  p : ℕ → Hist n → ℕ
  g : ℕ → ℕ → ℕ
  weight : ℕ → ℕ → ℝ
  Z : ℕ → ℕ → ℝ
  base : ℕ → Hist n → ℝ
  indicator : ℕ → Hist n → ℝ
  full : Function.Injective (p 0)
  empty : ∀ h l, p (slots n) h = p (slots n) l
  parent : ∀ i < slots n, ∀ h, g i (p i h) = p (i+1) h
  pos : ∀ i < slots n, ∀ c ∈ univ.image (p i), 0 < weight i c
  cover : ∀ i < slots n, ∀ z ∈ univ.image (p (i+1)),
    (∑ c ∈ univ.image (p i) with g i c = z, weight i c) ≤ Z i z
  mean : ∀ i < slots n, (∑ h, Z i (p (i+1) h)) ≤ (Fintype.card (Hist n) : ℝ) *
    ((xrank n i*C + (xrank n i)^4*n)/adjusted (xrank n i) k +
      xrank n i * ((slots n:ℝ)-n))
  split : ∀ i < slots n, ∀ h, Real.log (weight i (p i h)) =
    base i h - indicator i h * Real.log (adjusted (xrank n i) k)
  labels : ∀ h, ∑ i ∈ range (slots n), base i h = L
  freq : ∀ i < slots n, ∑ h, indicator i h =
    (Fintype.card (Hist n) : ℝ) * ((n:ℝ) / slots n)

theorem HistCert.bound {n : ℕ} {b k : ℝ} (h : HistCert n b k)
    (hn : 0 < n) (hq : 0 < a n) (hk : 1 ≤ k) :
    u n - b ≤ 18*n/k := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : 0 < (slots n:ℝ) := by
    exact_mod_cast (show 0 < slots n by unfold slots; omega)
  have he : ∀ i < slots n, (∑ z, h.Z i (h.p (i+1) z)) ≤
      (Fintype.card (Hist n) : ℝ) * (i+1 : ℝ) := by
    intro i hi
    apply (h.mean i hi).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hxi : xrank n i * slots n = (i:ℝ)+1 := div_mul_cancel₀ _ ha.ne'
    have h₁ := admissible (x := xrank n i) (by unfold xrank; positivity) hk hn' h.size_bound
    linarith only [hxi, h₁]
  have hcard : 0 < Fintype.card (Hist n) := by
    rw [history_card]
    exact Nat.mul_pos hq (Nat.factorial_pos _)
  let : Nonempty (Hist n) := Fintype.card_pos_iff.mp hcard
  have tot := historyTotal (slots n) (a n) hq (history_card n) h.p h.g h.weight h.Z
    h.full h.empty h.parent h.pos h.cover he
  have hc := weightedCount (slots n) (a n) h.L ((n:ℝ) / slots n)
    (fun i => Real.log (adjusted (xrank n i) k))
    (fun i z => Real.log (h.weight i (h.p i z))) h.base h.indicator
    tot h.split h.labels h.freq
  have hfin := errorBound n (slots n) (a n) h.L k hn' hk h.capacity hc
  unfold u
  rw [Real.log_div (by positivity) (by positivity), h.reference]
  linarith only [hfin]

end Cloitre
end
end PartHistories

-- Sparse.lean
section PartSparse
/-! A conditional implication at the exact catalogue expression.
The four mathematical inputs below remain obligations. -/
noncomputable section
namespace Cloitre
open OMA.S_oeis_a000170 Filter CloitreSharp QD QD.Queens QD.Queens.Plan
open scoped Topology

/-- All four quantities come from the same fitted full board. -/
def Initial (N : ℕ) (b t₀ : ℝ) : Prop :=
  ∃ (f : QD.Queens.Frame N) (R : Matrix (Fin (4*N-2)) (Fin (4*N-2)) ℝ)
    (rows cols : AxisData (1 + R) N),
    Full f t₀ ∧ logT f.m f.z = Real.log N.factorial + b ∧
    R.transpose = R ∧ (∀ i j, 0 ≤ R i j) ∧ (∀ i, ∑ j, R i j ≤ 1) ∧
    rows.cost + cols.cost = 4*sqMass (support f.T) f.P ∧
    Real.log (gammaDet (support f.T) f.P f.s f.g f.m) ≤
      -sqMass (support f.T) f.P + 1 - (rows.response + cols.response)

structure Sparse (b : ℕ → ℝ) (t₀ t k : ℝ) : Prop where
  positive : 0 < t₀
  widen : t₀ < t
  floor : 0 < k
  strict : k < Real.exp (-t₀)^4
  board : ∃ C c : ℝ, 0 < c ∧ ∀ᶠ j in atTop,
    Trial (size j - 1) C c (b (j+1) - 2*b j)
  markers : ∀ l : ℕ, 1 ≤ l → ∀ᶠ j in atTop,
    0 < a (size j) → Nonempty (HistCert (size j) (b j) l)
  initial : ∃ᶠ j in atTop, Initial ((size j)^12) (b (j*12)) t₀
  finish : ∀ᶠ j in atTop, (schedule t k (size j)).terminal ((size j)^12) (1/120)

variable {b : ℕ → ℝ} {t₀ t k : ℝ}

theorem size12 (j : ℕ) : size (j*12) = (size j)^12 := by rw [size,size,pow_mul]

theorem Sparse.inputs (h : Sparse b t₀ t k) : Inputs b where
  trial := h.board
  upper := by
    intro l hl
    filter_upwards [h.markers l hl] with j hj
    intro hp
    obtain ⟨cert⟩ := hj hp
    exact cert.bound (Nat.pos_of_ne_zero (by unfold size; positivity)) hp
      (by exact_mod_cast hl)
  lower := by
    have H := fullLower h.positive h.widen h.floor h.strict
      (show (0:ℝ) < 1/600 by norm_num) (by norm_num) (1/120)
    have E := h.initial.and_eventually (h.finish.and (size_top.eventually H))
    apply frequently_atTop.2
    intro l
    obtain ⟨j,hj,hinit,hend,hmain⟩ := frequently_atTop.mp E l
    obtain ⟨f,R,rows,cols,hf,ref,sym,nn,sub,mass,schur⟩ := hinit
    obtain ⟨pos,ineq⟩ := hmain hend f hf
    refine ⟨j*12,by omega,?_⟩
    rw [U,size12]
    refine ⟨pos,R,rows,cols,sqMass (support f.T) f.P,
      Real.log (gammaDet (support f.T) f.P f.s f.g f.m),sym,nn,sub,mass,schur,?_⟩
    unfold QD.Queens.Frame.fit logF at ineq
    rw [ref] at ineq
    linarith only [ineq]

theorem Sparse.conditionalTarget (h : Sparse b t₀ t k) : ¬ (
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / ((n.factorial : ℝ) / c ^ n)) atTop (nhds 1)) :=
  conditional h.inputs

theorem Sparse.conditionalLocal (h : Sparse b t₀ t k) :
    ¬ (OMA.R_oeis_a000170_R1_H2_R1.H1 ∧ OMA.R_oeis_a000170_R1_H2_R1.H2) :=
  incompatible h.inputs

end Cloitre
end
end PartSparse

-- Terminal.lean
section PartTerminal
/-! An exact lower transfer for a terminal board with private diagonal labels.
The sole comparison hypothesis is a bound at a negative exponential tilt.
No normalization or rescaling of the weight matrix is assumed in this file. -/
noncomputable section
namespace Terminal
open Real Finset

def tilt {ι : Type} [Fintype ι] (p X : ι → ℝ) (s : ℝ) :=
  ∑ i, p i * exp (s * X i)

/-- Both tangent inequalities are around the same center a. -/
lemma twoSlopes {ι : Type} [Fintype ι] {p X : ι → ℝ} {a t : ℝ}
    (ht : 0 < t) (hp : ∀ i, 0 ≤ p i)
    (low : exp (t*a) * tilt p X (-t) ≤ ∑ i, p i) :
    exp (2*a) * ∑ i, p i ≤ tilt p X 2 := by
  have one (i : ι) :
      2 * p i + t * p i ≤ 2 * (exp (t*a) * (p i * exp (-t * X i))) +
        t * (exp (-(2*a)) * (p i * exp (2 * X i))) := by
    have e₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (t*a + -t * X i)) (hp i)
    have e₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (-(2*a) + 2 * X i))
      (mul_nonneg ht.le (hp i))
    rw [exp_add] at e₁ e₂
    linarith only [e₁,e₂]
  have s := sum_le_sum (s := univ) (fun i _ => one i)
  simp only [sum_add_distrib, ← mul_sum] at s
  unfold tilt at low ⊢
  have step : ∑ i, p i ≤ exp (-(2*a)) * ∑ i, p i * exp (2 * X i) := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [s, low]
  rw [exp_neg, inv_mul_eq_div] at step
  rw [mul_comm]
  exact (le_div_iff₀ (exp_pos _)).mp step

variable {m : ℕ}
abbrev MatrixW (m : ℕ) := Fin m → Fin m → ℝ
def wt (P : MatrixW m) (σ : Equiv.Perm (Fin m)) := ∏ i, P i (σ i)
def score (P : MatrixW m) (σ : Equiv.Perm (Fin m)) := ∑ i, P i (σ i)
def perm (P : MatrixW m) := ∑ σ, wt P σ
def supportCount (P : MatrixW m) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin m) // ∀ i, P i (σ i) ≠ 0}

theorem tiltedPerm (P : MatrixW m) (t : ℝ) :
    perm (fun i j => P i j * exp (t * P i j)) = tilt (wt P) (score P) t := by
  unfold perm tilt wt score
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_sum, exp_sum, prod_mul_distrib]

lemma cell {p r : ℝ} (h : p ≤ 1) (f : p = exp r * (1-p)^2) :
    p * exp (2*p) ≤ exp r := by
  have h₁ : 1 - p ≤ exp (-p) := by linarith [add_one_le_exp (-p)]
  have h₂ : (1-p)^2 ≤ exp (-(2*p)) := by
    rw [show -(2*p) = -p + -p by ring, exp_add, sq]
    exact mul_self_le_mul_self (sub_nonneg.mpr h) h₁
  calc
    _ ≤ exp r * exp (-(2*p)) * exp (2*p) := by
      exact mul_le_mul_of_nonneg_right (f.le.trans
        (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le)) (exp_pos _).le
    _ = _ := by rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- At every supported entry of a private state, both diagonal slacks are 1-p.
Use their product to compare each supported permutation to its axis weight. -/
theorem privateBound (P : MatrixW m) (r c : Fin m → ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (cap : ∀ i j, P i j ≤ 1)
    (privateCell : ∀ i j, P i j ≠ 0 →
      P i j = exp (r i + c j) * (1-P i j)^2) :
    tilt (wt P) (score P) 2 ≤ (supportCount P : ℝ) * exp ((∑ i, r i) + ∑ j, c j) := by
  classical
  let S := univ.filter (fun σ : Equiv.Perm (Fin m) => ∀ i, P i (σ i) ≠ 0)
  have hc : supportCount P = S.card := by
    unfold supportCount S
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold tilt
  rw [hc, ← nsmul_eq_mul, ← sum_const]
  have he : ∑ σ ∈ S, wt P σ * exp (2*score P σ) =
      ∑ σ, wt P σ * exp (2*score P σ) := by
    refine sum_subset (subset_univ _) ?_
    intro σ _ hn
    simp only [S, mem_filter, mem_univ, true_and, not_forall, not_not] at hn
    obtain ⟨i, hi⟩ := hn
    rw [wt, prod_eq_zero (mem_univ i) hi, zero_mul]
  rw [← he]
  refine sum_le_sum ?_
  intro σ hσ
  have hn := (mem_filter.mp hσ).2
  rw [wt, score, mul_sum, exp_sum, ← prod_mul_distrib,
      ← Equiv.sum_comp σ c, ← sum_add_distrib, exp_sum]
  exact prod_le_prod (fun i _ => mul_nonneg (hp _ _) (exp_pos _).le)
    fun i _ => cell (cap _ _) (privateCell _ _ (hn i))

/-- A lower bound on the actual number of supported permutations. -/
theorem transfer (P : MatrixW m) (r c : Fin m → ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (cap : ∀ i j, P i j ≤ 1)
    (privateCell : ∀ i j, P i j ≠ 0 →
      P i j = exp (r i + c j) * (1-P i j)^2)
    {t a : ℝ} (ht : 0 < t)
    (estimate : exp (t*a) * perm (fun i j => P i j * exp (-t * P i j)) ≤ perm P) :
    exp (2*a) * perm P ≤ (supportCount P : ℝ) * exp ((∑ i, r i) + ∑ j, c j) := by
  rw [tiltedPerm] at estimate
  have hwt (σ) : 0 ≤ wt P σ := prod_nonneg fun _ _ => hp _ _
  exact (twoSlopes ht hwt estimate).trans (privateBound P r c hp cap privateCell)

end Terminal
end
end PartTerminal

-- TerminalCount.lean
section PartTerminalCount
/-! Any matrix supported on an embedded grid of a conflict-free terminal
board yields a lower count. The support may be a strict subset. -/

noncomputable section
namespace QD.Queens.Frame
open Finset
variable {n m : ℕ} {f : Frame n} {P : Terminal.MatrixW m}

theorem support_le (hm : f.m = m) (r c : Fin m ↪ Fin n)
    (supports : ∀ i j, P i j ≠ 0 → (r i,c j) ∈ f.T)
    (clear : conflicts f.T = ∅) :
    (Terminal.supportCount P : ℝ) ≤ Queens.count f.T f.m := by
  let S := {σ : Equiv.Perm (Fin m) // ∀ i, P i (σ i) ≠ 0}
  let cell (σ : S) (i : Fin m) : Square n := (r i,c (σ.val i))
  have ok (σ : S) (i : Fin m) : cell σ i ∈ f.T := supports i _ (σ.property i)
  have legal (σ : S) : univ.image (cell σ) ∈ packings f.T f.m := by
    refine mem_packings.mpr ⟨?_,?_,?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact ok σ i
    · rw [card_image_of_injective _ (fun i j h => r.injective (congrArg Prod.fst h)),
        card_univ,Fintype.card_fin,hm]
    · intro x hx y hy ne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      have neq : i ≠ j := fun h => ne (congrArg (cell σ) h)
      have hd : ¬(diff (cell σ i) = diff (cell σ j) ∨ plus (cell σ i) = plus (cell σ j)) := by
        intro h
        have bad : (cell σ i,cell σ j) ∈ conflicts f.T :=
          mem_filter.mpr ⟨mem_product.mpr ⟨ok σ i,ok σ j⟩,ne,h⟩
        rw [clear] at bad
        exact notMem_empty _ bad
      exact disjoint_iff.mpr ⟨fun h => neq (r.injective h),
        fun h => neq (σ.val.injective (c.injective h)),not_or.mp hd⟩
  let graph : S → ↥(packings f.T f.m) := fun σ => ⟨_,legal σ⟩
  have inj : Function.Injective graph := by
    intro σ τ h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have mem : cell σ i ∈ (graph σ).val := mem_image_of_mem _ (mem_univ i)
    rw [h] at mem
    obtain ⟨j,_,eq⟩ := mem_image.mp mem
    have hj : j = i := r.injective (congrArg Prod.fst eq)
    subst j
    exact c.injective (congrArg Prod.snd eq.symm)
  have h := Nat.card_le_card_of_injective graph inj
  rw [Nat.card_eq_fintype_card (α := ↥(packings f.T f.m)),Fintype.card_coe] at h
  exact Nat.cast_le.mpr h

end QD.Queens.Frame
end
end PartTerminalCount

-- TerminalCell.lean
section PartTerminalCell
/-! The two diagonal labels of a surviving cell are private on a
conflict-free board. Balance gives both slack factors exactly. -/
noncomputable section
namespace QD.Queens.Frame
open Finset Real
variable {n : ℕ} {f : Frame n}

theorem unique_diag (clear : conflicts f.T = ∅) {x y : Square n}
    (hx : x ∈ f.T) (hy : y ∈ f.T)
    (hd : diff x = diff y ∨ plus x = plus y) : x = y := by
  by_contra hne
  have hit : (x,y) ∈ conflicts f.T :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hne,hd⟩
  rw [clear] at hit
  exact notMem_empty _ hit

theorem private_slack (A : f.valid) (clear : conflicts f.T = ∅)
    (x : Square n) (hx : x ∈ f.T) (d : Fin (2*n-1) ⊕ Fin (2*n-1))
    (hd : Sum.inr d ∈ labels x) :
    exp (f.z (.inr d)) = 1 - f.P (labels x) := by
  obtain ⟨_,_,_,_,M⟩ := A
  have ha : Sum.inr d ∈ (rows f.R ∪ cols f.U)ᶜ := by
    simp [rows,cols,rowTag,colTag]
  have hs : star (support f.T) (.inr d) = {labels x} := by
    ext b
    rw [star, mem_filter, mem_singleton]
    constructor
    · rintro ⟨hb,hi⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      have he : x = y := by
        apply unique_diag clear hx hy
        cases d with
        | inl a =>
          simp [labels] at hd hi
          exact Or.inl (hd.symm.trans hi)
        | inr a =>
          simp [labels] at hd hi
          exact Or.inr (hd.symm.trans hi)
      rw [he]
    · rintro rfl
      exact ⟨mem_image_of_mem _ hx,hd⟩
  have h := Margins.bal M (.inr d)
  rw [load,hs,sum_singleton,(Margins.diag M (.inr d) ha).2] at h
  linarith only [h]

theorem cell (A : f.valid) (clear : conflicts f.T = ∅) (x : Square n) (hx : x ∈ f.T) :
    0 ≤ f.P (labels x) ∧ f.P (labels x) ≤ 1 ∧
    f.P (labels x) =
      exp (f.z (rowTag x.1) + f.z (colTag x.2)) * (1-f.P (labels x))^2 := by
  have d₁ := private_slack A clear x hx (.inl (diff x)) (by simp [labels])
  have d₂ := private_slack A clear x hx (.inr (plus x)) (by simp [labels])
  obtain ⟨_,_,_,_,M⟩ := A
  have hp := Margins.logs M x hx
  refine ⟨(exp_pos _).le.trans_eq hp.symm, by linarith only [d₁,exp_pos (f.z (.inr (.inl (diff x))))],?_⟩
  apply hp.trans
  have he : along f.z (labels x) =
      (f.z (rowTag x.1) + f.z (colTag x.2)) +
      (f.z (.inr (.inl (diff x))) + f.z (.inr (.inr (plus x)))) := by
    simp [along,labels,rowTag,colTag]
    ring
  rw [he,exp_add,exp_add (f.z (.inr (.inl (diff x)))),d₁,d₂,sq]

end QD.Queens.Frame
end
end PartTerminalCell

-- Endgame.lean
section PartEndgame
/-! A sufficient terminal obligation on the original fitted entries.
The two permanent inequalities in Tilt remain to be established. -/
noncomputable section
namespace QD.Queens.Frame
open Finset Real Terminal
variable {n : ℕ} (f : Frame n)

def entries (r c : Fin f.m ↪ Fin n) : MatrixW f.m :=
  fun i j => if (r i,c j) ∈ f.T then f.P (labels (r i,c j)) else 0

def axes (r c : Fin f.m ↪ Fin n) : ℝ :=
  (∑ i, f.z (rowTag (r i))) + ∑ j, f.z (colTag (c j))

def Tilt (τ : ℝ) : Prop :=
  ∃ (r c : Fin f.m ↪ Fin n) (t a : ℝ),
    0 < t ∧
    exp (t*a) * perm (fun i j => f.entries r c i j * exp (-t * f.entries r c i j)) ≤
      perm (f.entries r c) ∧
    exp (-τ) * exp f.fit * exp (f.axes r c) ≤ exp (2*a) * perm (f.entries r c)

variable {f} {τ : ℝ}
theorem Tilt.bound (H : f.Tilt τ) (A : f.valid) (clear : conflicts f.T = ∅) :
    exp (-τ) ≤ f.ratio := by
  obtain ⟨r,c,t,a,ht,est,base⟩ := H
  have supp (i j) (h : f.entries r c i j ≠ 0) : (r i,c j) ∈ f.T := by
    by_contra hn
    simp [entries,hn] at h
  have fitcell (i j) : 0 ≤ f.entries r c i j ∧ f.entries r c i j ≤ 1 ∧
      (f.entries r c i j ≠ 0 → f.entries r c i j =
      exp (f.z (rowTag (r i))+f.z (colTag (c j))) * (1-f.entries r c i j)^2) := by
    by_cases h : (r i,c j) ∈ f.T
    · obtain ⟨nn,le,eq⟩ := cell A clear _ h
      rw [entries,if_pos h]
      exact ⟨nn,le,fun _ => eq⟩
    · simp [entries,h]
  have h := Terminal.transfer (f.entries r c) (fun i => f.z (rowTag (r i)))
    (fun j => f.z (colTag (c j))) (fun i j => (fitcell i j).1) (fun i j => (fitcell i j).2.1)
    (fun i j => (fitcell i j).2.2) ht est
  have hc := support_le (f:=f) rfl r c supp clear
  apply (le_div_iff₀ (exp_pos f.fit)).mpr
  exact le_of_mul_le_mul_right ((base.trans h).trans
    (mul_le_mul_of_nonneg_right hc (exp_pos (f.axes r c)).le)) (exp_pos (f.axes r c))

end QD.Queens.Frame

namespace QD.Queens.Plan
open Real
def TiltEnd (p : Plan) (n : ℕ) (τ : ℝ) : Prop :=
  ∀ f : Frame n, f.atLevel p.C p.c p.δ p.k → f.m = p.L → conflicts f.T = ∅ → f.Tilt τ

theorem TiltEnd.finish {p : Plan} {n : ℕ} {τ : ℝ} (h : p.TiltEnd n τ) : p.terminal n τ :=
  fun f a l clear => (h f a l clear).bound ⟨_,_,_,_,a⟩ clear
end QD.Queens.Plan

namespace Cloitre
open OMA.S_oeis_a000170 Filter QD.Queens.Plan
variable {b : ℕ → ℝ} {t₀ t k : ℝ}

/-- The four substantive fields are conditional inputs, not checked instances. -/
structure Remaining (b : ℕ → ℝ) (t₀ t k : ℝ) : Prop where
  positive : 0 < t₀
  widen : t₀ < t
  floor : 0 < k
  strict : k < Real.exp (-t₀)^4
  board : ∃ C c : ℝ, 0 < c ∧ ∀ᶠ j in atTop,
    Trial (size j - 1) C c (b (j+1) - 2*b j)
  markers : ∀ l : ℕ, 1 ≤ l → ∀ᶠ j in atTop,
    0 < a (size j) → Nonempty (HistCert (size j) (b j) l)
  initial : ∃ᶠ j in atTop, Initial ((size j)^12) (b (j*12)) t₀
  tilt : ∀ᶠ j in atTop, (schedule t k (size j)).TiltEnd ((size j)^12) (1/120)

theorem Remaining.toSparse (h : Remaining b t₀ t k) : Sparse b t₀ t k :=
  ⟨h.positive,h.widen,h.floor,h.strict,h.board,h.markers,h.initial,
    h.tilt.mono fun _ H => H.finish⟩

theorem Remaining.conditionalTarget (h : Remaining b t₀ t k) : ¬ (
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / ((n.factorial : ℝ) / c ^ n)) atTop (nhds 1)) :=
  h.toSparse.conditionalTarget
end Cloitre
end
end PartEndgame

-- Grid.lean
section PartGrid
/-! The active axes give a square grid of fitted entries, with zeros
off support. No assumption on diagonal conflicts is necessary. -/

noncomputable section
namespace QD.Queens.Frame
open Finset Real
variable {n : ℕ} {f : Frame n}

theorem grid (A : f.valid) :
    ∃ r c : Fin f.m ↪ Fin n, (univ.image r = f.R) ∧ (univ.image c = f.U) ∧
      (∀ i, ∑ j, f.entries r c i j = 1) ∧ (∀ j, ∑ i, f.entries r c i j = 1) := by
  obtain ⟨_,_,_,_,a⟩ := A
  unfold atLevel at a
  have K := core a.mask f.P
  have sz := (axisCards a.regular.toParent K (fun _ => rfl)).2
  rw [colsCard] at sz
  have hu : f.U.card = f.m := by unfold m; exact_mod_cast sz
  let r : Fin f.m ↪ Fin n := (f.R.orderEmbOfFin (show f.R.card = f.m from rfl)).toEmbedding
  let c : Fin f.m ↪ Fin n := (f.U.orderEmbOfFin hu).toEmbedding
  have hr : univ.image r = f.R := image_orderEmbOfFin_univ f.R rfl
  have hc : univ.image c = f.U := image_orderEmbOfFin_univ f.U hu
  obtain ⟨_,row,col⟩ := axisMass _ _ _ _ _ _ _ _ _ a.regular.toParent K (fun _ => rfl)
  refine ⟨r,c,hr,hc,?_,?_⟩
  · intro i
    have mem : r i ∈ f.R := hr ▸ mem_image_of_mem r (mem_univ i)
    have h := row (rowTag (r i)) (mem_image_of_mem _ mem)
    have inj : Function.Injective (colTag (n:=n)) := by intro x y he; simpa [colTag] using he
    rw [cols,←hc,sum_image inj.injOn,sum_image c.injective.injOn] at h
    exact h
  · intro j
    have mem : c j ∈ f.U := hc ▸ mem_image_of_mem c (mem_univ j)
    have h := col (colTag (c j)) (mem_image_of_mem _ mem)
    have inj : Function.Injective (rowTag (n:=n)) := by intro x y he; simpa [rowTag] using he
    rw [rows,←hr,sum_image inj.injOn,sum_image r.injective.injOn] at h
    exact h

end QD.Queens.Frame
end
end PartGrid

-- Residual.lean
section PartResidual
/-! Row Gram matrix and the centered right-hand side for a bounded
doubly stochastic matrix on the terminal support. -/

noncomputable section
namespace Terminal
open Finset Real
variable {m : ℕ}

def gramRows (P : MatrixW m) (i k : Fin m) : ℝ := ∑ j, P i j * P k j

def marg (P : MatrixW m) (i : Fin m) : ℝ := ∑ j, P i j * (2 * P i j)

def rhs (P : MatrixW m) (i : Fin m) : ℝ :=
  marg P i - ∑ j, P i j * marg (fun a b => P b a) j

theorem residual (P : MatrixW m) (h : ℝ) (hh : 0 ≤ h)
    (nn : ∀ i j, 0 ≤ P i j) (cap : ∀ i j, P i j ≤ h)
    (row : ∀ i, ∑ j, P i j = 1) (col : ∀ j, ∑ i, P i j = 1) :
    (∀ i, ∑ j, gramRows P i j = 1) ∧ (∀ j, ∑ i, gramRows P i j = 1) ∧
    (∑ i, rhs P i = 0) ∧ (∀ i, |rhs P i| ≤ 2*h) ∧
    (∀ j, 0 ≤ marg (fun a b => P b a) j ∧ marg (fun a b => P b a) j ≤ 2*h) := by
  have avg (u v : Fin m → ℝ) (hu : ∀ j, 0 ≤ u j) (mass : ∑ j, u j = 1)
      (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 2*h) :
      0 ≤ ∑ j, u j * v j ∧ ∑ j, u j * v j ≤ 2*h := by
    refine ⟨sum_nonneg (fun j _ => mul_nonneg (hu j) (hv j).1),?_⟩
    calc
      _ ≤ ∑ j, u j * (2*h) := by
        apply sum_le_sum
        intro j _
        rw [mul_comm (u j),mul_comm (u j)]
        exact mul_le_mul (hv j).2 le_rfl (hu j) (by positivity)
      _ = 2*h := by rw [← sum_mul,mass,one_mul]
  have entry (i j : Fin m) : 0 ≤ 2*P i j ∧ 2*P i j ≤ 2*h :=
    ⟨mul_nonneg (by norm_num) (nn i j),mul_le_mul_of_nonneg_left (cap i j) (by norm_num)⟩
  have cm (j : Fin m) : 0 ≤ marg (fun a b => P b a) j ∧
      marg (fun a b => P b a) j ≤ 2*h :=
    avg (fun i => P i j) (fun i => 2 * P i j) (fun i => nn i j) (col j) (fun i => entry i j)
  refine ⟨?_,?_,?_,?_,cm⟩
  · intro i
    unfold gramRows
    rw [sum_comm]
    simp only [← mul_sum,col,mul_one,row]
  · intro j
    unfold gramRows
    rw [sum_comm]
    simp only [← sum_mul,col,one_mul,row]
  · unfold rhs
    rw [sum_sub_distrib,sum_comm (f := fun i j => P i j * marg (fun a b => P b a) j)]
    simp only [← sum_mul,col,one_mul]
    unfold marg
    rw [sum_comm,sub_self]
  · intro i
    have hu := avg (P i) (fun j => 2 * P i j) (nn i) (row i) (entry i)
    have hv := avg (P i) (marg (fun a b => P b a)) (nn i) (row i) cm
    rw [rhs,abs_le]
    change 0 ≤ marg P i ∧ marg P i ≤ 2*h at hu
    constructor <;> linarith only [hu,hv]

end Terminal
end
end PartResidual

-- GramBound.lean
section PartGramBound
/-! Any active-row and active-column enumeration carries the ordinary
common-column hypothesis to a positive minorization of the row Gram
kernel. Private diagonals are unnecessary for this estimate. -/

noncomputable section
namespace QD.Queens.Frame
open Finset Real Terminal
variable {n : ℕ} {f : Frame n} {C c δ k : ℝ}

theorem gramBound (A : f.atLevel C c δ k) (r u : Fin f.m ↪ Fin n)
    (hr : univ.image r = f.R) (hu : univ.image u = f.U) (i j : Fin f.m) :
    k*c^2/f.m ≤ gramRows (f.entries r u) i j := by
  have hr' (a : Fin f.m) : r a ∈ f.R := hr ▸ mem_image_of_mem r (mem_univ a)
  change Margins f.T f.R f.U f.P f.s f.z C c δ k at A
  obtain ⟨V,hV,sz,pairs⟩ := A.pairs _ (hr' i) _ (hr' j)
  have size : k*(f.m:ℝ) ≤ (V.card:ℝ) := sz
  have hm : 0 < (f.m:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hc : 0 < c := A.lo
  let w (a : Fin f.m) (y : Fin n) :=
    if (r a,y) ∈ f.T then f.P (labels (r a,y)) else 0
  have pos (a : Fin f.m) (y : Fin n) : 0 ≤ w a y := by
    unfold w
    split
    next h => rw [A.logs _ h]; exact (exp_pos _).le
    · exact le_rfl
  have low (a : Fin f.m) (y : Fin n) (hy : (r a,y) ∈ f.T) :
      c/f.m ≤ w a y := by
    rw [show w a y = f.P (labels (r a,y)) from if_pos hy]
    exact (A.weights _ hy).1
  calc
    _ = k*(f.m:ℝ) * ((c/f.m)*(c/f.m)) := by field_simp
    _ ≤ (V.card:ℝ) * ((c/f.m)*(c/f.m)) :=
      mul_le_mul_of_nonneg_right size (by positivity)
    _ = ∑ _y ∈ V, (c/f.m)*(c/f.m) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ y ∈ V, w i y * w j y := by
      apply sum_le_sum
      intro y hy
      exact mul_le_mul (low i y (pairs y hy).1) (low j y (pairs y hy).2)
        (by positivity) (pos i y)
    _ ≤ ∑ y ∈ f.U, w i y * w j y :=
      sum_le_sum_of_subset_of_nonneg hV fun y _ _ => mul_nonneg (pos i y) (pos j y)
    _ = _ := by rw [←hu,sum_image u.injective.injOn]; rfl

end QD.Queens.Frame
end
end PartGramBound

-- Minorant.lean
section PartMinorant
/-! A linear lower estimate of the positively tilted permanent after splitting
the exponent across row and column potentials. -/
noncomputable section
namespace Terminal
open Finset Real
variable {m : ℕ}

def minor (P : MatrixW m) (a b : Fin m → ℝ) (i j : Fin m) : ℝ :=
  P i j * (1 + (2 * P i j - a i - b j))

def squares (P : MatrixW m) : ℝ := ∑ i, ∑ j, (P i j)^2

/-- Only the total mass of the potentials and nonnegativity of the
linear minorant are needed for this comparison. -/
theorem minorant (P : MatrixW m) (a b r c : Fin m → ℝ)
    (nn : ∀ i j, 0 ≤ P i j) (cap : ∀ i j, P i j ≤ 1)
    (privateCell : ∀ i j, P i j ≠ 0 → P i j = exp (r i + c j) * (1-P i j)^2)
    (pos : ∀ i j, 0 ≤ minor P a b i j)
    (mass : (∑ i, a i) + (∑ j, b j) = 2*squares P) :
    exp (2*squares P) * perm (minor P a b) ≤
      (supportCount P : ℝ) * exp ((∑ i, r i) + ∑ j, c j) := by
  apply le_trans _ (privateBound P r c nn cap privateCell)
  rw [perm, mul_sum, tilt]
  refine sum_le_sum fun σ _ => ?_
  have h : wt (minor P a b) σ ≤ ∏ i, (P i (σ i) * exp (2*P i (σ i) - a i - b (σ i))) := by
    refine prod_le_prod (fun i _ => pos i (σ i)) (fun i _ => ?_)
    unfold minor
    exact mul_le_mul_of_nonneg_left (by rw [add_comm]; exact add_one_le_exp _) (nn i (σ i))
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [prod_mul_distrib, ← exp_sum]
  have hs : ∑ i, (2 * P i (σ i) - a i - b (σ i)) = 2 * score P σ - 2*squares P := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, Equiv.sum_comp σ b, score]
    linarith only [mass]
  rw [hs, mul_left_comm, ← exp_add,
      show 2*squares P + (2*score P σ - 2*squares P) = 2*score P σ by ring, wt]

end Terminal
end
end PartMinorant

-- Poisson.lean
section PartPoisson
/-! A finite Poisson equation for a doubly stochastic kernel with
a strictly positive lower bound. The correction by the unnormalized
sum makes the operator invertible without selecting a pivot coordinate. -/

noncomputable section
namespace Terminal
open Finset Real
variable {m : ℕ}

private def augmented (K : MatrixW m) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun x i := x i - (∑ j, K i j * x j) + ∑ j, x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
    ring
  map_smul' c x := by
    funext i
    have H : (∑ j, K i j * (c*x j)) = c * ∑ j, K i j * x j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,H,←mul_sum]
    ring

private lemma augTotal (K : MatrixW m) (col : ∀ j, ∑ i, K i j = 1) (x : Fin m → ℝ) :
    ∑ i, augmented K x i = (m:ℝ) * ∑ i, x i := by
  have H : (∑ i, ∑ j, K i j * x j) = ∑ j, x j := by
    rw [sum_comm]
    simp only [←sum_mul,col,one_mul]
  change (∑ i, (x i - (∑ j, K i j * x j) + ∑ j, x j)) = _
  rw [sum_add_distrib,sum_sub_distrib,H,sub_self,zero_add,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]

private lemma augBound (K : MatrixW m) (x : Fin m → ℝ) (q b : ℝ)
    (hq : 0 < q) (row : ∀ i, ∑ j, K i j = 1) (col : ∀ j, ∑ i, K i j = 1)
    (mix : ∀ i j, q ≤ K i j) (hf : ∑ i, augmented K x i = 0)
    (bound : ∀ i, |augmented K x i| ≤ b) (i : Fin m) :
    |x i| ≤ b / (m * q) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hz : ∑ j, x j = 0 :=
    (mul_eq_zero.mp ((augTotal K col x).symm.trans hf)).resolve_left hm.ne'
  obtain ⟨k,_,maxi⟩ := exists_max_image (univ : Finset (Fin m)) (fun j => |x j|)
    ⟨i,mem_univ i⟩
  have E : (∑ j, K k j * x j) = ∑ j, (K k j - q)*x j := by
    simp only [sub_mul,sum_sub_distrib,←mul_sum,hz,mul_zero,sub_zero]
  have F : |∑ j, K k j * x j| ≤ (1-(m:ℝ)*q)*|x k| := by
    rw [E]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j, (K k j - q)*|x k| := by
        apply sum_le_sum
        intro j hj
        have h := sub_nonneg.mpr (mix k j)
        rw [abs_mul,abs_of_nonneg h]
        exact mul_le_mul_of_nonneg_left (maxi j hj) h
      _ = _ := by
        rw [←sum_mul,sum_sub_distrib,row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have G : |x k - ∑ j, K k j * x j| ≤ b := by
    have H := bound k
    change |x k - (∑ j, K k j * x j) + ∑ j, x j| ≤ b at H
    rwa [hz,add_zero] at H
  have B := abs_sub_le (x k) (∑ j, K k j * x j) 0
  rw [sub_zero,sub_zero] at B
  exact (maxi i (mem_univ i)).trans ((le_div_iff₀ (mul_pos hm hq)).mpr (by
    linarith only [B,F,G]))


/-- The selected solution is centred, even though the equation alone
is invariant under adding a constant. -/
theorem poissonCentered (K : MatrixW m) (f : Fin m → ℝ) (q b : ℝ)
    (hq : 0 < q) (row : ∀ i, ∑ j, K i j = 1) (col : ∀ j, ∑ i, K i j = 1)
    (mix : ∀ i j, q ≤ K i j) (hf : ∑ i, f i = 0) (bound : ∀ i, |f i| ≤ b) :
    ∃ a : Fin m → ℝ, (∑ i, a i) = 0 ∧
      (∀ i, a i - ∑ j, K i j * a j = f i) ∧ ∀ i, |a i| ≤ b / (m * q) := by
  have inj : Function.Injective (augmented K) := by
    intro x y he
    have hz : augmented K (x-y) = 0 := by rw [map_sub,he,sub_self]
    have h := augBound K (x-y) q 0 hq row col mix (by simp [hz]) (by simp [hz])
    funext i
    have hi := h i
    rw [zero_div,Pi.sub_apply,abs_nonpos_iff,sub_eq_zero] at hi
    exact hi
  obtain ⟨a,ha⟩ := LinearMap.surjective_of_injective inj f
  have hs : ∑ i, augmented K a i = 0 := by rw [ha,hf]
  have zero : ∑ j, a j = 0 := by
    by_cases hm : m = 0
    · subst m
      simp
    · exact (mul_eq_zero.mp ((augTotal K col a).symm.trans hs)).resolve_left
        (Nat.cast_ne_zero.mpr hm)
  refine ⟨a,zero,?_,augBound K a q b hq row col mix hs (by rw [ha]; exact bound)⟩
  intro i
  have hi := congrFun ha i
  change a i - (∑ j, K i j * a j) + ∑ j, a j = f i at hi
  rwa [zero,add_zero] at hi

theorem poisson (K : MatrixW m) (f : Fin m → ℝ) (q b : ℝ) (hq : 0 < q) (hb : 0 ≤ b)
    (row : ∀ i, ∑ j, K i j = 1) (col : ∀ j, ∑ i, K i j = 1)
    (mix : ∀ i j, q ≤ K i j) (hf : ∑ i, f i = 0) (bound : ∀ i, |f i| ≤ b) :
    ∃ a : Fin m → ℝ, (∀ i, a i - ∑ j, K i j * a j = f i) ∧ ∀ i, |a i| ≤ b / (m * q) := by
  obtain ⟨a,_,eq,est⟩ := poissonCentered K f q b hq row col mix hf bound
  refine ⟨a,eq,fun i => ?_⟩
  by_cases h : a i = 0
  · rw [h,abs_zero]
    positivity
  · exact est i

end Terminal
end
end PartPoisson

-- LinearFinish.lean
section PartLinearFinish
/-! A one-sided replacement for a second fit or a negative tilt.
The permanent lower estimate on a doubly stochastic matrix is still needed. -/
noncomputable section
namespace Terminal
open Finset Real
variable {m : ℕ}

def deviation (h q : ℝ) (m : ℕ) := 4*h+2*(2*h/(m*q))

structure Near (P U : MatrixW m) (d : ℝ) : Prop where
  row : ∀ i, ∑ j, U i j = 1
  col : ∀ j, ∑ i, U i j = 1
  bounds : ∀ i j, (1-d)*P i j ≤ U i j ∧ U i j ≤ (1+d)*P i j
  nn : ∀ i j, 0 ≤ U i j

theorem constructNear (P : MatrixW m) (h q : ℝ) (hh : 0 ≤ h) (hq : 0 < q)
    (nn : ∀ i j, 0 ≤ P i j) (cap : ∀ i j, P i j ≤ h)
    (row : ∀ i, ∑ j, P i j = 1) (col : ∀ j, ∑ i, P i j = 1)
    (mix : ∀ i j, q ≤ gramRows P i j) (small : deviation h q m ≤ 1) :
    ∃ a b : Fin m → ℝ, Near P (minor P a b) (deviation h q m) ∧
      (∑ i, a i) + (∑ j, b j) = 2*squares P := by
  obtain ⟨kr,kc,sf,bf,bc⟩ := residual P h hh nn cap row col
  obtain ⟨a,ha,ba⟩ := poisson (gramRows P) (rhs P) q (2*h) hq (by positivity) kr kc mix sf bf
  let c := marg (fun i j => P j i)
  let b := fun j => c j - ∑ i, P i j * a i
  have act (i) : ∑ k, gramRows P i k * a k = ∑ j, P i j * ∑ k, P k j * a k := by
    simp only [gramRows, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  have front (i) : a i + ∑ j, P i j * b j = marg P i := by
    have H := ha i
    rw [act, rhs] at H
    simp only [b, c, mul_sub, sum_sub_distrib]
    linarith only [H]
  have rowU (i) : ∑ j, minor P a b i j = 1 := by
    have H := front i
    unfold marg at H
    simp only [minor, mul_add, mul_one, mul_sub, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, row, one_mul]
    linarith only [H]
  have colU (j) : ∑ i, minor P a b i j = 1 := by
    have H : b j = (∑ i, P i j * (2 * P i j)) - ∑ i, P i j * a i := rfl
    simp only [minor, mul_add, mul_one, mul_sub, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, col, one_mul]
    linarith only [H]
  have bounds (i j) : (1-deviation h q m)*P i j ≤ minor P a b i j ∧
      minor P a b i j ≤ (1+deviation h q m)*P i j := by
    let M := 2*h/(m*q)
    have H : |∑ k, P k j * a k| ≤ M := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ k, P k j * M := sum_le_sum fun k _ => by
          rw [abs_mul, abs_of_nonneg (nn k j)]
          exact mul_le_mul_of_nonneg_left (ba k) (nn k j)
        _ = M := by rw [← sum_mul, col, one_mul]
    have cb : 0 ≤ c j ∧ c j ≤ 2*h := bc j
    have A : -M ≤ a i ∧ a i ≤ M := abs_le.mp (ba i)
    have E := abs_le.mp H
    rw [minor, mul_comm (P i j)]
    constructor
    · apply mul_le_mul_of_nonneg_right _ (nn i j)
      change 1-(4*h+2*M) ≤ 1+(2*P i j - a i - (c j - ∑ k, P k j * a k))
      linarith only [A.2,cb.2,E.1,nn i j,hh]
    · apply mul_le_mul_of_nonneg_right _ (nn i j)
      change 1+(2*P i j - a i - (c j - ∑ k, P k j * a k)) ≤ 1+(4*h+2*M)
      linarith only [A.1,cb.1,E.2,cap i j,hh]
  refine ⟨a,b,⟨rowU,colU,bounds,fun i j =>
    (mul_nonneg (sub_nonneg.mpr small) (nn i j)).trans (bounds i j).1⟩,?_⟩
  have G := congrArg (fun v : Fin m → ℝ => ∑ i, v i) (funext front)
  change ∑ i, (a i + ∑ j, P i j * b j) = ∑ i, marg P i at G
  rw [sum_add_distrib, sum_comm (f := fun i j => P i j * b j)] at G
  simp only [← sum_mul, col, one_mul] at G
  rw [G, squares, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [marg, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- This conclusion refers to the original support. No tilted matrix
permanent or second nonlinear balancing estimate is an input. -/
theorem linearFinish (P : MatrixW m) (h q : ℝ) (hh : 0 ≤ h) (hq : 0 < q)
    (nn : ∀ i j, 0 ≤ P i j) (cap : ∀ i j, P i j ≤ h)
    (row : ∀ i, ∑ j, P i j = 1) (col : ∀ j, ∑ i, P i j = 1)
    (mix : ∀ i j, q ≤ gramRows P i j) (small : deviation h q m ≤ 1)
    (r c : Fin m → ℝ) (one : ∀ i j, P i j ≤ 1)
    (privateCell : ∀ i j, P i j ≠ 0 → P i j = exp (r i + c j) * (1-P i j)^2) :
    ∃ U, Near P U (deviation h q m) ∧
      exp (2*squares P) * perm U ≤ (supportCount P : ℝ) * exp ((∑ i, r i) + ∑ j, c j) := by
  obtain ⟨a,b,H,M⟩ := constructNear P h q hh hq nn cap row col mix small
  exact ⟨_,H,minorant P a b r c nn one privateCell H.nn M⟩

end Terminal
end
end PartLinearFinish

-- ViaLinear.lean
section PartViaLinear
/-! A direct route to the terminal estimate through a doubly stochastic
minorant. The last inequality in BaseEstimate remains a hypothesis. -/
noncomputable section
namespace QD.Queens.Frame
open Finset Real Terminal
variable {n : ℕ} {f : Frame n} {C c δ k τ : ℝ}

def allowanceCoeff (C c k : ℝ) := 4*C + 4*C/(k*c^2)

def BaseEstimate (f : Frame n) (C c k τ : ℝ) : Prop :=
  ∀ r u : Fin f.m ↪ Fin n, univ.image r = f.R → univ.image u = f.U →
    ∀ U, Near (f.entries r u) U (allowanceCoeff C c k/f.m) →
      exp (-τ) * exp f.fit * exp (f.axes r u) ≤ exp (2*squares (f.entries r u)) * perm U

theorem privateMatrix (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (large : allowanceCoeff C c k ≤ f.m) :
    ∃ (r u : Fin f.m ↪ Fin n) (U : MatrixW f.m),
      univ.image r = f.R ∧ univ.image u = f.U ∧
      Near (f.entries r u) U (allowanceCoeff C c k/f.m) ∧
      exp (2*squares (f.entries r u)) * perm U ≤ Queens.count f.T f.m * exp (f.axes r u) := by
  have F : f.valid := ⟨_,_,_,_,A⟩
  have hc := Margins.lo A
  have hk := Margins.overlap A
  have hC := Margins.caps A
  have hm : 0 < (f.m:ℝ) := by
    exact_mod_cast (show 0 < f.m by have : 2 ≤ f.m := Margins.size A; omega)
  obtain ⟨r,u,hr,hu,row,col⟩ := grid F
  have supp (i j) (h : f.entries r u i j ≠ 0) : (r i,u j) ∈ f.T := by
    by_contra hn
    simp [entries,hn] at h
  have fitcell (i j) : 0 ≤ f.entries r u i j ∧ f.entries r u i j ≤ 1 ∧
      (f.entries r u i j ≠ 0 → f.entries r u i j =
      exp (f.z (rowTag (r i))+f.z (colTag (u j))) * (1-f.entries r u i j)^2) := by
    by_cases h : (r i,u j) ∈ f.T
    · obtain ⟨nn,le,eq⟩ := cell F clear _ h
      rw [entries,if_pos h]
      exact ⟨nn,le,fun _ => eq⟩
    · simp [entries,h]
  have hs : 0 ≤ C/f.m := div_nonneg (by linarith only [hC]) hm.le
  have bound (i j) : f.entries r u i j ≤ C/f.m := by
    by_cases h : (r i,u j) ∈ f.T
    · rw [entries,if_pos h]
      exact (Margins.weights A _ h).2
    · simpa only [entries,if_neg h] using hs
  have coef : deviation (C/f.m) (k*c^2/f.m) f.m = allowanceCoeff C c k/f.m := by
    unfold deviation allowanceCoeff
    field_simp
    ring
  have small := (div_le_one hm).mpr large
  rw [← coef] at small
  obtain ⟨U,near,low⟩ := linearFinish (f.entries r u) _ _ hs (by positivity : 0 < k*c^2/f.m)
    (fun i j => (fitcell i j).1) bound row col (gramBound A r u hr hu) small
    (fun i => f.z (rowTag (r i))) (fun j => f.z (colTag (u j)))
    (fun i j => (fitcell i j).2.1) (fun i j => (fitcell i j).2.2)
  rw [coef] at near
  exact ⟨r,u,U,hr,hu,near,low.trans (mul_le_mul_of_nonneg_right
    (support_le (f:=f) rfl r u supp clear) (exp_pos (f.axes r u)).le)⟩

theorem BaseEstimate.bound (H : f.BaseEstimate C c k τ) (A : f.atLevel C c δ k)
    (clear : conflicts f.T = ∅) (large : allowanceCoeff C c k ≤ f.m) :
    exp (-τ) ≤ f.ratio := by
  obtain ⟨r,u,U,hr,hu,near,low⟩ := privateMatrix A clear large
  apply (le_div_iff₀ (exp_pos f.fit)).mpr
  exact le_of_mul_le_mul_right ((H r u hr hu U near).trans low) (exp_pos (f.axes r u))
end QD.Queens.Frame

namespace Cloitre
open OMA.S_oeis_a000170 Filter QD.Queens QD.Queens.Plan
variable {b : ℕ → ℝ} {t₀ t k : ℝ}

/-- Only the terminal field differs from Remaining. -/
structure LinearInputs (b : ℕ → ℝ) (t₀ t k : ℝ) : Prop where
  positive : 0 < t₀
  widen : t₀ < t
  floor : 0 < k
  strict : k < Real.exp (-t₀)^4
  board : ∃ C c : ℝ, 0 < c ∧ ∀ᶠ j in atTop,
    Trial (size j - 1) C c (b (j+1) - 2*b j)
  markers : ∀ l : ℕ, 1 ≤ l → ∀ᶠ j in atTop,
    0 < a (size j) → Nonempty (HistCert (size j) (b j) l)
  initial : ∃ᶠ j in atTop, Initial ((size j)^12) (b (j*12)) t₀
  base : ∀ᶠ j in atTop, ∀ f : Frame ((size j)^12),
    f.atLevel (Real.exp (4*t)) (Real.exp (-(4*t))) (Real.exp (-t)) k →
    f.m = (size j)^2 → conflicts f.T = ∅ →
    f.BaseEstimate (Real.exp (4*t)) (Real.exp (-(4*t))) k (1/120)

theorem LinearInputs.toSparse (h : LinearInputs b t₀ t k) : Sparse b t₀ t k := by
  refine ⟨h.positive,h.widen,h.floor,h.strict,h.board,h.markers,h.initial,?_⟩
  let B := Frame.allowanceCoeff (Real.exp (4*t)) (Real.exp (-(4*t))) k
  filter_upwards [h.base,w_top.eventually (eventually_ge_atTop B)] with j E hj
  intro f A hm clear
  have big : B ≤ f.m := by
    rw [hm]
    exact (show B ≤ (size j:ℝ) from hj).trans (by
      change (size j:ℝ) ≤ (↑((size j)^2:ℕ) : ℝ)
      exact_mod_cast (show size j ≤ (size j)^2 by nlinarith [Nat.zero_le (size j)]))
  exact (E f A hm clear).bound A clear big

theorem LinearInputs.conditionalTarget (h : LinearInputs b t₀ t k) : ¬ (
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / ((n.factorial : ℝ) / c ^ n)) atTop (nhds 1)) :=
  h.toSparse.conditionalTarget
end Cloitre
end
end PartViaLinear

-- Quadratic.lean
section PartQuadratic
/-! Quadratic correction on missing row and column sets.
Only finite algebra and magnitude bounds are addressed here. -/

noncomputable section
namespace Cofactor
open Finset Terminal
variable {m : ℕ}

structure Coeff (m : ℕ) where
  a : Fin m → ℝ
  b : Fin m → ℝ
  X : MatrixW m
  Y : MatrixW m
  Z : MatrixW m

def flip (P : MatrixW m) : MatrixW m := fun i j => P j i
def Coeff.swap (A : Coeff m) : Coeff m := ⟨A.b,A.a,flip A.X,A.Z,A.Y⟩

/-- Linear equations in one orientation. A second instance on the transpose
gives the column equations. The two constant offsets cancel at equal depth. -/
structure RowLaws (P : MatrixW m) (A : Coeff m) : Prop where
  row : ∀ i, ∑ j, P i j = 1
  affine : ∀ i, A.a i + (∑ j, P i j * A.b j) + (∑ j, P i j * A.X i j) = 0
  left : ∀ i k, (∑ j, P i j * A.X k j) - A.Y i k = 1/(2*(m:ℝ))
  right : ∀ i l, A.X i l - (∑ j, P i j * A.Z j l) = P i l - 1/(2*(m:ℝ))
  symY : ∀ i k, A.Y i k = A.Y k i
  symZ : ∀ j l, A.Z j l = A.Z l j

def pairs (M : MatrixW m) (I : Finset (Fin m)) :=
  (∑ i ∈ I, ∑ k ∈ I, if i = k then 0 else M i k) / 2

def g (A : Coeff m) (I J : Finset (Fin m)) :=
  (∑ i ∈ I, A.a i) + (∑ j ∈ J, A.b j) + (∑ i ∈ I, ∑ j ∈ J, A.X i j)
  - pairs A.Y I - pairs A.Z J

def F (A : Coeff m) (I J : Finset (Fin m)) := 1 + g A I J

def H (A : Coeff m) (I J : Finset (Fin m)) (i j : Fin m) :=
  A.a i + A.b j + A.X i j + (∑ k ∈ I, (A.X k j - A.Y i k)) +
  (∑ l ∈ J, (A.X i l - A.Z j l))

variable {P : MatrixW m} {A : Coeff m} {I J : Finset (Fin m)}
  {i j : Fin m}

lemma pairStep (M : MatrixW m) (sym : ∀ a b, M a b = M b a) (hi : i ∉ I) :
    pairs M (insert i I) = pairs M I + ∑ k ∈ I, M i k := by
  have off (k : Fin m) (hk : k ∈ I) : i ≠ k := fun he => hi (he ▸ hk)
  have fwd : ∑ k ∈ I, (if i = k then 0 else M i k) = ∑ k ∈ I, M i k :=
    sum_congr rfl fun k hk => if_neg (off k hk)
  have rev : ∑ k ∈ I, (if k = i then 0 else M k i) = ∑ k ∈ I, M i k :=
    sum_congr rfl fun k hk => (if_neg (off k hk).symm).trans (sym k i)
  simp only [pairs,sum_insert hi,if_true,sum_add_distrib,fwd,rev]
  ring

theorem RowLaws.step (L : RowLaws P A) (hi : i ∉ I) (hj : j ∉ J) :
    g A (insert i I) (insert j J) = g A I J + H A I J i j := by
  unfold g H
  rw [pairStep A.Y L.symY hi,pairStep A.Z L.symZ hj]
  simp only [sum_insert hi,sum_insert hj,sum_add_distrib,sum_sub_distrib]
  ring

theorem RowLaws.cancellation (L : RowLaws P A) (eq : I.card = J.card) (i : Fin m) :
    ∑ j, P i j * H A I J i j = ∑ l ∈ J, P i l := by
  have left (k : Fin m) : ∑ j, P i j * (A.X k j - A.Y i k) = 1/(2*(m:ℝ)) := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,L.row,one_mul,L.left]
  have right (l : Fin m) :
      ∑ j, P i j * (A.X i l - A.Z j l) = P i l - 1/(2*(m:ℝ)) := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,L.row,one_mul,L.right]
  simp only [H,mul_add,sum_add_distrib,←sum_mul,L.row,one_mul,L.affine,mul_sum]
  rw [sum_comm (f:=fun j k => P i j * (A.X k j - A.Y i k)),
      sum_comm (f:=fun j l => P i j * (A.X i l - A.Z j l))]
  simp only [left,right,sum_sub_distrib,sum_const,eq]
  ring

theorem RowLaws.residual (L : RowLaws P A) (eq : I.card = J.card) (hi : i ∉ I) :
    (∑ j ∈ Jᶜ, P i j * F A (insert i I) (insert j J)) - F A I J =
      -∑ j ∈ J, P i j * (g A I J + H A I J i j) := by
  let v (j) := P i j * (1 + (g A I J + H A I J i j))
  have allv : ∑ j, v j = F A I J + ∑ j ∈ J, P i j := by
    simp only [v,mul_add,mul_one,sum_add_distrib,←sum_mul,L.row,one_mul,L.cancellation eq,F,add_assoc]
  have first : ∑ j ∈ J, v j = (∑ j ∈ J, P i j) +
      (∑ j ∈ J, P i j * (g A I J + H A I J i j)) := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp [v,mul_add]
  have last : ∑ j ∈ Jᶜ, v j = ∑ j ∈ Jᶜ, P i j * F A (insert i I) (insert j J) := by
    exact sum_congr rfl fun j hj => by rw [F,L.step hi (mem_compl.mp hj)]
  have e := sum_add_sum_compl J v
  rw [first,last,allv] at e
  linarith only [e]

lemma swap_g (A : Coeff m) (I J : Finset (Fin m)) : g A.swap J I = g A I J := by
  simp only [g,Coeff.swap,flip]
  rw [sum_comm (f:=fun j i => A.X i j)]
  ring

lemma swap_H (A : Coeff m) (I J : Finset (Fin m)) (i j : Fin m) :
    H A.swap J I j i = H A I J i j := by
  simp only [H,Coeff.swap,flip]
  ring

theorem colCancellation (L : RowLaws (flip P) A.swap) (eq : I.card = J.card) (j : Fin m) :
    ∑ i, P i j * H A I J i j = ∑ k ∈ I, P k j := by
  simpa only [flip,swap_H] using L.cancellation eq.symm j

theorem colResidual (L : RowLaws (flip P) A.swap) (eq : I.card = J.card) (hj : j ∉ J) :
    (∑ i ∈ Iᶜ, P i j * F A (insert i I) (insert j J)) - F A I J =
      -∑ i ∈ I, P i j * (g A I J + H A I J i j) := by
  simpa only [F,flip,swap_g,swap_H] using L.residual eq.symm hj

structure Caps (A : Coeff m) (h : ℝ) : Prop where
  nn : 0 ≤ h
  a : ∀ i, |A.a i| ≤ h
  b : ∀ j, |A.b j| ≤ h
  X : ∀ i j, |A.X i j| ≤ h
  Y : ∀ i k, |A.Y i k| ≤ h
  Z : ∀ j l, |A.Z j l| ≤ h

variable {h u : ℝ}

lemma sumBound (S : Finset (Fin m)) (v : Fin m → ℝ) {z : ℝ} (hv : ∀ i, |v i| ≤ z) :
    |∑ i ∈ S, v i| ≤ S.card * z := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s:=S) (fun i _ => hv i)

lemma pairsBound (M : MatrixW m) (S : Finset (Fin m))
    (nn : 0 ≤ h) (cap : ∀ i j, |M i j| ≤ h) :
    |pairs M S| ≤ S.card * (S.card*h) / 2 := by
  rw [pairs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sumBound
  intro i
  apply sumBound
  intro j
  split
  · simpa only [abs_zero] using nn
  · exact cap i j

theorem Caps.g_bound (B : Caps A h) (eq : I.card = J.card) :
    |g A I J| ≤ 2*(J.card:ℝ)*(J.card+1)*h := by
  have x := sumBound I (fun i => ∑ j ∈ J, A.X i j) (fun i => sumBound J _ (B.X i))
  have a := sumBound I _ B.a
  have b := sumBound J _ B.b
  have y := pairsBound _ I B.nn B.Y
  have z := pairsBound _ J B.nn B.Z
  rw [eq] at x a y
  unfold g
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add a b)) x)) y)) z) |>.trans ?_
  exact le_of_eq (by ring)

theorem Caps.H_bound (B : Caps A h) (eq : I.card = J.card) (i j : Fin m) :
    |H A I J i j| ≤ (3+4*(J.card:ℝ))*h := by
  have x := sumBound I (fun k => A.X k j - A.Y i k) (fun k =>
    (abs_sub _ _).trans (add_le_add (B.X k j) (B.Y i k)))
  have y := sumBound J (fun l => A.X i l - A.Z j l) (fun l =>
    (abs_sub _ _).trans (add_le_add (B.X i l) (B.Z j l)))
  rw [eq] at x
  have z := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (B.a i) (B.b j))) (B.X i j))
  unfold H
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add z x)) y)).trans ?_
  exact le_of_eq (by ring)

/-- Taking both caps of order 1/m gives the required cubic depth error. -/
theorem RowLaws.error (L : RowLaws P A) (B : Caps A h) (cap : ∀ i j, |P i j| ≤ u)
    (eq : I.card = J.card) (hi : i ∉ I) :
    |(∑ j ∈ Jᶜ, P i j * F A (insert i I) (insert j J)) - F A I J| ≤
      J.card * (u * (2*(J.card:ℝ)*(J.card+1)*h + (3+4*(J.card:ℝ))*h)) := by
  rw [L.residual eq hi,abs_neg]
  apply sumBound
  intro j
  rw [abs_mul]
  exact mul_le_mul (cap i j)
    ((abs_add_le _ _).trans (add_le_add (B.g_bound eq) (B.H_bound eq i j)))
    (abs_nonneg _) ((abs_nonneg _).trans (cap i j))

theorem colError (L : RowLaws (flip P) A.swap) (B : Caps A h) (cap : ∀ i j, |P i j| ≤ u)
    (eq : I.card = J.card) (hj : j ∉ J) :
    |(∑ i ∈ Iᶜ, P i j * F A (insert i I) (insert j J)) - F A I J| ≤
      I.card * (u * (2*(I.card:ℝ)*(I.card+1)*h + (3+4*(I.card:ℝ))*h)) := by
  have D : Caps A.swap h := ⟨B.nn,B.b,B.a,fun i j => B.X j i,B.Z,B.Y⟩
  have p : ∀ j i, |flip P j i| ≤ u := fun j i => cap i j
  simpa only [F,flip,swap_g] using L.error D p eq.symm hj

end Cofactor
end
end PartQuadratic

-- Axis.lean
section PartAxis
/-! Compact active-axis form of the shifted matrix. -/

noncomputable section
namespace Terminal
open Matrix Finset Real
variable {m : ℕ}

def axisOff (U : MatrixW m) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => 1/(2*(m:ℝ)))
    (Matrix.of fun i j => U i j - 1/(2*(m:ℝ)))
    (Matrix.of fun i j => U j i - 1/(2*(m:ℝ)))
    (Matrix.of fun _ _ => 1/(2*(m:ℝ)))

def centered (U : MatrixW m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => U i j - 1/(m:ℝ)

end Terminal
end
end PartAxis

-- Envelope.lean
section PartEnvelope
/-! Uniform hypotheses on the doubly stochastic minorant. -/

noncomputable section
namespace Terminal
open Finset

structure Dense {m : ℕ} (U : MatrixW m) (H q : ℝ) : Prop where
  nn : ∀ i j, 0 ≤ U i j
  cap : ∀ i j, U i j ≤ H/m
  row : ∀ i, ∑ j, U i j = 1
  col : ∀ j, ∑ i, U i j = 1
  mix : ∀ i j, q/m ≤ gramRows U i j

end Terminal

namespace QD.Queens.Frame
open Finset Real Terminal
variable {n : ℕ} {f : Frame n} {C c δ k : ℝ}

theorem dense (A : f.atLevel C c δ k) (r u : Fin f.m ↪ Fin n)
    (hr : univ.image r = f.R) (hu : univ.image u = f.U) (U : Terminal.MatrixW f.m)
    (N : Terminal.Near (f.entries r u) U (allowanceCoeff C c k/f.m))
    (small : allowanceCoeff C c k/f.m ≤ 1/2) : Terminal.Dense U (2*C) (k*c^2/4) := by
  have B := Margins.regular A
  have cap (i j) : 0 ≤ f.entries r u i j ∧ f.entries r u i j ≤ C/f.m := by
    unfold entries
    split
    next h => exact B.weights _ (mem_image_of_mem _ h)
    · exact ⟨le_rfl,div_nonneg (by linarith only [B.cap]) (Nat.cast_nonneg _)⟩
  have half (i j) : 1/2 * f.entries r u i j ≤ U i j :=
    (mul_le_mul_of_nonneg_right (by linarith only [small] :
      (1:ℝ)/2 ≤ 1 - allowanceCoeff C c k/f.m) (cap i j).1).trans (N.bounds i j).1
  refine ⟨N.nn,?_,N.row,N.col,?_⟩
  · intro i j
    rw [mul_div_assoc]
    exact (N.bounds i j).2.trans (mul_le_mul (by linarith only [small]) (cap i j).2
      (cap i j).1 (by norm_num))
  · intro i j
    calc
      _ = (1/4:ℝ) * (k*c^2/f.m) := by ring
      _ ≤ (1/4:ℝ) * gramRows (f.entries r u) i j :=
        mul_le_mul_of_nonneg_left (gramBound A r u hr hu i j) (by norm_num)
      _ ≤ gramRows U i j := by
        rw [gramRows,gramRows,mul_sum]
        apply sum_le_sum
        intro a _
        have hh := mul_le_mul (half i a) (half j a)
          (mul_nonneg (by norm_num) (cap j a).1) (N.nn i a)
        linarith only [hh]

end QD.Queens.Frame
end
end PartEnvelope

-- Couple.lean
section PartCouple
/-! Common-child contraction for two positive expansions on a finite set.
No assumption of independence, strict positivity of child values, or
normalization of the raw coefficients is needed. -/

noncomputable section
namespace Terminal.Cofactor
open Finset
variable {ι : Type} {s : Finset ι} {p q w R : ι → ℝ} {D η e B : ℝ}

/-- After subtracting a common submass, at most 1-η of either normalized
law can contribute to the difference between the two weighted averages. -/
theorem couple (hp : ∑ i ∈ s, p i = 1) (hq : ∑ i ∈ s, q i = 1)
    (nq : ∀ i ∈ s, 0 ≤ q i) (wp : ∀ i ∈ s, w i ≤ p i) (wq : ∀ i ∈ s, w i ≤ q i)
    (overlap : η ≤ ∑ i ∈ s, w i) (upper : η ≤ 1) (hd : 0 ≤ D)
    (nn : ∀ i ∈ s, 0 ≤ R i) (ratio : ∀ i ∈ s, ∀ j ∈ s, R i ≤ (1+D)*R j) :
    (∑ i ∈ s, p i*R i) ≤ (1+(1-η)*D) * ∑ i ∈ s, q i*R i := by
  have ne : s.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at hp
    norm_num at hp
  obtain ⟨j,hj,low⟩ := exists_min_image s R ne
  have lo : R j ≤ ∑ i ∈ s, q i*R i := by
    calc
      _ = ∑ i ∈ s, q i * R j := by rw [← sum_mul,hq,one_mul]
      _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (low i hi) (nq i hi)
  have pHigh : (∑ i ∈ s, (p i - w i) * R i) ≤
      ∑ i ∈ s, (p i - w i) * ((1+D)*R j) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ratio i hi j hj) (sub_nonneg.mpr (wp i hi))
  have qLow : (∑ i ∈ s, (q i - w i) * R j) ≤ ∑ i ∈ s, (q i - w i) * R i :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (low i hi) (sub_nonneg.mpr (wq i hi))
  rw [← sum_mul,sum_sub_distrib,hp] at pHigh
  rw [← sum_mul,sum_sub_distrib,hq] at qLow
  simp only [sub_mul,sum_sub_distrib] at pHigh qLow
  have chk := mul_le_mul_of_nonneg_right (sub_le_sub_left overlap 1) (mul_nonneg hd (nn j hj))
  have cover := mul_le_mul_of_nonneg_left lo (mul_nonneg (sub_nonneg.mpr upper) hd)
  linarith only [pHigh,qLow,chk,cover]

/-- Unnormalized finite weights. A zero total on the left gives a trivial
bound. All divisions in the overlap hypothesis are Lean real divisions. -/
theorem coupleWeights (np : ∀ i ∈ s, 0 ≤ p i) (nq : ∀ i ∈ s, 0 ≤ q i)
    (totals : (∑ i ∈ s, p i) ≤ (1+e) * ∑ i ∈ s, q i)
    (overlap : η ≤ ∑ i ∈ s, min (p i / ∑ j ∈ s, p j) (q i / ∑ j ∈ s, q j))
    (upper : η ≤ 1) (hd : 0 ≤ D) (he : 0 ≤ e)
    (nn : ∀ i ∈ s, 0 ≤ R i) (ratio : ∀ i ∈ s, ∀ j ∈ s, R i ≤ (1+D)*R j) :
    (∑ i ∈ s, p i*R i) ≤ (1+e)*(1+(1-η)*D) * ∑ i ∈ s, q i*R i := by
  have hn := sub_nonneg.mpr upper
  have hq : 0 ≤ ∑ i ∈ s, q i * R i := sum_nonneg fun i hi => mul_nonneg (nq i hi) (nn i hi)
  rcases (sum_nonneg np).eq_or_lt with hz|pos
  · have z := (sum_eq_zero_iff_of_nonneg np).mp hz.symm
    rw [sum_eq_zero (s:=s) (f:=fun i => p i*R i) (fun i hi => by rw [z i hi,zero_mul])]
    positivity
  have pos' : 0 < ∑ i ∈ s, q i :=
    pos_of_mul_pos_right (pos.trans_le totals) (by positivity)
  have Q : ∀ i ∈ s, 0 ≤ q i / ∑ j ∈ s, q j := fun i hi => div_nonneg (nq i hi) pos'.le
  have H := couple (s:=s) (p:=fun i => p i / ∑ j ∈ s, p j)
    (q:=fun i => q i / ∑ j ∈ s, q j)
    (by simp only [div_eq_mul_inv,←sum_mul,mul_inv_cancel₀ pos.ne'])
    (by simp only [div_eq_mul_inv,←sum_mul,mul_inv_cancel₀ pos'.ne'])
    Q (fun _ _ => min_le_left _ _) (fun _ _ => min_le_right _ _) overlap upper hd nn ratio
  have avg (u : ι → ℝ) :
      ∑ i ∈ s, u i / (∑ j ∈ s, u j) * R i = (∑ i ∈ s, u i * R i)/(∑ j ∈ s, u j) := by
    simp only [div_eq_mul_inv,←sum_mul,mul_right_comm (u _) _ (R _)]
  rw [avg,avg,←mul_div_assoc,div_le_div_iff₀ pos pos'] at H
  apply le_of_mul_le_mul_right _ pos'
  refine H.trans ?_
  have h := mul_le_mul_of_nonneg_left totals
    (show 0 ≤ (1+(1-η)*D) * ∑ i ∈ s, q i*R i by positivity)
  convert h using 1
  ring

theorem coupleAdd (np : ∀ i ∈ s, 0 ≤ p i) (nq : ∀ i ∈ s, 0 ≤ q i)
    (totals : (∑ i ∈ s, p i) ≤ (1+e) * ∑ i ∈ s, q i)
    (overlap : η ≤ ∑ i ∈ s, min (p i / ∑ j ∈ s, p j) (q i / ∑ j ∈ s, q j))
    (lower : 0 ≤ η) (upper : η ≤ 1) (hd : 0 ≤ D) (cap : D ≤ B) (he : 0 ≤ e)
    (nn : ∀ i ∈ s, 0 ≤ R i) (ratio : ∀ i ∈ s, ∀ j ∈ s, R i ≤ (1+D)*R j) :
    (∑ i ∈ s, p i*R i) ≤ (1+(1-η)*D+e*(1+B)) * ∑ i ∈ s, q i*R i := by
  refine (coupleWeights np nq totals overlap upper hd he nn ratio).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun i hi => mul_nonneg (nq i hi) (nn i hi))
  linarith only [mul_le_mul_of_nonneg_left cap he,mul_nonneg he (mul_nonneg lower hd)]

end Terminal.Cofactor
end
end PartCouple

-- SharedMass.lean
section PartSharedMass
/-! A common submass for adjacent-row expansions after deleting columns.
The domination hypothesis on the normalized coefficients remains explicit. -/

noncomputable section
namespace Terminal.Cofactor
open Finset
variable {m : ℕ} {U : MatrixW m} {H q : ℝ}

theorem sharedMass (D : Dense U H q) (hm : 0 < (m:ℝ)) (hH : 0 < H)
    (i j : Fin m) (J : Finset (Fin m)) (loss : (J.card:ℝ)*(H/m) ≤ q/(2*H))
    (p r : Fin m → ℝ)
    (left : ∀ l ∈ Jᶜ, U i l / 6 ≤ p l) (right : ∀ l ∈ Jᶜ, U j l / 6 ≤ r l) :
    q/(12*H) ≤ ∑ l ∈ Jᶜ, min (p l) (r l) := by
  let w (l) := min (U i l) (U j l)
  have gram : gramRows U i j ≤ (H/m) * ∑ l, w l := by
    rw [gramRows,mul_sum]
    apply sum_le_sum
    intro l _
    unfold w
    rcases le_total (U i l) (U j l) with hl|hl
    · rw [min_eq_left hl,mul_comm (U i l)]
      exact mul_le_mul_of_nonneg_right (D.cap j l) (D.nn i l)
    · rw [min_eq_right hl]
      exact mul_le_mul_of_nonneg_right (D.cap i l) (D.nn j l)
  have total : q/H ≤ ∑ l, w l := by
    apply (div_le_iff₀ hH).mpr
    have cmp := (D.mix i j).trans gram
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hm,mul_comm H] at cmp
    exact cmp
  have deleted : ∑ l ∈ J, w l ≤ (J.card:ℝ)*(H/m) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun l _ => (min_le_left _ _).trans (D.cap i l))
  have rest : (∑ l ∈ Jᶜ, w l) ≤ 6 * ∑ l ∈ Jᶜ, min (p l) (r l) := by
    rw [mul_sum]
    refine sum_le_sum fun l hl => ?_
    have a : w l ≤ U i l := min_le_left _ _
    have b : w l ≤ U j l := min_le_right _ _
    rcases le_total (p l) (r l) with le|le
    · rw [min_eq_left le]
      linarith only [a,left l hl]
    · rw [min_eq_right le]
      linarith only [b,right l hl]
  rw [← sum_add_sum_compl J w] at total
  have d₂ : q/(2*H) = (q/H)/2 := by ring
  have d₁₂ : q/(12*H) = (q/H)/12 := by ring
  rw [d₂] at loss
  rw [d₁₂]
  linarith only [total,deleted,loss,rest]

end Terminal.Cofactor
end
end PartSharedMass

-- Window.lean
section PartWindow
noncomputable section
namespace Cofactor
open Finset Terminal
variable {m : ℕ} {P : MatrixW m} {A : Coeff m} {C B δ η : ℝ} {r : ℕ}

def err (C B m r : ℝ) := 64*C*B*(r+1)^3/m^2

structure Window (C B δ η : ℝ) : Prop where
  cap : 1 ≤ C
  bound : 0 ≤ B
  width : 0 < δ
  widthOne : δ ≤ 1
  mixing : 0 < η
  upper : η ≤ 1
  small : 8*B*δ ≤ 1
  cost : 512*C*B*δ ≤ η

variable {I J : Finset (Fin m)}

theorem Window.clamp (W : Window C B δ η) (hm : 0 < (m:ℝ)) (L : Caps A (B/m))
    (eq : I.card = J.card) (lo : 1 ≤ J.card) (inWin : (J.card:ℝ)^2 ≤ δ*m) :
    1/2 ≤ F A I J ∧ F A I J ≤ 3/2 := by
  have B0 := W.bound
  have dim : 1 ≤ (J.card:ℝ) := by exact_mod_cast lo
  have sm : 2*(J.card:ℝ)*(J.card+1)*(B/m) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_right W.small hm.le,
      mul_le_mul_of_nonneg_right inWin B0,
      mul_le_mul_of_nonneg_right (show (J.card:ℝ) ≤ (J.card:ℝ)^2 by nlinarith) B0]
  have h := abs_le.mp ((L.g_bound eq).trans sm)
  unfold F
  constructor <;> linarith only [h]

theorem Window.smallErr (W : Window C B δ η) (hm : 0 < (m:ℝ))
    (inWin : ((r:ℝ)+1)^2 ≤ δ*m) : 0 ≤ err C B m r ∧ err C B m r ≤ η/8 := by
  have C0 : 0 ≤ C := le_trans zero_le_one W.cap
  have B0 := W.bound
  have d0 := W.width
  have d1 := W.widthOne
  refine ⟨by unfold err; positivity,?_⟩
  have cmp : ((r:ℝ)+1)^3 ≤ δ*(m:ℝ)^2 := calc
    _ ≤ ((r:ℝ)+1)^4 := pow_le_pow_right₀ (by simp) (by decide)
    _ = (((r:ℝ)+1)^2)^2 := by ring
    _ ≤ (δ*m)^2 := pow_le_pow_left₀ (sq_nonneg _) inWin 2
    _ ≤ δ*(m:ℝ)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [err,div_le_iff₀ (by positivity : 0 < (m:ℝ)^2)]
  linarith only [mul_le_mul_of_nonneg_left cmp (show 0 ≤ C*B by positivity),
    mul_le_mul_of_nonneg_right W.cost (sq_nonneg (m:ℝ))]

def weights (P : MatrixW m) (A : Coeff m) (I J : Finset (Fin m)) (i j : Fin m) :=
  P i j * F A (insert i I) (insert j J) / F A I J

structure GoodLaw (p v : Fin m → ℝ) (J : Finset (Fin m)) (e : ℝ) : Prop where
  nn : ∀ j ∈ Jᶜ, 0 ≤ v j
  total : |(∑ j ∈ Jᶜ, v j) - 1| ≤ e/4
  cover : ∀ j ∈ Jᶜ, p j/6 ≤ v j / ∑ k ∈ Jᶜ, v k

theorem Window.good (W : Window C B δ η) (hm : 0 < (m:ℝ)) (L : Caps A (B/m))
    (nn : ∀ i j, 0 ≤ P i j) (cap : ∀ i j, P i j ≤ C/m) (law : RowLaws P A)
    (eq : I.card = J.card) (lo : 1 ≤ J.card) (inWin : ((J.card:ℝ)+1)^2 ≤ δ*m)
    {i : Fin m} (hi : i ∉ I) : GoodLaw (P i) (weights P A I J i) J (err C B m J.card) := by
  have p := W.clamp hm L eq lo (by nlinarith [Nat.cast_nonneg (α:=ℝ) J.card])
  have pp : 0 < F A I J := by linarith only [p]
  have hchild (j) (hj : j ∈ Jᶜ) : 1/2 ≤ F A (insert i I) (insert j J) := by
    have hc := card_insert_of_notMem (mem_compl.mp hj)
    exact (W.clamp hm L (by rw [card_insert_of_notMem hi,hc,eq]) (by rw [hc];omega)
      (by rw [hc,Nat.cast_add,Nat.cast_one];exact inWin)).1
  have nnv (j) (hj : j ∈ Jᶜ) : P i j/3 ≤ weights P A I J i j := by
    rw [weights,le_div_iff₀ pp]
    linarith only [mul_le_mul_of_nonneg_left p.2 (nn i j),
      mul_le_mul_of_nonneg_left (hchild j hj) (nn i j)]
  have total : |(∑ j ∈ Jᶜ, weights P A I J i j) - 1| ≤ err C B m J.card / 4 := by
    have h := law.error L (fun i j => by rw [abs_of_nonneg (nn i j)]; exact cap i j) eq hi
    have s := W.smallErr hm inWin
    simp only [weights,div_eq_mul_inv,←sum_mul]
    rw [←div_eq_mul_inv]
    rw [div_sub_one pp.ne',abs_div,abs_of_pos pp,div_le_iff₀ pp]
    refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_left p.1 (by have := s.1; positivity)))
    have nonneg : 0 ≤ C * B := mul_nonneg (le_trans zero_le_one W.cap) W.bound
    have v := Nat.cast_nonneg (α:=ℝ) J.card
    have q : (J.card:ℝ)*(2*J.card*(J.card+1)+(3+4*J.card)) ≤ 8*((J.card:ℝ)+1)^3 := by
      nlinarith only [v,sq_nonneg (J.card:ℝ),pow_nonneg v 3]
    unfold err
    field_simp
    linarith only [mul_le_mul_of_nonneg_left q nonneg]
  have E := W.smallErr hm inWin
  have Z := abs_le.mp total
  have pos : 0 < ∑ j ∈ Jᶜ, weights P A I J i j := by linarith only [E,Z,W.upper]
  refine ⟨fun j hj => le_trans (div_nonneg (nn i j) (by norm_num)) (nnv j hj),total,?_⟩
  intro j hj
  rw [le_div_iff₀ pos]
  have z : ∑ j ∈ Jᶜ, weights P A I J i j ≤ 2 := by linarith only [E,Z,W.upper]
  linarith only [mul_le_mul_of_nonneg_left z (nn i j), nnv j hj]

end Cofactor
end
end PartWindow

-- RatioControl.lean
section PartRatioControl
/-! A scalar comparison for adjacent minors. The matrix expansion,
common mass estimate and initial floor comparison are hypotheses here.
Only the row step has a fixed contraction. -/

noncomputable section
namespace Terminal

structure RatioControl (R S : ℕ → ℝ) (m δ η C L : ℝ) : Prop where
  pos : 0 < m
  window : 1 ≤ δ*m
  width : δ ≤ 1
  mixing : 0 < η
  upper : η ≤ 1
  cap : 0 ≤ C
  error : 0 ≤ L
  crude : ∀ r : ℕ, 1 ≤ r → (r:ℝ)^2 ≤ δ*m → R r ≤ 3*C*m^2 ∧ S r ≤ 3*C*m^2
  step : ∀ r : ℕ, 1 ≤ r → ((r:ℝ)+1)^2 ≤ δ*m →
    R r ≤ L*((r:ℝ)+1)^3/m^2 + (1+η/8)*(1-η)*S (r+1) ∧
    S r ≤ L*((r:ℝ)+1)^3/m^2 + (1+η/8)*R (r+1)

namespace RatioControl
variable {R S : ℕ → ℝ} {m δ η C L H A : ℝ}

private lemma square_step {a b : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1)
    (hb : 0 ≤ b) (h : b ≤ 1+a) : b^2 ≤ 1+3*a := by
  have p := pow_le_pow_left₀ hb h 2
  nlinarith only [p,mul_le_mul_of_nonneg_left hu ha]

private lemma shift_bound (hη : 0 < η) (h1 : η ≤ 1) (hH : 1 ≤ H)
    (shift : 512 ≤ η*H) (r : ℝ) (hr : 0 ≤ r) :
    (1+η/8)*(r+1+H)^8 ≤ (1+η/4)*(r+H)^8 := by
  let u := η/512
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ 1/512 := by unfold u; linarith
  have s := square_step hu (by linarith) (by positivity : 0 ≤ 1+u) le_rfl
  have t := square_step (by positivity : 0 ≤ 3*u) (by linarith) (by positivity) s
  have w := square_step (by positivity : 0 ≤ 3*(3*u)) (by linarith) (by positivity) t
  rw [←pow_mul,←pow_mul] at w
  have h : (1+η/8)*(1+u)^8 ≤ 1+η/4 := by
    have e := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 1+η/8)
    unfold u at e ⊢
    norm_num at e
    linarith only [e,hη,mul_le_mul_of_nonneg_left h1 hη.le]
  have hw : r+1+H ≤ (1+u)*(r+H) := by
    unfold u
    linarith only [shift,mul_nonneg hη.le hr]
  calc
    _ ≤ (1+η/8)*((1+u)*(r+H))^8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hw 8) (by positivity)
    _ ≤ _ := by
      rw [mul_pow,←mul_assoc]
      exact mul_le_mul_of_nonneg_right h (by positivity)

def budget (m H A r : ℝ) := A*(r+H)^8/m^2

private lemma advance (h : RatioControl R S m δ η C L) (hH : 1 ≤ H)
    (shift : 512 ≤ η*H) (ha : 0 ≤ A) (cost : 4*L ≤ A*η)
    {r : ℕ} (hr : 1 ≤ r) (next : ((r:ℝ)+1)^2 ≤ δ*m)
    (ih : R (r+1) ≤ (1-η/2)*budget m H A (r+1) ∧ S (r+1) ≤ budget m H A (r+1)) :
    R r ≤ (1-η/2)*budget m H A r ∧ S r ≤ budget m H A r := by
  have he := h.mixing
  have hev := h.upper
  have hc := h.error
  have hcost : L*((r:ℝ)+1)^3/m^2 ≤ (η/4)*budget m H A r := by
    rw [budget,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have pow_le : ((r:ℝ)+1)^3 ≤ ((r:ℝ)+H)^8 :=
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hH (r:ℝ)) 3).trans
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) r]) (by decide : 3 ≤ 8))
    linarith only [mul_le_mul_of_nonneg_left pow_le hc,
      mul_le_mul_of_nonneg_right cost (by positivity : 0 ≤ ((r:ℝ)+H)^8)]
  have scale : (1+η/8)*budget m H A (r+1) ≤ (1+η/4)*budget m H A r := by
    unfold budget
    rw [←mul_div_assoc,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left
      (shift_bound he hev hH shift r (Nat.cast_nonneg _)) ha]
  have hb : 0 ≤ budget m H A r := by unfold budget; positivity
  have hq : 0 ≤ 1-η/2 := by linarith
  obtain ⟨stepR,stepS⟩ := h.step r hr next
  constructor
  · have d := mul_le_mul_of_nonneg_left ih.2
      (mul_nonneg (by positivity : 0 ≤ 1+η/8) (sub_nonneg.mpr hev))
    have v := mul_le_mul_of_nonneg_left scale (sub_nonneg.mpr hev)
    linarith only [d,v,hcost,stepR,mul_nonneg (sq_nonneg η) hb]
  · have d := mul_le_mul_of_nonneg_left ih.1 (by positivity : 0 ≤ 1+η/8)
    have v := mul_le_mul_of_nonneg_left scale hq
    linarith only [d,v,hcost,stepS,mul_nonneg (sq_nonneg η) hb]

private lemma last (h : RatioControl R S m δ η C L) (hH : 1 ≤ H)
    (ha : 0 ≤ A) (boundary : 6*C ≤ A*δ^4) {r : ℕ}
    (hr : 1 ≤ r) (eligible : (r:ℝ)^2 ≤ δ*m) (stop : δ*m < ((r:ℝ)+1)^2) :
    R r ≤ (1-η/2)*budget m H A r ∧ S r ≤ budget m H A r := by
  have he := h.upper
  have hp := h.pos
  have cmp : (δ*m)^4 ≤ ((r:ℝ)+H)^8 := by
    rw [show 8 = 2*4 from rfl, pow_mul]
    exact pow_le_pow_left₀ (zero_le_one.trans h.window)
      (stop.le.trans (pow_le_pow_left₀ (by positivity) (add_le_add_right hH (r:ℝ)) 2)) 4
  have big : 6*C*m^2 ≤ budget m H A r := by
    rw [budget,le_div_iff₀ (by positivity : 0 < m^2)]
    linarith only [mul_le_mul_of_nonneg_left cmp ha,
      mul_le_mul_of_nonneg_right boundary (by positivity : 0 ≤ m^4)]
  have hb : 0 ≤ budget m H A r := by unfold budget; positivity
  obtain ⟨p,q⟩ := h.crude r hr eligible
  constructor
  · linarith only [p,big,mul_le_mul_of_nonneg_right he hb]
  · linarith only [q,big,hb]

private theorem envelopeAux (h : RatioControl R S m δ η C L) (hH : 1 ≤ H)
    (shift : 512 ≤ η*H) (ha : 0 ≤ A) (cost : 4*L ≤ A*η) (boundary : 6*C ≤ A*δ^4)
    (N : ℕ) (large : m ≤ N) (r : ℕ) (hr : 1 ≤ r) (eligible : (r:ℝ)^2 ≤ δ*m) :
    R r ≤ (1-η/2)*budget m H A r ∧ S r ≤ budget m H A r := by
  by_cases next : ((r:ℝ)+1)^2 ≤ δ*m
  · apply advance h hH shift ha cost hr next
    simpa only [Nat.cast_add,Nat.cast_one] using envelopeAux h hH shift ha cost boundary N large (r+1) (by omega)
      (by rw [Nat.cast_add,Nat.cast_one]; exact next)
  · exact last h hH ha boundary hr eligible (lt_of_not_ge next)
termination_by N-r
decreasing_by
  have hsmall : (r:ℝ)+1 ≤ N := by
    nlinarith only [next,large,mul_le_mul_of_nonneg_right h.width h.pos.le,
      Nat.cast_nonneg (α:=ℝ) r,sq_nonneg (r:ℝ)]
  have hnat : r+1 ≤ N := by exact_mod_cast hsmall
  omega

theorem first (h : RatioControl R S m δ η C L) (hH : 1 ≤ H)
    (shift : 512 ≤ η*H) (ha : 0 ≤ A) (cost : 4*L ≤ A*η) (boundary : 6*C ≤ A*δ^4) :
    R 1 ≤ A*(1+H)^8/m^2 ∧ S 1 ≤ A*(1+H)^8/m^2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt m
  have e := envelopeAux h hH shift ha cost boundary N hN.le 1 le_rfl (by simpa using h.window)
  rw [Nat.cast_one] at e
  have hb : 0 ≤ budget m H A 1 := by unfold budget; positivity
  exact ⟨e.1.trans (mul_le_of_le_one_left hb (by linarith only [h.mixing])),e.2⟩

end RatioControl
end Terminal
end
end PartRatioControl

-- InductiveCap.lean
section PartInductiveCap
/-! Lift the scalar envelope to monotone comparison predicates.
At each depth use the better of the floor estimate and a single recursive
step. This does not require maxima of ratios or division by a minor. -/

noncomputable section
namespace Terminal

structure PropControl (R S : ℕ → ℝ → Prop) (m δ η C L : ℝ) : Prop where
  pos : 0 < m
  window : 1 ≤ δ*m
  width : δ ≤ 1
  mixing : 0 < η
  upper : η ≤ 1
  cap : 0 ≤ C
  error : 0 ≤ L
  crude : ∀ r : ℕ, 1 ≤ r → (r:ℝ)^2 ≤ δ*m → R r (3*C*m^2) ∧ S r (3*C*m^2)
  step : ∀ r : ℕ, 1 ≤ r → ((r:ℝ)+1)^2 ≤ δ*m →
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → R (r+1) x → S (r+1) y →
    R r (L*((r:ℝ)+1)^3/m^2 + (1+η/8)*(1-η)*y) ∧
    S r (L*((r:ℝ)+1)^3/m^2 + (1+η/8)*x)
  monoR : ∀ r x y, R r x → x ≤ y → R r y
  monoS : ∀ r x y, S r x → x ≤ y → S r y

namespace PropControl
variable {R S : ℕ → ℝ → Prop} {m δ η C L H A : ℝ}

private def limits (m δ η C L : ℝ) (r : ℕ) : ℕ → ℝ × ℝ
  | 0 => (3*C*m^2, 3*C*m^2)
  | n+1 =>
    if ((r:ℝ)+1)^2 ≤ δ*m then
      let p := limits m δ η C L (r+1) n
      (min (3*C*m^2) (L*((r:ℝ)+1)^3/m^2 + (1+η/8)*(1-η)*p.2),
       min (3*C*m^2) (L*((r:ℝ)+1)^3/m^2 + (1+η/8)*p.1))
    else (3*C*m^2, 3*C*m^2)

private lemma take_min {P : ℝ → Prop} {x y : ℝ} (p : P x) (q : P y) : P (min x y) := by
  rcases le_total x y with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

private theorem valid (h : PropControl R S m δ η C L)
    (n r : ℕ) (hr : 1 ≤ r) (eligible : (r:ℝ)^2 ≤ δ*m) :
    let p := limits m δ η C L r n
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ R r p.1 ∧ S r p.2 := by
  have cap := h.cap
  have e := h.error
  have mix := h.mixing
  have gap := sub_nonneg.mpr h.upper
  have nonneg : 0 ≤ 3*C*m^2 := by positivity
  induction n generalizing r with
  | zero => exact ⟨nonneg,nonneg,h.crude r hr eligible⟩
  | succ n ih =>
    rw [limits]
    by_cases next : ((r:ℝ)+1)^2 ≤ δ*m
    · rw [if_pos next]
      let p := limits m δ η C L (r+1) n
      obtain ⟨hx,hy,pr,ps⟩ := ih (r+1) (by omega) (by push_cast; exact next)
      obtain ⟨qr,qs⟩ := h.step r hr next p.1 p.2 hx hy pr ps
      obtain ⟨cr,cs⟩ := h.crude r hr eligible
      refine ⟨le_min nonneg ?_,le_min nonneg ?_,take_min cr qr,take_min cs qs⟩
      · exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) gap) hy)
      · exact add_nonneg (by positivity) (mul_nonneg (by positivity) hx)
    · rw [if_neg next]
      exact ⟨nonneg,nonneg,h.crude r hr eligible⟩

private theorem controls (h : PropControl R S m δ η C L)
    (N : ℕ) (large : m ≤ N) :
    RatioControl (fun r => (limits m δ η C L r (N-r)).1)
      (fun r => (limits m δ η C L r (N-r)).2) m δ η C L := by
  refine ⟨h.pos,h.window,h.width,h.mixing,h.upper,h.cap,h.error,?_,?_⟩
  · intro r _ _
    cases N-r with
    | zero => exact ⟨le_rfl,le_rfl⟩
    | succ n =>
      rw [limits]
      split
      · exact ⟨min_le_left _ _,min_le_left _ _⟩
      · exact ⟨le_rfl,le_rfl⟩
  · intro r _ next
    have hsmall : (r:ℝ)+1 ≤ N := by
      nlinarith only [next,large,mul_le_mul_of_nonneg_right h.width h.pos.le,
        Nat.cast_nonneg (α:=ℝ) r,sq_nonneg (r:ℝ)]
    have hnat : r+1 ≤ N := by exact_mod_cast hsmall
    rw [show N-r = (N-(r+1))+1 by omega,limits,if_pos next]
    exact ⟨min_le_right _ _,min_le_right _ _⟩

theorem first (h : PropControl R S m δ η C L) (hH : 1 ≤ H)
    (shift : 512 ≤ η*H) (ha : 0 ≤ A) (cost : 4*L ≤ A*η) (boundary : 6*C ≤ A*δ^4) :
    R 1 (A*(1+H)^8/m^2) ∧ S 1 (A*(1+H)^8/m^2) := by
  obtain ⟨N,hN⟩ := exists_nat_gt m
  have E := (controls h N hN.le).first hH shift ha cost boundary
  obtain ⟨_,_,p,q⟩ := valid h (N-1) 1 le_rfl (by simpa using h.window)
  exact ⟨h.monoR _ _ _ p E.1,h.monoS _ _ _ q E.2⟩

end PropControl
end Terminal
end
end PartInductiveCap

-- Neighbor.lean
section PartNeighbor
noncomputable section
namespace Cofactor
open Finset Terminal
variable {m : ℕ}

abbrev MinFun (m : ℕ) := Finset (Fin m) → Finset (Fin m) → ℝ
def rev (M : MinFun m) : MinFun m := fun I J => M J I

def Adj (M : MinFun m) (A : Coeff m) (r : ℕ) (x : ℝ) : Prop :=
  ∀ (I J : Finset (Fin m)), I.card + 1 = r → J.card = r →
    ∀ i ∉ I, ∀ l ∉ I,
      M (insert i I) J / F A (insert i I) J ≤ (1+x) * (M (insert l I) J / F A (insert l I) J)

structure Oriented (M : MinFun m) (P : MatrixW m) (A : Coeff m) (C B : ℝ) : Prop where
  positive : ∀ I J, 0 ≤ M I J
  expand : ∀ {I J : Finset (Fin m)}, I.card = J.card → ∀ {i}, i ∉ I →
    M I J = ∑ j ∈ Jᶜ, P i j * M (insert i I) (insert j J)
  floor : ∀ i j, 1/(m:ℝ)^3 ≤ P i j
  cap : ∀ i j, P i j ≤ C/m
  law : RowLaws P A
  bound : Caps A (B/m)

end Cofactor
end
end PartNeighbor

-- NeighborStep.lean
section PartNeighborStep
/-! Expand two adjacent minors along their differing rows.
The resulting normalized weights are on exactly the same children. -/
noncomputable section
namespace Cofactor
open Finset Terminal
variable {m r : ℕ} {M : MinFun m} {P : MatrixW m} {A : Coeff m} {C B δ η θ x : ℝ}

def Share (P : MatrixW m) (δ θ : ℝ) : Prop :=
  ∀ (i l : Fin m) (J : Finset (Fin m)), 1 ≤ J.card → (J.card:ℝ)^2 ≤ δ*m →
    ∀ p v : Fin m → ℝ, (∀ j ∈ Jᶜ, P i j/6 ≤ p j) → (∀ j ∈ Jᶜ, P l j/6 ≤ v j) →
      θ ≤ ∑ j ∈ Jᶜ, min (p j) (v j)

lemma share_pos {q : ℝ} (D : Dense P C q) (hm : 0 < (m:ℝ)) (hc : 0 < C)
    (loss : δ*C ≤ q/(2*C)) : Share P δ (q/(12*C)) := by
  intro i l J h w p v a b
  apply Terminal.Cofactor.sharedMass D hm hc i l J _ p v a b
  have hh : 1 ≤ (J.card:ℝ) := by exact_mod_cast h
  rw [← mul_div_assoc]
  refine le_trans ?_ loss
  rw [div_le_iff₀ hm]
  have z : (J.card:ℝ) ≤ δ*m := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right z hc.le]

lemma share_zero (nn : ∀ i j, 0 ≤ P i j) : Share P δ 0 := by
  intro i l J _ _ p v a b
  exact sum_nonneg fun j hj => le_min ((div_nonneg (nn i j) (by norm_num)).trans (a j hj))
    ((div_nonneg (nn l j) (by norm_num)).trans (b j hj))

lemma mass_ratio {p v e : ℝ} (hp : |p-1| ≤ e/4) (hv : |v-1| ≤ e/4)
    (he : 0 ≤ e) (h1 : e ≤ 1) : p ≤ (1+e)*v := by
  have h := (abs_le.mp hv).1
  have half : 1/2 ≤ v := by linarith
  linarith only [(abs_le.mp hp).2,h,mul_le_mul_of_nonneg_left half he]

lemma Oriented.nn (O : Oriented M P A C B) (i j) : 0 ≤ P i j :=
  le_trans (by positivity) (O.floor i j)

theorem Oriented.step (O : Oriented M P A C B) (W : Window C B δ η)
    (hm : 0 < (m:ℝ)) (lo : 1 ≤ r) (next : ((r:ℝ)+1)^2 ≤ δ*m)
    (s : Share P δ θ) (up : θ ≤ 1) (hx : 0 ≤ x) (child : Adj (rev M) A.swap (r+1) x) :
    Adj M A r (err C B m r + (1+η/8)*(1-θ)*x) := by
  intro I J hI hJ i hi l hl
  have a : (insert i I).card = J.card := by rw [card_insert_of_notMem hi,hI,hJ]
  have b : (insert l I).card = J.card := by rw [card_insert_of_notMem hl,hI,hJ]
  have w : 1 ≤ J.card := hJ ▸ lo
  have n : ((J.card:ℝ)+1)^2 ≤ δ*m := by rw [hJ]; exact next
  have small : (J.card:ℝ)^2 ≤ δ*m := by nlinarith [Nat.cast_nonneg (α:=ℝ) J.card]
  by_cases same : l = i
  · subst l
    have d := (W.clamp hm O.bound a w small).1
    have z := (W.smallErr hm next).1
    have hη := W.mixing
    apply le_mul_of_one_le_left (div_nonneg (O.positive _ _) (by linarith only [d]))
    exact le_add_of_nonneg_right (add_nonneg z (mul_nonneg
      (mul_nonneg (by positivity) (sub_nonneg.mpr up)) hx))
  have li : l ∉ insert i I := by simp [same,hl]
  have il : i ∉ insert l I := by simp [Ne.symm same,hi]
  let K := insert l (insert i I)
  have size : K.card = r+1 := by rw [show K = _ from rfl,card_insert_of_notMem li,a,hJ]
  let Y (j) := M K (insert j J) / F A K (insert j J)
  have denom (j) (hj : j ∈ Jᶜ) : 0 < F A K (insert j J) := by
    have cj : (insert j J).card = r+1 := by rw [card_insert_of_notMem (mem_compl.mp hj),hJ]
    have cc := W.clamp hm O.bound (size.trans cj.symm) (by omega)
      (by rw [cj,Nat.cast_add,Nat.cast_one];exact next)
    linarith only [cc.1]
  have ny (j) (hj : j ∈ Jᶜ) : 0 ≤ Y j := div_nonneg (O.positive _ _) (denom j hj).le
  have rr (j) (hj : j ∈ Jᶜ) (k) (hk : k ∈ Jᶜ) : Y j ≤ (1+x)*Y k := by
    have c := child J K (by omega) size j (mem_compl.mp hj) k (mem_compl.mp hk)
    simpa only [Y,rev,F,swap_g] using c
  have expansion (R : Finset (Fin m)) (eq : R.card = J.card) (v) (hv : v ∉ R)
      (common : insert v R = K) :
      M R J / F A R J = ∑ j ∈ Jᶜ, weights P A R J v j * Y j := by
    rw [O.expand eq hv,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro j hj
    unfold weights Y
    rw [common]
    have nz := (denom j hj).ne'
    rw [div_eq_mul_inv,div_eq_mul_inv]
    calc
      _ = P v j * M K (insert j J) * (F A R J)⁻¹ *
          (F A K (insert j J) * (F A K (insert j J))⁻¹) := by rw [mul_inv_cancel₀ nz,mul_one]
      _ = _ := by ring
  have G := W.good hm O.bound O.nn O.cap O.law a w n li
  have H := W.good hm O.bound O.nn O.cap O.law b w n il
  obtain ⟨ep,es⟩ := W.smallErr hm n
  have rt := mass_ratio G.total H.total ep (es.trans (by linarith only [W.upper]))
  have co := s l i J w small _ _ G.cover H.cover
  have res := Terminal.Cofactor.coupleWeights G.nn H.nn rt co up hx ep ny rr
  rw [expansion _ a l li rfl,expansion _ b i il (insert_comm i l I)]
  refine res.trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg (fun j hj => mul_nonneg (H.nn j hj) (ny j hj))))
  rw [← hJ]
  linarith only [mul_le_mul_of_nonneg_right es (mul_nonneg (sub_nonneg.mpr up) hx)]
end Cofactor
end
end PartNeighborStep

-- Crude.lean
section PartCrude
/-! The entry floor yields a comparison with an error allowed to grow
quadratically in the original matrix size. Only the two parent F values
need positive lower bounds. -/

noncomputable section
namespace Cofactor
open Finset Terminal

theorem Oriented.crude {m r : ℕ} {M : MinFun m} {P : MatrixW m}
    {A : Coeff m} {C B δ η : ℝ} (O : Oriented M P A C B) (W : Window C B δ η)
    (hm : 0 < (m:ℝ)) (lo : 1 ≤ r) (win : (r:ℝ)^2 ≤ δ*m) :
    Adj M A r (3*C*(m:ℝ)^2) := by
  intro I J size card i hi l hl
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one W.cap
  have left : (insert i I).card = J.card := by rw [card_insert_of_notMem hi,size,card]
  have right : (insert l I).card = J.card := by rw [card_insert_of_notMem hl,size,card]
  have p := W.clamp hm O.bound left (by rw [card];exact lo) (by rw [card];exact win)
  have q := W.clamp hm O.bound right (by rw [card];exact lo) (by rw [card];exact win)
  have pi : 0 < F A (insert i I) J := by linarith only [p]
  have pl : 0 < F A (insert l I) J := by linarith only [q]
  have raw : M (insert i I) J ≤ C*(m:ℝ)^2*M (insert l I) J := by
    by_cases ie : i = l
    · subst l
      have dim : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from Nat.zero_lt_of_lt i.isLt)
      exact le_mul_of_one_le_left (O.positive _ _) (one_le_mul_of_one_le_of_one_le W.cap
        (one_le_pow₀ dim))
    have ih : i ∉ insert l I := by simp [ie,hi]
    have lh : l ∉ insert i I := by simp [Ne.symm ie,hl]
    rw [O.expand left lh,O.expand right ih,insert_comm l i,mul_sum]
    refine sum_le_sum fun j _ => ?_
    have cap : P l j ≤ C*(m:ℝ)^2*P i j := calc
      _ ≤ C/m := O.cap _ _
      _ = C*(m:ℝ)^2*(1/(m:ℝ)^3) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (O.floor _ _) (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right cap (O.positive _ _)
  rw [← mul_div_assoc,div_le_div_iff₀ pi pl]
  have aux : C*(m:ℝ)^2*F A (insert l I) J ≤
      (1+3*C*(m:ℝ)^2)*F A (insert i I) J := by
    have sn : 0 ≤ C*(m:ℝ)^2 := by positivity
    linarith only [pi,mul_le_mul_of_nonneg_left p.1 sn,mul_le_mul_of_nonneg_left q.2 sn]
  exact (mul_le_mul_of_nonneg_right raw pl.le).trans (by
    linarith only [mul_le_mul_of_nonneg_right aux (O.positive (insert l I) J)])

end Cofactor
end
end PartCrude

-- Choose.lean
section PartChoose
/-! A single choice of depth and error parameters for each set of
density constants. None depends on the order of the matrix. -/

noncomputable section
namespace Cofactor
open Filter

theorem choose_window {C q B : ℝ} (hC : 1 ≤ C) (hq : 0 < q)
    (hq1 : q ≤ 1) (hb : 0 ≤ B) :
    ∃ δ H A : ℝ, Window C B δ (q/(12*C)) ∧ δ*C ≤ q/(2*C) ∧
      1 ≤ H ∧ 512 ≤ (q/(12*C))*H ∧ 0 ≤ A ∧
      4*(64*C*B) ≤ A*(q/(12*C)) ∧ 6*C ≤ A*δ^4 := by
  let η := q/(12*C)
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have pos : 0 < η := by unfold η; positivity
  have up : η ≤ 1 := (div_le_one (by positivity : 0 < 12*C)).mpr (by linarith)
  let δ := η/(C + 512*C*B)
  have hd : 0 < δ := by unfold δ; positivity
  have eq : δ*C + 512*C*B*δ = η := by
    rw [mul_comm (512*C*B), ← mul_add]
    exact div_mul_cancel₀ _ (by positivity)
  have l : δ*C ≤ η := by linarith only [eq,show 0 ≤ 512*C*B*δ by positivity]
  have r : 512*C*B*δ ≤ η := by linarith only [eq,show 0 ≤ δ*C by positivity]
  have width : δ ≤ 1 := (le_mul_of_one_le_right hd.le hC).trans (l.trans up)
  have small : 8*B*δ ≤ 1 := by
    refine le_trans ?_ (r.trans up)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hC]) hb) hd.le
  let A := 4*(64*C*B)/η + 6*C/δ^4
  refine ⟨δ,512/η,A,⟨hC,hb,hd,width,pos,up,small,r⟩,?_,?_,?_,?_,?_,?_⟩
  · exact l.trans (div_le_div_of_nonneg_left hq.le (by positivity) (by linarith only [hc]))
  · exact (one_le_div pos).mpr (by linarith only [up])
  · change 512 ≤ η * (512/η)
    rw [mul_div_cancel₀ _ pos.ne']
  · unfold A
    positivity
  · exact (div_le_iff₀ pos).mp (le_add_of_nonneg_right (by positivity))
  · exact (div_le_iff₀ (by positivity : 0 < δ^4)).mp (le_add_of_nonneg_left (by positivity))

theorem eventually_ready {δ H A : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in Filter.atTop, 0 < (m:ℝ) ∧ 1 ≤ δ*m ∧
      A*(1+H)^8/(m:ℝ)^2 ≤ 1/10 := by
  have E (a : ℝ) := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop a)
  filter_upwards [E 1,E (1/δ),E (10*A*(1+H)^8)] with m h hd' big
  have hm : 0 < (m:ℝ) := zero_lt_one.trans_le h
  refine ⟨hm,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hd).mp hd'
  · rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)^2)]
    linarith only [big, show (m:ℝ) ≤ (m:ℝ)^2 by rw [sq]; exact le_mul_of_one_le_right hm.le h]

end Cofactor
end
end PartChoose

-- Budget.lean
section PartBudget
/-! A trace estimate for a small correction against the original inverse.
All budgets count absolute entries, even for nonsymmetric corrections. -/
noncomputable section
namespace QD.Finish
open Finset Matrix Real
variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- Product estimates adapted from the private helpers in ZBounds.
omit [DecidableEq ι] in
theorem productRow (H P : Matrix ι ι ℝ) (i : ι) :
    ∑ j, |(H*P) i j| ≤ ∑ k, |H i k| * (∑ j, |P k j|) := by
  simp only [Matrix.mul_apply, mul_sum]
  rw [sum_comm (f:=fun k j => |H i k| * |P k j|)]
  apply sum_le_sum
  intro j _
  simpa only [abs_mul] using abs_sum_le_sum_abs (fun k => H i k * P k j) univ

omit [DecidableEq ι] in
private theorem productBounds (H P : Matrix ι ι ℝ) (K b L : ℝ)
    (hk : 0 ≤ K) (hb : 0 ≤ b)
    (hrow : ∀ i, ∑ j, |H i j| ≤ K) (hcol : ∀ j, ∑ i, |H i j| ≤ K)
    (prow : ∀ i, ∑ j, |P i j| ≤ b) (ptot : ∑ i, ∑ j, |P i j| ≤ L) :
    (∀ i, ∑ j, |(H*P) i j| ≤ K*b) ∧ (∑ i, ∑ j, |(H*P) i j| ≤ K*L) := by
  constructor
  · intro i
    refine (productRow H P i).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hrow i) hb))
    rw [sum_mul]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (prow k) (abs_nonneg _)
  · refine (sum_le_sum (s:=univ) (fun i _ => productRow H P i)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ptot hk)
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro k _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol k) (sum_nonneg fun _ _ => abs_nonneg _)


omit [DecidableEq ι] in
lemma tr_bound (A B : Matrix ι ι ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (bound : ∀ i j, |A i j| ≤ a) (mass : ∑ i, ∑ j, |B i j| ≤ b) :
    |trace (A*B)| ≤ a*b := by
  rw [trace_mul_comm]
  unfold Matrix.trace
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left mass ha))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (bound j i) (abs_nonneg _)

def loss (C K R L : ℝ) := 2*K*R*(K*L) + (2*K*C)*L

theorem small_change (M E : Matrix ι ι ℝ) {m C K R L : ℝ}
    (hm : 0 < m) (hc : 0 ≤ C) (hk : 0 ≤ K) (hr : 0 ≤ R) (hl : 0 ≤ L)
    (ne : M.det ≠ 0)
    (inv : ∀ i j, |M⁻¹ i j - (1 : Matrix ι ι ℝ) i j| ≤ K*2*(C/m))
    (rwH : ∀ i, ∑ j, |M⁻¹ i j| ≤ K) (clH : ∀ j, ∑ i, |M⁻¹ i j| ≤ K)
    (rwE : ∀ i, ∑ j, |E i j| ≤ R/m) (totE : ∑ i, ∑ j, |E i j| ≤ L)
    (big : 2*K*R ≤ m) :
    (M+E).det ≠ 0 ∧
    |log (M+E).det - log M.det - trace E| ≤ loss C K R L / m := by
  let Z := M⁻¹ * E
  let d := K*(R/m)
  have dn : 0 ≤ d := by unfold d; positivity
  have ds : d ≤ 1/2 := by
    unfold d
    rw [← mul_div_assoc,div_le_iff₀ hm]
    linarith only [big]
  obtain ⟨rows,total⟩ := productBounds M⁻¹ E K (R/m) L hk (by positivity) rwH clH rwE totE
  obtain ⟨zn,logErr⟩ := logDetError Z dn ds rows total
  have quad := tr_bound Z Z dn (fun i j =>
    (single_le_sum (f:=fun a => |Z i a|) (fun a _ => abs_nonneg _) (mem_univ j)).trans
      (rows i)) total
  have first := tr_bound (M⁻¹-1) E (by positivity : 0 ≤ K*2*(C/m)) inv totE
  rw [sub_mul,one_mul,trace_sub] at first
  have eq : M + E = M * (1+Z) := by
    rw [mul_add,mul_one,← Matrix.mul_assoc,Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr ne),
      one_mul]
  rw [eq,det_mul,Real.log_mul ne zn]
  refine ⟨mul_ne_zero ne zn,?_⟩
  have scale : 2*(K*L)*d^2 ≤ d*(K*L) := by
    have H := mul_le_mul_of_nonneg_right ds (show 0 ≤ 2*d*(K*L) by positivity)
    linarith only [H]
  have pos : 0 ≤ d*(K*L) := by positivity
  rw [show loss C K R L/m = 2*(d*(K*L)) + K*2*(C/m)*L by unfold loss d;ring]
  change |trace Z - trace E| ≤ _ at first
  rw [abs_le] at first quad logErr ⊢
  constructor <;> linarith only [first,quad,logErr,scale,pos]

end QD.Finish
end
end PartBudget

-- Pad.lean
section PartPad
/-! Extending a compact matrix by zero away from active labels. -/
noncomputable section
namespace QD.Finish
open Finset Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ↪ κ) (A : Matrix ι ι ℝ)

def incl (e : ι ↪ κ) : Matrix κ ι ℝ := Matrix.of fun i j => if e j = i then 1 else 0

def pad (e : ι ↪ κ) (A : Matrix ι ι ℝ) : Matrix κ κ ℝ := incl e * A * (incl e)ᵀ

omit [DecidableEq ι] [Fintype κ] in
lemma pad_off {i j : κ} (h : i ∉ Set.range e ∨ j ∉ Set.range e) : pad e A i j = 0 := by
  rcases h with hi|hj
  · have z (k) : e k ≠ i := fun b => hi ⟨k,b⟩
    simp [pad,Matrix.mul_apply,incl,z]
  · have z (k) : e k ≠ j := fun b => hj ⟨k,b⟩
    simp [pad,Matrix.mul_apply,incl,z]

omit [DecidableEq ι] [Fintype κ] in
lemma pad_on (i j : ι) : pad e A (e i) (e j) = A i j := by
  classical
  simp [pad,Matrix.mul_apply,incl,e.injective.eq_iff]

omit [DecidableEq ι] [Fintype κ] in
lemma pad_sub (B : Matrix ι ι ℝ) : pad e (A-B) = pad e A - pad e B := by
  rw [pad,pad,pad,Matrix.mul_sub,Matrix.sub_mul]

lemma pad_det : (1 + pad e A).det = (1 + A).det := by
  have E : (incl e)ᵀ * incl e = 1 := by
    ext i j
    simp [Matrix.mul_apply,incl,Matrix.one_apply,e.injective.eq_iff,eq_comm]
  rw [pad,Matrix.det_one_add_mul_comm,← Matrix.mul_assoc,E,Matrix.one_mul]

omit [DecidableEq ι] in
lemma sum_image_eq (f : κ → ℝ) (off : ∀ i, i ∉ Set.range e → f i = 0) :
    ∑ i, f i = ∑ j, f (e j) := by
  rw [← sum_image e.injective.injOn]
  symm
  exact sum_subset (subset_univ _) fun i _ h => off _ (fun ⟨j,hj⟩ =>
    h (mem_image.mpr ⟨j,mem_univ _,hj⟩))

omit [DecidableEq ι] in
theorem pad_norms {d L : ℝ} (hd : 0 ≤ d)
    (row : ∀ i, ∑ j, |A i j| ≤ d) (total : ∑ i, ∑ j, |A i j| ≤ L) :
    (∀ i, ∑ j, |pad e A i j| ≤ d) ∧ (∑ i, ∑ j, |pad e A i j| ≤ L) ∧
      (pad e A).trace = A.trace := by
  have off (i) (hi : i ∉ Set.range e) : ∑ j, |pad e A i j| = 0 :=
    sum_eq_zero fun j _ => by rw [pad_off e A (Or.inl hi),abs_zero]
  have onAxis (i) : ∑ j, |pad e A (e i) j| = ∑ j, |A i j| := by
    rw [sum_image_eq e (fun j => |pad e A (e i) j|) (fun j h => by
      rw [pad_off e A (Or.inr h),abs_zero])]
    simp only [pad_on]
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases h : i ∈ Set.range e
    · obtain ⟨l,rfl⟩ := h
      rw [onAxis]
      exact row l
    · rwa [off _ h]
  · rw [sum_image_eq e _ off]
    simp only [onAxis]
    exact total
  · simp only [Matrix.trace, Matrix.diag_apply]
    rw [sum_image_eq e (fun i => pad e A i i) (fun i h => pad_off e A (Or.inl h))]
    simp only [pad_on]
end QD.Finish
end
end PartPad

-- Active.lean
section PartActive
/-! The compact shifted axis block on enumerated rows and columns is
exactly the restriction of the ambient shifted off-identity matrix. -/

noncomputable section
namespace QD.Queens.Frame
open Finset
variable {n : ℕ}

def indexAxes (f : Frame n) (r u : Fin f.m ↪ Fin n) : (Fin f.m ⊕ Fin f.m) ↪ Label n where
  toFun := Sum.elim (fun i => rowTag (r i)) (fun j => colTag (u j))
  inj' := by
    rintro (i|i) (j|j) <;> simp [rowTag,colTag]

def AA (f : Frame n) : Matrix (Label n) (Label n) ℝ := Matrix.of fun i j =>
  if f.g i ≠ 0 ∧ f.g j ≠ 0 then offMatrix (support f.T) f.P f.g f.m i j else 0

theorem axisIndex (f : Frame n) (r u : Fin f.m ↪ Fin n)
    (hr : univ.image r = f.R) (hu : univ.image u = f.U) (i : Label n) :
    f.g i ≠ 0 ↔ i ∈ Set.range (f.indexAxes r u) := by
  rw [ne_eq,f.off_axes,mem_compl,not_not,mem_union,rows,cols,←hr,←hu]
  constructor
  · rintro (h|h)
    · obtain ⟨_,hx,rfl⟩ := mem_image.mp h
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact ⟨.inl a,rfl⟩
    · obtain ⟨_,hx,rfl⟩ := mem_image.mp h
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact ⟨.inr a,rfl⟩
  · rintro ⟨(i|j),rfl⟩
    · exact Or.inl (mem_image_of_mem rowTag (mem_image_of_mem r (mem_univ i)))
    · exact Or.inr (mem_image_of_mem colTag (mem_image_of_mem u (mem_univ j)))

private theorem sameRows (f : Frame n) (i j : Fin n) :
    neighbour (support f.T) f.P (rowTag i) (rowTag j) = 0 := by
  apply sum_eq_zero
  intro b hb
  obtain ⟨hb,hi⟩ := mem_filter.mp hb
  obtain ⟨x,_,rfl⟩ := mem_image.mp hb
  simp [rowTag,labels] at hi
  subst i
  simp [rowTag,labels]

private theorem sameCols (f : Frame n) (i j : Fin n) :
    neighbour (support f.T) f.P (colTag i) (colTag j) = 0 := by
  apply sum_eq_zero
  intro b hb
  obtain ⟨hb,hi⟩ := mem_filter.mp hb
  obtain ⟨x,_,rfl⟩ := mem_image.mp hb
  simp [colTag,labels] at hi
  subst i
  simp [colTag,labels]

theorem actualAxes (f : Frame n) (r u : Fin f.m ↪ Fin n)
    (hr : univ.image r = f.R) (hu : univ.image u = f.U)
    (i j : Fin f.m ⊕ Fin f.m) :
    f.AA (f.indexAxes r u i) (f.indexAxes r u j) = Terminal.axisOff (f.entries r u) i j := by
  have pos (i : Fin f.m) : f.g (rowTag (r i)) = 1 := by
    simp [g,signed,rows,cols,rowTag,colTag,←hr]
  have neg (j : Fin f.m) : f.g (colTag (u j)) = -1 := by
    simp [g,signed,rows,cols,rowTag,colTag,←hu]
  have cross (i j : Fin f.m) :
      neighbour (support f.T) f.P (rowTag (r i)) (colTag (u j)) = f.entries r u i j := by
    change _ = matrix f.T f.P (rowTag (r i)) (colTag (u j))
    rw [matrixExpansion,neighbour,star,sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases h : rowTag (r i) ∈ b
    · simp [h,show colTag (u j) ≠ rowTag (r i) by simp [colTag,rowTag]]
    · simp [h]
  have active (i : Fin f.m ⊕ Fin f.m) : f.g (f.indexAxes r u i) ≠ 0 :=
    (f.axisIndex r u hr hu _).mpr ⟨i,rfl⟩
  rw [AA,Matrix.of_apply,if_pos ⟨active i,active j⟩,offMatrix]
  have left (i : Fin f.m) : f.indexAxes r u (.inl i) = rowTag (r i) := rfl
  have right (j : Fin f.m) : f.indexAxes r u (.inr j) = colTag (u j) := rfl
  rcases i with i|i <;> rcases j with j|j <;> simp only [left,right]
  · simp [Terminal.axisOff,sameRows,pos]
  · simp [Terminal.axisOff,cross,pos,neg,sub_eq_add_neg,neg_div]
  · rw [neighbour_symm,cross]
    simp [Terminal.axisOff,pos,neg,sub_eq_add_neg,neg_div]
  · simp [Terminal.axisOff,sameCols,neg]

end QD.Queens.Frame
end
end PartActive

-- PrivateDiag.lean
section PartPrivateDiag
/-! Private diagonal block in the original label space. The inactive axes
and all unused diagonal coordinates give zero rows of DD. -/

noncomputable section
namespace QD.Queens.Frame
open Finset
variable {n : ℕ} (f : Frame n)

def DD : Matrix (Label n) (Label n) ℝ := Matrix.of fun i j =>
  if f.g i = 0 ∧ f.g j = 0 then neighbour (support f.T) f.P i j else 0

variable {f} {C c δ k : ℝ}

theorem DD_nonneg (A : f.atLevel C c δ k) (i j : Label n) : 0 ≤ f.DD i j := by
  have P := (Margins.regular A).toParent
  rw [DD, Matrix.of_apply]
  split
  · exact sum_nonneg fun b hb => ite_nonneg (P.weights b (mem_filter.mp hb).1).1 le_rfl
  · exact le_rfl

theorem DD_symm (f : Frame n) (i j : Label n) : f.DD i j = f.DD j i := by
  simp only [DD,Matrix.of_apply,neighbour_symm _ _ i j,and_comm]

theorem offAxisStar (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    {i : Label n} (hi : f.g i = 0) : (star (support f.T) i).card ≤ 1 := by
  apply card_le_one.mpr
  intro b hb e he
  obtain ⟨hb,hib⟩ := mem_filter.mp hb
  obtain ⟨he,hie⟩ := mem_filter.mp he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp he
  obtain ⟨hr,hc⟩ := Margins.mask A x hx
  apply congrArg labels
  apply unique_diag clear hx hy
  rcases i with (i|i)|(i|i)
  · simp [labels] at hib
    subst i
    simp [g,signed,rows,cols,rowTag,colTag,hr] at hi
  · simp [labels] at hib
    subst i
    simp [g,signed,rows,cols,rowTag,colTag,hc] at hi
  · simp [labels] at hib hie
    exact Or.inl (hib.symm.trans hie)
  · simp [labels] at hib hie
    exact Or.inr (hib.symm.trans hie)

theorem offAxisSum (A : f.atLevel C c δ k) {b : Finset (Label n)}
    (hb : b ∈ support f.T) (v : ℝ) :
    ∑ i ∈ b, (if f.g i = 0 then v else 0) = 2*v := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  obtain ⟨hr,hc⟩ := Margins.mask A x hx
  simp [labels,g,signed,rows,cols,rowTag,colTag,hr,hc,two_mul]

/-- Summing a scalar test over a row amounts to evaluating it at
the one private cell, if present. -/
theorem DD_row_fun (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (F : ℝ → ℝ) (zero : F 0 = 0) (i : Label n) :
    (∑ j, F (f.DD i j)) =
      if f.g i = 0 then ∑ b ∈ star (support f.T) i, F (f.P b) else 0 := by
  by_cases hi : f.g i = 0
  · rw [if_pos hi]
    by_cases h : (star (support f.T) i).Nonempty
    · obtain ⟨b,hb⟩ := h
      have eq : star (support f.T) i = {b} :=
        eq_singleton_iff_unique_mem.mpr ⟨hb,fun _ hy => card_le_one.mp (offAxisStar A clear hi) _ hy _ hb⟩
      rw [eq,sum_singleton]
      have entry (j : Label n) : F (f.DD i j) =
          if j ∈ b.erase i then (if f.g j = 0 then F (f.P b) else 0) else 0 := by
        by_cases hj : f.g j = 0 <;> by_cases he : j ∈ b.erase i <;>
          simp [DD,neighbour,eq,hi,hj,he,zero,-mem_erase]
      simp_rw [entry]
      rw [sum_ite_mem,univ_inter]
      obtain ⟨hs,hib⟩ := mem_filter.mp hb
      have H := offAxisSum A hs (F (f.P b))
      rw [← add_sum_erase b _ hib, if_pos hi] at H
      linarith only [H]
    · have eq := not_nonempty_iff_eq_empty.mp h
      simp [DD,neighbour,eq,zero]
  · simp [DD,hi,zero]

theorem DD_sum_fun (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (F : ℝ → ℝ) (zero : F 0 = 0) :
    (∑ i, ∑ j, F (f.DD i j)) = 2 * ∑ b ∈ support f.T, F (f.P b) := by
  simp_rw [DD_row_fun A clear F zero]
  have term (i : Label n) : (if f.g i = 0 then ∑ b ∈ star (support f.T) i, F (f.P b) else 0) =
      ∑ b ∈ support f.T, if i ∈ b then (if f.g i = 0 then F (f.P b) else 0) else 0 := by
    by_cases h : f.g i = 0 <;> simp [h,star,sum_filter]
  simp_rw [term]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [sum_ite_mem,univ_inter,offAxisSum A hb]

theorem DD_row (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅) (i : Label n) :
    (∑ j, |f.DD i j|) ≤ C/f.m := by
  have P := (Margins.regular A).toParent
  have hC : 0 ≤ C := le_trans zero_le_one (Margins.caps A)
  have hc : 0 ≤ C/f.m := div_nonneg hC (Nat.cast_nonneg _)
  rw [DD_row_fun A clear abs abs_zero]
  split
  next hi =>
    have H := sum_le_card_nsmul (star (support f.T) i) (fun b => |f.P b|) (C/f.m) (by
      intro b hb
      have ha := P.weights b (mem_filter.mp hb).1
      rw [abs_of_nonneg ha.1]
      exact ha.2)
    rw [nsmul_eq_mul] at H
    exact H.trans (mul_le_of_le_one_left hc (by exact_mod_cast offAxisStar A clear hi))
  · exact hc

theorem DD_total (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅) :
    (∑ i, ∑ j, |f.DD i j|) = 2*(f.m:ℝ) := by
  have P := (Margins.regular A).toParent
  rw [DD_sum_fun A clear abs abs_zero]
  apply congrArg ((2:ℝ)*·)
  refine Eq.trans ?_ P.total
  exact sum_congr rfl fun b hb => abs_of_nonneg (P.weights b hb).1

theorem DD_trace (f : Frame n) : Matrix.trace f.DD = 0 := by
  simp [Matrix.trace,DD,neighbour]

theorem DD_trace_sq (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅) :
    Matrix.trace (f.DD*f.DD) = 2*sqMass (support f.T) f.P := by
  refine Eq.trans ?_ (DD_sum_fun A clear (fun x => x^2) (by norm_num))
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  rw [DD_symm f j i,sq]

theorem DD_log (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (hm : C/f.m ≤ 1/2) :
    (1+f.DD).det ≠ 0 ∧
      |Real.log (1+f.DD).det + sqMass (support f.T) f.P| ≤ 4*(f.m:ℝ)*(C/f.m)^2 := by
  have hC : 0 ≤ C := le_trans zero_le_one (Margins.caps A)
  obtain ⟨unit,est⟩ := logDetError f.DD (div_nonneg hC (Nat.cast_nonneg _)) hm
    (DD_row A clear) (DD_total A clear).le
  refine ⟨unit,?_⟩
  rw [DD_trace,sub_zero,DD_trace_sq A clear,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at est
  convert est using 1
  ring

end QD.Queens.Frame
end
end PartPrivateDiag

-- Cross.lean
section PartCross
/-! Axis–diagonal corner of the original shifted matrix. Only the column
bound uses private diagonals. The trace counts four pairs per cell. -/

noncomputable section
namespace QD.Queens.Frame
open Finset
variable {n : ℕ} (f : Frame n)

def X : Matrix (Label n) (Label n) ℝ := Matrix.of fun i j =>
  if f.g i ≠ 0 ∧ f.g j = 0 then neighbour (support f.T) f.P i j else 0

structure CrossBounds (C : ℝ) : Prop where
  nn : ∀ i j, 0 ≤ f.X i j
  cap : ∀ i j, f.X i j ≤ C/f.m
  row : ∀ i, ∑ j, f.X i j ≤ 2
  col : ∀ j, ∑ i, f.X i j ≤ 2*C/f.m
  total : ∑ i, ∑ j, f.X i j ≤ 4*(f.m:ℝ)
  tr : Matrix.trace (f.X * f.X.transpose) = 4*sqMass (support f.T) f.P

variable {f} {C c δ k : ℝ}

private lemma abs_signed (f : Frame n) (i : Label n) (hi : f.g i ≠ 0) : |f.g i| = 1 := by
  by_cases hr : i ∈ rows f.R
  · simp [g,signed,hr,disjoint_left.mp (axisDisjoint f.R f.U) hr]
  · have hc : i ∈ cols f.U := by
      by_contra hc
      simp [g,signed,hr,hc] at hi
    simp [g,signed,hr,hc]

private lemma cross_row_sum (A : f.atLevel C c δ k) (p : Finset (Label n) → ℝ)
    (i : Label n) :
    (∑ j, if f.g i ≠ 0 ∧ f.g j = 0 then neighbour (support f.T) p i j else 0) =
      2 * (|f.g i| * load (support f.T) p i) := by
  by_cases hi : f.g i = 0
  · simp [hi]
  have B := Margins.regular A
  have H (j : Label n) : (if f.g i ≠ 0 ∧ f.g j = 0 then neighbour (support f.T) p i j else 0) =
      neighbour (support f.T) p i j * (1-|f.g j|) := by
    by_cases hj : f.g j = 0
    · simp [hi,hj]
    · simp [hj,abs_signed f j hj]
  simp_rw [H]
  rw [neighbourEval,abs_signed f i hi,one_mul,load,mul_sum]
  apply sum_congr rfl
  intro b hb
  obtain ⟨hs,hi'⟩ := mem_filter.mp hb
  have h : ∑ j ∈ b, (1-|f.g j|) = 2 := by
    rw [sum_sub_distrib,sum_const,B.lin.1 _ hs,nsmul_eq_mul]
    have z : ∑ j ∈ b, |f.g j| = 2 := B.axesCount _ hs
    rw [z]
    norm_num
  rw [← add_sum_erase b _ hi',abs_signed f i hi,sub_self,zero_add] at h
  rw [h,mul_comm]

private lemma cross_total (A : f.atLevel C c δ k) (p : Finset (Label n) → ℝ) :
    (∑ i, ∑ j, if f.g i ≠ 0 ∧ f.g j = 0 then neighbour (support f.T) p i j else 0) =
      4 * (∑ b ∈ support f.T, p b) := by
  simp_rw [cross_row_sum A]
  rw [← mul_sum,dot_load,mul_sum,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have h : along (fun i => |f.g i|) b = 2 := (Margins.regular A).axesCount b hb
  rw [h]
  ring

private lemma cross_square (S : Board (Label n)) (p : Finset (Label n) → ℝ)
    (L : LinearBoard S) (i j : Label n) :
    neighbour S p i j * neighbour S p i j = neighbour S (fun b => (p b)^2) i j := by
  let U := (star S i).filter (fun b => j ∈ b.erase i)
  have size : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb e he
    have rb := mem_filter.mp hb
    have re := mem_filter.mp he
    have sb := mem_filter.mp rb.1
    have se := mem_filter.mp re.1
    have ub := mem_erase.mp rb.2
    have ue := mem_erase.mp re.2
    by_contra hne
    exact ub.1 (card_le_one.mp (L.2 b sb.1 e se.1 hne)
      j (mem_inter.mpr ⟨ub.2,ue.2⟩) i (mem_inter.mpr ⟨sb.2,se.2⟩))
  unfold neighbour
  rw [← sum_filter,← sum_filter]
  change (∑ b ∈ U, p b) * (∑ b ∈ U, p b) = ∑ b ∈ U, (p b)^2
  rcases eq_empty_or_nonempty U with hu|⟨b,hb⟩
  · simp [hu]
  · have eq : U = {b} := by
      ext e
      rw [mem_singleton]
      exact ⟨fun he => card_le_one.mp size e he b hb, fun he => he.symm ▸ hb⟩
    simp [eq,sq]

private lemma private_load (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (j : Label n) (hj : f.g j = 0) : load (support f.T) f.P j ≤ C/f.m := by
  have B := Margins.regular A
  have hs : ((star (support f.T) j).card : ℝ) ≤ 1 := by exact_mod_cast offAxisStar A clear hj
  have h := sum_le_card_nsmul (star (support f.T) j) f.P (C/f.m)
    (fun b hb => (B.weights b (mem_filter.mp hb).1).2)
  rw [nsmul_eq_mul] at h
  have hn : 0 ≤ C/f.m := div_nonneg (by linarith only [B.cap]) (Nat.cast_nonneg _)
  exact h.trans ((mul_le_mul_of_nonneg_right hs hn).trans_eq (one_mul _))

theorem crossBounds (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅) : f.CrossBounds C := by
  have B := Margins.regular A
  have hC : 0 ≤ C/f.m := div_nonneg (by linarith only [B.cap]) (Nat.cast_nonneg _)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i j
    simp only [X,Matrix.of_apply]
    split
    · exact (neighbourCap B.toParent hC i j).1
    · exact le_rfl
  · intro i j
    simp only [X,Matrix.of_apply]
    split
    · exact (neighbourCap B.toParent hC i j).2
    · exact hC
  · intro i
    simp only [X,Matrix.of_apply]
    rw [cross_row_sum A]
    have hh : |f.g i| * load (support f.T) f.P i ≤ 1 :=
      mul_le_one₀ (B.axesBound _) (B.toParent.load_bounds _).1 (B.toParent.load_bounds _).2
    linarith only [hh]
  · intro j
    by_cases hj : f.g j = 0
    · have h (i : Label n) : f.X i j = neighbour (support f.T) f.P j i * |f.g i| := by
        rw [neighbour_symm _ _ j i]
        by_cases hi : f.g i = 0
        · simp [X,hi]
        · simp [X,hi,hj,abs_signed f i hi]
      simp_rw [h]
      rw [neighbourEval]
      have hsum : (∑ b ∈ star (support f.T) j, f.P b * ∑ i ∈ b.erase j, |f.g i|) =
          2 * load (support f.T) f.P j := by
        rw [load,mul_sum]
        refine sum_congr rfl fun b hb => ?_
        obtain ⟨hs,hj'⟩ := mem_filter.mp hb
        have z : ∑ i ∈ b, |f.g i| = 2 := B.axesCount _ hs
        rw [← add_sum_erase b _ hj',hj,abs_zero,zero_add] at z
        rw [z,mul_comm]
      rw [hsum,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (private_load A clear j hj) (by norm_num)
    · simp [X,hj]
      rw [mul_div_assoc]
      exact mul_nonneg (by norm_num) hC
  · simp only [X,Matrix.of_apply]
    rw [cross_total A, B.total]
    exact le_rfl
  · rw [Matrix.trace]
    simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
    refine Eq.trans ?_ (cross_total A (fun b => (f.P b)^2))
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [X,Matrix.of_apply]
    split
    · exact cross_square _ _ B.lin i j
    · exact zero_mul _

end QD.Queens.Frame
end
end PartCross

-- AxisDet.lean
section PartAxisDet
/-! The gauge factor is exactly two. This determinant identity only
requires the row and column sums and a positive order. -/

noncomputable section
namespace Terminal
open Matrix Finset Real
variable {m : ℕ}

theorem axisDet (U : MatrixW m) (hm : 0 < (m:ℝ))
    (row : ∀ i, ∑ j, U i j = 1) (col : ∀ j, ∑ i, U i j = 1) :
    (1 + axisOff U).det = 2 * (1 - (centered U).transpose * centered U).det := by
  let v : Fin m ⊕ Fin m → ℝ := fun _ => 1
  let w : Fin m ⊕ Fin m → ℝ := fun _ => 1/(2*(m:ℝ))
  let D := fromBlocks 1 (centered U) (centered U).transpose 1
  have gv : D * replicateCol Unit v = replicateCol Unit v := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    cases i <;> simp [D,centered,replicateCol,v,Matrix.one_apply,sum_sub_distrib,
      row,col,hm.ne',nsmul_eq_mul]
  have base : D + replicateCol Unit v * replicateRow Unit w = 1 + axisOff U := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> simp [D,centered,axisOff,Matrix.one_apply,Matrix.mul_apply,
      replicateCol,replicateRow,v,w] <;> ring
  have factor : 1 + axisOff U = D * (1 + replicateCol Unit v * replicateRow Unit w) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, gv, base]
  have rank : (1 + replicateCol Unit v * replicateRow Unit w).det = 2 := by
    rw [det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct,v,w,nsmul_eq_mul,Fintype.card_sum]
    field_simp
    ring
  rw [factor,det_mul,rank,show D.det = _ from
    det_fromBlocks_one₁₁ (centered U) (centered U).transpose 1,mul_comm]

end Terminal
end
end PartAxisDet

-- Shear.lean
section PartShear
/-! Exact triangular factorization. The error E uses only first-degree
and quadratic products. There is no inverse of a diagonal block. -/
noncomputable section
namespace QD.Queens.Frame
open Finset Matrix Finish Terminal
variable {n : ℕ} (f : Frame n)
def fullMat := shiftedMat (support f.T) f.P f.s f.g f.m

lemma split_full (V : f.valid) :
    f.fullMat = 1 + f.AA + f.X + f.Xᵀ + f.DD := by
  obtain ⟨_,_,_,_,A⟩ := V
  ext i j
  have h : f.fullMat i j = (1 : Matrix (Label n) (Label n) ℝ) i j + offMatrix (support f.T) f.P f.g f.m i j := shiftedMat_entry (Margins.regular A).toParent i j
  rw [h]
  simp only [Matrix.add_apply,AA,DD,X,Matrix.transpose_apply,of_apply,offMatrix]
  by_cases hi : f.g i = 0 <;> by_cases hj : f.g j = 0 <;>
    simp [hi,hj,neighbour_symm _ _ j i]

lemma shear_det : (1 + f.X).det = 1 := by
  let D := diagonal (fun i => if f.g i = 0 then (0:ℝ) else 1)
  have dx : D*f.X = f.X := by
    ext i j
    by_cases h : f.g i = 0 <;> simp [D,diagonal_mul,X,h]
  have xd : f.X*D = 0 := by
    ext i j
    by_cases h : f.g j = 0 <;> simp [D,mul_diagonal,X,h]
  rw [← dx,det_one_add_mul_comm,xd,add_zero,det_one]

theorem pad_original (r u : Fin f.m ↪ Fin n)
    (hr : univ.image r = f.R) (hu : univ.image u = f.U) :
    pad (f.indexAxes r u) (axisOff (f.entries r u)) = f.AA := by
  ext i j
  by_cases a : f.g i ≠ 0 ∧ f.g j ≠ 0
  · obtain ⟨a,rfl⟩ := (f.axisIndex r u hr hu i).mp a.1
    obtain ⟨b,rfl⟩ := (f.axisIndex r u hr hu j).mp a.2
    rw [pad_on,f.actualAxes r u hr hu]
  · have h := a
    rw [f.axisIndex r u hr hu,f.axisIndex r u hr hu,not_and_or] at h
    rw [pad_off _ _ h,AA,of_apply,if_neg a]

def deltaAxes (r u : Fin f.m ↪ Fin n) (U : MatrixW f.m) :=
  pad (f.indexAxes r u) (axisOff U - axisOff (f.entries r u))
def repair (r u : Fin f.m ↪ Fin n) (U : MatrixW f.m) :=
  f.deltaAxes r u U + f.X * f.Xᵀ + f.X * f.DD

theorem shear (V : f.valid) (r u : Fin f.m ↪ Fin n)
    (hr : univ.image r = f.R) (hu : univ.image u = f.U) (U : MatrixW f.m) :
    f.fullMat + f.repair r u U =
      (1 + f.X) * (1 + pad (f.indexAxes r u) (axisOff U)) * (1 + f.Xᵀ) * (1 + f.DD) := by
  let A := pad (f.indexAxes r u) (axisOff U)
  have h (i) (hi : f.g i = 0) : i ∉ Set.range (f.indexAxes r u) :=
    fun H => (f.axisIndex r u hr hu i).mpr H hi
  have xa : f.X * A = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : f.g k = 0
    · exact mul_eq_zero_of_right _ (pad_off _ _ (Or.inl (h k hk)))
    · simp [X,hk]
  have ax : A * f.Xᵀ = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : f.g k = 0
    · exact mul_eq_zero_of_left (pad_off _ _ (Or.inr (h k hk))) _
    · simp [X,hk]
  have ad : A * f.DD = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : f.g k = 0
    · exact mul_eq_zero_of_left (pad_off _ _ (Or.inr (h k hk))) _
    · simp [DD,hk]
  have xd : f.Xᵀ * f.DD = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : f.g k = 0 <;> simp [DD,X,hk]
  have inner : (1 + f.X) * (1 + A) * (1 + f.Xᵀ) * (1+f.DD) =
      (1+f.X)*(1+A+f.Xᵀ+f.DD) := by
    rw [Matrix.mul_assoc (1+f.X), Matrix.mul_assoc (1+f.X)]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, ax, ad, xd,
      add_zero]
  rw [inner,repair,deltaAxes,pad_sub,pad_original f r u hr hu,split_full f V]
  change 1 + f.AA + f.X + f.Xᵀ + f.DD + (A - f.AA + f.X * f.Xᵀ + f.X * f.DD) = _
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_add,Matrix.mul_add,xa]
  noncomm_ring

theorem shear_product (V : f.valid) (r u : Fin f.m ↪ Fin n)
    (hr : univ.image r = f.R) (hu : univ.image u = f.U) (U : MatrixW f.m) :
    (f.fullMat + f.repair r u U).det = (1 + axisOff U).det * (1 + f.DD).det := by
  have tr : (1 + f.Xᵀ).det = 1 := by
    simpa only [transpose_add, transpose_one, det_transpose] using
      (det_transpose (1 + f.X)).trans f.shear_det
  rw [shear f V r u hr hu,det_mul,det_mul,det_mul,pad_det,f.shear_det,tr,one_mul,mul_one]
end QD.Queens.Frame
end
end PartShear

-- Adjust.lean
section PartAdjust
/-! Entrywise relative errors give absolute row bounds on both axis
blocks. The perturbation is purely off-diagonal. -/

noncomputable section
namespace Terminal
open Matrix Finset Real
variable {m : ℕ}

theorem adjust (P U : MatrixW m) (d : ℝ) (hd : 0 ≤ d) (N : Near P U d)
    (row : ∀ i, ∑ j, P i j = 1) (col : ∀ j, ∑ i, P i j = 1) :
    (∀ i, ∑ j, |(axisOff U - axisOff P) i j| ≤ d) ∧
    (∑ i, ∑ j, |(axisOff U - axisOff P) i j| ≤ 2*m*d) ∧
    (axisOff U - axisOff P).trace = 0 := by
  have E (i j) : |U i j - P i j| ≤ d*P i j := by
    obtain ⟨hl,hu⟩ := N.bounds i j
    have hp : 0 ≤ P i j :=
      nonneg_of_mul_nonneg_right ((N.nn i j).trans hu) (by linarith only [hd] : 0 < 1+d)
    have hdP := mul_nonneg hd hp
    rw [abs_le]
    constructor <;> linarith only [hl,hu,hdP]
  have R (i) : ∑ j, |(axisOff U - axisOff P) i j| ≤ d := by
    rcases i with i|i
    · simp [Fintype.sum_sum_type,axisOff]
      exact (sum_le_sum (s:=univ) (fun j _ => E i j)).trans_eq (by rw [← mul_sum,row,mul_one])
    · simp [Fintype.sum_sum_type,axisOff]
      exact (sum_le_sum (s:=univ) (fun j _ => E j i)).trans_eq (by rw [← mul_sum,col,mul_one])
  refine ⟨R,?_,?_⟩
  · have H := sum_le_card_nsmul univ (fun i => ∑ j, |(axisOff U - axisOff P) i j|) d
        (fun i _ => R i)
    simp only [card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add] at H
    linarith only [H]
  · unfold Matrix.trace
    apply sum_eq_zero
    rintro (i|i) _ <;> simp [axisOff]

end Terminal

namespace QD.Queens.Frame
open Finset
variable {n : ℕ} {f : Frame n}

theorem gridSums (A : f.valid) (r u : Fin f.m ↪ Fin n)
    (hr : univ.image r = f.R) (hu : univ.image u = f.U) :
    (∀ i, ∑ j, f.entries r u i j = 1) ∧ (∀ j, ∑ i, f.entries r u i j = 1) := by
  obtain ⟨_,_,_,_,a⟩ := A
  unfold atLevel at a
  have K := core a.mask f.P
  obtain ⟨_,row,col⟩ := axisMass _ _ _ _ _ _ _ _ _ a.regular.toParent K (fun _ => rfl)
  constructor
  · intro i
    have mem : r i ∈ f.R := hr ▸ mem_image_of_mem r (mem_univ i)
    have h := row (rowTag (r i)) (mem_image_of_mem _ mem)
    have inj : Function.Injective (colTag (n:=n)) := by intro x y he; simpa [colTag] using he
    rw [cols,←hu,sum_image inj.injOn,sum_image u.injective.injOn] at h
    exact h
  · intro j
    have mem : u j ∈ f.U := hu ▸ mem_image_of_mem u (mem_univ j)
    have h := col (colTag (u j)) (mem_image_of_mem _ mem)
    have inj : Function.Injective (rowTag (n:=n)) := by intro x y he; simpa [rowTag] using he
    rw [rows,←hr,sum_image inj.injOn,sum_image r.injective.injOn] at h
    exact h

end QD.Queens.Frame
end
end PartAdjust

-- Repair.lean
section PartRepair
/-! Explicit bounds on the correction. Each small row contains a part
from changing the active fit, two cross terms and no inactive mass. -/
noncomputable section
namespace QD.Finish
open Finset Matrix
variable {ι : Type} [Fintype ι]

theorem rows_left (H P : Matrix ι ι ℝ) (i : ι) {b : ℝ} (p : ∀ i, ∑ j, |P i j| ≤ b) :
    ∑ j, |(H*P) i j| ≤ (∑ j, |H i j|)*b := by
  refine (productRow H P i).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (p k) (abs_nonneg _)

lemma combine (A B D : Matrix ι ι ℝ) (i : ι) :
    ∑ j, |(A+B+D) i j| ≤ (∑ j, |A i j|) + (∑ j, |B i j|) + ∑ j, |D i j| := by
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simp only [Matrix.add_apply]
  exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)

end QD.Finish

namespace QD.Queens.Frame
open Finset Matrix Finish Terminal
variable {n : ℕ} {f : Frame n} {C c δ k : ℝ}

def rowCost (C c k : ℝ) := allowanceCoeff C c k + 6*C
def totalCost (C c k : ℝ) := 2*allowanceCoeff C c k + 12*C

theorem repair_bounds (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (r u : Fin f.m ↪ Fin n) (hr : univ.image r = f.R) (hu : univ.image u = f.U)
    (U : MatrixW f.m) (N : Near (f.entries r u) U (allowanceCoeff C c k/f.m)) :
    (∀ i, ∑ j, |f.repair r u U i j| ≤ rowCost C c k/f.m) ∧
    (∑ i, ∑ j, |f.repair r u U i j| ≤ totalCost C c k) ∧
    (f.repair r u U).trace = 4*sqMass (support f.T) f.P := by
  have B := Margins.regular A
  have hm : 0 < (f.m:ℝ) := lt_trans zero_lt_one B.size
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one B.cap
  have d0 : 0 ≤ allowanceCoeff C c k/f.m := by
    have := Margins.overlap A
    unfold allowanceCoeff
    positivity
  obtain ⟨row,col⟩ := gridSums (f:=f) ⟨_,_,_,_,A⟩ r u hr hu
  obtain ⟨ar,atot,atrc⟩ := adjust _ _ _ d0 N row col
  obtain ⟨yr,ytot,ytr⟩ := pad_norms (f.indexAxes r u) _ d0 ar atot
  rw [atrc] at ytr
  have Xb := crossBounds A clear
  have tr (i) : ∑ j, |f.Xᵀ i j| ≤ 2*C/f.m := by
    simp only [transpose_apply,abs_of_nonneg (Xb.nn _ _)]
    exact Xb.col i
  have bound (i) : ∑ j, |f.repair r u U i j| ≤
      (∑ j, |f.deltaAxes r u U i j|) + (∑ j, f.X i j)*(3*C/f.m) := by
    refine (QD.Finish.combine _ _ _ _).trans ?_
    have a := rows_left f.X f.Xᵀ i tr
    have b := rows_left f.X f.DD i (DD_row A clear)
    simp only [abs_of_nonneg (Xb.nn i _)] at a b
    rw [show 3*C/(f.m:ℝ) = 2*C/f.m + C/f.m by ring,mul_add,← add_assoc]
    exact add_le_add (add_le_add le_rfl a) b
  refine ⟨fun i => (bound i).trans ?_,(sum_le_sum (s:=univ) (fun i _ => bound i)).trans ?_,?_⟩
  · exact (add_le_add (yr i)
      (mul_le_mul_of_nonneg_right (Xb.row i) (by positivity : 0 ≤ 3*C/f.m))).trans_eq
      (by unfold rowCost; ring)
  · rw [sum_add_distrib, ← sum_mul]
    exact (add_le_add ytot
      (mul_le_mul_of_nonneg_right Xb.total (by positivity : 0 ≤ 3*C/f.m))).trans_eq
      (by unfold totalCost; field_simp; ring)
  · have z : trace (f.X * f.DD) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rw [diag_apply,Matrix.mul_apply]
      refine sum_eq_zero fun j _ => ?_
      by_cases h : f.g i = 0 <;> simp [X,DD,h]
    rw [repair,trace_add,trace_add,Xb.tr,z,deltaAxes,ytr,zero_add,add_zero]
end QD.Queens.Frame
end
end PartRepair

-- GramGap.lean
section PartGramGap
/-! Quadratic-form spectral bound for the centered terminal matrix. -/

noncomputable section
namespace Terminal
open Finset
variable {m : ℕ} {U : MatrixW m} {H q : ℝ}

theorem Dense.gramContraction (D : Dense U H q) (hm : 0 < (m:ℝ))
    (x : Fin m → ℝ) (zero : ∑ i, x i = 0) :
    (∑ j, (∑ i, U i j * x i)^2) ≤ (1-q) * ∑ i, (x i)^2 := by
  let K (i l : Fin m) := gramRows U i l - q/m
  have row (i) : ∑ l, K i l = 1-q := by
    have H₁ : ∑ l, gramRows U i l = 1 := by
      unfold gramRows
      rw [sum_comm]
      simp only [← mul_sum,D.col,mul_one,D.row]
    simp [K,sum_sub_distrib,H₁,nsmul_eq_mul]
    field_simp
  have sym (i l : Fin m) : K i l = K l i := by
    simp [K,gramRows,mul_comm]
  have spread (j : Fin m) :
      (∑ i, U i j * x i)^2 = ∑ i, ∑ l, (U i j*U l j) * (x i*x l) := by
    rw [sq,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  calc
    _ = ∑ i, ∑ l, K i l * (x i*x l) := by
      simp_rw [spread]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      simp only [K,sub_mul,sum_sub_distrib,← sum_mul,← mul_sum,zero,mul_zero,sub_zero,gramRows]
    _ ≤ ∑ i, ∑ l, (K i l * x i^2 + K l i * x l^2)/2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
      have hk : 0 ≤ K i l := sub_nonneg.mpr (D.mix i l)
      rw [sym l i]
      linarith only [mul_nonneg hk (sq_nonneg (x i - x l))]
    _ = (1-q) * ∑ i, (x i)^2 := by
      simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,row]
      rw [sum_comm (f := fun i l => K l i * x l ^ 2)]
      simp only [← sum_mul,row,← mul_sum]
      ring

theorem Dense.contraction (D : Dense U H q) (hm : 0 < (m:ℝ)) (x : Fin m → ℝ) :
    (∑ i, (∑ j, centered U i j * x j)^2) ≤ (1-q) * ∑ j, x j^2 := by
  let y (i) := ∑ j, centered U i j * x j
  have zero : ∑ i, y i = 0 := by
    unfold y
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [← sum_mul]
    simp [centered,sum_sub_distrib,D.col,nsmul_eq_mul,hm.ne']
  have eq : ∑ j, (∑ i, U i j * y i) * x j = ∑ i, y i^2 := by
    have sub (j) : ∑ i, U i j * y i = ∑ i, y i * centered U i j := by
      simp only [centered,Matrix.of_apply,mul_sub,sum_sub_distrib,← sum_mul,zero,
        zero_mul,sub_zero]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    simp_rw [sub,sum_mul,mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← mul_sum,sq]
  have hn : 0 ≤ ∑ j, x j^2 := sum_nonneg fun _ _ => sq_nonneg _
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun j => ∑ i, U i j * y i) x
  rw [eq] at cs
  have comp := cs.trans (mul_le_mul_of_nonneg_right (D.gramContraction hm y zero) hn)
  change ∑ i, y i^2 ≤ _
  rcases le_or_gt (∑ i, y i^2) 0 with hz|hz
  · have hs : q ≤ 1 := by
      have hh : 0 < m := by exact_mod_cast hm
      let i : Fin m := ⟨0,hh⟩
      have mix := sum_le_sum (s:=univ) (fun l _ => D.mix i l)
      have norm : ∑ l, gramRows U i l = 1 := by
        unfold gramRows
        rw [sum_comm]
        simp only [← mul_sum,D.col,mul_one,D.row]
      rw [norm] at mix
      simpa [nsmul_eq_mul,show (m:ℝ)*(q/m) = q by field_simp] using mix
    exact hz.trans (mul_nonneg (sub_nonneg.mpr hs) hn)
  · apply le_of_mul_le_mul_left _ hz
    linarith only [comp]

end Terminal
end
end PartGramGap

-- GammaPos.lean
section PartGammaPos
/-! The sign of the shifted determinant, by the straight segment from
the identity. The spectral gap excludes a zero all along the segment. -/
namespace QD
open Matrix Polynomial Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem det_line_cont (Y : Matrix ι ι ℝ) :
    Continuous (fun t : ℝ => det (1+t • Y)) := by
  let p := det (1 + (X : ℝ[X]) • Y.map Polynomial.C)
  have he (x : ℝ) : p.eval x = det (1 + x • Y) := by
    simp [p, eval_det, ← Matrix.smul_eq_mul_diagonal]
  apply continuous_iff_continuousAt.mpr
  intro t
  simpa only [he] using (p.hasDerivAt t).continuousAt

theorem det_pos_of_gap (M : Matrix ι ι ℝ) {γ : ℝ} (hγ : 0 < γ)
    (gap : ∀ x : ι → ℝ, γ * (∑ i, (x i)^2) ≤ ∑ i, x i * (M *ᵥ x) i) :
    0 < M.det := by
  let f := fun t : ℝ => det (1 + t • (M - 1))
  have hf : Continuous f := det_line_cont (M-1)
  have hf₀ : f 0 = 1 := by simp [f]
  have hf₁ : f 1 = M.det := by simp [f]
  by_contra! h
  have hz : (0:ℝ) ∈ Set.Icc (f 1) (f 0) := by rw [hf₀,hf₁]; exact ⟨h,zero_le_one⟩
  obtain ⟨t,⟨ht₀,ht₁⟩,ht⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn hz
  have hu : IsUnit (1 + t • (M - 1)) := by
    apply mulVec_injective_iff_isUnit.mp
    intro x y he
    let z := x-y
    have H : (1 + t • (M - 1)) *ᵥ z = 0 := by
      unfold z
      rw [mulVec_sub,he,sub_self]
    have hid : (1-t) * (∑ i, (z i)^2) + t * (∑ i, z i * (M *ᵥ z) i) = 0 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_eq_zero fun i _ => ?_
      have hi := congrFun H i
      rw [add_mulVec, one_mulVec, smul_mulVec, sub_mulVec, one_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply] at hi
      linarith only [congrArg (fun y : ℝ => y * z i) hi]
    have hp : 0 < 1 - t + t*γ := by
      rcases ht₀.eq_or_lt with h₀ | h₀
      · rw [← h₀]; norm_num
      · linarith only [ht₁, mul_pos h₀ hγ]
    have hq : ∑ i, (z i)^2 ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ hp
      linarith only [hid,mul_le_mul_of_nonneg_left (gap z) ht₀]
    funext i
    have hi := single_le_sum (f:=fun i => (z i)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have h₀ : z i = 0 := by nlinarith only [hi,hq]
    exact sub_eq_zero.mp h₀
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero ht

theorem Regular.gamma_pos {S : Board ι} {p : Finset ι → ℝ} {s g : ι → ℝ}
    {m C γ : ℝ} (A : Regular S p s g m C γ) : 0 < gammaDet S p s g m := by
  change 0 < (shiftedMat S p s g m).det
  apply det_pos_of_gap _ A.margin
  intro x
  rw [shiftedMat_mulVec]
  exact A.gap x
end QD
end PartGammaPos

-- PrivateT.lean
section PartPrivateT
/-! The two private slacks contribute a finite correction to log T.
The sums are over the actual surviving cells and original label universe.
The bound uses the maximum cell weight, independently of unused labels. -/

noncomputable section
namespace QD.Queens.Frame
open Finset Real
variable {n : ℕ} {f : Frame n} {C c δ k : ℝ}

theorem gridSquares (A : f.atLevel C c δ k)
    (r u : Fin f.m ↪ Fin n) (hr : univ.image r = f.R) (hu : univ.image u = f.U) :
    Terminal.squares (f.entries r u) = sqMass (support f.T) f.P := by
  let G (x : Square n) := (if x ∈ f.T then f.P (labels x) else 0)^2
  have sub : f.T ⊆ f.R ×ˢ f.U := fun x hx => mem_product.mpr (Margins.mask A x hx)
  have ext : ∑ x ∈ f.T, (f.P (labels x))^2 = ∑ x ∈ f.R ×ˢ f.U, G x := by
    refine sum_subset_zero_on_sdiff sub ?_ ?_
    · intro x hx
      simp [G,(mem_sdiff.mp hx).2]
    · intro x hx
      simp [G,hx]
  rw [sqMass,support,sum_image labelsInjective.injOn,ext,sum_product,←hr,←hu,
    sum_image r.injective.injOn]
  simp only [sum_image u.injective.injOn]
  rfl

private theorem slackCharge (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (i : Label n) (hi : i ∈ (rows f.R ∪ cols f.U)ᶜ) :
    f.z i = ∑ x ∈ f.T, if i ∈ labels x then log (1-f.P (labels x)) else 0 := by
  by_cases live : ∃ x ∈ f.T, i ∈ labels x
  · obtain ⟨x,hx,h⟩ := live
    rw [sum_eq_single_of_mem x hx]
    · rw [if_pos h]
      rcases i with (a|a)|d
      · have : a = x.1 := by simpa [labels] using h
        subst a
        exact False.elim ((mem_compl.mp hi)
          (mem_union_left _ (mem_image_of_mem rowTag (Margins.mask A x hx).1)))
      · have : a = x.2 := by simpa [labels] using h
        subst a
        exact False.elim ((mem_compl.mp hi)
          (mem_union_right _ (mem_image_of_mem colTag (Margins.mask A x hx).2)))
      · rw [← private_slack (f:=f) ⟨_,_,_,_,A⟩ clear x hx d h,log_exp]
    · intro y hy ne
      refine if_neg fun g => ne (unique_diag clear hy hx ?_)
      rcases i with (a|a)|(d|d)
      · have e : a = x.1 := by simpa [labels] using h
        subst a
        exact False.elim ((mem_compl.mp hi)
          (mem_union_left _ (mem_image_of_mem rowTag (Margins.mask A x hx).1)))
      · have e : a = x.2 := by simpa [labels] using h
        subst a
        exact False.elim ((mem_compl.mp hi)
          (mem_union_right _ (mem_image_of_mem colTag (Margins.mask A x hx).2)))
      · simp [labels] at g h
        exact Or.inl (g.symm.trans h)
      · simp [labels] at g h
        exact Or.inr (g.symm.trans h)
  · have dead (x : Square n) (hx : x ∈ f.T) : i ∉ labels x :=
      fun h => live ⟨x,hx,h⟩
    have none : star (support f.T) i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro b hb
      obtain ⟨hb,hi'⟩ := mem_filter.mp hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      exact dead x hx hi'
    have hz := Margins.bal A i
    rw [load,none,sum_empty,(Margins.diag A i hi).2] at hz
    rw [sum_eq_zero (fun x hx => if_neg (dead x hx))]
    simpa using hz

theorem privateLogs (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (r u : Fin f.m ↪ Fin n) (hr : univ.image r = f.R) (hu : univ.image u = f.U) :
    (∑ i, f.z i) = f.axes r u + 2 * ∑ x ∈ f.T, log (1 - f.P (labels x)) := by
  rw [← sum_add_sum_compl (rows f.R ∪ cols f.U) f.z]
  congr 1
  · have ri : Function.Injective (rowTag (n:=n)) := by
      intro i j h
      simpa [rowTag] using h
    have ui : Function.Injective (colTag (n:=n)) := by
      intro i j h
      simpa [colTag] using h
    rw [sum_union (axisDisjoint _ _), rows, cols, ←hr, ←hu, sum_image ri.injOn,
      sum_image ui.injOn,sum_image r.injective.injOn,sum_image u.injective.injOn]
    rfl
  · rw [sum_congr rfl (slackCharge A clear),sum_comm,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have he : (rows f.R ∪ cols f.U)ᶜ ∩ labels x =
        {Sum.inr (.inl (diff x)), Sum.inr (.inr (plus x))} := by
      obtain ⟨a,b⟩ := Margins.mask A x hx
      ext l
      rcases l with (l|l)|(l|l) <;> simp [labels,rows,cols,rowTag,colTag,a,b]
    rw [sum_ite_mem _ _ (fun _ => log (1-f.P (labels x))), he]
    simp [two_mul]

private theorem scalarFit {p h : ℝ} (hp : 0 ≤ p) (hu : p ≤ h) (hh : h ≤ 1/2) :
    -2 * p - 2*log (1-p) ≤ p^2 + 4*p*h^2 := by
  have hl : 0 < 1-p := by linarith
  have h₀ : p ≤ -log (1-p) := by linarith only [log_le_sub_one_of_pos hl]
  have h₁ := sum_le_exp_of_nonneg (hp.trans h₀) 3
  rw [exp_neg, exp_log hl] at h₁
  norm_num [Finset.sum_range_succ, Nat.factorial] at h₁
  have h₂ : (1-p)⁻¹ ≤ 1+p+p^2+2*p^3 := by
    rw [inv_le_iff_one_le_mul₀ hl]
    linarith only [mul_nonneg (show 0 ≤ 1-2*p by linarith) (pow_nonneg hp 3)]
  have h₃ : p^2 ≤ (-log (1-p))^2 := pow_le_pow_left₀ hp h₀ 2
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hu 2) hp]

theorem privateT (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (hm : C/f.m ≤ 1/2) (r u : Fin f.m ↪ Fin n)
    (hr : univ.image r = f.R) (hu : univ.image u = f.U) :
    logT f.m f.z + f.axes r u ≤
      log ((f.m.factorial:ℝ)/(f.m:ℝ)^f.m) + sqMass (support f.T) f.P +
      4*(f.m:ℝ)*(C/f.m)^2 := by
  have sumP : ∑ x ∈ f.T, f.P (labels x) = f.m := by
    have e := (Margins.regular A).toParent.total
    rw [support,sum_image labelsInjective.injOn] at e
    exact e
  have localFit (x : Square n) (hx : x ∈ f.T) :=
    scalarFit (h:=C/f.m) (show 0 ≤ f.P (labels x) by rw [Margins.logs A x hx]; exact (exp_pos _).le)
      (Margins.weights A x hx).2 hm
  have bound := sum_le_sum localFit
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,←sum_mul,←mul_sum,sumP] at bound
  rw [logT,privateLogs A clear r u hr hu,sqMass,support,sum_image labelsInjective.injOn]
  linarith only [bound]

end QD.Queens.Frame
end
end PartPrivateT

-- GammaFinish.lean
section PartGammaFinish
/-! The terminal determinant comparison and an upper bound on the
predictor, uniform over the original board and the corrected matrix. -/
noncomputable section
namespace Terminal
open Matrix Finset Real
variable {m : ℕ} {U : MatrixW m} {H q : ℝ}

def gramDet (U : MatrixW m) := (1 - (centered U)ᵀ * centered U).det

theorem Dense.positive (D : Dense U H q) (hm : 0 < (m:ℝ)) (hq : 0 < q) :
    0 < gramDet U := by
  apply QD.det_pos_of_gap _ hq
  intro x
  let B := centered U
  have eq : ∑ i, x i * ((1-Bᵀ*B) *ᵥ x) i =
      (∑ i, (x i)^2) - ∑ i, ((B *ᵥ x) i)^2 := by
    rw [sub_mulVec,one_mulVec,←mulVec_mulVec]
    simp only [Pi.sub_apply,mul_sub,sum_sub_distrib]
    congr 1
    · simp [sq]
    · change x ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ x)) = _
      rw [dotProduct_mulVec,vecMul_transpose]
      simp only [dotProduct,sq]
  rw [eq]
  have h : (∑ i, ((B *ᵥ x) i)^2) ≤ (1-q) * ∑ j, (x j)^2 := D.contraction hm x
  linarith only [h]
end Terminal

namespace QD.Queens.Frame
open Matrix Finset Terminal Real Finish
variable {n : ℕ} {f : Frame n} {C c δ k : ℝ}

def cutoffDet (C c δ k : ℝ) :=
  max (2*C) (max (2*allowanceCoeff C c k) (2*boardK C c δ k*rowCost C c k))
def detCost (C c δ k : ℝ) :=
  loss C (boardK C c δ k) (rowCost C c k) (totalCost C c k) + 4*C^2
def fitCost (C c δ k : ℝ) := 4*C^2 + detCost C c δ k/2

theorem terminalGamma (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (r u : Fin f.m ↪ Fin n) (hr : univ.image r = f.R) (hu : univ.image u = f.U)
    (U : MatrixW f.m) (N : Near (f.entries r u) U (allowanceCoeff C c k/f.m))
    (large : cutoffDet C c δ k ≤ f.m) :
    |log (gammaDet (support f.T) f.P f.s f.g f.m) -
      (log 2 + log (gramDet U) - 5*sqMass (support f.T) f.P)| ≤ detCost C c δ k/f.m := by
  obtain ⟨h1,h2⟩ := max_le_iff.mp large
  obtain ⟨h2,h3⟩ := max_le_iff.mp h2
  have B := Margins.regular A
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one B.cap
  have hk := Margins.overlap A
  have hm : 0 < (f.m:ℝ) := lt_trans zero_lt_one B.size
  have small : C/f.m ≤ 1/2 := by rw [div_le_iff₀ hm]; linarith only [h1]
  have K : 0 ≤ boardK C c δ k := by
    unfold boardK invConstant
    have := B.margin
    positivity
  have R : 0 ≤ rowCost C c k := by unfold rowCost allowanceCoeff; positivity
  have L : 0 ≤ totalCost C c k := by unfold totalCost allowanceCoeff; positivity
  obtain ⟨row,tot,tr⟩ := repair_bounds A clear r u hr hu U N
  obtain ⟨iv,rwH,clH⟩ := B.inverseBounds
  obtain ⟨ne,sc⟩ := small_change f.fullMat (f.repair r u U) hm hc.le K R L B.det_ne
    iv rwH clH row tot h3
  have dd := DD_log A clear small
  have gp := (dense A r u hr hu U N (by rw [div_le_iff₀ hm];linarith only [h2])).positive hm
    (by have := Margins.lo A; positivity)
  have factor : (f.fullMat+f.repair r u U).det = 2 * gramDet U * (1+f.DD).det := by
    rw [shear_product _ ⟨_,_,_,_,A⟩ r u hr hu U,axisDet U hm N.row N.col]
    rfl
  rw [tr,factor,log_mul (by positivity) dd.1,log_mul (by norm_num) gp.ne'] at sc
  have err := dd.2
  rw [show 4*(f.m:ℝ)*(C/f.m)^2 = 4*C^2/f.m by field_simp] at err
  change |log f.fullMat.det - _| ≤ _
  rw [abs_le,detCost,add_div]
  rw [abs_le] at sc err
  constructor <;> linarith only [sc,err]

theorem terminalFit (A : f.atLevel C c δ k) (clear : conflicts f.T = ∅)
    (r u : Fin f.m ↪ Fin n) (hr : univ.image r = f.R) (hu : univ.image u = f.U)
    (U : MatrixW f.m) (N : Near (f.entries r u) U (allowanceCoeff C c k/f.m))
    (large : cutoffDet C c δ k ≤ f.m) :
    f.fit + f.axes r u - 2*squares (f.entries r u) ≤
      log ((f.m.factorial:ℝ)/(f.m:ℝ)^f.m) - log (gramDet U)/2 + fitCost C c δ k/f.m := by
  have hm : 0 < (f.m:ℝ) := lt_trans zero_lt_one (Margins.regular A).size
  have small : C/f.m ≤ 1/2 := by
    rw [div_le_iff₀ hm]
    linarith only [(max_le_iff.mp large).1]
  have G := (abs_le.mp (terminalGamma A clear r u hr hu U N large)).1
  have T := privateT A clear small r u hr hu
  rw [show 4*(f.m:ℝ)*(C/f.m)^2 = 4*C^2/f.m by field_simp] at T
  rw [gridSquares A r u hr hu,fit,logF,fitCost,add_div,div_right_comm (detCost C c δ k)]
  linarith only [G,T]
end QD.Queens.Frame
end
end PartGammaFinish

-- LastMile.lean
section PartLastMile
/-! No fitted-board data are needed in the remaining permanent problem.
This file gives the implication at exactly the catalogue expression. -/
noncomputable section
namespace Terminal
open Filter Real

def baseline (m : ℕ) := log ((m.factorial:ℝ)/(m:ℝ)^m)

/-- Discharged in Control.lean. A fixed tolerance on one side suffices. -/
def Floor (H q : ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ U : MatrixW m, Dense U H q →
    exp (baseline m - log (gramDet U)/2 - 1/240) ≤ perm U

end Terminal

namespace QD.Queens.Frame
open Filter Finset Real Terminal
variable {C c δ k : ℝ}

theorem eventualBase (F : Floor (2*C) (k*c^2/4)) :
    ∀ᶠ m : ℕ in atTop, ∀ (n : ℕ) (f : Frame n), f.m = m →
      f.atLevel C c δ k → conflicts f.T = ∅ → f.BaseEstimate C c k (1/120) := by
  have E (a : ℝ) := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop a)
  filter_upwards [F,E (cutoffDet C c δ k),E (240*fitCost C c δ k)] with m h big enough
  intro n f eq A clear r u hr hu U N
  subst m
  have hm : 0 < (f.m:ℝ) := lt_trans zero_lt_one (Margins.regular A).size
  have small : allowanceCoeff C c k/f.m ≤ 1/2 := by
    rw [div_le_iff₀ hm]
    linarith only [(max_le_iff.mp (max_le_iff.mp big).2).1]
  have claim := h U (dense A r u hr hu U N small)
  have paid : fitCost C c δ k/f.m ≤ 1/240 := by
    rw [div_le_iff₀ hm]
    linarith only [enough]
  have terminal := terminalFit A clear r u hr hu U N big
  refine le_trans ?_ (mul_le_mul_of_nonneg_left claim (exp_pos _).le)
  simp only [← exp_add,exp_le_exp,baseline]
  linarith only [terminal,paid]
end QD.Queens.Frame

namespace Cloitre
open OMA.S_oeis_a000170 Filter Terminal QD.Queens QD.Queens.Plan
variable {b : ℕ → ℝ} {t₀ t k : ℝ}

structure OpenInputs (b : ℕ → ℝ) (t₀ t k : ℝ) : Prop where
  positive : 0 < t₀
  widen : t₀ < t
  floor : 0 < k
  strict : k < Real.exp (-t₀)^4
  board : ∃ C c : ℝ, 0 < c ∧ ∀ᶠ j in atTop,
    Trial (size j - 1) C c (b (j+1) - 2*b j)
  markers : ∀ l : ℕ, 1 ≤ l → ∀ᶠ j in atTop,
    0 < a (size j) → Nonempty (HistCert (size j) (b j) l)
  initial : ∃ᶠ j in atTop, Initial ((size j)^12) (b (j*12)) t₀
  permanent : Terminal.Floor (2*Real.exp (4*t)) (k*Real.exp (-(4*t))^2/4)

theorem OpenInputs.toLinear (h : OpenInputs b t₀ t k) : LinearInputs b t₀ t k := by
  refine ⟨h.positive,h.widen,h.floor,h.strict,h.board,h.markers,h.initial,?_⟩
  have E := Frame.eventualBase (C:=Real.exp (4*t)) (c:=Real.exp (-(4*t)))
    (δ:=Real.exp (-t)) (k:=k) h.permanent
  have top : Tendsto (fun j => (size j)^2) atTop atTop :=
    tendsto_atTop_mono (fun j => show size j ≤ (size j)^2 by nlinarith [Nat.zero_le (size j)]) size_top
  filter_upwards [top.eventually E] with j hj
  exact fun f A eq clear => hj _ f eq A clear

theorem OpenInputs.conditionalTarget (h : OpenInputs b t₀ t k) : ¬ (
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / ((n.factorial : ℝ) / c ^ n)) atTop (nhds 1)) :=
  h.toLinear.conditionalTarget
end Cloitre
end
end PartLastMile

-- PathDefs.lean
section PartPathDefs
noncomputable section
namespace Terminal.Path
open Finset Matrix Real
variable {m : ℕ}

def blend (U : MatrixW m) (t : ℝ) : MatrixW m :=
  fun i j => 1/(m:ℝ) + t * centered U i j

def first (P : MatrixW m) (i j : Fin m) :=
  ∑ σ : Equiv.Perm (Fin m), if σ i = j then ∏ k ∈ univ.erase i, P k (σ k) else 0

def G (U : MatrixW m) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 + (-(t^2)) • ((centered U)ᵀ * centered U)

def response (U : MatrixW m) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  t • (centered U * (G U t)⁻¹)

def scoreD (U : MatrixW m) (t : ℝ) :=
  ∑ i, ∑ j, centered U i j * response U t i j

def stop (m : ℕ) := 1 - 1/(m:ℝ)^2

lemma blend_eq (U : MatrixW m) (t : ℝ) (i j : Fin m) :
    blend U t i j = (1-t)/(m:ℝ) + t*U i j := by
  simp only [blend,centered,of_apply]
  ring

lemma pos {U : MatrixW m} {t H q : ℝ} (D : Dense U H q) (hm : 0 < (m:ℝ))
    (h0 : 0 ≤ t) (h1 : t ≤ stop m) : 0 < perm (blend U t) := by
  have hp : 0 < 1-t := by
    unfold stop at h1
    linarith only [h1,show 0 < 1/(m:ℝ)^2 by positivity]
  refine sum_pos (fun σ _ => prod_pos fun i _ => ?_) univ_nonempty
  rw [blend_eq]
  exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg h0 (D.nn _ _))

end Terminal.Path
end
end PartPathDefs

-- Segment.lean
section PartSegment
noncomputable section
namespace Terminal.Path
open Matrix Finset Real
variable {m : ℕ} {U : MatrixW m} {t H q : ℝ}

theorem gram_id (D : Dense U H q) (hm : 0 < (m:ℝ)) (i k) :
    (centered U * (centered U)ᵀ) i k = gramRows U i k - 1/m := by
  have E (j) : centered U i j * centered U k j =
      U i j * U k j - U i j*(1/m) - U k j*(1/m) + (1/m)*(1/m) := by
    simp [centered]
    ring
  simp only [Matrix.mul_apply,transpose_apply,E,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,D.row, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,gramRows]
  field_simp
  ring

theorem on_segment (D : Dense U H q) (hm : 0 < (m:ℝ)) (hH : 1 ≤ H) (hq : q ≤ 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : Dense (blend U t) H q := by
  have tp := ht.1
  have h1 := sub_nonneg.mpr ht.2
  have one : (m:ℝ)*(1/(m:ℝ)) = 1 := by field_simp
  have sums (i) : ∑ j, blend U t i j = 1 := by
    simp only [blend,centered,of_apply,sum_add_distrib,←mul_sum,sum_sub_distrib,D.row,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one,sub_self,mul_zero,add_zero]
  have cols (j) : ∑ i, blend U t i j = 1 := by
    simp only [blend,centered,of_apply,sum_add_distrib,←mul_sum,sum_sub_distrib,D.col,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one,sub_self,mul_zero,add_zero]
  refine ⟨?_,?_,sums,cols,?_⟩
  · intro i j
    rw [blend_eq]
    exact add_nonneg (by positivity) (mul_nonneg tp (D.nn _ _))
  · intro i j
    rw [blend_eq]
    have h := div_le_div_of_nonneg_right (show 1-t ≤ (1-t)*H from
      le_mul_of_one_le_right h1 hH) hm.le
    exact (add_le_add h (mul_le_mul_of_nonneg_left (D.cap i j) tp)).trans_eq (by ring)
  · intro i k
    have e (j) : blend U t i j * blend U t k j = t^2*(U i j*U k j) +
        ((1-t)/m*t)*(U i j + U k j) + ((1-t)/m)^2 := by rw [blend_eq,blend_eq];ring
    have E : gramRows (blend U t) i k = t^2*gramRows U i k + (1-t^2)/m := by
      simp only [gramRows,e,sum_add_distrib,←mul_sum,D.row,
        sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
      ring
    rw [E]
    have h := mul_le_mul_of_nonneg_left (D.mix i k) (sq_nonneg t)
    have h2 := div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (show 0 ≤ 1-t^2 by nlinarith [ht.2]) hq) hm.le
    exact le_trans (le_of_eq (by ring)) (add_le_add h h2)

lemma centered_blend (U : MatrixW m) (t : ℝ) : centered (blend U t) = t • centered U := by
  ext i j
  simp [centered,blend]

theorem response_blend (U : MatrixW m) (t : ℝ) :
    response (blend U t) 1 = response U t := by
  have e : G (blend U t) 1 = G U t := by
    rw [G,G,centered_blend,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul]
    ring_nf
  rw [response,response,e,centered_blend,one_smul,Matrix.smul_mul]

theorem massB (D : Dense U H q) (hm : 0 < (m:ℝ)) :
    ∑ i, ∑ j, |centered U i j| ≤ 2*m := by
  have step (i) : ∑ j, |centered U i j| ≤ 2 := by
    calc
      _ ≤ ∑ j, (|U i j| + |1/(m:ℝ)|) := sum_le_sum fun j _ => abs_sub _ _
      _ = 2 := by
        simp only [abs_of_nonneg (D.nn i _), abs_of_pos (by positivity : 0 < 1/(m:ℝ)),
          sum_add_distrib,D.row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp
        ring
  exact (sum_le_sum (s:=univ) (fun i _ => step i)).trans_eq (by simp [mul_comm])
end Terminal.Path
end
end PartSegment

-- ResponseBound.lean
section PartResponseBound
/-! A response bound by subtracting a constant from each entry of the
row Gram kernel on a centered column. -/

noncomputable section
namespace Terminal.Path
open Matrix Finset Real
variable {m : ℕ} {U : MatrixW m} {H q : ℝ}

theorem response_cols (D : Dense U H q) (hm : 0 < (m:ℝ)) (j : Fin m) :
    ∑ i, response U 1 i j = 0 := by
  simp only [response,one_smul,mul_apply]
  rw [sum_comm]
  apply sum_eq_zero
  intro l _
  rw [← sum_mul]
  simp [centered,sum_sub_distrib,D.col,nsmul_eq_mul,hm.ne']

theorem response_eq (D : Dense U H q) (hm : 0 < (m:ℝ)) (hq : 0 < q) :
    response U 1 - (centered U * (centered U)ᵀ) * response U 1 = centered U := by
  have E : G U 1 = 1 - (centered U)ᵀ * centered U := by
    simp [G,sub_eq_add_neg]
  have hu : IsUnit (G U 1).det := by
    rw [E]
    exact isUnit_iff_ne_zero.mpr (D.positive hm hq).ne'
  let B := centered U
  have H₀ : B * G U 1 = B - B * Bᵀ * B := by rw [E,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc]
  rw [response,one_smul,←Matrix.mul_assoc,←Matrix.sub_mul,←H₀,
    Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one]

theorem response_bound (D : Dense U H q) (hm : 0 < (m:ℝ)) (hH : 1 ≤ H)
    (hq : 0 < q) (i j : Fin m) : |response U 1 i j| ≤ (H/q)/m := by
  let X := response U 1
  obtain ⟨k,_,maxi⟩ := exists_max_image (univ : Finset (Fin m)) (fun l => |X l j|)
    ⟨i,mem_univ i⟩
  let K (l : Fin m) := gramRows U k l - q/m
  have row : ∑ l, K l = 1-q := by
    have H₁ : ∑ l, gramRows U k l = 1 := by
      unfold gramRows
      rw [sum_comm]
      simp only [← mul_sum,D.col,mul_one,D.row]
    simp [K,sum_sub_distrib,H₁,nsmul_eq_mul]
    field_simp
  have pred : |∑ l, K l * X l j| ≤ (1-q)*|X k j| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ l, K l * |X k j| := by
        apply sum_le_sum
        intro l hl
        have h : 0 ≤ K l := sub_nonneg.mpr (D.mix k l)
        rw [abs_mul,abs_of_nonneg h]
        exact mul_le_mul_of_nonneg_left (maxi l hl) h
      _ = _ := by rw [←sum_mul,row]
  have eq : X k j - ∑ l, K l * X l j = centered U k j := by
    rw [←response_eq D hm hq,Matrix.sub_apply,Matrix.mul_apply]
    have zero := response_cols D hm j
    simp only [K,X,gram_id D hm,sub_mul,sum_sub_distrib,←mul_sum,zero,mul_zero,sub_zero]
  have diff : |X k j - ∑ l, K l * X l j| ≤ H/m := by
    rw [eq,centered,of_apply,abs_le]
    have lo := div_le_div_of_nonneg_right hH hm.le
    have hi : 0 ≤ 1/(m:ℝ) := by positivity
    constructor <;> linarith only [lo,hi,D.nn k j,D.cap k j]
  have tri := abs_sub_le (X k j) (∑ l, K l * X l j) 0
  rw [sub_zero,sub_zero] at tri
  refine (maxi i (mem_univ _)).trans ?_
  rw [div_right_comm,le_div_iff₀ hq]
  linarith only [tri,pred,diff]

end Terminal.Path
end
end PartResponseBound

-- Potentials.lean
section PartPotentials
/-! Row and column potentials for the cofactor expansion. Eliminate
the column potential and solve a centered finite Poisson equation. -/

noncomputable section
namespace Cofactor
open Finset Terminal

private lemma average_bound {m : ℕ} (u v : Fin m → ℝ) (M : ℝ)
    (hu : ∀ j, 0 ≤ u j) (mass : ∑ j, u j = 1) (hv : ∀ j, |v j| ≤ M) :
    |∑ j, u j * v j| ≤ M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, u j * M := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_of_nonneg (hu j)]
      exact mul_le_mul_of_nonneg_left (hv j) (hu j)
    _ = _ := by rw [← sum_mul,mass,one_mul]

theorem potentials {m : ℕ} {P : MatrixW m} {H q : ℝ} (D : Dense P H q)
    (hm : 0 < (m:ℝ)) (hH : 1 ≤ H) (hq : 0 < q) (X : MatrixW m)
    (bound : ∀ i j, |X i j| ≤ (H/q)/m) :
    ∃ a b : Fin m → ℝ,
      (∀ i, a i + (∑ j, P i j * b j) + (∑ j, P i j * X i j) = 0) ∧
      (∀ j, b j + (∑ i, P i j * a i) + (∑ i, P i j * X i j) = 0) ∧
      (∀ i, |a i| ≤ (1+H/q+2*(H/q)/q)/m) ∧
      (∀ j, |b j| ≤ (1+H/q+2*(H/q)/q)/m) := by
  let d (i : Fin m) := ∑ j, P i j * X i j
  let e (j : Fin m) := ∑ i, P i j * X i j
  let z (i : Fin m) := (∑ j, P i j * e j) - d i
  have H0 : 0 < H := lt_of_lt_of_le zero_lt_one hH
  obtain ⟨kr,kc,_⟩ := residual P (H/m) (by positivity) D.nn D.cap D.row D.col
  have hz : ∑ i, z i = 0 := by
    unfold z
    rw [sum_sub_distrib,sum_comm (f:=fun i j => P i j * e j)]
    simp only [← sum_mul,D.col,one_mul]
    unfold d e
    rw [sum_comm,sub_self]
  have bd (i) : |d i| ≤ (H/q)/m := average_bound (P i) (X i) _ (D.nn i) (D.row i) (bound i)
  have be (j) : |e j| ≤ (H/q)/m :=
    average_bound (fun i => P i j) (fun i => X i j) _ (fun i => D.nn i j) (D.col j)
      (fun i => bound i j)
  have bz (i) : |z i| ≤ 2*((H/q)/m) := by
    have pe := average_bound (P i) e _ (D.nn i) (D.row i) be
    apply (abs_sub _ _).trans
    linarith only [pe,bd i]
  obtain ⟨a,_,eq,est⟩ := poissonCentered (gramRows P) z (q/m) _ (by positivity)
    kr kc D.mix hz bz
  let b := fun j => -(e j) - ∑ i, P i j * a i
  have act (i) : ∑ k, gramRows P i k * a k = ∑ j, P i j * ∑ k, P k j * a k := by
    simp only [gramRows, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  have ba (i) : |a i| ≤ (2*(H/q)/q)/m := by
    refine (est i).trans_eq ?_
    field_simp
  refine ⟨a,b,?_,?_,?_,?_⟩
  · intro i
    have h := eq i
    rw [act] at h
    change a i + (∑ j, P i j * b j) + d i = 0
    simp only [b,mul_sub,mul_neg,sum_sub_distrib,sum_neg_distrib]
    unfold z at h
    linarith only [h]
  · intro j
    change b j + (∑ i, P i j * a i) + e j = 0
    unfold b
    ring
  · intro i
    exact (ba i).trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) hm.le)
  · intro j
    have pa := average_bound (fun i => P i j) a _ (fun i => D.nn i j) (D.col j) ba
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    refine (add_le_add (be j) pa).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hm.le

end Cofactor
end
end PartPotentials

-- Coefficients.lean
section PartCoefficients
/-! Quadratic coefficients built from the centered Gram inverse. The same
response controls the two orientations of the minor recurrence. -/

noncomputable section
namespace Cofactor
open Finset Terminal Terminal.Path Matrix
variable {m : ℕ} {P : MatrixW m} {H q : ℝ}

def block (P X : MatrixW m) (i k : Fin m) :=
  (∑ j, P i j * X k j) - 1/(2*(m:ℝ))

private theorem blockEq (P : MatrixW m) (X : Matrix (Fin m) (Fin m) ℝ)
    (zero : ∀ i, ∑ j, X i j = 0) (i k : Fin m) :
    block P X i k = (centered P * Xᵀ) i k - 1/(2*(m:ℝ)) := by
  simp only [block,Matrix.mul_apply,transpose_apply,centered,of_apply,sub_mul,sum_sub_distrib,
    ←Finset.mul_sum,zero,mul_zero,sub_zero]

private theorem blockSymm (P : MatrixW m) (X : Matrix (Fin m) (Fin m) ℝ)
    (zero : ∀ i, ∑ j, X i j = 0) (sym : (centered P * Xᵀ)ᵀ = centered P * Xᵀ)
    (i k : Fin m) : block P X i k = block P X k i := by
  rw [blockEq P X zero,blockEq P X zero,←transpose_apply (centered P * Xᵀ) i k,sym]

private theorem blockRight (P : MatrixW m) (X : Matrix (Fin m) (Fin m) ℝ)
    (hm : 0 < (m:ℝ)) (col : ∀ j, ∑ i, P i j = 1) (zero : ∀ i, ∑ j, X i j = 0)
    (eq : Xᵀ - ((centered P)ᵀ * centered P) * Xᵀ = (centered P)ᵀ) (j k : Fin m) :
    X k j - ∑ i, P i j * block P X i k = P k j - 1/(2*(m:ℝ)) := by
  let B := centered P
  have cz (l) : ∑ i, B i l = 0 := by
    simp [B,centered,sum_sub_distrib,col,nsmul_eq_mul,hm.ne']
  have zz : ∑ i, (B * Xᵀ) i k = 0 := by
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [←Finset.sum_mul,cz,zero_mul,sum_const_zero]
  have e : (Bᵀ * B * Xᵀ) j k = ∑ i, P i j * (B * Xᵀ) i k := by
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp only [transpose_apply,show ∀ i, B i j = P i j - 1/(m:ℝ) from fun _ => rfl,
      sub_mul,sum_sub_distrib,←Finset.mul_sum,zz,mul_zero,sub_zero]
  have E : X k j - (Bᵀ * B * Xᵀ) j k = P k j - 1/(m:ℝ) :=
    congrArg (fun M => M j k) eq
  rw [e] at E
  simp only [blockEq P X zero, mul_sub,sum_sub_distrib,←Finset.sum_mul,col,one_mul]
  change X k j - ((∑ i, P i j * (B * Xᵀ) i k) - 1/(2*(m:ℝ))) = _
  rw [show (1:ℝ)/(m:ℝ) = 2*(1/(2*(m:ℝ))) by field_simp] at E
  linarith only [E]

private theorem blockCap (hm : 0 < (m:ℝ)) (hH : 1 ≤ H) (hq : 0 < q)
    (nn : ∀ i j, 0 ≤ P i j) (row : ∀ i, ∑ j, P i j = 1)
    (X : MatrixW m) (cap : ∀ i j, |X i j| ≤ (H/q)/m) (i k : Fin m) :
    |block P X i k| ≤ (1+H/q+2*(H/q)/q)/m := by
  have avg : |∑ j, P i j * X k j| ≤ (H/q)/m := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j, P i j * ((H/q)/m) := sum_le_sum fun j _ => by
        rw [abs_mul,abs_of_nonneg (nn i j)]
        exact mul_le_mul_of_nonneg_left (cap k j) (nn i j)
      _ = _ := by rw [←Finset.sum_mul,row,one_mul]
  refine (abs_sub _ _).trans ((add_le_add_left avg _).trans ?_)
  rw [abs_of_pos (by positivity : 0 < 1/(2*(m:ℝ)))]
  have hs : 0 ≤ H := zero_le_one.trans hH
  field_simp
  linarith only [sq_nonneg q,hs]

private theorem rightEq (D : Dense P H q) (hm : 0 < (m:ℝ)) (hq : 0 < q) :
    response P 1 - response P 1 * ((centered P)ᵀ * centered P) = centered P := by
  have E : G P 1 = 1 - (centered P)ᵀ * centered P := by simp [G,sub_eq_add_neg]
  have hu : IsUnit (G P 1).det := by
    rw [E]
    exact isUnit_iff_ne_zero.mpr (D.positive hm hq).ne'
  have e : response P 1 * G P 1 = centered P := by
    rw [response,one_smul,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.mul_one]
  rwa [E,Matrix.mul_sub,Matrix.mul_one] at e

private theorem rowZero (D : Dense P H q) (hm : 0 < (m:ℝ)) (hq : 0 < q) (i : Fin m) :
    ∑ j, response P 1 i j = 0 := by
  let B := centered P
  have z (k) : ∑ j, B k j = 0 := by
    simp [B,centered,sum_sub_distrib,D.row,nsmul_eq_mul,hm.ne']
  have ez : ∑ j, (response P 1 * (Bᵀ * B)) i j = 0 := by
    rw [←Matrix.mul_assoc]
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [←Finset.mul_sum,z,mul_zero,sum_const_zero]
  have e : ∑ j, (response P 1 i j - (response P 1 * (Bᵀ * B)) i j) = ∑ j, B i j :=
    congrArg (fun M => ∑ j, M i j) (rightEq D hm hq)
  rwa [sum_sub_distrib,ez,sub_zero,z] at e

private theorem symBoth (D : Dense P H q) (hm : 0 < (m:ℝ)) (hq : 0 < q) :
    (centered P * (response P 1)ᵀ)ᵀ = centered P * (response P 1)ᵀ ∧
    ((centered P)ᵀ * response P 1)ᵀ = (centered P)ᵀ * response P 1 := by
  have E : G P 1 = 1 - (centered P)ᵀ * centered P := by simp [G,sub_eq_add_neg]
  have hu : IsUnit (G P 1).det := by
    rw [E]
    exact isUnit_iff_ne_zero.mpr (D.positive hm hq).ne'
  have sym : (G P 1)ᵀ = G P 1 := by
    rw [E,transpose_sub,transpose_one,transpose_mul,transpose_transpose]
  have inv : ((G P 1)⁻¹)ᵀ = (G P 1)⁻¹ := by rw [transpose_nonsing_inv,sym]
  constructor
  · rw [transpose_mul,transpose_transpose,response,one_smul,transpose_mul,inv,Matrix.mul_assoc]
  · have eq : (centered P)ᵀ * response P 1 = (G P 1)⁻¹ - 1 := by
      rw [response,one_smul,←Matrix.mul_assoc,show (centered P)ᵀ * centered P = 1 - G P 1 by
        rw [E,sub_sub_cancel],Matrix.sub_mul,Matrix.one_mul,Matrix.mul_nonsing_inv _ hu]
    rw [eq,transpose_sub,inv,transpose_one]

/-- Both orientations of the affine cancellation are realized by the
actual response matrix used to differentiate the determinant. -/
theorem coefficients (D : Dense P H q) (hm : 0 < (m:ℝ)) (hH : 1 ≤ H) (hq : 0 < q) :
    ∃ A : Coeff m, (∀ i j, A.X i j = response P 1 i j) ∧ RowLaws P A ∧
      RowLaws (flip P) A.swap ∧ Caps A ((1+H/q+2*(H/q)/q)/m) := by
  let X := response P 1
  have cap : ∀ i j, |X i j| ≤ (H/q)/m := response_bound D hm hH hq
  obtain ⟨a,b,ha,hb,ca,cb⟩ := potentials D hm hH hq X cap
  have rz : ∀ i, ∑ j, X i j = 0 := rowZero D hm hq
  have cz : ∀ i, ∑ j, Xᵀ i j = 0 := response_cols D hm
  obtain ⟨sy,sz⟩ := symBoth D hm hq
  have y := blockSymm P X rz sy
  have tr : centered (flip P) = (centered P)ᵀ := rfl
  have z := blockSymm (flip P) Xᵀ cz (by rw [tr,transpose_transpose]; exact sz)
  have fwd := blockRight (flip P) Xᵀ hm D.row cz (by
    rw [tr,transpose_transpose,transpose_transpose]
    exact response_eq D hm hq)
  have rev := blockRight P X hm D.col rz (by
    have e := congrArg Matrix.transpose (rightEq D hm hq)
    rw [transpose_sub,transpose_mul,transpose_mul,transpose_transpose] at e
    exact e)
  refine ⟨⟨a,b,X,block P X,block (flip P) Xᵀ⟩, fun _ _ => rfl, ?_, ?_, ?_⟩
  · exact ⟨D.row,ha,fun i k => sub_sub_cancel _ _,fwd,y,z⟩
  · exact ⟨D.col,hb,fun i k => sub_sub_cancel _ _,rev,z,y⟩
  · have hn := zero_le_one.trans hH
    have bigger : H/q ≤ 1+H/q+2*(H/q)/q := by
      linarith only [show 0 ≤ 2*(H/q)/q by positivity]
    exact ⟨by positivity,ca,cb,fun i j =>
      (cap i j).trans (div_le_div_of_nonneg_right bigger hm.le),
      blockCap hm hH hq D.nn D.row X cap,
      blockCap (P:=flip P) hm hH hq (fun i j => D.nn j i) D.col Xᵀ (fun i j => cap j i)⟩

end Cofactor
end
end PartCoefficients

-- Score.lean
section PartScore
/-! The derivative of the negative log Gram correction coincides
with the first cofactor response summed against the direction of motion. -/

noncomputable section
namespace Terminal.Path
open Finset Matrix Real
variable {m : ℕ}

theorem scoreTrace (U : MatrixW m) (t : ℝ) :
    scoreD U t = t * trace ((G U t)⁻¹ * ((centered U)ᵀ * centered U)) := by
  have E : scoreD U t = trace ((centered U)ᵀ * response U t) := by
    simp only [scoreD,trace,diag_apply,mul_apply,transpose_apply]
    rw [sum_comm]
  rw [E,response,Matrix.mul_smul,trace_smul,smul_eq_mul,trace_mul_cycle']

theorem logGram (U : MatrixW m) (t : ℝ) (hne : (G U t).det ≠ 0) :
    HasDerivAt (fun s => Real.log (G U s).det / 2) (-scoreD U t) t := by
  have unit := (Matrix.isUnit_iff_isUnit_det (G U t)).mpr (isUnit_iff_ne_zero.mpr hne)
  have J := QD.jacobi ((centered U)ᵀ * centered U) (-(t^2)) unit
  have D : HasDerivAt (fun s : ℝ => -(s^2)) (-(2*t)) t := by
    have D₀ := ((hasDerivAt_id' t).pow 2).neg
    norm_num at D₀
    exact D₀
  have E := (J.comp t D).div_const 2
  rw [scoreTrace]
  unfold G
  convert! E using 1
  ring

theorem positiveG {U : MatrixW m} {H q : ℝ} (D : Dense U H q)
    (hm : 0 < (m:ℝ)) (hq : 0 < q) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < (G U t).det := by
  apply QD.det_pos_of_gap _ hq
  intro x
  let B := centered U
  have eq : ∑ i, x i * ((G U t) *ᵥ x) i =
      (∑ i, (x i)^2) + (-(t^2)) * ∑ i, ((B *ᵥ x) i)^2 := by
    have Q : ∑ i, x i * (Bᵀ *ᵥ (B *ᵥ x)) i = ∑ i, ((B *ᵥ x) i)^2 := by
      change x ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ x)) = _
      rw [dotProduct_mulVec,vecMul_transpose]
      simp only [dotProduct,sq]
    rw [G,add_mulVec,one_mulVec,smul_mulVec,←mulVec_mulVec,←Q]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib]
    congr 1
    · simp [sq]
    · rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [eq]
  have con : (∑ i, ((B *ᵥ x) i)^2) ≤ (1-q) * ∑ j, (x j)^2 := D.contraction hm x
  have small : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
  have nn : 0 ≤ ∑ i, ((B *ᵥ x) i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [con,mul_le_mul_of_nonneg_right small nn]

end Terminal.Path
end
end PartScore

-- First.lean
section PartFirst
/-! Exact derivative by deleting a factor from each weighted
permutation. This works even at zero entries of the matrix. -/

noncomputable section
namespace Terminal.Path
open Finset Real
variable {m : ℕ}

theorem startPerm (U : MatrixW m) :
    Real.log (perm (blend U 0)) = baseline m := by
  simp [baseline,perm,wt,blend,Fintype.card_perm,nsmul_eq_mul,div_eq_mul_inv]

theorem derivPerm (U : MatrixW m) (t : ℝ) :
    HasDerivAt (fun s => perm (blend U s))
      (∑ i, ∑ j, centered U i j * first (blend U t) i j) t := by
  let term (σ : Equiv.Perm (Fin m)) (i : Fin m) :=
    ∏ k ∈ univ.erase i, blend U t k (σ k)
  have single (σ : Equiv.Perm (Fin m)) : HasDerivAt (fun s => wt (blend U s) σ)
      (∑ i, term σ i * centered U i (σ i)) t := by
    have d (i : Fin m) (_ : i ∈ univ) :
        HasDerivAt (fun s => blend U s i (σ i)) (centered U i (σ i)) t := by
      simpa only [blend,one_mul] using
        ((hasDerivAt_id' t).mul_const (centered U i (σ i))).const_add (1/(m:ℝ))
    exact HasDerivAt.fun_finsetProd (f:=fun i s => blend U s i (σ i)) d
  have H := HasDerivAt.fun_sum (u:=univ) (A:=fun σ s => wt (blend U s) σ)
    (fun σ _ => single σ)
  convert! H using 1
  rw [sum_comm (f:=fun σ i => term σ i * centered U i (σ i))]
  refine sum_congr rfl fun i _ => ?_
  simp only [first,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp [mul_ite,term,mul_comm]

theorem logPerm (U : MatrixW m) (t : ℝ) (hne : perm (blend U t) ≠ 0) :
    HasDerivAt (fun s => Real.log (perm (blend U s)))
      (∑ i, ∑ j, centered U i j * (first (blend U t) i j / perm (blend U t))) t := by
  have H := (derivPerm U t).log hne
  simpa only [div_eq_mul_inv,←mul_assoc,←sum_mul] using H

end Terminal.Path
end
end PartFirst

-- Endpoint.lean
section PartEndpoint
/-! The distance from the last strictly positive blend to the actual
permanent is controlled by its first minors, including at zero entries. -/

noncomputable section
namespace Terminal.Path
open Finset
variable {m : ℕ}

private lemma product_loss {ι : Type} [DecidableEq ι] (s : Finset ι)
    (P B : ι → ℝ) (nn : ∀ i, 0 ≤ B i) (le : ∀ i, B i ≤ P i) :
    (∏ i ∈ s, P i) - (∏ i ∈ s, B i) ≤
      ∑ i ∈ s, (P i - B i) * ∏ j ∈ s.erase i, P j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have H : (∑ i ∈ s, (P i - B i) * ∏ j ∈ (insert a s).erase i, P j) =
        P a * (∑ i ∈ s, (P i - B i) * ∏ j ∈ s.erase i, P j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have ne : a ≠ i := fun h => ha (h ▸ hi)
      have out : a ∉ s.erase i := fun h => ha (mem_erase.mp h).2
      rw [erase_insert_of_ne ne,prod_insert out,mul_left_comm]
    rw [prod_insert ha,prod_insert ha,sum_insert ha,erase_insert ha,H]
    have prod_le := prod_le_prod (s:=s) (fun i _ => nn i) (fun i _ => le i)
    linarith only [mul_le_mul_of_nonneg_left ih ((nn a).trans (le a)),
      mul_le_mul_of_nonneg_left prod_le (sub_nonneg.mpr (le a))]

lemma first_total (P : MatrixW m) :
    (∑ σ : Equiv.Perm (Fin m), ∑ i, ∏ k ∈ univ.erase i, P k (σ k)) =
      ∑ i, ∑ j, first P i j := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  unfold first
  rw [sum_comm (f := fun j (σ : Equiv.Perm (Fin m)) =>
    if σ i = j then ∏ k ∈ univ.erase i, P k (σ k) else 0)]
  simp

theorem endpoint {U : MatrixW m} {H q : ℝ} (D : Dense U H q) (hm : 3 ≤ (m:ℝ))
    (bound : ∀ i j, first (blend U (stop m)) i j / perm (blend U (stop m)) ≤ 2) :
    (1-2/(m:ℝ))*perm (blend U (stop m)) ≤ perm U := by
  have hp : 0 < (m:ℝ) := by linarith
  have ht : 0 ≤ stop m := by
    rw [stop, sub_nonneg,div_le_iff₀ (by positivity : 0 < (m:ℝ)^2)]
    nlinarith
  have ht' : stop m ≤ 1 := sub_le_self _ (by positivity)
  let P := blend U (stop m)
  let B : MatrixW m := fun i j => stop m * U i j
  let e := (1-stop m)/(m:ℝ)
  have he : 0 ≤ e := div_nonneg (sub_nonneg.mpr ht') hp.le
  have nn (i j) : 0 ≤ B i j := mul_nonneg ht (D.nn i j)
  have add (i j) : P i j = e + B i j := blend_eq _ _ _ _
  have small : perm B ≤ perm U := by
    apply sum_le_sum
    intro σ _
    exact prod_le_prod (fun i _ => nn i _) (fun i _ => mul_le_of_le_one_left (D.nn _ _) ht')
  have loss : perm P - perm B ≤ e * ∑ i, ∑ j, first P i j := by
    unfold perm
    rw [← first_total,←sum_sub_distrib,mul_sum]
    refine sum_le_sum fun σ _ => ?_
    have l := product_loss univ (fun i => P i (σ i)) (fun i => B i (σ i))
      (fun i => nn _ _) (fun i => by rw [add]; exact le_add_of_nonneg_left he)
    rw [mul_sum]
    refine l.trans_eq (sum_congr rfl fun i _ => ?_)
    rw [add i (σ i),add_sub_cancel_right]
  have positive : 0 < perm P := pos D hp ht le_rfl
  have total : (∑ i, ∑ j, first P i j) ≤ (m:ℝ)^2 * (2 * perm P) := by
    calc
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, 2 * perm P :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => (div_le_iff₀ positive).mp (bound i j)
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  have h : e * ((m:ℝ)^2 * (2 * perm P)) = 2/(m:ℝ) * perm P := by
    unfold e stop
    field_simp
    ring
  change (1-2/(m:ℝ))*perm P ≤ perm U
  linarith only [small,loss,mul_le_mul_of_nonneg_left total he,h]

end Terminal.Path
end
end PartEndpoint

-- Interpolate.lean
section PartInterpolate
/-! Only the positive part of the line segment needs a cofactor estimate. -/
noncomputable section
namespace Terminal.Path
open Finset Real Filter
variable {m : ℕ} {U : MatrixW m} {t H q K : ℝ}

structure Local (P : MatrixW m) (K : ℝ) : Prop where
  bound : ∀ i j, first P i j / perm P ≤ 2
  approx : ∃ a b : Fin m → ℝ, ∀ i j,
    |first P i j / perm P - (1 + a i + b j + response P 1 i j)| ≤ K/(m:ℝ)^2

/-- Finite first-minor estimate with a positive entry floor, proved in Control.lean. -/
def PositiveMinors (H q : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m : ℕ in atTop, ∀ P : MatrixW m, Dense P H q →
    (∀ i j, 1/(m:ℝ)^3 ≤ P i j) → Local P K

lemma pair_bound (D : Dense U H q) (hm : 0 < (m:ℝ)) (F : MatrixW m)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i j, |F i j| ≤ b) :
    |∑ i, ∑ j, centered U i j * F i j| ≤ 2*m*b := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (massB D hm) hb))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)

lemma drift_bound (D : Dense U H q) (hm : 0 < (m:ℝ)) (hk : 0 ≤ K)
    (M : Local (blend U t) K) :
    |(∑ i, ∑ j, centered U i j * (first (blend U t) i j / perm (blend U t))) +
        -scoreD U t| ≤ 2*K/m := by
  obtain ⟨a,b,E⟩ := M.approx
  simp only [response_blend] at E
  let R (i j) := first (blend U t) i j / perm (blend U t)
  let F (i j) := R i j - (1 + a i + b j + response U t i j)
  have z (i) : ∑ j, centered U i j = 0 := by
    simp [centered,sum_sub_distrib,D.row,nsmul_eq_mul,hm.ne']
  have z' (j) : ∑ i, centered U i j = 0 := by
    simp [centered,sum_sub_distrib,D.col,nsmul_eq_mul,hm.ne']
  have off : ∑ i, ∑ j, centered U i j * (1 + a i + b j) = 0 := by
    simp only [mul_add,mul_one,sum_add_distrib,← sum_mul,z,zero_mul,zero_add]
    rw [sum_comm]
    simp only [← sum_mul,z',zero_mul,sum_const_zero]
  have e : ∑ i, ∑ j, centered U i j * F i j =
      (∑ i, ∑ j, centered U i j * R i j) + -scoreD U t := by
    unfold F
    simp only [mul_sub,sum_sub_distrib]
    simp_rw [mul_add (centered U _ _) (1+_+_) _,sum_add_distrib]
    rw [off,zero_add,sub_eq_add_neg,scoreD]
  change |(∑ i, ∑ j, centered U i j * R i j) + -scoreD U t| ≤ _
  rw [← e]
  exact (pair_bound D hm F (by positivity : 0 ≤ K/(m:ℝ)^2) E).trans_eq (by field_simp)

lemma mean_lower (f d : ℝ → ℝ) (a b L : ℝ) (lt : a < b)
    (diff : ∀ x ∈ Set.Icc a b, HasDerivAt f (d x) x)
    (bound : ∀ x ∈ Set.Icc a b, |d x| ≤ L) :
    f a - L * (b-a) ≤ f b := by
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope f d lt
    (fun x hx => (diff x hx).continuousAt.continuousWithinAt)
    (fun x hx => diff x (Set.Ioo_subset_Icc_self hx))
  have g := (abs_le.mp (bound t (Set.Ioo_subset_Icc_self ht))).1
  rw [h] at g
  linarith only [(le_div_iff₀ (sub_pos.mpr lt)).mp g]

theorem integrate (D : Dense U H q) (hm : 0 < (m:ℝ)) (hq : 0 < q)
    (hk : 0 ≤ K) (low : 0 < stop m)
    (M : ∀ t ∈ Set.Icc (0:ℝ) (stop m), Local (blend U t) K) :
    baseline m - 2*K/m ≤ log (perm (blend U (stop m))) + log (G U (stop m)).det/2 := by
  have high : stop m ≤ 1 := sub_le_self _ (by positivity)
  have main := mean_lower
    (fun t => log (perm (blend U t)) + log (G U t).det/2)
    (fun t => (∑ i, ∑ j, centered U i j * (first (blend U t) i j / perm (blend U t))) +
      -scoreD U t) 0 (stop m) (2*K/m) low
    (fun t ht => (logPerm U t (pos D hm ht.1 ht.2).ne').add
      (logGram U t (positiveG D hm hq t ⟨ht.1,ht.2.trans high⟩).ne'))
    (fun t ht => drift_bound D hm hk (M t ht))
  have eq : log (G U 0).det = 0 := by simp [G]
  rw [startPerm,eq] at main
  linarith only [main,mul_le_of_le_one_right (by positivity : 0 ≤ 2*K/(m:ℝ)) high]
end Terminal.Path
end
end PartInterpolate

-- RootAverage.lean
section PartRootAverage
/-! Conversion at depth one. Expansion along the row of interest needs
only a comparison among the columns deleted in that row. -/

noncomputable section
namespace Cofactor
open Finset Terminal Terminal.Path
variable {m : ℕ} {P : MatrixW m} {A : Coeff m}

theorem singletonF (A : Coeff m) (i j : Fin m) :
    F A {i} {j} = 1 + A.a i + A.b j + A.X i j := by
  simp [F,g,pairs,add_assoc]

theorem rowNorm (L : RowLaws P A) (i : Fin m) :
    ∑ j, P i j * F A {i} {j} = 1 := by
  simp only [singletonF,mul_add,mul_one,sum_add_distrib,←sum_mul,L.row,one_mul]
  linarith only [L.affine i]

theorem rootAverage {s : ℝ} (pos : 0 < perm P) (hs : 0 ≤ s) (small : s ≤ 1/10)
    (nn : ∀ i j, 0 ≤ P i j) (X : ∀ i j, A.X i j = response P 1 i j)
    (L : RowLaws P A) (close : ∀ i j, 1/2 ≤ F A {i} {j} ∧ F A {i} {j} ≤ 3/2)
    (cols : ∀ i j l, first P i j / F A {i} {j} ≤ (1+s) * (first P i l / F A {i} {l}))
    (expand : ∀ i, perm P = ∑ j, P i j * first P i j)
    (hpos : ∀ i j, 0 ≤ first P i j) (K : ℝ) (err : 5*s ≤ K/(m:ℝ)^2) :
    Local P K := by
  let R (i j : Fin m) := first P i j / F A {i} {j}
  let w (i j : Fin m) := P i j * F A {i} {j}
  have fp (i j) : 0 < F A {i} {j} := lt_of_lt_of_le (by norm_num) (close i j).1
  have wn (i j) : 0 ≤ w i j := mul_nonneg (nn i j) (fp i j).le
  have avg (i) : ∑ j, w i j * R i j = perm P := by
    rw [expand i]
    exact sum_congr rfl fun j _ => by
      unfold w R
      rw [mul_assoc,mul_div_cancel₀ _ (fp i j).ne']
  have high (i j) : R i j ≤ (1+s)*perm P := by
    calc
      _ = ∑ l, w i l * R i j := by rw [←sum_mul,show ∑ l, w i l = 1 from rowNorm L i,one_mul]
      _ ≤ ∑ l, w i l * ((1+s)*R i l) := sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (cols i j l) (wn i l)
      _ = _ := by simp_rw [mul_left_comm (w i _) (1+s),←mul_sum,avg]
  have low (i j) : (1-s)*perm P ≤ R i j := by
    have rev : perm P ≤ (1+s)*R i j := by
      calc
        _ = ∑ l, w i l * R i l := (avg i).symm
        _ ≤ ∑ l, w i l * ((1+s)*R i j) := sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (cols i l j) (wn i l)
        _ = _ := by rw [←sum_mul,show ∑ l, w i l = 1 from rowNorm L i,one_mul]
    refine (mul_le_mul_of_nonneg_left rev (by linarith only [small] : 0 ≤ 1-s)).trans ?_
    have r : 0 ≤ R i j := div_nonneg (hpos i j) (fp i j).le
    linarith only [mul_nonneg (sq_nonneg s) r]
  have upper (i j) : first P i j / perm P ≤ (1+s)*F A {i} {j} := by
    apply (div_le_iff₀ pos).mpr
    exact ((div_le_iff₀ (fp i j)).mp (high i j)).trans_eq (by ring)
  have lower (i j) : (1-s)*F A {i} {j} ≤ first P i j / perm P := by
    apply (le_div_iff₀ pos).mpr
    exact le_trans (le_of_eq (by ring)) ((le_div_iff₀ (fp i j)).mp (low i j))
  constructor
  · intro i j
    refine (upper i j).trans ?_
    have h := mul_le_mul_of_nonneg_left (close i j).2 (by positivity : 0 ≤ 1+s)
    linarith only [h,small]
  · refine ⟨A.a,A.b,fun i j => ?_⟩
    rw [←X i j, ←singletonF A i j,abs_le]
    have h := mul_le_mul_of_nonneg_left (close i j).2 hs
    constructor <;> linarith only [upper i j, lower i j, h,err,hs]

end Cofactor
end
end PartRootAverage

-- Minors.lean
section PartMinors
/-! Complementary permanents by uniform extension of a partial permutation.
Each live assignment is represented once for each bijection on the deleted
sets. The proofs below use permutation symmetry and allow zeros. -/

noncomputable section
namespace Cofactor
open Finset Terminal
variable {m : ℕ}

def aligned (I J : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ i, i ∈ I ↔ σ i ∈ J

open scoped Classical in
def extended (P : MatrixW m) (I J : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) : ℝ :=
  if aligned I J σ then ∏ k ∈ Iᶜ, P k (σ k) else 0

def minor (P : MatrixW m) (I J : Finset (Fin m)) : ℝ :=
  (∑ σ, extended P I J σ) / (I.card.factorial : ℝ)

theorem minor_nn (P : MatrixW m) (nn : ∀ i j, 0 ≤ P i j) (I J : Finset (Fin m)) :
    0 ≤ minor P I J := by
  classical
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro σ _
  unfold extended
  exact ite_nonneg (prod_nonneg fun k _ => nn k _) le_rfl

theorem minor_empty (P : MatrixW m) : minor P ∅ ∅ = perm P := by
  simp [minor,extended,aligned,perm,wt]

theorem minor_single (P : MatrixW m) (i j : Fin m) :
    minor P {i} {j} = Terminal.Path.first P i j := by
  have cmp (σ : Equiv.Perm (Fin m)) : aligned {i} {j} σ ↔ σ i = j := by
    constructor
    · exact fun h => mem_singleton.mp ((h i).mp (mem_singleton_self _))
    · intro he k
      simp only [mem_singleton,←he,σ.injective.eq_iff]
  have E : ({i} : Finset (Fin m))ᶜ = univ.erase i := by ext; simp
  simp [minor,extended,cmp,E,Terminal.Path.first]

variable {I J : Finset (Fin m)} {i j : Fin m}

/-- Sum over all extensions prescribing one value of the permutation. -/
private def part (P : MatrixW m) (I J : Finset (Fin m)) (i j : Fin m) :=
  ∑ σ : Equiv.Perm (Fin m), if σ i = j then extended P I J σ else 0

private lemma part_eq (P : MatrixW m) (I : Finset (Fin m)) (i : Fin m)
    {k : Fin m} (hj : j ∈ J) (hk : k ∈ J) :
    part P I J i j = part P I J i k := by
  let e := Equiv.mulLeft (Equiv.swap j k)
  unfold part
  rw [← Equiv.sum_comp e (fun σ => if σ i = k then extended P I J σ else 0)]
  refine sum_congr rfl fun σ _ => ?_
  have h (x) : (e σ) x = Equiv.swap j k (σ x) := rfl
  have cmp : aligned I J (e σ) ↔ aligned I J σ := by
    have same (x : Fin m) : Equiv.swap j k x ∈ J ↔ x ∈ J := by
      by_cases a : x = j
      · simp [a,hj,hk]
      by_cases b : x = k
      · simp [b,hj,hk]
      rw [Equiv.swap_apply_of_ne_of_ne a b]
    simp only [aligned,h,same]
  have hv : extended P I J (e σ) = extended P I J σ := by
    by_cases H : aligned I J σ
    · rw [extended,extended,if_pos (cmp.mpr H),if_pos H]
      apply prod_congr rfl
      intro x hx
      have off : σ x ∉ J := fun HJ => (mem_compl.mp hx) ((H x).mpr HJ)
      have ne : σ x ≠ j := by rintro ee; exact off (ee ▸ hj)
      have ne' : σ x ≠ k := by rintro ee; exact off (ee ▸ hk)
      rw [h,Equiv.swap_apply_of_ne_of_ne ne ne']
    · rw [extended,extended,if_neg (mt cmp.mp H),if_neg H]
  simp only [hv,h,Equiv.swap_apply_eq_iff,Equiv.swap_apply_right]

private lemma partition (P : MatrixW m) (I J S : Finset (Fin m)) (i : Fin m)
    (ok : ∀ σ, aligned I J σ → σ i ∈ S) :
    (∑ σ, extended P I J σ) = ∑ j ∈ S, part P I J i j := by
  unfold part
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_ite_eq]
  by_cases h : aligned I J σ
  · rw [if_pos (ok σ h)]
  · simp [extended,h]

private lemma part_delete (P : MatrixW m) (hi : i ∉ I) (hj : j ∉ J) :
    part P I J i j = P i j * part P (insert i I) (insert j J) i j := by
  rw [part,part,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  by_cases h : σ i = j
  · rw [if_pos h,if_pos h]
    have cmp : aligned (insert i I) (insert j J) σ ↔ aligned I J σ := by
      have claim (x : Fin m) : (x ∈ insert i I ↔ σ x ∈ insert j J) ↔ (x ∈ I ↔ σ x ∈ J) := by
        by_cases hx : x = i
        · simp [hx,h,hi,hj]
        · simp only [mem_insert,←h,σ.injective.eq_iff,hx,false_or]
      simp only [aligned,claim]
    by_cases H : aligned I J σ
    · rw [extended,extended,if_pos H,if_pos (cmp.mpr H),compl_insert,← h]
      exact (mul_prod_erase _ (fun k => P k (σ k)) (mem_compl.mpr hi)).symm
    · rw [extended,extended,if_neg H,if_neg (mt cmp.mp H),mul_zero]
  · rw [if_neg h,if_neg h,mul_zero]

private lemma minor_step (P : MatrixW m) (eq : I.card = J.card)
    (hi : i ∉ I) (hj : j ∉ J) :
    minor P (insert i I) (insert j J) =
      part P (insert i I) (insert j J) i j / (I.card.factorial : ℝ) := by
  let I' := insert i I
  let J' := insert j J
  have H := partition P I' J' J' i (fun σ h => (h i).mp (mem_insert_self _ _))
  have C : (∑ k ∈ J', part P I' J' i k) = ∑ _k ∈ J', part P I' J' i j :=
    sum_congr rfl fun _ hk => part_eq P I' i hk (mem_insert_self _ _)
  rw [C,sum_const,nsmul_eq_mul] at H
  unfold minor
  rw [H,card_insert_of_notMem hi,Nat.factorial_succ]
  rw [show J'.card = I.card+1 by rw [eq]; exact card_insert_of_notMem hj]
  push_cast
  exact mul_div_mul_left _ _ (by positivity)

theorem minor_row (P : MatrixW m) {I J : Finset (Fin m)} (eq : I.card = J.card)
    {i : Fin m} (hi : i ∉ I) :
    minor P I J = ∑ j ∈ Jᶜ, P i j * minor P (insert i I) (insert j J) := by
  have H := partition P I J Jᶜ i (fun σ h => mem_compl.mpr (mt (h i).mpr hi))
  rw [minor,H,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [part_delete P hi (mem_compl.mp hj),minor_step P eq hi (mem_compl.mp hj),
    div_eq_mul_inv,mul_assoc]

/-- Transposition, with equal deletion cardinalities for the normalization. -/
theorem minor_transpose (P : MatrixW m) {I J : Finset (Fin m)} (eq : I.card = J.card) :
    minor P I J = minor (fun x y => P y x) J I := by
  rw [minor,minor,eq]
  congr 1
  let e := Equiv.symmEquiv (Fin m) (Fin m)
  rw [← Equiv.sum_comp e (extended (fun x y => P y x) J I)]
  refine sum_congr rfl fun σ _ => ?_
  have cmp : aligned J I σ.symm ↔ aligned I J σ := by
    constructor
    · intro h x
      simpa only [Equiv.symm_apply_apply] using (h (σ x)).symm
    · intro h x
      simpa only [Equiv.apply_symm_apply] using (h (σ.symm x)).symm
  change extended P I J σ = extended (fun x y => P y x) J I σ.symm
  by_cases h : aligned I J σ
  · rw [extended,extended,if_pos h,if_pos (cmp.mpr h)]
    apply prod_bij' (fun x _ => σ x) (fun y _ => σ.symm y)
    · exact fun x hx => mem_compl.mpr (mt (h x).mpr (mem_compl.mp hx))
    · exact fun y hy => mem_compl.mpr (mt ((cmp.mpr h) y).mpr (mem_compl.mp hy))
    · exact fun x _ => σ.symm_apply_apply x
    · exact fun y _ => σ.apply_symm_apply y
    · intro x _
      rw [σ.symm_apply_apply]
  · rw [extended,extended,if_neg h,if_neg (mt cmp.mp h)]

theorem minor_col (P : MatrixW m) {I J : Finset (Fin m)} (eq : I.card = J.card)
    {j : Fin m} (hj : j ∉ J) :
    minor P I J = ∑ i ∈ Iᶜ, P i j * minor P (insert i I) (insert j J) := by
  rw [minor_transpose P eq,minor_row _ eq.symm hj]
  refine sum_congr rfl fun i hi => ?_
  have step : (insert i I).card = (insert j J).card := by
    rw [card_insert_of_notMem (mem_compl.mp hi),card_insert_of_notMem hj,eq]
  rw [minor_transpose P step]

end Cofactor
end
end PartMinors

-- FromAdjacent.lean
section PartFromAdjacent
/-! Specialization to actual complementary permanents.
Adjacent columns at depth one suffice for the local estimate. -/

noncomputable section
namespace Cofactor
open Finset Terminal Terminal.Path
variable {m : ℕ} {P : MatrixW m} {A : Coeff m}

theorem orientations {C q B : ℝ} (D : Dense P C q) (floor : ∀ i j, 1/(m:ℝ)^3 ≤ P i j)
    (L : RowLaws P A) (L' : RowLaws (flip P) A.swap) (Bnd : Caps A (B/m)) :
    Oriented (Cofactor.minor P) P A C B ∧
      Oriented (rev (Cofactor.minor P)) (flip P) A.swap C B := by
  constructor
  · exact ⟨minor_nn P D.nn,fun {_ _} h {_} hi => minor_row P h hi, floor,D.cap,L,Bnd⟩
  · exact ⟨fun I J => minor_nn P D.nn J I,fun {_ _} h {_} hi => minor_col P h.symm hi,
      fun i j => floor j i,fun i j => D.cap j i,L',
      ⟨Bnd.nn,Bnd.b,Bnd.a,fun i j => Bnd.X j i,Bnd.Z,Bnd.Y⟩⟩

theorem fromAdjacent {s : ℝ} (pos : 0 < perm P) (hs : 0 ≤ s) (small : s ≤ 1/10)
    (nn : ∀ i j, 0 ≤ P i j) (X : ∀ i j, A.X i j = response P 1 i j)
    (L : RowLaws P A) (close : ∀ i j, 1/2 ≤ F A {i} {j} ∧ F A {i} {j} ≤ 3/2)
    (cols : Adj (rev (Cofactor.minor P)) A.swap 1 s)
    (K : ℝ) (err : 5*s ≤ K/(m:ℝ)^2) : Local P K := by
  refine rootAverage pos hs small nn X L close ?_ ?_ ?_ K err
  · intro i j l
    have H := cols ∅ {i} rfl (card_singleton _) j (notMem_empty _) l (notMem_empty _)
    simpa only [rev,insert_empty_eq,minor_single,F,swap_g] using H
  · intro i
    have H := minor_row P (I:=∅) (J:=∅) rfl (notMem_empty i)
    simpa only [minor_empty,compl_empty,insert_empty_eq,minor_single] using H
  · intro i j
    rw [←minor_single]
    exact minor_nn P nn _ _

end Cofactor
end
end PartFromAdjacent

-- FloorTransfer.lean
section PartFloorTransfer
/-! A uniform cofactor estimate only on strictly positive matrices would
supply the permanent bound, even for supports with many missing entries. -/
noncomputable section
namespace Terminal.Path
open Finset Real Filter
variable {m : ℕ} {U : MatrixW m} {t H q K : ℝ}

theorem end_det (D : Dense U H q) (hm : 0 < (m:ℝ)) (hH : 1 ≤ H)
    (hq : 0 < q) (hq' : q ≤ 1) (low : 0 < stop m) :
    log (G U (stop m)).det/2 - 2*(H/q)/(m:ℝ)^2 ≤ log (gramDet U)/2 := by
  have high : stop m < 1 := sub_lt_self _ (by positivity)
  have incl (t : ℝ) (ht : t ∈ Set.Icc (stop m) 1) : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨low.le.trans ht.1,ht.2⟩
  have d (t) (ht : t ∈ Set.Icc (stop m) 1) : |-scoreD U t| ≤ 2*(H/q) := by
    have B := on_segment D hm hH hq' (incl t ht)
    have X := response_bound B hm hH hq
    simp only [response_blend] at X
    rw [abs_neg]
    have hpos : 0 ≤ H := by linarith
    exact (pair_bound D hm _ (by positivity : 0 ≤ (H/q)/m) X).trans_eq (by field_simp)
  have E := mean_lower (fun t => log (G U t).det/2) (fun t => -scoreD U t) _ _ _ high
    (fun t ht => logGram U t (positiveG D hm hq t (incl t ht)).ne') d
  rw [show G U 1 = 1 - (centered U).transpose * centered U by simp [G,sub_eq_add_neg],
    show 1 - stop m = 1/(m:ℝ)^2 by unfold stop; ring] at E
  simpa only [gramDet,←mul_div_assoc,mul_one] using E

lemma last_log (hm : 4 ≤ (m:ℝ)) :
    -(4/(m:ℝ)) ≤ log (1-2/(m:ℝ)) := by
  have h : 0 < (m:ℝ) := by linarith
  have v : 2/(m:ℝ) ≤ 1/2 := by rw [div_le_iff₀ h];linarith
  have p : 0 < 1-2/(m:ℝ) := by linarith
  have r := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at r
  have s : (1-2/(m:ℝ))⁻¹ ≤ 1+4/(m:ℝ) := by
    rw [inv_le_iff_one_le_mul₀ p]
    field_simp
    linarith
  linarith only [s,r]

theorem finite_floor (D : Dense U H q) (hm : 4 ≤ (m:ℝ)) (hH : 1 ≤ H)
    (hq : 0 < q) (hq' : q ≤ 1) (hk : 0 ≤ K)
    (minors : ∀ P : MatrixW m, Dense P H q → (∀ i j, 1/(m:ℝ)^3 ≤ P i j) → Local P K) :
    exp (baseline m - log (gramDet U)/2 - (2*K+4+2*(H/q))/m) ≤ perm U := by
  have hp : 0 < (m:ℝ) := by linarith
  have low : 0 < stop m := by
    rw [stop, sub_pos,div_lt_iff₀ (by positivity : 0 < (m:ℝ)^2)]
    nlinarith
  have high : stop m ≤ 1 := sub_le_self _ (by positivity)
  have M (t) (ht : t ∈ Set.Icc (0:ℝ) (stop m)) : Local (blend U t) K := by
    apply minors _ (on_segment D hp hH hq' ⟨ht.1,ht.2.trans high⟩)
    intro i j
    rw [blend_eq]
    have b : 1/(m:ℝ)^2 ≤ 1-t := by unfold stop at ht; linarith only [ht.2]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg ht.1 (D.nn i j)))
    rw [show 1/(m:ℝ)^3 = 1/(m:ℝ)^2/m by ring]
    exact div_le_div_of_nonneg_right b hp.le
  have endp := endpoint D (by linarith only [hm]) (M (stop m) ⟨low.le,le_rfl⟩).bound
  have pp := pos D hp low.le (le_refl (stop m))
  have p : 0 < 1-2/(m:ℝ) := by rw [sub_pos, div_lt_iff₀ hp]; linarith
  refine le_trans ?_ endp
  rw [← log_le_log_iff (exp_pos _) (mul_pos p pp),log_exp,log_mul p.ne' pp.ne']
  have r := integrate D hp hq hk low M
  have s := end_det D hp hH hq hq' low
  have hh : 0 ≤ H := by linarith
  have cmp := div_le_div_of_nonneg_left (show 0 ≤ 2*(H/q) by positivity) hp
    (by nlinarith : (m:ℝ) ≤ (m:ℝ)^2)
  rw [add_div,add_div]
  linarith only [r,s,cmp,last_log hm]

theorem PositiveMinors.floor (P : PositiveMinors H q) (hH : 1 ≤ H)
    (hq : 0 < q) (hq' : q ≤ 1) : Terminal.Floor H q := by
  obtain ⟨K,hK,minor⟩ := P
  have e (x : ℝ) := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop x)
  filter_upwards [minor,e 4,e (240*(2*K+4+2*(H/q)))] with m M hm h
  intro U D
  have hp : 0 < (m:ℝ) := by linarith
  refine le_trans (exp_le_exp.mpr ?_) (finite_floor D hm hH hq hq' hK M)
  apply sub_le_sub_left
  rw [div_le_iff₀ hp]
  linarith only [h]
end Terminal.Path
end
end PartFloorTransfer

-- Control.lean
section PartControl
/-! No boundary control on minors is assumed. The estimates are proved
from the cap, row Gram lower bound and a small positive entry floor. -/
noncomputable section
namespace Cofactor
open Finset Terminal Terminal.Path Filter
variable {m : ℕ} {M : MinFun m} {P : MatrixW m} {A : Coeff m} {C B δ η : ℝ}

def Guard (M : MinFun m) (A : Coeff m) (δ : ℝ) (r : ℕ) (x : ℝ) : Prop :=
  1 ≤ r → (r:ℝ)^2 ≤ δ*m → Adj M A r x

lemma monoGuard (O : Oriented M P A C B) (W : Window C B δ η) (hm : 0 < (m:ℝ))
    (r : ℕ) (x y : ℝ) (p : Guard M A δ r x) (le : x ≤ y) : Guard M A δ r y := by
  intro lo win I J hr hj i hi l hl
  have eq : (insert l I).card = J.card := by rw [card_insert_of_notMem hl,hr,hj]
  have clam := W.clamp hm O.bound eq (by omega) (by rwa [hj])
  exact (p lo win I J hr hj i hi l hl).trans (mul_le_mul_of_nonneg_right
    (by linarith only [le]) (div_nonneg (O.positive _ _) (by linarith only [clam.1])))

theorem control (O : Oriented M P A C B) (T : Oriented (rev M) (flip P) A.swap C B)
    (W : Window C B δ η) (hm : 0 < (m:ℝ)) (hw : 1 ≤ δ*m) (s : Share P δ η) :
    PropControl (Guard M A δ) (Guard (rev M) A.swap δ) m δ η C (64*C*B) := by
  have c := W.cap
  have b := W.bound
  refine ⟨hm,hw,W.widthOne,W.mixing,W.upper,zero_le_one.trans c,
    by have h := zero_le_one.trans c; positivity,?_,?_,monoGuard O W hm,monoGuard T W hm⟩
  · intro r hr he
    exact ⟨fun _ _ => O.crude W hm hr he,fun _ _ => T.crude W hm hr he⟩
  · intro r hr next x y hx hy R S
    have ne : ((r+1:ℕ):ℝ)^2 ≤ δ*m := by rw [Nat.cast_add,Nat.cast_one];exact next
    have r' := R (by omega) ne
    have s' := S (by omega) ne
    refine ⟨fun _ _ => O.step W hm hr next s W.upper hy s',?_⟩
    intro _ _
    have revR : Adj (rev (rev M)) A.swap.swap (r+1) x := r'
    have h := T.step W hm hr next (share_zero T.nn) zero_le_one hx revR
    rw [sub_zero,mul_one] at h
    exact h

theorem positiveMinors {q : ℝ} (hC : 1 ≤ C) (hq : 0 < q) (hq1 : q ≤ 1) :
    PositiveMinors C q := by
  have hc := zero_lt_one.trans_le hC
  let B := 1+C/q+2*(C/q)/q
  have hb : 0 ≤ B := by unfold B; positivity
  obtain ⟨δ,H,A,W,loss,hH,shift,ha,cost,boundary⟩ := choose_window hC hq hq1 hb
  have hp := zero_lt_one.trans_le hH
  let K := 5*(A*(1+H)^8)
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [eventually_ready (H:=H) (A:=A) W.width] with m good
  obtain ⟨hm,hw,hsmall⟩ := good
  intro P D floor
  obtain ⟨Z,hx,L,L',cap⟩ := coefficients D hm hC hq
  obtain ⟨O,T⟩ := orientations D floor L L' cap
  have F := control O T W hm hw (share_pos D hm hc loss)
  have cols := (F.first hH shift ha cost boundary).2 le_rfl (by simpa using hw)
  have pos : 0 < perm P := sum_pos (fun σ _ => prod_pos fun i _ =>
    lt_of_lt_of_le (by positivity) (floor i (σ i))) univ_nonempty
  have cl (i j : Fin m) : 1/2 ≤ Cofactor.F Z {i} {j} ∧ Cofactor.F Z {i} {j} ≤ 3/2 :=
    W.clamp hm cap (by simp) (by simp) (by simpa using hw)
  exact fromAdjacent pos (by positivity) hsmall D.nn hx L cl cols K (by unfold K; exact le_of_eq (by ring))

/-- The uniform one-sided permanent result, independent of queens. -/
theorem permanentFloor {q : ℝ} (hC : 1 ≤ C) (hq : 0 < q) (hq1 : q ≤ 1) :
    Terminal.Floor C q :=
  (positiveMinors hC hq hq1).floor hC hq hq1
end Cofactor
end
end PartControl

-- Complete.lean
section PartComplete
/-! Terminal comparison without a permanent hypothesis. The remaining
obligations at the catalogue target are named in ThreeInputs. -/
noncomputable section
namespace QD.Queens.Frame
open Filter Finset Real Terminal

theorem terminal_ratio {C c δ k : ℝ} (hc : 1 ≤ C) (hlo : 0 < c)
    (hk : 0 < k) (hcap : k*c^2/4 ≤ 1) :
    ∀ᶠ m : ℕ in atTop, ∀ (n : ℕ) (f : Frame n), f.m = m →
      f.atLevel C c δ k → conflicts f.T = ∅ → exp (-(1/120)) ≤ f.ratio := by
  have P := _root_.Cofactor.permanentFloor (show 1 ≤ 2*C by linarith)
    (by positivity : 0 < k*c^2/4) hcap
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (allowanceCoeff C c k))
  filter_upwards [eventualBase (δ:=δ) P,grow] with m E big
  intro n f eq A clear
  exact (E n f eq A clear).bound A clear (by rw [eq];exact big)
end QD.Queens.Frame

namespace Cloitre
open OMA.S_oeis_a000170 Filter Real QD.Queens QD.Queens.Plan
variable {b : ℕ → ℝ} {t₀ : ℝ}

def safeK (t₀ : ℝ) := exp (-t₀)^4/2

theorem constants (ht : 0 < t₀) :
    0 < safeK t₀ ∧ safeK t₀ < exp (-t₀)^4 ∧
    Terminal.Floor (2*exp (4*(t₀+1))) (safeK t₀*exp (-(4*(t₀+1)))^2/4) := by
  have e := exp_le_one_iff.mpr (by linarith : -t₀ ≤ 0)
  have e' := exp_le_one_iff.mpr (by linarith : -(4*(t₀+1)) ≤ 0)
  unfold safeK
  refine ⟨by positivity,by linarith only [show 0 < exp (-t₀)^4 by positivity],?_⟩
  apply _root_.Cofactor.permanentFloor _ (by positivity)
  · have x := mul_le_mul (show exp (-t₀)^4 ≤ 1 from pow_le_one₀ (exp_pos _).le e)
      (show exp (-(4*(t₀+1)))^2 ≤ 1 from pow_le_one₀ (exp_pos _).le e') (by positivity) zero_le_one
    linarith only [x]
  · linarith only [one_le_exp_iff.mpr (by linarith : 0 ≤ 4*(t₀+1))]

/-- Every sufficiently large full fitted frame in this family enjoys
the lower estimate. Existence of those fits is a separate problem. -/
theorem fittedLower (ht : 0 < t₀) :
    ∀ᶠ r : ℕ in atTop, ∀ f : Frame (r^12), Full f t₀ →
      0 < a (r^12) ∧ f.fit - 1/60 - log (Nat.factorial (r^12)) ≤ u (r^12) := by
  obtain ⟨hk,strict,P⟩ := constants ht
  have top : Tendsto (fun r : ℕ => r^2) atTop atTop :=
    tendsto_atTop_mono (fun r => show r ≤ r^2 by nlinarith [Nat.zero_le r]) tendsto_id
  have E := Frame.eventualBase (C:=exp (4*(t₀+1))) (c:=exp (-(4*(t₀+1))))
    (δ:=exp (-(t₀+1))) (k:=safeK t₀) P
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (Frame.allowanceCoeff (exp (4*(t₀+1))) (exp (-(4*(t₀+1)))) (safeK t₀)))
  have F := fullLower ht (show t₀ < t₀+1 by linarith) hk strict
    (show (0:ℝ) < 1/600 by norm_num) (by norm_num) (1/120)
  filter_upwards [top.eventually E,top.eventually grow,F] with r B big main
  have endgame : (schedule (t₀+1) (safeK t₀) r).terminal (r^12) (1/120) := by
    intro f A eq clear
    exact (B _ f eq A clear).bound A clear (by rw [eq]; exact big)
  intro f h
  obtain ⟨pos,low⟩ := main endgame f h
  exact ⟨pos,by linarith only [low]⟩

structure ThreeInputs (b : ℕ → ℝ) (t₀ : ℝ) : Prop where
  positive : 0 < t₀
  board : ∃ C c : ℝ, 0 < c ∧ ∀ᶠ j in atTop,
    Trial (size j - 1) C c (b (j+1) - 2*b j)
  markers : ∀ l : ℕ, 1 ≤ l → ∀ᶠ j in atTop,
    0 < a (size j) → Nonempty (HistCert (size j) (b j) l)
  initial : ∃ᶠ j in atTop, Initial ((size j)^12) (b (j*12)) t₀

theorem ThreeInputs.toOpen (h : ThreeInputs b t₀) : OpenInputs b t₀ (t₀+1) (safeK t₀) := by
  obtain ⟨hk,lt,P⟩ := constants h.positive
  exact ⟨h.positive,by linarith,hk,lt,h.board,h.markers,h.initial,P⟩

theorem ThreeInputs.conditionalTarget (h : ThreeInputs b t₀) : ¬ (
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / ((n.factorial : ℝ) / c ^ n)) atTop (nhds 1)) :=
  h.toOpen.conditionalTarget

end Cloitre
end
end PartComplete

-- FitCore.lean
section PartFitCore
/-! Full-board variables in the centered coordinates used by the deletion estimate. -/
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

abbrev Diag (n : ℕ) := Fin (2*n-1) ⊕ Fin (2*n-1)
def prices (x : Label n → ℝ) (b : Finset (Label n)) := exp (along x b) / n
def slacks (x : Label n → ℝ) : Label n → ℝ
  | .inl _ => 0
  | .inr l => exp (x (.inr l))

def objective (x : Label n → ℝ) :=
  (∑ b ∈ support (univ : Finset (Square n)), prices x b) +
    (∑ l : Diag n, exp (x (.inr l))) - ∑ i, x i

structure Reference (W : Fin n → Fin n → ℝ) : Prop where
  lower : ∀ i j, 1/5 ≤ (n:ℝ)*W i j
  upper : ∀ i j, (n:ℝ)*W i j ≤ 6/5
  row : ∀ i, ∑ j, W i j = 1
  col : ∀ j, ∑ i, W i j = 1
  diag : ∀ l : Diag n, (∑ i, ∑ j, if Sum.inr l ∈ labels (i,j) then W i j else 0) ≤ 4/5

theorem along_xy (x : Label n → ℝ) (i j : Fin n) :
    along x (labels (i,j)) = x (rowTag i) + x (colTag j) +
      x (.inr (.inl (diff (i,j)))) + x (.inr (.inr (plus (i,j)))) := by
  simp [along,labels,rowTag,colTag,add_assoc]

end QD.Queens.StartFit
end
end PartFitCore

-- FitSums.lean
section PartFitSums
/-! Full-board sums in the original label universe. -/
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

theorem cells (p : Finset (Label n) → ℝ) :
    (∑ b ∈ support (univ : Finset (Square n)), p b) = ∑ i, ∑ j, p (labels (i,j)) := by
  rw [support,sum_image labelsInjective.injOn,Fintype.sum_prod_type]

theorem load_xy (p : Finset (Label n) → ℝ) (l : Label n) :
    load (support univ) p l = ∑ i, ∑ j, if l ∈ labels (i,j) then p (labels (i,j)) else 0 := by
  rw [load,star,sum_filter,cells]

theorem load_row (p : Finset (Label n) → ℝ) (i : Fin n) :
    load (support univ) p (rowTag i) = ∑ j, p (labels (i,j)) := by
  rw [load_xy,sum_comm]
  simp [rowTag,labels]

theorem load_col (p : Finset (Label n) → ℝ) (j : Fin n) :
    load (support univ) p (colTag j) = ∑ i, p (labels (i,j)) := by
  rw [load_xy]
  simp [colTag,labels]

theorem diag_unique (i : Fin n) (l : Diag n) : ∀ j k : Fin n,
    Sum.inr l ∈ labels (i,j) → Sum.inr l ∈ labels (i,k) → j = k := by
  intro j k a b
  rcases l with l|l <;> simp [labels,Fin.ext_iff,diff,plus] at a b ⊢ <;> omega

private theorem diagSum {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f g : α → β) (hf : Function.Injective f) (hg : Function.Injective g)
    (u : β ⊕ β → ℝ) :
    (∑ i, (|u (.inl (f i))| + |u (.inr (g i))|)) ≤ ∑ j, |u j| := by
  rw [sum_add_distrib, Fintype.sum_sum_type]
  apply add_le_add
  · rw [← sum_image (f:=fun i => |u (.inl i)|) hf.injOn]
    exact sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
  · rw [← sum_image (f:=fun i => |u (.inr i)|) hg.injOn]
    exact sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _

theorem diagRow (x : Label n → ℝ) (i : Fin n) :
    (∑ j, (|x (.inr (.inl (diff (i,j))))| + |x (.inr (.inr (plus (i,j))))|)) ≤
      ∑ l : Diag n, |x (.inr l)| := by
  apply diagSum (fun j => diff (i,j)) (fun j => plus (i,j)) _ _ (fun l => x (.inr l))
  all_goals intro j k h; simp [Fin.ext_iff,diff,plus] at h ⊢; omega

theorem diagCol (x : Label n → ℝ) (j : Fin n) :
    (∑ i, (|x (.inr (.inl (diff (i,j))))| + |x (.inr (.inr (plus (i,j))))|)) ≤
      ∑ l : Diag n, |x (.inr l)| := by
  apply diagSum (fun i => diff (i,j)) (fun i => plus (i,j)) _ _ (fun l => x (.inr l))
  all_goals intro i k h; simp [Fin.ext_iff,diff,plus] at h ⊢; omega

end QD.Queens.StartFit
end
end PartFitSums

-- Coercive.lean
section PartCoercive
/-! A strictly feasible trial measure controls every cell log and diagonal log
on the initial sublevel. No stationarity assumption enters these bounds. -/
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

def embed (W : Fin n → Fin n → ℝ) : Finset (Label n) → ℝ :=
  Function.extend labels (fun u => W u.1 u.2) (fun _ => 0)

lemma on_grid (W : Fin n → Fin n → ℝ) (i j : Fin n) : embed W (labels (i,j)) = W i j :=
  labelsInjective.extend_apply (fun u => W u.1 u.2) _ (i,j)

lemma tangentCost (u a : ℝ) (h : 1/5 ≤ a) (k : a ≤ 6/5) :
    |u| ≤ 5*(exp u - a*u) := by
  rcases le_total u 0 with hu|hu
  · rw [abs_of_nonpos hu]
    linarith only [mul_le_mul_of_nonpos_right h hu, exp_pos u]
  rw [abs_of_nonneg hu]
  have z : u ≤ exp u / exp 1 := by rw [← exp_sub]; linarith only [add_one_le_exp (u-1)]
  have l := (le_div_iff₀ (exp_pos 1)).mp z
  linarith only [l,hu,mul_le_mul_of_nonneg_left (add_one_le_exp 1) hu,
    mul_le_mul_of_nonneg_right k hu]

variable {W : Fin n → Fin n → ℝ}

lemma refAxis (ref : Reference W) (l : Fin n ⊕ Fin n) :
    load (support univ) (embed W) (.inl l) = 1 := by
  rcases l with i|j
  · change load _ _ (rowTag i) = _
    simp only [load_row,on_grid,ref.row]
  · change load _ _ (colTag j) = _
    simp only [load_col,on_grid,ref.col]

def unused (W : Fin n → Fin n → ℝ) (l : Diag n) :=
  1 - load (support univ) (embed W) (.inr l)

theorem refSlack (ref : Reference W) (hn : 0 < (n:ℝ)) (l : Diag n) :
    1/5 ≤ unused W l ∧ unused W l ≤ 6/5 := by
  unfold unused
  rw [load_xy]
  simp only [on_grid]
  have nn (i j) : 0 ≤ W i j := nonneg_of_mul_nonneg_right
    (le_trans (by norm_num) (ref.lower i j)) hn
  have pos : 0 ≤ ∑ i, ∑ j, if Sum.inr l ∈ labels (i,j) then W i j else 0 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => ite_nonneg (nn i j) le_rfl
  constructor <;> linarith only [pos,ref.diag l]

theorem linearValue (ref : Reference W) (x : Label n → ℝ) :
    (∑ i, x i) = (∑ b ∈ support (univ : Finset (Square n)), embed W b * along x b) +
       ∑ l : Diag n, unused W l * x (.inr l) := by
  rw [← dot_load, Fintype.sum_sum_type, Fintype.sum_sum_type
    (fun i => x i * load (support univ) (embed W) i),add_assoc,← sum_add_distrib]
  congr 1
  · simp only [refAxis ref,mul_one]
  · apply sum_congr rfl
    intro l _
    unfold unused
    ring

def cellCost (x : Label n → ℝ) := ∑ i, ∑ j, |along x (labels (i,j))|
def diagCost (x : Label n → ℝ) := ∑ l : Diag n, |x (.inr l)|

theorem sublevel (ref : Reference W) (hn : 0 < (n:ℝ)) (x : Label n → ℝ)
    (low : objective x ≤ 5*n) :
    cellCost x + (n:ℝ)*diagCost x ≤ 25*(n:ℝ)*n := by
  have cb (b) (hb : b ∈ support (univ : Finset (Square n))) :
      |along x b| ≤ 5*(n:ℝ)*(prices x b - embed W b*along x b) := by
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hb
    rw [on_grid,prices]
    refine (tangentCost _ _ (ref.lower i j) (ref.upper i j)).trans_eq ?_
    field_simp
  have c := sum_le_sum cb
  rw [cells,← mul_sum,sum_sub_distrib] at c
  have ds (l : Diag n) : |x (.inr l)| ≤ 5*(exp (x (.inr l)) - unused W l*x (.inr l)) :=
    tangentCost _ _ (refSlack ref hn l).1 (refSlack ref hn l).2
  have d := sum_le_sum (s:=univ) (fun l _ => ds l)
  rw [← mul_sum,sum_sub_distrib] at d
  rw [objective,linearValue ref] at low
  unfold cellCost diagCost
  linarith only [c,mul_le_mul_of_nonneg_left d hn.le, mul_le_mul_of_nonneg_left low hn.le]

theorem zeroCost (hn : 0 < (n:ℝ)) :
    objective (fun _ : Label n => (0:ℝ)) ≤ 5*n := by
  rw [objective,cells]
  simp only [prices,along,sum_const_zero,exp_zero,sum_const,card_univ,
    Fintype.card_fin,Fintype.card_sum,nsmul_eq_mul,sub_zero]
  have h : (n:ℝ)*(1/(n:ℝ)) = 1 := by field_simp
  have size : (↑(2*n-1) : ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast Nat.sub_le (2*n) 1
  rw [h]
  simp only [Nat.cast_add,mul_one]
  linarith only [size]

end QD.Queens.StartFit
end
end PartCoercive

-- GaugeBox.lean
section PartGaugeBox
/-! A common sublevel in the equal-means gauge is bounded.
For compactness the bound may depend on n. The mean estimates below
are uniform and will sharpen the box at a minimizer. -/
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

def rowSum (x : Label n → ℝ) := ∑ i, x (rowTag i)
def colSum (x : Label n → ℝ) := ∑ i, x (colTag i)

def shift (x : Label n → ℝ) (t : ℝ) : Label n → ℝ
  | .inl (.inl i) => x (rowTag i) + t
  | .inl (.inr i) => x (colTag i) - t
  | .inr l => x (.inr l)

theorem shift_axes (x : Label n → ℝ) (t : ℝ) :
    rowSum (shift x t) = rowSum x + (n:ℝ)*t ∧
    colSum (shift x t) = colSum x - (n:ℝ)*t := by
  simp [rowSum,colSum,rowTag,colTag,shift,sum_add_distrib,sum_sub_distrib,nsmul_eq_mul]

theorem shift_value (x : Label n → ℝ) (t : ℝ) :
    objective (shift x t) = objective x := by
  have eh (i j : Fin n) : along (shift x t) (labels (i,j)) = along x (labels (i,j)) := by
    rw [along_xy,along_xy]
    simp only [rowTag,colTag,shift]
    ring
  have total (u : Label n → ℝ) :
      ∑ i, u i = rowSum u + colSum u + ∑ l : Diag n, u (.inr l) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type (fun i : Fin n ⊕ Fin n => u (.inl i))]
    rfl
  rw [objective,objective,cells,cells,total,total,(shift_axes x t).1,(shift_axes x t).2]
  simp only [prices,eh,shift]
  ring

theorem normalize (hn : 0 < (n:ℝ)) (x : Label n → ℝ) :
    ∃ y : Label n → ℝ, rowSum y = colSum y ∧ objective y = objective x := by
  let t := (colSum x-rowSum x)/(2*(n:ℝ))
  refine ⟨shift x t,?_,shift_value _ _⟩
  rw [(shift_axes x t).1,(shift_axes x t).2]
  unfold t
  field_simp
  ring

lemma coreBound (x : Label n → ℝ) (i j : Fin n) :
    |x (rowTag i) + x (colTag j)| ≤ |along x (labels (i,j))| +
      (|x (.inr (.inl (diff (i,j))))| + |x (.inr (.inr (plus (i,j))))|) := by
  rw [along_xy]
  generalize x (rowTag i) + x (colTag j) = a
  generalize x (.inr (.inl (diff (i,j)))) = b
  generalize x (.inr (.inr (plus (i,j)))) = c
  rw [show |a| = |(a+b+c) - (b+c)| by ring_nf]
  exact (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))

theorem axesCost (x : Label n → ℝ)
    (bound : cellCost x + (n:ℝ)*diagCost x ≤ 25*(n:ℝ)*n) :
    (∑ i, ∑ j, |x (rowTag i) + x (colTag j)|) ≤ 25*(n:ℝ)*n := by
  refine le_trans ?_ bound
  unfold cellCost
  rw [show (n:ℝ)*diagCost x = ∑ _i : Fin n, diagCost x by simp [nsmul_eq_mul],
    ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := sum_le_sum (s:=univ) (fun j _ => coreBound x i j)
  rw [sum_add_distrib] at h
  exact h.trans (add_le_add le_rfl (diagRow x i))

theorem means (hn : 0 < (n:ℝ)) (x : Label n → ℝ) (eq : rowSum x = colSum x)
    (bound : (∑ i, ∑ j, |x (rowTag i) + x (colTag j)|) ≤ 25*(n:ℝ)*n) :
    |rowSum x| ≤ 25/2*n ∧ |colSum x| ≤ 25/2*n := by
  have h : |∑ i, ∑ j, (x (rowTag i) + x (colTag j))| ≤ 25*(n:ℝ)*n :=
    (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun i _ => abs_sum_le_sum_abs _ _).trans bound)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at h
  change |(n:ℝ)*rowSum x + (n:ℝ)*colSum x| ≤ _ at h
  rw [← eq,←mul_add,abs_mul,abs_of_pos hn,mul_comm (25*(n:ℝ))] at h
  have v := le_of_mul_le_mul_left h hn
  rw [← eq]
  rw [abs_le] at v
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [v]

theorem diagBound (hn : 0 < (n:ℝ)) (x : Label n → ℝ)
    (bound : cellCost x + (n:ℝ)*diagCost x ≤ 25*(n:ℝ)*n) :
    diagCost x ≤ 25*(n:ℝ) := by
  have h : 0 ≤ cellCost x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  apply le_of_mul_le_mul_left _ hn
  linarith only [h,bound]

private lemma axisBox (hn : 0 < (n:ℝ)) (a : ℝ) (b : Fin n → ℝ)
    (bound : (∑ i, |a + b i|) ≤ 25*(n:ℝ)*n)
    (other : |∑ i, b i| ≤ 25/2*n) :
    |a| ≤ 25*(n:ℝ) + 25/2 := by
  have h := (abs_sum_le_sum_abs _ _).trans bound
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have y := abs_sub ((n:ℝ)*a + ∑ i, b i) (∑ i, b i)
  rw [add_sub_cancel_right,abs_mul,abs_of_pos hn] at y
  apply le_of_mul_le_mul_left _ hn
  linarith only [y,h,other]

theorem boxBound {W : Fin n → Fin n → ℝ} (ref : Reference W) (hn : 0 < (n:ℝ))
    (x : Label n → ℝ) (eq : rowSum x = colSum x) (low : objective x ≤ 5*n) :
    ∀ l, |x l| ≤ 25*(n:ℝ)+25/2 := by
  have h := sublevel ref hn x low
  have b := axesCost x h
  obtain ⟨r,c⟩ := means hn x eq b
  rintro ((i|j)|l)
  · apply axisBox hn _ (fun j => x (colTag j)) _ c
    exact (single_le_sum (f:=fun i => ∑ j, |x (rowTag i)+x (colTag j)|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)).trans b
  · apply axisBox hn _ (fun i => x (rowTag i)) _ r
    rw [sum_comm] at b
    have d := (single_le_sum (f:=fun j => ∑ i, |x (rowTag i)+x (colTag j)|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ j)).trans b
    simpa only [add_comm,colTag] using d
  · have d := diagBound hn x h
    have p : |x (.inr l)| ≤ diagCost x :=
      single_le_sum (f:=fun i : Diag n => |x (.inr i)|) (fun _ _ => abs_nonneg _) (mem_univ l)
    linarith only [p,d]

end QD.Queens.StartFit
end
end PartGaugeBox

-- TrialBands.lean
section PartTrialBands
/-! A strictly feasible reference for boards whose order is divisible
by four. In each displaced diagonal the two band boundaries account for
at most two changes per unit of displacement. -/

noncomputable section
namespace QD.Queens.StartFit
open Finset
variable {n h k : ℕ}

private def mark (i t : ℕ) : ℝ := if i < t then 1 else 0

private lemma mark_sum (t : ℕ) (ht : t ≤ n) :
    ∑ i : Fin n, mark i.val t = (t:ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => mark i t)]
  unfold mark
  rw [sum_boole]
  have e : (range n).filter (fun i => i < t) = range t := by
    ext x
    simp only [mem_filter,mem_range]
    omega
  rw [e,card_range]

private lemma shift_sum (t k : ℕ) (ht : t ≤ n) :
    ∑ i : Fin n, mark (i.val+k) t = ((t-k:ℕ):ℝ) := by
  apply Eq.trans _ (mark_sum _ (le_trans (Nat.sub_le _ k) ht))
  refine sum_congr rfl fun i _ => ?_
  unfold mark
  simp only [show i.val + k < t ↔ i.val < t-k by omega]

private def band (h i : ℕ) : ℝ := if i < h then 1 else if i < 3*h then -1 else 1

private lemma band_sum (eq : n = 4*h) : (∑ i : Fin n, band h i.val) = 0 := by
  have e (i : ℕ) : band h i = 1 + 2 * mark i h - 2 * mark i (3*h) := by
    unfold band mark
    split_ifs <;> norm_num
    all_goals omega
  simp only [e,sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mark_sum h (show h ≤ n by omega),
    mark_sum (3*h) (show 3*h ≤ n by omega)]
  rw [eq]
  push_cast
  ring

private lemma band_rev (eq : n = 4*h) (i : Fin n) : band h i.rev.val = band h i.val := by
  simp only [band, Fin.val_rev]
  split_ifs <;> first | rfl | omega

private def cost (h i j : ℕ) := 5 - band h i * band h j

private lemma cost_bounds (h i j : ℕ) : 1 ≤ cost h i j ∧ cost h i j ≤ 6 := by
  unfold cost band
  split_ifs <;> norm_num

private lemma cost_shift (h i k : ℕ) : cost h i (i+k) ≤
    4 + 2*(mark i h - mark (i+k) h) + 2*(mark i (3*h) - mark (i+k) (3*h)) := by
  unfold cost band mark
  split_ifs <;> norm_num <;> omega

private def budget (n h i k : ℕ) :=
    4*mark (i+k) n + 2*(mark i h - mark (i+k) h) +
      2*(mark i (3*h) - mark (i+k) (3*h))

private lemma budget_nonneg (n h i k : ℕ) : 0 ≤ budget n h i k := by
  have m (t : ℕ) : 0 ≤ mark i t - mark (i+k) t := by
    unfold mark
    split_ifs <;> norm_num
    omega
  have z : 0 ≤ mark (i+k) n := by unfold mark; split <;> norm_num
  unfold budget
  linarith only [m h,m (3*h),z]

private lemma budget_sum (eq : n = 4*h) (lo : k ≤ n) :
    (∑ i : Fin n, budget n h i.val k) ≤ 4*(n:ℝ) := by
  simp only [budget,sum_add_distrib,←mul_sum,sum_sub_distrib,
    shift_sum n k (le_refl n),mark_sum h (show h ≤ n by omega),
    shift_sum h k (show h ≤ n by omega),mark_sum (3*h) (show 3*h ≤ n by omega),
    shift_sum (3*h) k (show 3*h ≤ n by omega)]
  have en : ((n-k:ℕ):ℝ) + k = n := by exact_mod_cast Nat.sub_add_cancel lo
  have g (t : ℕ) : (t:ℝ) ≤ ((t-k:ℕ):ℝ) + k := by
    exact_mod_cast (show t ≤ t-k+k by omega)
  linarith only [en,g h,g (3*h)]

private lemma shift_bound (eq : n = 4*h) (lo : k ≤ n) :
    (∑ i : Fin n, ∑ j : Fin n, if i.val + k = j.val then cost h i.val j.val else 0) ≤
    4*(n:ℝ) := by
  refine le_trans (sum_le_sum ?_) (budget_sum eq lo)
  intro i _
  by_cases hk : i.val + k < n
  · let j : Fin n := ⟨i.val + k,hk⟩
    rw [sum_eq_single j]
    · have hp : mark (i.val+k) n = 1 := if_pos hk
      rw [if_pos (show i.val + k = j.val from rfl),budget,hp,mul_one]
      exact cost_shift h i.val k
    · intro l _ ne
      exact if_neg (fun e => ne (Fin.ext e.symm))
    · simp
  · have ne (j : Fin n) : i.val + k ≠ j.val := by omega
    simp only [ne,if_false,sum_const_zero]
    exact budget_nonneg _ _ _ _

private lemma diff_bound (eq : n = 4*h) (l : Fin (2*n-1)) :
    (∑ i : Fin n, ∑ j : Fin n, if l = diff (i,j) then cost h i.val j.val else 0) ≤
    4*(n:ℝ) := by
  by_cases lo : l.val ≤ n-1
  · have e (i j : Fin n) : l = diff (i,j) ↔ i.val+(n-1-l.val)=j.val := by
      rw [Fin.ext_iff]
      simp only [diff]
      omega
    simp only [e]
    exact shift_bound eq (by omega)
  · have e (i j : Fin n) : l = diff (i,j) ↔ j.val+(l.val-(n-1))=i.val := by
      rw [Fin.ext_iff]
      simp only [diff]
      omega
    rw [sum_comm]
    have symm (i j : ℕ) : cost h i j = cost h j i := by unfold cost; rw [mul_comm]
    simp only [e]
    refine le_trans (le_of_eq ?_) (shift_bound eq (show l.val-(n-1) ≤ n by omega))
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [symm]

private lemma diag_bound (eq : n = 4*h) (l : Diag n) :
    (∑ i : Fin n, ∑ j : Fin n, if Sum.inr l ∈ labels (i,j) then cost h i.val j.val else 0)
    ≤ 4*(n:ℝ) := by
  rcases l with l|l
  · simpa only [labels,mem_insert,Sum.inr.injEq,Sum.inr_ne_inl,Sum.inl_ne_inr,
      mem_singleton,Sum.inl.injEq,or_false,false_or] using diff_bound eq l
  · refine le_trans (le_of_eq ?_) (diff_bound eq l)
    refine sum_congr rfl fun i _ => Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
    change _ = if l = diff (i,j.rev) then cost h i.val j.rev.val else 0
    have e : diff (i,j.rev) = plus (i,j) := by
      ext
      simp only [diff,plus,Fin.val_rev]
      omega
    unfold cost
    rw [band_rev eq j,e]
    simp [labels]

/-- A positive, doubly stochastic reference with diagonal slack at least 1/5. -/
theorem trial_exists {n : ℕ} (hn : 0 < n) (div : 4 ∣ n) :
    ∃ W : Fin n → Fin n → ℝ, Reference W := by
  obtain ⟨h,eq⟩ := div
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  let W (i j : Fin n) := cost h i.val j.val / (5*(n:ℝ))
  have scale (i j : Fin n) : (n:ℝ)*W i j = cost h i.val j.val / 5 := by
    unfold W
    field_simp
  have row (i : Fin n) : ∑ j, W i j = 1 := by
    unfold W cost
    simp only [div_eq_mul_inv,←sum_mul]
    rw [sum_sub_distrib,←mul_sum,band_sum eq]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_zero,sub_zero]
    field_simp
  refine ⟨W,⟨?_,?_,row,?_,?_⟩⟩
  · intro i j
    rw [scale]
    exact div_le_div_of_nonneg_right (cost_bounds _ _ _).1 (by norm_num)
  · intro i j
    rw [scale]
    exact div_le_div_of_nonneg_right (cost_bounds _ _ _).2 (by norm_num)
  · intro j
    refine Eq.trans ?_ (row j)
    refine sum_congr rfl fun i _ => ?_
    unfold W cost
    rw [mul_comm]
  · intro l
    have e (i j : Fin n) : (if Sum.inr l ∈ labels (i,j) then W i j else 0) =
        (if Sum.inr l ∈ labels (i,j) then cost h i.val j.val else 0) / (5*(n:ℝ)) := by
      split <;> simp [W]
    simp only [e,div_eq_mul_inv,←sum_mul]
    rw [←div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < 5*(n:ℝ))]
    linarith only [diag_bound eq l]
end QD.Queens.StartFit
end
end PartTrialBands

-- BFitLine.lean
section PartBFitLine
/-! A balanced line has mean exponential one. Global log estimates on
the opposite axis and the diagonals therefore control its axis coordinate. -/
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

theorem lineCeiling {a : ℝ} (hn : 0 < (n : ℝ)) (r y d : Fin n → ℝ)
    (line : (∑ i, exp (r i)/(n:ℝ)) = 1)
    (mean : -(25/2)*(n:ℝ) ≤ ∑ i, y i)
    (cost : (∑ i, d i) ≤ 25*(n:ℝ))
    (point : ∀ i, a + y i + 1 ≤ exp (r i) + d i) : a ≤ 75/2 := by
  have E := congrArg (fun z : ℝ => z*(n:ℝ)) line
  simp only [sum_mul,div_mul_cancel₀ _ hn.ne',one_mul] at E
  have h := sum_le_sum (s:=univ) (fun i _ => point i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ hn
  linarith only [E,mean,cost,h]

theorem lineFloor {a : ℝ} (hn : 0 < (n : ℝ)) (r : Fin n → ℝ)
    (line : (∑ i, exp (r i)/(n:ℝ)) = 1)
    (point : ∀ i, r i ≤ a+75/2) : -(75/2) ≤ a := by
  have h : 1 ≤ exp (a+75/2) := calc
    _ = _ := line.symm
    _ ≤ ∑ _i : Fin n, exp (a+75/2)/(n:ℝ) := by
      exact sum_le_sum fun i _ => div_le_div_of_nonneg_right
        (exp_le_exp.mpr (point i)) hn.le
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
  linarith only [one_le_exp_iff.mp h]

theorem diagFloor {a p : ℝ} (bal : exp a + p = 1) (hi : p ≤ exp (a+75)) :
    -76 ≤ a := by
  have h : 1 ≤ exp (a+76) := calc
    _ = _ := bal.symm
    _ ≤ exp (a+75) + exp (a+75) := add_le_add (exp_le_exp.mpr (by linarith)) hi
    _ = exp (a+75)*(1+1) := by ring
    _ ≤ exp (a+75)*exp 1 := mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1;ring
  linarith only [one_le_exp_iff.mp h]

theorem linePoint (x : Label n → ℝ) (i j : Fin n) :
    x (rowTag i) + x (colTag j) + 1 ≤ exp (along x (labels (i,j))) +
      (|x (.inr (.inl (diff (i,j))))| + |x (.inr (.inr (plus (i,j))))|) := by
  rw [along_xy]
  have h := add_one_le_exp (x (rowTag i) + x (colTag j) +
    x (.inr (.inl (diff (i,j)))) + x (.inr (.inr (plus (i,j)))))
  linarith only [h,neg_le_abs (x (.inr (.inl (diff (i,j))))),
    neg_le_abs (x (.inr (.inr (plus (i,j)))))]

theorem pointDiag (x : Label n → ℝ) (rows : ∀ i, x (rowTag i) ≤ 75/2)
    (cols : ∀ j, x (colTag j) ≤ 75/2) (diags : ∀ l : Diag n, x (.inr l) ≤ 0)
    (l : Diag n) (i j : Fin n) (h : Sum.inr l ∈ labels (i,j)) :
    prices x (labels (i,j)) ≤ exp (x (.inr l) + 75) / n := by
  unfold prices
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [exp_le_exp,along_xy]
  rcases l with l|l
  · simp [labels] at h
    subst l
    linarith only [rows i,cols j,diags (.inr (plus (i,j)))]
  · simp [labels] at h
    subst l
    linarith only [rows i,cols j,diags (.inl (diff (i,j)))]

end QD.Queens.StartFit
end
end PartBFitLine

-- BoundFit.lean
section PartBoundFit
/-! A bound of 76 in the centered coordinates of every balanced full fit
satisfying the aggregate estimates. The constant is independent of size. -/
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

theorem diagonalLoad (hn : 0 < (n : ℝ)) (x : Label n → ℝ)
    (rows : ∀ i, x (rowTag i) ≤ 75/2) (cols : ∀ j, x (colTag j) ≤ 75/2)
    (diags : ∀ l : Diag n, x (.inr l) ≤ 0) (l : Diag n) :
    load (support univ) (prices x) (.inr l) ≤ exp (x (.inr l) + 75) := by
  let c := exp (x (.inr l) + 75) / (n:ℝ)
  rw [load_xy]
  calc
    _ ≤ ∑ _i : Fin n, c := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter]
      let s := univ.filter (fun j : Fin n => Sum.inr l ∈ labels (i,j))
      have hc : s.card ≤ 1 := card_le_one.mpr (fun j h k g =>
        diag_unique i l j k (mem_filter.mp h).2 (mem_filter.mp g).2)
      have hh : (s.card:ℝ) ≤ 1 := by exact_mod_cast hc
      refine (sum_le_card_nsmul s _ c (fun j h =>
        pointDiag x rows cols diags l i j (mem_filter.mp h).2)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_of_le_one_left (by unfold c; positivity) hh
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold c
      field_simp

theorem uniform (hn : 0 < n) (x : Label n → ℝ)
    (bal : QD.balance (support (univ : Finset (Square n))) (prices x) (slacks x))
    (means : -(25/2)*(n:ℝ) ≤ ∑ i, x (rowTag i) ∧ -(25/2)*(n:ℝ) ≤ ∑ i, x (colTag i))
    (d : (∑ l : Diag n, |x (.inr l)|) ≤ 25*(n:ℝ)) : ∀ i, |x i| ≤ 76 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have row (i : Fin n) : (∑ j, exp (along x (labels (i,j))) / n) = 1 := by
    have H := bal (rowTag i)
    rw [load_row] at H
    simpa only [rowTag,slacks,zero_add,prices] using H
  have col (j : Fin n) : (∑ i, exp (along x (labels (i,j))) / n) = 1 := by
    have H := bal (colTag j)
    rw [load_col] at H
    simpa only [colTag,slacks,zero_add,prices] using H
  have diag (l : Diag n) : x (.inr l) ≤ 0 := by
    have H := bal (.inr l)
    rw [slacks] at H
    have nn : 0 ≤ load (support univ) (prices x) (.inr l) :=
      sum_nonneg fun _ _ => div_nonneg (exp_pos _).le hn'.le
    exact exp_le_one_iff.mp (by linarith only [H, nn])
  have rh (i : Fin n) : x (rowTag i) ≤ 75/2 :=
    lineCeiling hn' _ _ _ (row i) means.2 ((diagRow x i).trans d) (linePoint x i)
  have ch (j : Fin n) : x (colTag j) ≤ 75/2 := by
    refine lineCeiling hn' _ _ _ (col j) means.1 ((diagCol x j).trans d) ?_
    intro i
    rw [add_comm (x (colTag j))]
    exact linePoint x i j
  rintro ((i|j)|l)
  · change |x (rowTag i)| ≤ 76
    have lo : -(75/2) ≤ x (rowTag i) := by
      refine lineFloor hn' _ (row i) (fun j => ?_)
      rw [along_xy]
      linarith only [ch j,diag (.inl (diff (i,j))),diag (.inr (plus (i,j)))]
    rw [abs_le]
    constructor <;> linarith only [rh i,lo]
  · change |x (colTag j)| ≤ 76
    have lo : -(75/2) ≤ x (colTag j) := by
      refine lineFloor hn' _ (col j) (fun i => ?_)
      rw [along_xy]
      linarith only [rh i,diag (.inl (diff (i,j))),diag (.inr (plus (i,j)))]
    rw [abs_le]
    constructor <;> linarith only [ch j,lo]
  · rw [abs_le]
    exact ⟨diagFloor (bal (.inr l)) (diagonalLoad hn' x rh ch diag l),
      (diag l).trans (by norm_num)⟩

end QD.Queens.StartFit
end
end PartBoundFit

-- Stationary.lean
section PartStationary
/-! Exact variation of the scaled full-board objective in one coordinate.
A finite move by minus the logarithm of the total mass proves balance. -/

noncomputable section
namespace QD.Queens.StartFit
open Real Finset
variable {n : ℕ}

private lemma optimal_mass (w : ℝ) (low : ∀ t : ℝ, t ≤ (exp t - 1) * w) : w = 1 := by
  have hw : 0 < w := by
    by_contra! h
    have H := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (one_le_exp_iff.mpr zero_le_one)) h
    linarith only [H,low 1]
  have z := low (-log w)
  rw [exp_neg, exp_log hw, sub_mul, inv_mul_cancel₀ hw.ne', one_mul] at z
  by_contra h
  linarith only [z, log_lt_sub_one_of_pos hw h]

private def bump (x : Label n → ℝ) (i : Label n) (t : ℝ) (j : Label n) : ℝ :=
  x j + if i = j then t else 0

private lemma cell_shift (x : Label n → ℝ) (i : Label n) (t : ℝ)
    (b : Finset (Label n)) :
    prices (bump x i t) b = prices x b + (exp t - 1) * (if i ∈ b then prices x b else 0) := by
  unfold prices along bump
  rw [sum_add_distrib, sum_ite_eq b i (fun _ => t)]
  split
  · rw [exp_add]; ring
  · simp

private lemma slack_shift (x : Label n → ℝ) (i : Label n) (t : ℝ) :
    (∑ l : Diag n, exp (bump x i t (.inr l))) =
      (∑ l : Diag n, exp (x (.inr l))) + (exp t - 1) * slacks x i := by
  cases i with
  | inl a => simp [bump, slacks]
  | inr a =>
    have H (l : Diag n) : exp (bump x (.inr a) t (.inr l)) =
        exp (x (.inr l)) + if a = l then (exp t - 1) * exp (x (.inr l)) else 0 := by
      simp only [bump, Sum.inr.injEq]
      split
      · rw [exp_add]; ring
      · simp
    simp_rw [H]
    rw [sum_add_distrib, sum_ite_eq]
    simp [slacks]

theorem stationary (x : Label n → ℝ) (opt : ∀ y : Label n → ℝ, objective x ≤ objective y) :
    balance (support (univ : Finset (Square n))) (prices x) (slacks x) := by
  intro i
  apply optimal_mass
  intro t
  have E := opt (bump x i t)
  unfold objective at E
  simp_rw [cell_shift] at E
  have total : (∑ j, bump x i t j) = (∑ j, x j) + t := by
    unfold bump
    rw [sum_add_distrib, sum_ite_eq univ i (fun _ => t), if_pos (mem_univ i)]
  rw [slack_shift, total, sum_add_distrib, ← mul_sum] at E
  rw [load, star, sum_filter, mul_add]
  linarith only [E]

end QD.Queens.StartFit
end
end PartStationary

-- FitFrame.lean
section PartFitFrame
/-! Recover the original unscaled labels, the full frame and its reference. -/

noncomputable section
namespace QD.Queens.StartFit
open Real Finset
variable {n : ℕ}

def unscale (x : Label n → ℝ) (i : Label n) :=
  x i - axisHalf (signed univ univ) i * log (n:ℝ)

def asFrame (x : Label n → ℝ) : Frame n :=
  ⟨univ,univ,univ,prices x,slacks x,unscale x⟩

theorem unscale_prices (hn : 0 < (n:ℝ)) (x : Label n → ℝ) (a : Square n) :
    prices x (labels a) = exp (along (unscale x) (labels a)) := by
  have mask : Masked (univ : Finset (Square n)) univ univ := by simp [Masked]
  have hc : ∑ i ∈ labels a, |signed univ univ i| = 2 :=
    axesCount mask _ (mem_image_of_mem labels (mem_univ a))
  have h : along (unscale x) (labels a) = along x (labels a) - log (n:ℝ) := by
    simp only [along,unscale,axisHalf,div_eq_mul_inv,sum_sub_distrib,← sum_mul,hc]
    ring
  rw [h,exp_sub,exp_log hn,prices]

theorem full (hn : 2 ≤ n) (x : Label n → ℝ)
    (bal : balance (support univ) (prices x) (slacks x))
    (bounds : ∀ i, |x i| ≤ 76) : Plan.Full (asFrame x) 76 := by
  refine ⟨?_,rfl,by simp [Frame.m,asFrame],?_⟩
  · have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    refine ⟨exp (4*76), exp (-(4*76)), exp (-76), 1, ?_⟩
    change Margins univ univ univ (prices x) (slacks x) (unscale x) _ _ _ _
    refine ⟨by simp [Masked],by simpa using hn,one_le_exp_iff.mpr (by norm_num),
      exp_pos _,exp_pos _,zero_lt_one,bal,?_,?_,fun a _ => unscale_prices hp x a,?_,?_⟩
    · intro i hi
      cases i with
      | inl a => rfl
      | inr l => simp [rows,cols,rowTag,colTag] at hi
    · intro i hi
      rcases i with (i|j)|l
      · simp [rows,cols,rowTag,colTag] at hi
      · simp [rows,cols,rowTag,colTag] at hi
      · refine ⟨exp_le_exp.mpr (abs_le.mp (bounds (.inr l))).1, ?_⟩
        simp [slacks,unscale,axisHalf,signed,rows,cols,rowTag,colTag]
    · intro a _
      have h : |along x (labels a)| ≤ 4*76 := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _i ∈ labels a, (76:ℝ) := sum_le_sum (fun i _ => bounds i)
          _ = 4*76 := by simp
      rw [card_univ,Fintype.card_fin,prices]
      exact ⟨div_le_div_of_nonneg_right (exp_le_exp.mpr (abs_le.mp h).1) hp.le,
        div_le_div_of_nonneg_right (exp_le_exp.mpr (abs_le.mp h).2) hp.le⟩
    · intro _ _ _ _
      exact ⟨univ,Subset.rfl,by simp,fun _ _ => ⟨mem_univ _,mem_univ _⟩⟩
  · intro i
    simpa [asFrame, Frame.m,Frame.g,coord,unscale] using bounds i

end QD.Queens.StartFit
end
end PartFitFrame

-- FitFrameRef.lean
section PartFitFrameRef
/-! Exact identification of the objective with the log comparison
reference, including the contribution from every diagonal label. -/

noncomputable section
namespace QD.Queens.StartFit
open Real Finset
variable {n : ℕ}

theorem cell_total (x : Label n → ℝ)
    (bal : balance (support univ) (prices x) (slacks x)) :
    ∑ b ∈ support (univ : Finset (Square n)), prices x b = n := by
  have row (i : Fin n) : (∑ j, prices x (labels (i,j))) = 1 := by
    simpa [load_row,slacks,rowTag] using
      (show slacks x (rowTag i) + (∑ j, prices x (labels (i,j))) = 1 by
        rw [← load_row]; exact bal _)
  rw [cells]
  simp [row]

theorem diag_total (hn : 2 ≤ n) (x : Label n → ℝ)
    (bal : balance (support univ) (prices x) (slacks x)) :
    ∑ l : Diag n, exp (x (.inr l)) = 2*(n:ℝ)-2 := by
  have mass : (∑ i, load (support univ) (prices x) i) = 4*(n:ℝ) := by
    unfold load star
    simp only [sum_filter]
    rw [sum_comm]
    have count (b : Finset (Label n)) (h : b ∈ support univ) :
        (∑ i, if i ∈ b then prices x b else 0) = 4*prices x b := by
      have card : b.card = 4 := (linear univ).1 b h
      rw [sum_ite_mem _ _ (fun _ => prices x b), univ_inter, sum_const, card, nsmul_eq_mul]
      norm_num
    rw [sum_congr rfl count, ← mul_sum,cell_total x bal]
  have slack : (∑ i, slacks x i) = ∑ l : Diag n, exp (x (.inr l)) := by
    rw [Fintype.sum_sum_type]
    simp [slacks]
  have total := sum_congr (s₁:=univ) rfl (fun i _ => bal i)
  rw [sum_add_distrib, slack, mass, sum_const, card_univ, nsmul_eq_mul, mul_one] at total
  have small : 1 ≤ 2*n := by omega
  simp only [Label,Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_sub small,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at total
  linarith only [total]

theorem log_total (x : Label n → ℝ) :
    (∑ i, unscale x i) = (∑ i, x i) - (n:ℝ)*log (n:ℝ) := by
  have axes : (∑ i : Label n, axisHalf (signed univ univ) i) = n := by
    simp [Fintype.sum_sum_type, axisHalf, signed, rows, cols, rowTag, colTag, nsmul_eq_mul]
    ring
  simp only [unscale,sum_sub_distrib,←sum_mul,axes]

theorem reference_eq (hn : 2 ≤ n) (x : Label n → ℝ)
    (bal : balance (support univ) (prices x) (slacks x)) :
    logT n (unscale x) - log (n.factorial:ℝ) = objective x - ((4:ℝ)*n - 2) - n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [objective,cell_total x bal,diag_total hn x bal,logT,log_total,
    log_div (by positivity) (by positivity),log_pow]
  ring

end QD.Queens.StartFit
end
end PartFitFrameRef

-- LiftDefs.lean
section PartLiftDefs
/-! Variational coordinates with a unit ghost at each end of a diagonal family. -/
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

def toLogs (a b : Fin n → ℝ) (s t : ℕ → ℝ) : Label n → ℝ
  | .inl (.inl i) => a i
  | .inl (.inr j) => b j
  | .inr (.inl k) => log (s (k.val+1))
  | .inr (.inr k) => log (t (k.val+1))

def slackSeq (x : Fin (2*n-1) → ℝ) (k : ℕ) :=
  if h : 0 < k ∧ k < 2*n then exp (x ⟨k-1, by omega⟩) else 1

def halves (s : ℕ → ℝ) (k : ℕ) :=
  if k % 2 = 0 then s (k/2) else (s (k/2) + s (k/2+1))/2

def doubleAxis (a : Fin n → ℝ) (i : Fin (2*n)) := a ⟨i.val/2, by omega⟩

def penSum (n : ℕ) (s : ℕ → ℝ) :=
  ∑ k ∈ range (2*n), C2Lift.penalty (s k)

def mass (x : Label n → ℝ) :=
  ∑ i, ∑ j, prices x (labels (i,j))

def entries (x : Label n → ℝ) (i j : Fin n) := prices x (labels (i,j))

def reduced (n : ℕ) (x : Label n → ℝ) := objective x - ((4:ℝ)*n - 2) - n

end QD.Queens.StartFit
end
end PartLiftDefs

-- FitMinimum.lean
section PartFitMinimum
/-! Compactness at each order, followed by dimension-independent bounds.
A witness is chosen at all positive multiples of four. Other orders use
zero coordinates, so the resulting function is total. -/
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

theorem objective_continuous : Continuous (objective (n:=n)) := by
  unfold objective
  refine Continuous.sub (Continuous.add ?_ ?_) ?_
  · refine continuous_finsetSum _ fun b _ => ?_
    exact (Real.continuous_exp.comp (continuous_finsetSum b fun i _ =>
      (continuous_apply i : Continuous (fun x : Label n → ℝ => x i)))).div_const _
  · exact continuous_finsetSum _ fun l _ => Real.continuous_exp.comp (continuous_apply (Sum.inr l))
  · exact continuous_finsetSum _ fun _ _ => continuous_apply _

theorem existsMinimum {W : Fin n → Fin n → ℝ} (ref : Reference W) (hn : 0 < (n:ℝ)) :
    ∃ x : Label n → ℝ, rowSum x = colSum x ∧
      ∀ y : Label n → ℝ, objective x ≤ objective y := by
  let bound := 25*(n:ℝ)+25/2
  let S := Set.Icc (fun _ : Label n => -bound) (fun _ => bound)
  have nonneg : 0 ≤ bound := by unfold bound; positivity
  have origin : (fun _ : Label n => (0:ℝ)) ∈ S :=
    ⟨fun _ => neg_nonpos.mpr nonneg,fun _ => nonneg⟩
  have compact : IsCompact S := isCompact_Icc
  obtain ⟨z,_,minimal⟩ := compact.exists_isMinOn ⟨_,origin⟩ objective_continuous.continuousOn
  obtain ⟨x,eq,ex⟩ := normalize hn z
  refine ⟨x,eq,?_⟩
  intro y
  rw [ex]
  rcases le_total (objective y) (5*n) with h|h
  · obtain ⟨v,e,w⟩ := normalize hn y
    have low := boxBound ref hn v e (w.le.trans h)
    have mem : v ∈ S := ⟨fun i => (abs_le.mp (low i)).1,fun i => (abs_le.mp (low i)).2⟩
    exact (minimal mem).trans w.le
  exact (minimal origin).trans ((zeroCost hn).trans h)

structure Fitted (x : Label n → ℝ) : Prop where
  equal : rowSum x = colSum x
  optimal : ∀ y : Label n → ℝ, objective x ≤ objective y
  balanced : balance (support univ) (prices x) (slacks x)
  bounded : ∀ i, |x i| ≤ 76
  start : Plan.Full (asFrame x) 76
  value : logT n (unscale x) - log (n.factorial:ℝ) = reduced n x

theorem fitted_exists (hn : 0 < n) (div : 4 ∣ n) :
    ∃ x : Label n → ℝ, Fitted x := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h2 : 2 ≤ n := by omega
  obtain ⟨W,ref⟩ := trial_exists hn div
  obtain ⟨x,eq,opt⟩ := existsMinimum ref hn'
  have bal := stationary x opt
  have b := sublevel ref hn' x ((opt _).trans (zeroCost hn'))
  obtain ⟨h,g⟩ := means hn' x eq (axesCost x b)
  have lows : -(25/2)*(n:ℝ) ≤ rowSum x ∧ -(25/2)*(n:ℝ) ≤ colSum x := by
    simp only [neg_mul]
    exact ⟨(abs_le.mp h).1,(abs_le.mp g).1⟩
  have bounds := uniform hn x bal lows (diagBound hn' x b)
  exact ⟨x,eq,opt,bal,bounds,full h2 x bal bounds,reference_eq h2 x bal⟩

def chosen (n : ℕ) : Label n → ℝ :=
  if h : 0 < n ∧ 4 ∣ n then (fitted_exists h.1 h.2).choose else fun _ => 0

theorem chosenFit (hn : 0 < n) (div : 4 ∣ n) : Fitted (chosen n) := by
  rw [chosen,dif_pos (And.intro hn div)]
  exact (fitted_exists hn div).choose_spec

theorem value_unique {x y : Label n → ℝ} (h : Fitted x) (k : Fitted y) :
    reduced n x = reduced n y := by
  rw [reduced,reduced,le_antisymm (h.optimal y) (k.optimal x)]

end QD.Queens.StartFit
end
end PartFitMinimum

-- FitUnique.lean
section PartFitUnique
/-! Pairing the difference of two balance equations with the difference
of their log coordinates forces identical prices and diagonal logs.
Equal axis means then fix the one remaining gauge freedom. -/

noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ} {x y : Label n → ℝ}

private lemma exp_mono_product (a b : ℝ) :
    0 ≤ (exp a - exp b)*(a-b) := by
  rcases le_total a b with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr h)) (sub_nonpos.mpr h)
  · exact mul_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)) (sub_nonneg.mpr h)

private lemma balance_pair (z g : Label n → ℝ)
    (h : balance (support univ) (prices z) (slacks z)) :
    (∑ b ∈ support (univ : Finset (Square n)), prices z b * along g b) +
      (∑ l : Diag n, exp (z (.inr l)) * g (.inr l)) = ∑ i, g i := by
  have E (i : Label n) : g i * load (support univ) (prices z) i + slacks z i * g i = g i := by
    linarith only [congrArg (fun t => g i * t) (h i)]
  have sumE := sum_congr (s₁:=univ) rfl (fun i _ => E i)
  rw [sum_add_distrib, dot_load, Fintype.sum_sum_type (fun i => slacks z i * g i)] at sumE
  simpa only [slacks,zero_mul,sum_const_zero,zero_add] using sumE

theorem balanced_exact (hn : 0 < n)
    (hx : balance (support univ) (prices x) (slacks x))
    (hy : balance (support univ) (prices y) (slacks y)) :
    (∀ i j : Fin n, along x (labels (i,j)) = along y (labels (i,j))) ∧
    (∀ l : Diag n, x (.inr l) = y (.inr l)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let g (i : Label n) := x i - y i
  have diff (b : Finset (Label n)) : along g b = along x b - along y b := by
    simp only [along,g,sum_sub_distrib]
  let A (b : Finset (Label n)) := (prices x b - prices y b) * along g b
  let B (l : Diag n) := (exp (x (.inr l)) - exp (y (.inr l))) * g (.inr l)
  have nnA (b) (_ : b ∈ support (univ : Finset (Square n))) : 0 ≤ A b := by
    unfold A prices
    rw [← sub_div,div_mul_eq_mul_div,diff]
    exact div_nonneg (exp_mono_product _ _) hp.le
  have nnB (l : Diag n) (_ : l ∈ univ) : 0 ≤ B l := exp_mono_product _ _
  have E : (∑ b ∈ support (univ : Finset (Square n)), A b) + (∑ l, B l) = 0 := by
    simp only [A,B,sub_mul,sum_sub_distrib]
    linarith only [balance_pair x g hx,balance_pair y g hy]
  obtain ⟨sel,diag⟩ := (add_eq_zero_iff_of_nonneg (sum_nonneg nnA) (sum_nonneg nnB)).mp E
  constructor
  · intro i j
    have e := (sum_eq_zero_iff_of_nonneg nnA).mp sel _ (mem_image_of_mem labels (mem_univ (i,j)))
    unfold A prices at e
    rw [←sub_div,div_mul_eq_mul_div,diff,div_eq_zero_iff] at e
    rcases mul_eq_zero.mp (e.resolve_right hp.ne') with h|h
    · exact exp_injective (sub_eq_zero.mp h)
    · exact sub_eq_zero.mp h
  · intro l
    have e := (sum_eq_zero_iff_of_nonneg nnB).mp diag l (mem_univ l)
    rcases mul_eq_zero.mp e with h|h
    · exact exp_injective (sub_eq_zero.mp h)
    · exact sub_eq_zero.mp h

theorem same_prices (hn : 0 < n) (hx : Fitted x) (hy : Fitted y) :
    (∀ i j : Fin n, prices x (labels (i,j)) = prices y (labels (i,j))) ∧
    (∀ l : Diag n, x (.inr l) = y (.inr l)) := by
  obtain ⟨grid,diag⟩ := balanced_exact hn hx.balanced hy.balanced
  refine ⟨fun i j => ?_,diag⟩
  rw [prices,prices,grid]

theorem normalized_unique (hn : 0 < n)
    (hx : balance (support univ) (prices x) (slacks x))
    (hy : balance (support univ) (prices y) (slacks y))
    (ex : rowSum x = colSum x) (ey : rowSum y = colSum y) : x = y := by
  obtain ⟨grid,diag⟩ := balanced_exact hn hx hy
  have axes (i j : Fin n) : x (rowTag i) + x (colTag j) = y (rowTag i) + y (colTag j) := by
    have h := grid i j
    rw [along_xy,along_xy,diag,diag] at h
    exact add_right_cancel (add_right_cancel h)
  have line (i : Fin n) :
      (n:ℝ) * x (rowTag i) + colSum x = (n:ℝ) * y (rowTag i) + colSum y := by
    have e := sum_congr (s₁:=univ) rfl (fun j _ => axes i j)
    simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,colSum] using e
  have totals : (n:ℝ) * rowSum x + (n:ℝ) * colSum x =
      (n:ℝ) * rowSum y + (n:ℝ) * colSum y := by
    have e := sum_congr (s₁:=univ) rfl (fun i _ => line i)
    simpa only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,rowSum] using e
  rw [ex,ey] at totals
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have same : colSum x = colSum y := by
    apply mul_left_cancel₀ hp.ne'
    linarith only [totals]
  have sameRow (i : Fin n) : x (rowTag i) = y (rowTag i) := by
    apply mul_left_cancel₀ hp.ne'
    exact add_right_cancel ((line i).trans (congrArg (_ + ·) same.symm))
  funext k
  rcases k with (i|j)|l
  · exact sameRow i
  · have h := axes ⟨0,hn⟩ j
    rw [sameRow] at h
    exact add_left_cancel h
  · exact diag l

theorem Fitted.unique (hn : 0 < n) (hx : Fitted x) (hy : Fitted y) : x = y :=
  normalized_unique hn hx.balanced hy.balanced hx.equal hy.equal

end QD.Queens.StartFit
end
end PartFitUnique

-- FitSymmetry.lean
section PartFitSymmetry
/-! Reflection across either diagonal preserves the full-board objective.
Use uniqueness at a minimum to transfer both symmetries to the prices. -/

noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

private def reflectFit (x : Label n → ℝ) (r : Equiv.Perm (Fin n))
    (d p : Equiv.Perm (Fin (2*n-1))) : Label n → ℝ
  | .inl (.inl i) => x (colTag (r i))
  | .inl (.inr j) => x (rowTag (r j))
  | .inr (.inl k) => x (.inr (.inl (d k)))
  | .inr (.inr k) => x (.inr (.inr (p k)))

private lemma reflectPrice (x : Label n → ℝ) (r : Equiv.Perm (Fin n))
    (d p : Equiv.Perm (Fin (2*n-1)))
    (hd : ∀ i j, d (diff (i,j)) = diff (r j,r i))
    (hp : ∀ i j, p (plus (i,j)) = plus (r j,r i)) (i j : Fin n) :
    prices (reflectFit x r d p) (labels (i,j)) = prices x (labels (r j,r i)) := by
  simp only [prices,along_xy,colTag,rowTag,reflectFit,hd,hp]
  rw [add_comm (x (.inl (.inr (r i))))]

private lemma reflectObjective (x : Label n → ℝ) (r : Equiv.Perm (Fin n))
    (d p : Equiv.Perm (Fin (2*n-1)))
    (hd : ∀ i j, d (diff (i,j)) = diff (r j,r i))
    (hp : ∀ i j, p (plus (i,j)) = plus (r j,r i)) :
    objective (reflectFit x r d p) = objective x := by
  have C : (∑ i, ∑ j, prices (reflectFit x r d p) (labels (i,j))) =
      ∑ i, ∑ j, prices x (labels (i,j)) := by
    rw [sum_comm]
    refine Fintype.sum_equiv r _ _ fun j => Fintype.sum_equiv r _ _ fun i => ?_
    exact reflectPrice x r d p hd hp i j
  have L : (∑ i, reflectFit x r d p i) = ∑ i, x i := by
    simp only [Label,Fintype.sum_sum_type,reflectFit,colTag,rowTag]
    rw [Equiv.sum_comp r (fun i => x (.inl (.inr i))),Equiv.sum_comp r (fun i => x (.inl (.inl i))),
      Equiv.sum_comp d (fun k => x (.inr (.inl k))),Equiv.sum_comp p (fun k => x (.inr (.inr k)))]
    rw [add_comm (∑ i, x (.inl (.inr i)))]
  have S : (∑ l : Diag n, exp (reflectFit x r d p (.inr l))) =
      ∑ l : Diag n, exp (x (.inr l)) := by
    simp only [Diag,Fintype.sum_sum_type,reflectFit]
    rw [Equiv.sum_comp d (fun k => exp (x (.inr (.inl k)))),Equiv.sum_comp p (fun k => exp (x (.inr (.inr k))))]
  rw [objective,objective,L,S,cells,cells,C]

private lemma reflectInvariant (hn : 0 < n) {x : Label n → ℝ} (hx : Fitted x)
    (r : Equiv.Perm (Fin n)) (d p : Equiv.Perm (Fin (2*n-1)))
    (hd : ∀ i j, d (diff (i,j)) = diff (r j,r i))
    (hp : ∀ i j, p (plus (i,j)) = plus (r j,r i)) :
    x = reflectFit x r d p := by
  apply normalized_unique hn hx.balanced _ hx.equal
  · have row : rowSum (reflectFit x r d p) = colSum x :=
      Equiv.sum_comp r (fun i => x (colTag i))
    have col : colSum (reflectFit x r d p) = rowSum x :=
      Equiv.sum_comp r (fun i => x (rowTag i))
    rw [row,col,hx.equal]
  · apply stationary
    intro z
    rw [reflectObjective x r d p hd hp]
    exact hx.optimal z

private lemma main_diff (i j : Fin n) : (diff (i,j)).rev = diff (j,i) := by
  ext
  simp only [diff,Fin.val_rev]
  omega

private lemma main_plus (i j : Fin n) : plus (i,j) = plus (j,i) := by
  ext
  simp only [plus]
  omega

private lemma anti_diff (i j : Fin n) : diff (i,j) = diff (j.rev,i.rev) := by
  ext
  simp only [diff,Fin.val_rev]
  omega

private lemma anti_plus (i j : Fin n) : (plus (i,j)).rev = plus (j.rev,i.rev) := by
  ext
  simp only [plus,Fin.val_rev]
  omega

theorem sym_logs (hn : 0 < n) {x : Label n → ℝ} (hx : Fitted x) :
    (∀ i, x (rowTag i) = x (colTag i)) ∧ (∀ i, x (rowTag i) = x (colTag i.rev)) ∧
    (∀ k : Fin (2*n-1), x (.inr (.inl k)) = x (.inr (.inl k.rev))) ∧
    (∀ k : Fin (2*n-1), x (.inr (.inr k)) = x (.inr (.inr k.rev))) := by
  have E := reflectInvariant hn hx (Equiv.refl _) Fin.revPerm (Equiv.refl _) main_diff main_plus
  have G := reflectInvariant hn hx Fin.revPerm (Equiv.refl _) Fin.revPerm anti_diff anti_plus
  exact ⟨fun i => congrFun E (rowTag i), fun i => congrFun G (rowTag i),
    fun k => congrFun E (.inr (.inl k)),fun k => congrFun G (.inr (.inr k))⟩

theorem sym_prices (hn : 0 < n) {x : Label n → ℝ} (hx : Fitted x) (i j : Fin n) :
    prices x (labels (i,j)) = prices x (labels (j,i)) ∧
    prices x (labels (i,j)) = prices x (labels (j.rev,i.rev)) := by
  have E := reflectInvariant hn hx (Equiv.refl _) Fin.revPerm (Equiv.refl _) main_diff main_plus
  have G := reflectInvariant hn hx Fin.revPerm (Equiv.refl _) Fin.revPerm anti_diff anti_plus
  constructor
  · exact (congrArg (fun w => prices w (labels (i,j))) E).trans
      (reflectPrice x (Equiv.refl _) Fin.revPerm (Equiv.refl _) main_diff main_plus i j)
  · exact (congrArg (fun w => prices w (labels (i,j))) G).trans
      (reflectPrice x Fin.revPerm (Equiv.refl _) Fin.revPerm anti_diff anti_plus i j)

end QD.Queens.StartFit
end
end PartFitSymmetry

-- DoubleCost.lean
section PartDoubleCost
/-! Translate a genuine full-board potential to the arithmetic lift.
The zero-index ghost contributes no penalty. Pairing the fine indices
accounts for both the old slacks and their consecutive midpoints. -/

noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

private lemma family_cost (hn : 0 < n) (s : ℕ → ℝ) (s0 : s 0 = 1) :
    penSum n s = (∑ i : Fin (2*n-1), s (i.val+1)) - (2*(n:ℝ)-1) -
      ∑ i : Fin (2*n-1), log (s (i.val+1)) := by
  have one : 1 ≤ 2*n := by omega
  have e := sum_range_succ' (fun k => C2Lift.penalty (s k)) (2*n-1)
  rw [Nat.sub_add_cancel one, s0, ← Fin.sum_univ_eq_sum_range
    (fun k => C2Lift.penalty (s (k+1))) (2*n-1)] at e
  unfold penSum
  rw [e]
  simp only [C2Lift.penalty,sub_self,log_one,add_zero,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_sub one,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]

theorem cost_form (hn : 0 < n) (a b : Fin n → ℝ) (s t : ℕ → ℝ)
    (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k) (s0 : s 0 = 1) (t0 : t 0 = 1) :
    reduced n (toLogs a b s t) = mass (toLogs a b s t) + penSum n s + penSum n t -
      (∑ i, a i) - (∑ j, b j) - n := by
  rw [family_cost hn s s0,family_cost hn t t0]
  unfold reduced objective mass
  rw [cells]
  simp only [Diag,Label,Fintype.sum_sum_type,toLogs,Real.exp_log (hs _),Real.exp_log (ht _)]
  ring

private lemma split_even_odd (f : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range (2*m), f i) = ∑ i ∈ range m, (f (2*i) + f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ,sum_range_succ,
      ih,sum_range_succ,add_assoc]

theorem double_pen (n : ℕ) (s : ℕ → ℝ) :
    penSum (2*(n+1)) (halves s) - 2*penSum (n+1) s = C2Lift.slackExcess n s := by
  unfold penSum C2Lift.slackExcess
  rw [split_even_odd,show 2*(n+1) = 2*n+2 by omega]
  have even (i : ℕ) : halves s (2*i) = s i := by
    rw [halves,if_pos (by omega),show 2*i/2=i by omega]
  have odd (i : ℕ) : halves s (2*i+1) = (s i + s (i+1))/2 := by
    rw [halves,if_neg (by omega),show (2*i+1)/2=i by omega]
  simp only [even,odd]

theorem double_sum (a : Fin n → ℝ) :
    (∑ i, doubleAxis a i) = 2*∑ i, a i := by
  rw [sum_fin_eq_sum_range,split_even_odd,sum_fin_eq_sum_range a,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [dif_pos (show 2*i < 2*n by omega),dif_pos (show 2*i+1 < 2*n by omega),
    dif_pos h,two_mul (a ⟨i,h⟩)]
  congr 1 <;> unfold doubleAxis <;> congr 1 <;> apply Fin.ext <;> simp only <;> omega
end QD.Queens.StartFit
end
end PartDoubleCost

-- DoubleCell.lean
section PartDoubleCell
/-! Pair the fine-board indices with one parent index and a bit. -/
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

def index2 (i : Fin n) (k : Fin 2) : Fin (2*n) := ⟨2*i.val+k.val, by omega⟩

theorem pair_sum (u : Fin (2*n) → ℝ) :
    ∑ l, u l = ∑ i, (u (index2 i 0) + u (index2 i 1)) := by
  let f : Fin n × Fin 2 → Fin (2*n) := fun p => index2 p.1 p.2
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨i,k⟩ ⟨j,l⟩ eq
      simp only [f,index2,Fin.mk.injEq] at eq
      exact Prod.ext (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
    · intro l
      refine ⟨(⟨l.val/2, by omega⟩,⟨l.val%2, by omega⟩),?_⟩
      apply Fin.ext
      simp only [f,index2]
      omega
  rw [← Fintype.sum_bijective f bij (fun p => u (f p)) u (fun _ => rfl),Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,f]

theorem doubleIndex (a : Fin n → ℝ) (i : Fin n) (k : Fin 2) :
    doubleAxis a (index2 i k) = a i := by
  unfold doubleAxis
  congr 1
  apply Fin.ext
  simp only [index2]
  omega

end QD.Queens.StartFit
end
end PartDoubleCell

-- DoubleMass.lean
section PartDoubleMass
/-! The four actual fine cells have one displaced diagonal apiece.
Their total excess is the arithmetic lift from LiftCost. -/
noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

private theorem half_pos {s : ℕ → ℝ} (h : ∀ k, 0 < s k) (k : ℕ) :
    0 < halves s k := by
  unfold halves
  split
  · exact h _
  · exact div_pos (add_pos (h _) (h _)) (by norm_num)

private theorem half_center (s : ℕ → ℝ) (k : ℕ) : halves s (2*k) = s k := by
  rw [halves, if_pos (by omega), show 2*k/2 = k by omega]

private theorem half_low (s : ℕ → ℝ) (k : ℕ) (hk : 0 < k) :
    halves s (2*k-1) = (s k + s (k-1))/2 := by
  rw [halves, if_neg (by omega), show (2*k-1)/2 = k-1 by omega,
    Nat.sub_add_cancel hk,add_comm]

private theorem half_high (s : ℕ → ℝ) (k : ℕ) :
    halves s (2*k+1) = (s k + s (k+1))/2 := by
  rw [halves, if_neg (by omega), show (2*k+1)/2 = k by omega]

theorem cell_formula (a b : Fin n → ℝ) (s t : ℕ → ℝ)
    (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k) (i j : Fin n) :
    prices (toLogs a b s t) (labels (i,j)) =
      exp (a i + b j) * s ((diff (i,j)).val+1) * t ((plus (i,j)).val+1) / n := by
  rw [prices,along_xy, exp_add,exp_add]
  simp only [rowTag,colTag,toLogs,exp_log (ht _),exp_log (hs _)]

private theorem mass_lemma {N u v v₁ v₂ w w₁ w₂ : ℝ} (hN : 0 < N)
    (hv : 0 < v) (hw : 0 < w) :
    (u*v*((w+w₁)/2)/(2*N) + u*((v+v₁)/2)*w/(2*N)) +
      (u*((v+v₂)/2)*w/(2*N) + u*v*((w+w₂)/2)/(2*N)) - 2*(u*v*w/N) =
    C2Lift.share (u*v*w/N) w w₁ + C2Lift.share (u*v*w/N) v v₁ +
      C2Lift.share (u*v*w/N) v v₂ + C2Lift.share (u*v*w/N) w w₂ - 2*(u*v*w/N) := by
  unfold C2Lift.share
  field_simp
  ring

theorem double_cell (a b : Fin (n+1) → ℝ) (s t : ℕ → ℝ)
    (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k) (i j : Fin (n+1)) :
    let p := entries (toLogs a b s t) i j
    let W := entries (toLogs (doubleAxis a) (doubleAxis b) (halves s) (halves t))
    (W (index2 i 0) (index2 j 0) + W (index2 i 0) (index2 j 1)) +
      (W (index2 i 1) (index2 j 0) + W (index2 i 1) (index2 j 1)) - 2*p =
        C2Lift.childExcess p s t (C2Lift.diff i j) (C2Lift.plus i j) := by
  let d := C2Lift.diff i j
  let z := C2Lift.plus i j
  have hd : 0 < d := by unfold d C2Lift.diff; omega
  have hz : 0 < z := by unfold z C2Lift.plus; omega
  have d0 : (diff (i,j)).val+1 = d := by simp only [diff,d,C2Lift.diff];omega
  have z0 : (plus (i,j)).val+1 = z := rfl
  have d00 : (diff (index2 i 0,index2 j 0)).val+1 = 2*d := by
    simp [diff,index2,d,C2Lift.diff]; omega
  have d01 : (diff (index2 i 0,index2 j 1)).val+1 = 2*d-1 := by
    simp [diff,index2,d,C2Lift.diff]; omega
  have d10 : (diff (index2 i 1,index2 j 0)).val+1 = 2*d+1 := by
    simp [diff,index2,d,C2Lift.diff]; omega
  have d11 : (diff (index2 i 1,index2 j 1)).val+1 = 2*d := by
    simp [diff,index2,d,C2Lift.diff]; omega
  have z00 : (plus (index2 i 0,index2 j 0)).val+1 = 2*z-1 := by
    simp [plus,index2,z,C2Lift.plus]; omega
  have z01 : (plus (index2 i 0,index2 j 1)).val+1 = 2*z := by
    simp [plus,index2,z,C2Lift.plus]; omega
  have z10 : (plus (index2 i 1,index2 j 0)).val+1 = 2*z := by
    simp [plus,index2,z,C2Lift.plus]; omega
  have z11 : (plus (index2 i 1,index2 j 1)).val+1 = 2*z+1 := by
    simp [plus,index2,z,C2Lift.plus]; omega
  simp only [entries,cell_formula a b s t hs ht,
    cell_formula (doubleAxis a) (doubleAxis b) (halves s) (halves t) (half_pos hs) (half_pos ht),
    doubleIndex,d0,z0,d00,d01,d10,d11,z00,z01,z10,z11,
    half_low s d hd,half_low t z hz,half_high,half_center,Nat.cast_mul,Nat.cast_ofNat,
    C2Lift.childExcess]
  exact mass_lemma (by positivity) (hs d) (ht z)

theorem double_mass (a b : Fin (n+1) → ℝ) (s t : ℕ → ℝ)
    (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k) :
    mass (toLogs (doubleAxis a) (doubleAxis b) (halves s) (halves t)) -
      2*mass (toLogs a b s t) = C2Lift.fourMass (entries (toLogs a b s t)) s t := by
  unfold mass C2Lift.fourMass
  rw [pair_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [pair_sum, pair_sum, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => double_cell a b s t hs ht i j

end QD.Queens.StartFit
end
end PartDoubleMass

-- FitTrial.lean
section PartFitTrial
/-! Translate full-board balance to the shifted family indices of
the duplication estimate, including both ghost endpoints. -/

noncomputable section
namespace QD.Queens.StartFit
open Real Finset
variable {n : ℕ}

private theorem trial_balanced (x : Label (n+1) → ℝ)
    (bal : balance (support univ) (prices x) (slacks x))
    (p : Fin (2*(n+1)-1) → Diag (n+1)) (f : C2Lift.Family n)
    (rangef : ∀ i j, 0 < f i j ∧ f i j < 2*(n+1))
    (hit : ∀ i j k, Sum.inr (p k) ∈ labels (i,j) ↔ f i j = k.val + 1) :
    C2Lift.Balanced (entries x) f (slackSeq (n:=n+1) (fun k => x (.inr (p k)))) := by
  intro k _
  unfold slackSeq
  split
  next h =>
    let l : Fin (2*(n+1)-1) := ⟨k-1, by omega⟩
    have H := bal (.inr (p l))
    have index : l.val + 1 = k := by unfold l; simp; omega
    rw [load_xy] at H
    simp only [hit, index,slacks] at H
    exact eq_sub_of_add_eq' H
  next h =>
    have ne (i j) : f i j ≠ k := fun e => h (e ▸ rangef i j)
    simp [C2Lift.load,ne]

private theorem trial_lower {m : ℕ}
    (x : Fin (2*m-1) → ℝ) (low : ∀ k, |x k| ≤ 76) (k : ℕ) :
    exp (-76) ≤ slackSeq (n:=m) x k := by
  unfold slackSeq
  split
  · exact exp_le_exp.mpr (abs_le.mp (low _)).1
  · exact exp_le_one_iff.mpr (by norm_num)

private theorem trial_index {m : ℕ} (u : Fin (2*m-1) → ℝ) (k : Fin (2*m-1)) :
    slackSeq (n:=m) u (k.val+1) = exp (u k) := by
  unfold slackSeq
  rw [dif_pos (by omega)]
  rfl

theorem toTrial (x : Label (n+1) → ℝ)
    (bal : balance (support univ) (prices x) (slacks x)) (bounds : ∀ i, |x i| ≤ 76)
    {cost : ℝ} (ineq : cost ≤ C2Lift.trialExcess (entries x)
      (slackSeq (n:=n+1) (fun i => x (.inr (.inl i))))
      (slackSeq (n:=n+1) (fun i => x (.inr (.inr i))))) :
    Cloitre.Trial n (exp (4*76)) (exp (-76)) cost := by
  refine ⟨entries x,slackSeq (n:=n+1) (fun i => x (.inr (.inl i))),
    slackSeq (n:=n+1) (fun i => x (.inr (.inr i))),fun i => unscale x (rowTag i),
    fun j => unscale x (colTag j),?_,?_,?_,?_,?_,?_,?_,ineq⟩
  · intro i
    have h := bal (rowTag i)
    rw [load_row] at h
    simpa [rowTag,slacks,entries] using h
  · apply trial_balanced x bal Sum.inl C2Lift.diff
    · intro i j; unfold C2Lift.diff; omega
    · intro i j k
      simp [labels, Fin.ext_iff, diff, C2Lift.diff]
      all_goals omega
  · apply trial_balanced x bal Sum.inr C2Lift.plus
    · intro i j; unfold C2Lift.plus; omega
    · intro i j k
      simp [labels, Fin.ext_iff, plus, C2Lift.plus]
      all_goals omega
  · intro i j
    have hp : 0 < ((n+1:ℕ):ℝ) := by positivity
    have diffEq : C2Lift.diff i j = (diff (i,j)).val + 1 := by simp [C2Lift.diff,diff]
    have plusEq : C2Lift.plus i j = (plus (i,j)).val + 1 := rfl
    rw [entries,unscale_prices hp,along_xy,diffEq,plusEq, trial_index, trial_index,
      exp_add,exp_add]
    simp [unscale,axisHalf,signed,rows,cols,rowTag,colTag]
  · intro i j
    have h : along x (labels (i,j)) ≤ 4*76 := by
      exact (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans (calc
        _ ≤ ∑ _l ∈ labels (i,j), (76:ℝ) := sum_le_sum (fun l _ => bounds l)
        _ = 4*76 := by simp))
    rw [entries,prices,Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr h) (by positivity)
  · intro k _
    exact trial_lower (m:=n+1) _ (fun i => bounds (.inr (.inl i))) k
  · intro k _
    exact trial_lower (m:=n+1) _ (fun i => bounds (.inr (.inr i))) k

end QD.Queens.StartFit
end
end PartFitTrial

-- FitDoubling.lean
section PartFitDoubling
/-! The lifted trial compares the reduced objective on two actual boards.
Only the fine-board fit needs to minimize the objective for this step. -/

noncomputable section
namespace QD.Queens.StartFit
open Finset Real
variable {n : ℕ}

private lemma halves_pos {s : ℕ → ℝ} (hs : ∀ k, 0 < s k) (k : ℕ) :
    0 < halves s k := by
  unfold halves
  split
  · exact hs _
  · exact div_pos (add_pos (hs _) (hs _)) (by norm_num)

/-- A finite equality for the lifted candidate before minimization. -/
theorem lifted_cost (a b : Fin (n+1) → ℝ) (s t : ℕ → ℝ)
    (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k) (s0 : s 0 = 1) (t0 : t 0 = 1) :
    reduced (2*(n+1)) (toLogs (doubleAxis a) (doubleAxis b) (halves s) (halves t)) -
      2*reduced (n+1) (toLogs a b s t) = C2Lift.trialExcess (entries (toLogs a b s t)) s t := by
  rw [cost_form (by omega) _ _ _ _ (halves_pos hs) (halves_pos ht)
    (by simpa [halves] using s0) (by simpa [halves] using t0),
    cost_form (by omega) a b s t hs ht s0 t0,double_sum,double_sum,
    C2Lift.trialExcess,←double_mass a b s t hs ht,←double_pen,←double_pen]
  rw [Nat.cast_mul,Nat.cast_ofNat]
  ring

private lemma slackSeq_pos (u : Fin (2*n-1) → ℝ) (k : ℕ) :
    0 < slackSeq (n:=n) u k := by
  unfold slackSeq
  split
  · exact exp_pos _
  · exact zero_lt_one

private lemma log_slackSeq (u : Fin (2*n-1) → ℝ) (k : Fin (2*n-1)) :
    log (slackSeq (n:=n) u (k.val+1)) = u k := by
  rw [slackSeq,dif_pos (by omega),log_exp]
  rfl

theorem reconstruct_logs (x : Label n → ℝ) :
    toLogs (fun i => x (rowTag i)) (fun j => x (colTag j))
      (slackSeq (n:=n) (fun i => x (.inr (.inl i))))
      (slackSeq (n:=n) (fun i => x (.inr (.inr i)))) = x := by
  funext l
  rcases l with (i|j)|(i|j)
  · rfl
  · rfl
  · exact log_slackSeq (n:=n) (fun k => x (.inr (.inl k))) i
  · exact log_slackSeq (n:=n) (fun k => x (.inr (.inr k))) j

theorem doubled_trial (x : Label (n+1) → ℝ) (y : Label (2*(n+1)) → ℝ)
    (bal : balance (support univ) (prices x) (slacks x)) (bounds : ∀ i, |x i| ≤ 76)
    (opt : ∀ z : Label (2*(n+1)) → ℝ, objective y ≤ objective z) :
    Cloitre.Trial n (exp (4*76)) (exp (-76)) (reduced (2*(n+1)) y - 2*reduced (n+1) x) := by
  apply toTrial x bal bounds
  have E := lifted_cost (fun i => x (rowTag i)) (fun j => x (colTag j))
    (slackSeq (n:=n+1) (fun i => x (.inr (.inl i))))
    (slackSeq (n:=n+1) (fun i => x (.inr (.inr i))))
    (slackSeq_pos (n:=n+1) _) (slackSeq_pos (n:=n+1) _)
    (by simp [slackSeq]) (by simp [slackSeq])
  rw [reconstruct_logs] at E
  rw [←E]
  gcongr
  unfold reduced
  gcongr
  exact opt _
end QD.Queens.StartFit
end
end PartFitDoubling

-- FitValue.lean
section PartFitValue
/-! A single reference for the dyadic sequence. The trial estimate no
longer needs to be supplied by a caller. Only j ≥ 2 is used. -/
noncomputable section
namespace Cloitre
open QD QD.Queens QD.Queens.StartFit Filter Real Finset

def refValue (n : ℕ) := reduced n (chosen n)
def reference (j : ℕ) := refValue (size j)
def fittedBoard (n : ℕ) := asFrame (chosen n)

theorem sideFit {j : ℕ} (hj : 2 ≤ j) : Fitted (chosen (size j)) := by
  refine chosenFit (by unfold size; positivity) ?_
  change (2:ℕ)^2 ∣ 2^j
  exact pow_dvd_pow _ hj

theorem dyadicValue {j : ℕ} (hj : 2 ≤ j) :
    Plan.Full (fittedBoard (size j)) 76 ∧
    logT (size j) (fittedBoard (size j)).z - log ((size j).factorial : ℝ) = reference j ∧
    ∀ x : Label (size j) → ℝ, reference j ≤ reduced (size j) x := by
  have F := sideFit hj
  refine ⟨F.start,F.value,?_⟩
  intro x
  unfold reference refValue reduced
  linarith only [F.optimal x]

theorem compare_double {n : ℕ} (hn : 0 < n) (div : 4 ∣ n) :
    Trial (n-1) (exp (4*76)) (exp (-76)) (refValue (2*n) - 2*refValue n) := by
  cases n with
  | zero => omega
  | succ n =>
    have p := chosenFit hn div
    have q := chosenFit (show 0 < 2*(n+1) by omega) (dvd_mul_of_dvd_right div 2)
    exact doubled_trial _ _ p.balanced p.bounded q.optimal

theorem dyadicTrial {j : ℕ} (hj : 2 ≤ j) :
    Trial (size j - 1) (exp (4*76)) (exp (-76)) (reference (j+1) - 2*reference j) := by
  rw [reference,reference,size_step]
  apply compare_double (by unfold size; positivity)
  change (2:ℕ)^2 ∣ 2^j
  exact pow_dvd_pow _ hj

theorem duplication {j : ℕ} (hj : 2 ≤ j) :
    reference (j+1) - 2*reference j ≤
      (exp (4*76)^2 / exp (-76)^2) / w j := by
  have h := (dyadicTrial hj).bound (exp_pos _)
  have hs : 1 ≤ size j := Nat.one_le_iff_ne_zero.mpr (by unfold size; positivity)
  rw [Nat.cast_sub hs, Nat.cast_one,sub_add_cancel] at h
  exact h

theorem referenceLift : Lift reference := by
  intro ε he
  filter_upwards [eventually_ge_atTop 2,
    (w_top.const_div_atTop (exp (4*76)^2 / exp (-76)^2)).eventually_le_const he] with j hj hh
  exact (duplication hj).trans hh

end Cloitre
end
end PartFitValue

-- UpperPermanent.lean
section PartUpperPermanent
/-! The matching upper log estimate uses the same first-minor bounds.
At the endpoint every term of the blended permanent dominates the
corresponding original term multiplied by the stop parameter to power m. -/

noncomputable section
namespace Terminal.Path
open Finset Real Filter
variable {m : ℕ} {U : MatrixW m} {t H q K : ℝ}

lemma mean_upper (f d : ℝ → ℝ) (a b L : ℝ) (lt : a < b)
    (diff : ∀ x ∈ Set.Icc a b, HasDerivAt f (d x) x)
    (bound : ∀ x ∈ Set.Icc a b, |d x| ≤ L) :
    f b ≤ f a + L * (b-a) := by
  have E := mean_lower (fun x => -f x) (fun x => -d x) a b L lt
    (fun x hx => (diff x hx).neg) (fun x hx => by rw [abs_neg]; exact bound x hx)
  linarith only [E]

theorem integrateUpper (D : Dense U H q) (hm : 0 < (m:ℝ)) (hq : 0 < q)
    (hk : 0 ≤ K) (low : 0 < stop m)
    (M : ∀ t ∈ Set.Icc (0:ℝ) (stop m), Local (blend U t) K) :
    log (perm (blend U (stop m))) + log (G U (stop m)).det/2 ≤ baseline m + 2*K/m := by
  have high : stop m ≤ 1 := sub_le_self _ (by positivity)
  have main := mean_upper
    (fun t => log (perm (blend U t)) + log (G U t).det/2)
    (fun t => (∑ i, ∑ j, centered U i j * (first (blend U t) i j / perm (blend U t))) +
      -scoreD U t) 0 (stop m) (2*K/m) low
    (fun t ht => (logPerm U t (pos D hm ht.1 ht.2).ne').add
      (logGram U t (positiveG D hm hq t ⟨ht.1,ht.2.trans high⟩).ne'))
    (fun t ht => drift_bound D hm hk (M t ht))
  have eq : log (G U 0).det = 0 := by simp [G]
  rw [startPerm,eq] at main
  linarith only [main,mul_le_of_le_one_right (by positivity : 0 ≤ 2*K/(m:ℝ)) high]

theorem end_det_upper (D : Dense U H q) (hm : 0 < (m:ℝ)) (hH : 1 ≤ H)
    (hq : 0 < q) (hq' : q ≤ 1) (low : 0 < stop m) :
    log (gramDet U)/2 ≤ log (G U (stop m)).det/2 + 2*(H/q)/(m:ℝ)^2 := by
  have high : stop m < 1 := sub_lt_self _ (by positivity)
  have incl (t : ℝ) (ht : t ∈ Set.Icc (stop m) 1) : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨low.le.trans ht.1,ht.2⟩
  have d (t) (ht : t ∈ Set.Icc (stop m) 1) : |-scoreD U t| ≤ 2*(H/q) := by
    have B := on_segment D hm hH hq' (incl t ht)
    have X := response_bound B hm hH hq
    simp only [response_blend] at X
    rw [abs_neg]
    have hpos : 0 ≤ H := by linarith
    exact (pair_bound D hm _ (by positivity : 0 ≤ (H/q)/m) X).trans_eq (by field_simp)
  have E := mean_upper (fun t => log (G U t).det/2) (fun t => -scoreD U t) _ _ _ high
    (fun t ht => logGram U t (positiveG D hm hq t (incl t ht)).ne') d
  rw [show G U 1 = 1 - (centered U).transpose * centered U by simp [G,sub_eq_add_neg],
    show 1 - stop m = 1/(m:ℝ)^2 by unfold stop; ring] at E
  simpa only [gramDet,←mul_div_assoc,mul_one] using E

lemma scaled_upper (D : Dense U H q) (low : 0 < stop m) :
    stop m ^ m * perm U ≤ perm (blend U (stop m)) := by
  rw [perm,mul_sum,perm]
  apply sum_le_sum
  intro σ _
  have E : stop m ^ m * wt U σ = ∏ i, (stop m * U i (σ i)) := by
    simp [prod_mul_distrib,wt]
  rw [E,wt]
  refine prod_le_prod (fun i _ => mul_nonneg low.le (D.nn i _)) fun i _ => ?_
  rw [blend_eq]
  have h : 0 ≤ 1-stop m := sub_nonneg.mpr (sub_le_self _ (by positivity))
  exact le_add_of_nonneg_left (div_nonneg h (Nat.cast_nonneg _))

lemma stop_cost (hm : 4 ≤ (m:ℝ)) : -(4/(m:ℝ)) ≤ m * log (stop m) := by
  have hp : 0 < (m:ℝ) := by linarith
  have sq : 4 ≤ (m:ℝ)^2 := by nlinarith
  have h := last_log (m:=m^2) (by simpa using sq)
  rw [Nat.cast_pow] at h
  have small : 1/(m:ℝ)^2 ≤ 2/(m:ℝ)^2 :=
    div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  have pos' : 0 < 1-2/(m:ℝ)^2 := by
    rw [sub_pos,div_lt_iff₀ (by positivity : 0 < (m:ℝ)^2)]
    linarith
  have hlog : -(4/(m:ℝ)^2) ≤ log (stop m) :=
    h.trans (log_le_log pos' (sub_le_sub_left small 1))
  exact (le_of_eq (by field_simp)).trans (mul_le_mul_of_nonneg_left hlog hp.le)

theorem upper_floor (D : Dense U H q) (hm : 4 ≤ (m:ℝ)) (hH : 1 ≤ H)
    (hq : 0 < q) (hq' : q ≤ 1) (hk : 0 ≤ K)
    (minors : ∀ P : MatrixW m, Dense P H q → (∀ i j, 1/(m:ℝ)^3 ≤ P i j) → Local P K) :
    log (perm U) ≤ baseline m - log (gramDet U)/2 + (2*K+4+2*(H/q))/m := by
  have hp : 0 < (m:ℝ) := by linarith
  have low : 0 < stop m := by
    rw [stop, sub_pos,div_lt_iff₀ (by positivity : 0 < (m:ℝ)^2)]
    nlinarith
  have high : stop m ≤ 1 := sub_le_self _ (by positivity)
  have M (t) (ht : t ∈ Set.Icc (0:ℝ) (stop m)) : Local (blend U t) K := by
    apply minors _ (on_segment D hp hH hq' ⟨ht.1,ht.2.trans high⟩)
    intro i j
    rw [blend_eq]
    have b : 1/(m:ℝ)^2 ≤ 1-t := by unfold stop at ht; linarith only [ht.2]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg ht.1 (D.nn i j)))
    rw [show 1/(m:ℝ)^3 = 1/(m:ℝ)^2/m by ring]
    exact div_le_div_of_nonneg_right b hp.le
  have pu := (exp_pos _).trans_le (finite_floor D hm hH hq hq' hk minors)
  have E := log_le_log (mul_pos (pow_pos low m) pu) (scaled_upper D low)
  rw [log_mul (pow_pos low _).ne' pu.ne', log_pow] at E
  have r := integrateUpper D hp hq hk low M
  have s := end_det_upper D hp hH hq hq' low
  have hh : 0 ≤ H := by linarith
  have cmp := div_le_div_of_nonneg_left (show 0 ≤ 2*(H/q) by positivity) hp
    (by nlinarith : (m:ℝ) ≤ (m:ℝ)^2)
  rw [add_div,add_div]
  linarith only [r,s,cmp,E,stop_cost hm]

end Terminal.Path
end
end PartUpperPermanent

-- Uniform.lean
section PartUniform
noncomputable section
namespace Terminal.Path
open Filter Real

theorem uniformPermanent {H q : ℝ} (hH : 1 ≤ H) (hq : 0 < q) (hq' : q ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m : ℕ in atTop, ∀ U : MatrixW m, Dense U H q →
    0 < perm U ∧ 0 < gramDet U ∧
    |log (perm U) - (log ((m.factorial:ℝ)/(m:ℝ)^m) - log (gramDet U)/2)| ≤ K/m := by
  obtain ⟨K,hK,g⟩ := _root_.Cofactor.positiveMinors hH hq hq'
  have hp : 0 < H := zero_lt_one.trans_le hH
  refine ⟨2*K+4+2*(H/q),by positivity,?_⟩
  filter_upwards [g,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop 4)] with m M hm
  intro U D
  have L := finite_floor D hm hH hq hq' hK M
  have R := upper_floor D hm hH hq hq' hK M
  have P := (exp_pos _).trans_le L
  have bound := log_le_log (exp_pos _) L
  rw [log_exp] at bound
  refine ⟨P,D.positive (by linarith only [hm]) hq,?_⟩
  unfold baseline at R bound
  rw [abs_le]
  constructor <;> linarith only [R,bound]

end Terminal.Path
end
end PartUniform

-- SmallLoss.lean
section PartSmallLoss
/-! Any fixed positive loss is available on the sparse sequence.
The threshold can depend on that loss and the initial coordinate bound. -/
noncomputable section
namespace QD.Queens.Frame
open Filter Finset Real Terminal

theorem terminalSmallLoss {C c δ k : ℝ} (hc : 1 ≤ C) (hlo : 0 < c)
    (hk : 0 < k) (hcap : k*c^2/4 ≤ 1) (τ : ℝ) (hp : 0 < τ) :
    ∀ᶠ m : ℕ in atTop, ∀ (n : ℕ) (f : Frame n), f.m = m →
      f.atLevel C c δ k → conflicts f.T = ∅ → exp (-τ) ≤ f.ratio := by
  obtain ⟨K,_,uniform⟩ := Terminal.Path.uniformPermanent (show 1 ≤ 2*C by linarith)
    (by positivity : 0 < k*c^2/4) hcap
  have E (a : ℝ) := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop a)
  filter_upwards [uniform,E (cutoffDet C c δ k),E ((fitCost C c δ k + K)/τ),
    E (allowanceCoeff C c k)] with m h big enough large
  intro n f eq A clear
  subst m
  have hm : 0 < (f.m:ℝ) := lt_trans zero_lt_one (Margins.regular A).size
  have small : allowanceCoeff C c k/f.m ≤ 1/2 := by
    rw [div_le_iff₀ hm]
    linarith only [(max_le_iff.mp (max_le_iff.mp big).2).1]
  have paid : fitCost C c δ k/f.m + K/f.m ≤ τ := by
    rw [← add_div,div_le_iff₀ hm,mul_comm τ]
    exact (div_le_iff₀ hp).mp enough
  refine BaseEstimate.bound (C:=C) (c:=c) (k:=k) (τ:=τ) ?_ A clear large
  intro r u hr hu U N
  obtain ⟨pos,_,bound⟩ := h U (dense A r u hr hu U N small)
  have terminal := terminalFit A clear r u hr hu U N big
  rw [← exp_log pos,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [terminal,paid,(abs_le.mp bound).1]

end QD.Queens.Frame

namespace Cloitre
open OMA.S_oeis_a000170 Filter Real QD.Queens QD.Queens.Plan

theorem fittedSmallLoss {t₀ : ℝ} (ht : 0 < t₀) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ f : Frame (r^12), Full f t₀ →
      0 < a (r^12) ∧ f.fit - ε - log (Nat.factorial (r^12)) ≤ u (r^12) := by
  obtain ⟨hk,strict,_⟩ := constants ht
  have top : Tendsto (fun r : ℕ => r^2) atTop atTop :=
    tendsto_atTop_mono (fun r => show r ≤ r^2 by nlinarith [Nat.zero_le r]) tendsto_id
  have cap : safeK t₀*exp (-(4*(t₀+1)))^2/4 ≤ 1 := by
    have e := exp_le_one_iff.mpr (by linarith : -t₀ ≤ 0)
    have e' := exp_le_one_iff.mpr (by linarith : -(4*(t₀+1)) ≤ 0)
    have x := mul_le_mul (strict.le.trans (pow_le_one₀ (exp_pos _).le e))
      (show exp (-(4*(t₀+1)))^2 ≤ 1 from pow_le_one₀ (exp_pos _).le e') (by positivity) zero_le_one
    linarith only [x]
  have E := Frame.terminalSmallLoss (C:=exp (4*(t₀+1))) (c:=exp (-(4*(t₀+1))))
    (δ:=exp (-(t₀+1))) (k:=safeK t₀) (one_le_exp_iff.mpr (by linarith)) (by positivity)
    hk cap (ε/2) (by positivity)
  let a₀ := min (ε/10) (1/2)
  have small : a₀ ≤ ε/10 := min_le_left _ _
  have F := fullLower ht (show t₀ < t₀+1 by linarith) hk strict
    (show 0 < a₀ by unfold a₀; positivity) (min_le_right _ _) (ε/2)
  filter_upwards [top.eventually E,F] with r B main
  have endgame : (schedule (t₀+1) (safeK t₀) r).terminal (r^12) (ε/2) :=
    fun f A eq clear => B _ f eq A clear
  intro f h
  obtain ⟨pos,low⟩ := main endgame f h
  exact ⟨pos,by linarith only [low,small]⟩

end Cloitre
end
end PartSmallLoss

-- FitLower.lean
section PartFitLower
/-! No fitted-board inputs are required for these one-sided estimates.
Only sides (2^j)^12 are used in the obstruction to a unit prefactor. -/
noncomputable section
namespace Cloitre
open OMA.S_oeis_a000170 Filter Real QD QD.Queens QD.Queens.StartFit

def correction (n : ℕ) :=
  let f := fittedBoard n
  (log 2 - log (gammaDet (support f.T) f.P f.s f.g f.m))/2 -
    3*sqMass (support f.T) f.P/2

theorem corrected_value {j : ℕ} (hj : 2 ≤ j) :
    (fittedBoard (size j)).fit - log ((size j).factorial : ℝ) =
    reference j + correction (size j) := by
  obtain ⟨a,b,_⟩ := dyadicValue hj
  rw [← b,Frame.fit,logF,correction]
  rw [a.size]
  ring

theorem lower_count (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, 0 < a (size (j*12)) ∧
      exp ((fittedBoard (size (j*12))).fit - ε) ≤ (a (size (j*12)) : ℝ) := by
  filter_upwards [size_top.eventually (fittedSmallLoss (by norm_num : (0:ℝ) < 76) ε he),
    eventually_ge_atTop 1] with j est hj
  have low : 2 ≤ j*12 := by omega
  have fit := (dyadicValue low).1
  rw [size12] at fit ⊢
  obtain ⟨pos,ineq⟩ := est _ fit
  have hp : (0:ℝ) < a (size j ^ 12) := by exact_mod_cast pos
  rw [u,log_div hp.ne' (by positivity)] at ineq
  exact ⟨pos,(exp_le_exp.mpr (sub_le_sub_iff_right _ |>.mp ineq)).trans_eq (exp_log hp)⟩

theorem lower_surplus (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, 0 < a (size (j*12)) ∧
      correction (size (j*12)) - ε ≤ U (j*12) - reference (j*12) := by
  filter_upwards [lower_count ε he,eventually_ge_atTop 1] with j h hj
  have low := log_le_log (exp_pos _) h.2
  rw [log_exp] at low
  have hp : (0:ℝ) < a (size (j*12)) := by exact_mod_cast h.1
  refine ⟨h.1,?_⟩
  rw [U,u,log_div hp.ne' (by positivity)]
  linarith only [low,corrected_value (show 2 ≤ j*12 by omega)]

end Cloitre
end
end PartFitLower

-- FitTarget.lean
section PartFitTarget
/-! No varying reference or fitted data in the outstanding hypotheses.
The upper and determinant witnesses may occur at different indices. -/
noncomputable section
namespace Cloitre
open OMA.S_oeis_a000170 Filter Real Topology QD QD.Queens QD.Queens.StartFit

structure TwoInputs : Prop where
  upper : Small (U - reference)
  gain : ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ j in atTop, δ ≤ correction (size (j*12))

theorem TwoInputs.surplus (h : TwoInputs) :
    ∃ d : ℝ, 0 < d ∧ ∃ᶠ j in atTop, d ≤ U j - reference j := by
  obtain ⟨δ,p,g⟩ := h.gain
  refine ⟨δ/2,by positivity,frequently_atTop.2 ?_⟩
  intro l
  obtain ⟨j,hj,b,hx⟩ := frequently_atTop.mp
    (g.and_eventually (lower_surplus (δ/2) (by positivity))) l
  exact ⟨j*12,by omega,by linarith only [b,hx.2]⟩

theorem TwoInputs.conditionalTarget (h : TwoInputs) : ¬ (
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / ((n.factorial : ℝ) / c ^ n)) atTop (nhds 1)) := by
  obtain ⟨_,pos,win⟩ := h.surplus
  exact exclude pos referenceLift h.upper win

theorem TwoInputs.conditionalLocal (h : TwoInputs) :
    ¬ (OMA.R_oeis_a000170_R1_H2_R1.H1 ∧ OMA.R_oeis_a000170_R1_H2_R1.H2) := by
  rintro ⟨hl,hr⟩
  have t := (hr.sub hl).comp size_top
  rw [sub_zero] at t
  have hg : Tendsto gap atTop (𝓝 0) := by
    refine t.congr fun j => ?_
    unfold gap U u
    rw [size_step]
    simp only [Function.comp_apply]
    ring
  obtain ⟨d,pos,win⟩ := h.surplus
  have hp := spikes (t:=d/2) referenceLift h.upper win (by linarith) (by linarith)
  obtain ⟨_,h₁,h₂⟩ := (hp.and_eventually (hg.eventually_le_const
    (by linarith : 0 < d/2))).exists
  exact (not_lt_of_ge h₂) h₁

/-- Sufficient history data. One sufficiently late witness per precision
suffices. Positivity on the sparse sequence is already known. -/
def MarkerWitnesses : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ j : ℕ, k ≤ j ∧
    Nonempty (HistCert (size (j*12)) (reference (j*12)) k)

theorem MarkerWitnesses.upper (h : MarkerWitnesses) : Small (U - reference) := by
  intro ε he
  have hc : Tendsto (fun k : ℕ => 18 / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 18
  obtain ⟨n,ln⟩ := eventually_atTop.1 (lower_count 1 zero_lt_one)
  apply frequently_atTop.2
  intro l
  obtain ⟨k,hk,hε⟩ := ((eventually_ge_atTop (max 1 (max n l))).and
    (hc.eventually_le_const he)).exists
  obtain ⟨j,hj,⟨witness⟩⟩ := h k (by omega)
  refine ⟨j*12,by omega,?_⟩
  have pos : 0 < size (j*12) := by unfold size; positivity
  have main := witness.bound pos (ln j (by omega)).1 (by exact_mod_cast (show 1 ≤ k by omega))
  rw [Pi.sub_apply,U,w]
  apply main.trans
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)

/-- The two axes in the original diagonal index type, without reindexing. -/
def Projected (n : ℕ) : Prop :=
  let f := fittedBoard n
  let S := sqMass (support f.T) f.P
  ∃ (R : Matrix (Diag n) (Diag n) ℝ) (rows cols : CloitreSharp.AxisData (1+R) n),
    R.transpose = R ∧ (∀ i j, 0 ≤ R i j) ∧ (∀ i, ∑ j, R i j ≤ 1) ∧
    rows.cost + cols.cost = 4*S ∧
    log (gammaDet (support f.T) f.P f.s f.g f.m) ≤
      -S + 1 - (rows.response + cols.response)

theorem Projected.bound {n : ℕ} (h : Projected n) (hn : 2 ≤ n) : 1/30 ≤ correction n := by
  obtain ⟨R,r,c,sym,nn,sub,mass,schur⟩ := h
  exact CloitreSharp.gain_of_rows hn sym nn sub r c mass schur

theorem ofWitnesses (markers : MarkerWitnesses)
    (matrix : ∃ᶠ j in atTop, Projected (size (j*12))) : TwoInputs := by
  refine ⟨markers.upper,1/30,by norm_num,?_⟩
  apply (matrix.and_eventually (eventually_ge_atTop 1)).mono
  intro j hj
  apply hj.1.bound
  change 2 ≤ 2 ^ (j*12)
  convert Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ j*12 by have := hj.2;omega) using 1

end Cloitre
end
end PartFitTarget

-- GainDefs.lean
section PartGainDefs
/-! The two non-axis blocks of the full shifted matrix, on the original labels. -/

noncomputable section
namespace QD.Queens.StartFit
open Finset Matrix
variable {n : ℕ}

abbrev Ax (n : ℕ) := Fin n ⊕ Fin n

def crossB (x : Label n → ℝ) : Matrix (Ax n) (Diag n) ℝ :=
  Matrix.of fun i j => neighbour (support univ) (prices x) (.inl i) (.inr j)

def offD (x : Label n → ℝ) : Matrix (Diag n) (Diag n) ℝ :=
  Matrix.of fun i j => neighbour (support univ) (prices x) (.inr i) (.inr j)

end QD.Queens.StartFit
end
end PartGainDefs

-- GainTrace.lean
section PartGainTrace
/-! The tangent inequality for the log determinant by the affine Jacobi
identity. For Z = M - I and Y = (I + tZ)⁻¹ Z, the derivative deficit is
t tr(ZY). Each diagonal summand of ZY is the energy of a column of Y.
This argument needs no spectral decomposition. -/

noncomputable section
namespace QD.LogGain
open Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem dot_pos (x : ι → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact sum_pos' (fun j _ => mul_self_nonneg (x j))
    ⟨i,mem_univ i,mul_self_pos.mpr hi⟩

private theorem segment (M : Matrix ι ι ℝ)
    (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x))
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (x : ι → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ ((1 + t • (M - 1)) *ᵥ x) := by
  rw [add_mulVec,one_mulVec,smul_mulVec,sub_mulVec,one_mulVec,
    dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_sub]
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,zero_mul,add_zero]
    exact dot_pos x hx
  · linarith only [mul_pos h (pos x hx),
      mul_nonneg (sub_nonneg.mpr ht.2) (dot_pos x hx).le]

omit [DecidableEq ι] in
private theorem energy_trace (Z A Y : Matrix ι ι ℝ) (sym : Zᵀ = Z) (solve : A * Y = Z)
    (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) :
    0 ≤ (Z * Y).trace := by
  refine sum_nonneg fun i _ => ?_
  have eq : A *ᵥ Y.col i = Z.col i := by
    exact congrArg (fun B : Matrix ι ι ℝ => B.col i) solve
  change 0 ≤ ∑ j, Z i j * Y j i
  have E : (∑ j, Z i j * Y j i) = Y.col i ⬝ᵥ (A *ᵥ Y.col i) := by
    rw [eq,dotProduct_comm,dotProduct]
    refine sum_congr rfl fun j _ => ?_
    have h : Z j i = Z i j := congrArg (fun B : Matrix ι ι ℝ => B i j) sym
    rw [col_apply,col_apply,h]
  rw [E]
  by_cases h : Y.col i = 0
  · rw [h,zero_dotProduct]
  · exact (pos _ h).le

theorem trace_bound (M : Matrix ι ι ℝ) (sym : Mᵀ = M)
    (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)) :
    Real.log M.det ≤ M.trace - (Fintype.card ι : ℝ) := by
  let Z := M - 1
  let f (t : ℝ) := Real.log (1 + t • Z).det
  let d (t : ℝ) := trace ((1 + t • Z)⁻¹ * Z)
  have unit (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : IsUnit (1 + t • Z) := by
    apply mulVec_injective_iff_isUnit.mp
    intro x y he
    by_contra h
    have H : 0 < (x-y) ⬝ᵥ ((1 + t • Z) *ᵥ (x-y)) :=
      segment M pos t ht _ (sub_ne_zero.mpr h)
    rw [mulVec_sub,he,sub_self,dotProduct_zero] at H
    exact lt_irrefl _ H
  have diff (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (d t) t :=
    jacobi Z t (unit t ht)
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope f d (show (0:ℝ)<1 by norm_num)
    (fun x hx => (diff x hx).continuousAt.continuousWithinAt)
    (fun x hx => diff x (Set.Ioo_subset_Icc_self hx))
  have hc := Set.Ioo_subset_Icc_self ht
  let A := 1 + t • Z
  let Y := A⁻¹ * Z
  have solve : A * Y = Z :=
    Matrix.mul_nonsing_inv_cancel_left A Z ((Matrix.isUnit_iff_isUnit_det A).mp (unit t hc))
  have s : Zᵀ = Z := by rw [show Z = M-1 from rfl,transpose_sub,sym,transpose_one]
  have low := energy_trace Z A Y s solve (segment M pos t hc)
  have diag := congrArg Matrix.trace solve
  unfold A at diag
  rw [add_mul,one_mul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul] at diag
  have upper : d t ≤ trace Z := by
    change Y.trace ≤ trace Z
    linarith only [diag,mul_nonneg ht.1.le low]
  rw [h] at upper
  simpa [f,Z,trace_sub,trace_one] using upper

end QD.LogGain
end
end PartGainTrace

-- GainBoard.lean
section PartGainBoard
/-! Identification with the determinant already used by the deletion estimate.
The shifted matrix is strictly positive by the same uniform gap. -/

noncomputable section
namespace QD.Queens.StartFit
open Finset Matrix Real
variable {n : ℕ} {x : Label n → ℝ}

def fullM (x : Label n → ℝ) :=
  shiftedMat (support univ) (prices x) (slacks x) (signed univ univ) (n:ℝ)

def axisM (x : Label n → ℝ) : Matrix (Ax n) (Ax n) ℝ :=
  Matrix.of fun i j => fullM x (.inl i) (.inl j)

theorem full_regular (hx : Fitted x) :
    ∃ C γ, Regular (support univ) (prices x) (slacks x) (signed univ univ) n C γ := by
  obtain ⟨C,c,δ,k,h⟩ := hx.start.valid
  have B := Margins.regular h
  simp only [asFrame,card_univ,Fintype.card_fin] at B
  exact ⟨_,_,B⟩

theorem full_symmetric (hx : Fitted x) : (fullM x)ᵀ = fullM x := by
  obtain ⟨_,_,R⟩ := full_regular hx
  exact shiftedMat_symm R.toParent

theorem full_positive (hx : Fitted x) (y : Label n → ℝ) (hy : y ≠ 0) :
    0 < y ⬝ᵥ (fullM x *ᵥ y) := by
  obtain ⟨_,_,R⟩ := full_regular hx
  have pos : 0 < ∑ i, (y i)^2 := by simpa [dotProduct,sq] using LogGain.dot_pos y hy
  rw [fullM,shiftedMat_mulVec]
  exact (mul_pos R.margin pos).trans_le (R.gap y)

theorem full_block (hx : Fitted x) :
    fullM x = fromBlocks (axisM x) (crossB x) (crossB x)ᵀ (1 + offD x) := by
  obtain ⟨_,_,R⟩ := full_regular hx
  have E (i j : Label n) : fullM x i j =
      (1 : Matrix (Label n) (Label n) ℝ) i j +
      offMatrix (support univ) (prices x) (signed univ univ) (n:ℝ) i j :=
    shiftedMat_entry R.toParent _ _
  have s (i : Diag n) : signed univ univ (.inr i) = 0 := by
    simp [signed,rows,cols,rowTag,colTag]
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · simp [E,offMatrix,crossB,s]
  · simp [E,offMatrix,crossB,s]
    exact neighbour_symm _ _ _ _
  · simp [E,offMatrix,offD,s,Matrix.one_apply]

theorem full_trace (hn : 0 < n) (hx : Fitted x) :
    trace (fullM x) = (Fintype.card (Label n) : ℝ) + 1 := by
  obtain ⟨_,_,R⟩ := full_regular hx
  have E (i : Label n) : fullM x i i =
      1 + signed univ univ i * signed univ univ i / (2*(n:ℝ)) := by
    rw [fullM,shiftedMat_entry R.toParent]
    simp [offMatrix,neighbour]
  have sum : (∑ i : Label n, signed univ univ i * signed univ univ i / (2*(n:ℝ))) = 1 := by
    simp [Fintype.sum_sum_type, signed,rows,cols,rowTag,colTag,nsmul_eq_mul]
    have hp : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  simp only [trace,diag_apply,E,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sum]

end QD.Queens.StartFit
end
end PartGainBoard

-- GainMass.lean
section PartGainMass
/-! No diagonal privacy hypothesis. Each pair of distinct labels has
at most one common cell, even when both label loads are large. -/

noncomputable section
namespace QD.Queens.StartFit
open Finset Matrix Real
variable {n : ℕ} {x : Label n → ℝ}

abbrev Slant (n : ℕ) := Fin (2*n-1)

def meetK (x : Label n → ℝ) : Matrix (Slant n) (Slant n) ℝ :=
  Matrix.of fun i j => offD x (.inl i) (.inr j)

private lemma one_pair (p : Finset (Label n) → ℝ) (i j : Label n) :
    neighbour (support univ) p i j ^ 2 =
    neighbour (support univ) (fun b => p b ^ 2) i j := by
  let T := (star (support univ) i).filter (fun b => j ∈ b.erase i)
  have size : T.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro b hb e he
    obtain ⟨hb, hbj⟩ := mem_filter.mp hb
    obtain ⟨he, hej⟩ := mem_filter.mp he
    obtain ⟨bs,bi⟩ := mem_filter.mp hb
    obtain ⟨es,ei⟩ := mem_filter.mp he
    by_contra hne
    exact (mem_erase.mp hbj).1 (card_le_one.mp ((linear univ).2 b bs e es hne)
      j (mem_inter.mpr ⟨(mem_erase.mp hbj).2,(mem_erase.mp hej).2⟩)
      i (mem_inter.mpr ⟨bi,ei⟩))
  unfold neighbour
  rw [← sum_filter, ← sum_filter]
  change (∑ b ∈ T, p b)^2 = ∑ b ∈ T, p b ^ 2
  rcases eq_empty_or_nonempty T with h|⟨b,hb⟩
  · simp [h]
  · have eq := eq_singleton_iff_unique_mem.mpr ⟨hb,fun _ hy => card_le_one.mp size _ hy _ hb⟩
    simp [eq]

private lemma cross_row (p : Finset (Label n) → ℝ) (i : Ax n) :
    ∑ j : Diag n, neighbour (support univ) p (.inl i) (.inr j) =
    2 * load (support univ) p (.inl i) := by
  unfold neighbour load
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_filter.mp hb).1
  simp [Fintype.sum_sum_type,labels,two_mul]

theorem cross_mass (x : Label n → ℝ) :
    ∑ i, (crossB x i) ⬝ᵥ (crossB x i) = 4 * sqMass (support univ) (prices x) := by
  simp only [dotProduct,crossB,of_apply,← sq,one_pair,cross_row]
  rw [← mul_sum, Fintype.sum_sum_type]
  let p := fun b => prices x b ^ 2
  change 2 * ((∑ i, load (support univ) p (rowTag i)) +
    ∑ j, load (support univ) p (colTag j)) = 4 * ∑ b ∈ support univ, p b
  simp_rw [load_row,load_col]
  rw [cells, sum_comm (f:=fun j i => p (labels (i,j)))]
  ring

theorem slant_load (p : Finset (Label n) → ℝ) (i : Slant n) :
    (∑ j : Slant n, neighbour (support univ) p (.inr (.inl i)) (.inr (.inr j))) =
    load (support univ) p (.inr (.inl i)) := by
  unfold neighbour load
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_filter.mp hb).1
  simp [labels]

theorem meet_mass (x : Label n → ℝ) :
    ∑ i, ∑ j, (meetK x i j)^2 = sqMass (support univ) (prices x) := by
  simp only [meetK,offD,of_apply,one_pair,slant_load]
  unfold load star sqMass
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨a,_,rfl⟩ := mem_image.mp hb
  simp [labels]

end QD.Queens.StartFit
end
end PartGainMass

-- GainBlock.lean
section PartGainBlock
/-! The two diagonal families form a substochastic interaction.
A diagonal has one neighbour per incident square in the other family. -/

noncomputable section
namespace QD.Queens.StartFit
open Finset Matrix Real
variable {n : ℕ} {x : Label n → ℝ}

theorem off_sym (x : Label n → ℝ) : (offD x)ᵀ = offD x := by
  ext i j
  exact neighbour_symm _ _ _ _

theorem off_row (hx : Fitted x) (i : Diag n) : ∑ j, offD x i j ≤ 1 := by
  have E : ∑ j, offD x i j = load (support univ) (prices x) (.inr i) := by
    simp only [offD,of_apply,neighbour,load]
    rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨hb,hi⟩ := mem_filter.mp hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    rcases i with i|i <;> simp [labels] at hi <;> subst i <;>
      simp [Fintype.sum_sum_type,labels]
  rw [E,← hx.balanced (.inr i)]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem off_nonneg (x : Label n → ℝ) (i j : Diag n) : 0 ≤ offD x i j := by
  refine sum_nonneg fun b _ => ite_nonneg ?_ le_rfl
  exact div_nonneg (exp_pos _).le (Nat.cast_nonneg _)

theorem diag_upper (hx : Fitted x) (z : Diag n → ℝ) :
    z ⬝ᵥ ((1 + offD x) *ᵥ z) ≤ 2 * (z ⬝ᵥ z) := by
  rw [add_mulVec,one_mulVec,dotProduct_add]
  linarith only [CloitreSharp.signed_row_bound (off_sym x) (off_nonneg x) (off_row hx) z 1
    (by norm_num)]

theorem diag_block (x : Label n → ℝ) :
    1 + offD x = fromBlocks 1 (meetK x) (meetK x)ᵀ 1 := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · have zero : offD x (.inl i) (.inl j) = 0 := by
      refine sum_eq_zero fun b hb => ?_
      obtain ⟨hb,hi⟩ := mem_filter.mp hb
      obtain ⟨a,_,rfl⟩ := mem_image.mp hb
      simp [labels] at hi
      subst i
      simp [labels]
    simp [Matrix.one_apply,zero]
  · simp [meetK]
  · have h : offD x (.inr i) (.inl j) = offD x (.inl j) (.inr i) := neighbour_symm _ _ _ _
    simp [meetK,h]
  · have zero : offD x (.inr i) (.inr j) = 0 := by
      refine sum_eq_zero fun b hb => ?_
      obtain ⟨hb,hi⟩ := mem_filter.mp hb
      obtain ⟨a,_,rfl⟩ := mem_image.mp hb
      simp [labels] at hi
      subst i
      simp [labels]
    simp [Matrix.one_apply,zero]

end QD.Queens.StartFit
end
end PartGainBlock

-- GainDirection.lean
section PartGainDirection
/-! One explicit test row suffices. The polynomial inequality only
requires a symmetric upper bound and one fixed direction of D. -/

noncomputable section
namespace QD.LogGain
open Matrix Finset

variable {ι : Type} [Fintype ι]

theorem row_saving (D : Matrix ι ι ℝ) (sym : Dᵀ = D)
    (hi : ∀ z, z ⬝ᵥ (D *ᵥ z) ≤ 2 * (z ⬝ᵥ z))
    (b v : ι → ℝ) (fixed : D *ᵥ v = v) (c : ℝ) :
    let w := ((1:ℝ)/2) • (b + c • v)
    b ⬝ᵥ b + 2*c*(b ⬝ᵥ v) - c^2*(v ⬝ᵥ v) ≤
      2 * (2*(b ⬝ᵥ w) - w ⬝ᵥ (D *ᵥ w)) := by
  dsimp only
  have swap : v ⬝ᵥ (D *ᵥ b) = b ⬝ᵥ v := by
    rw [dotProduct_mulVec,← mulVec_transpose,sym,fixed,dotProduct_comm]
  have h := hi (b - c • v)
  simp only [mulVec_add,mulVec_sub,mulVec_smul,fixed,sub_dotProduct,dotProduct_sub,
    add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,swap,
    dotProduct_comm v b] at h ⊢
  linarith only [h]

open CloitreSharp in
theorem row_witness {n i : ℕ} (hn : 2 ≤ n) (D : Matrix ι ι ℝ) (sym : Dᵀ = D)
    (hi : ∀ z, z ⬝ᵥ (D *ᵥ z) ≤ 2 * (z ⬝ᵥ z))
    (b v : ι → ℝ) (fixed : D *ᵥ v = v)
    (moment : b ⬝ᵥ v = 2*x n i) (length : v ⬝ᵥ v = 4*d n i) :
    ∃ w, b ⬝ᵥ b + (x n i)^2 / d n i ≤
      2 * (2*(b ⬝ᵥ w) - w ⬝ᵥ (D *ᵥ w)) := by
  have lower := row_saving D sym hi b v fixed (x n i / (2*d n i))
  dsimp only at lower
  rw [moment,length] at lower
  refine ⟨_,le_trans ?_ lower⟩
  have hp := d_pos hn i
  field_simp
  linarith

end QD.LogGain

namespace QD.Queens.StartFit
open Matrix Finset

def projectedSum (n : ℕ) :=
  ∑ i ∈ range n, (CloitreSharp.x n i)^2 / CloitreSharp.d n i

theorem both_projections (n : ℕ) :
    ∑ a : Ax n, (CloitreSharp.x n (Sum.elim Fin.val Fin.val a))^2 /
       CloitreSharp.d n (Sum.elim Fin.val Fin.val a) = 2 * projectedSum n := by
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,projectedSum,two_mul]
  rw [← Fin.sum_univ_eq_sum_range]

end QD.Queens.StartFit
end
end PartGainDirection

-- GainOdd.lean
section PartGainOdd
/-! Opposite axis signs give the same geometric moment. Truncate each odd
coordinate only beyond the furthest incident diagonal of that axis. -/

noncomputable section
namespace QD.Queens.StartFit
open Matrix Finset
variable {n : ℕ}

private def tickRight (n h k : ℕ) : ℝ :=
  if n ≤ k ∧ k < n+h then (k:ℝ) + 1 - n else 0

private def tick (n h : ℕ) (k : Fin (2*n-1)) : ℝ :=
  tickRight n h k.val - tickRight n h k.rev.val

private theorem tick_rev (h : ℕ) (k : Fin (2*n-1)) :
    tick n h k.rev = -tick n h k := by
  simp [tick]

private theorem tick_on (h : ℕ) (k : Fin (2*n-1))
    (hl : n ≤ k.val + h + 1) (hr : k.val < n + h) :
    tick n h k = (k.val:ℝ) + 1 - n := by
  have E : (k.rev.val:ℝ) + k.val + 2 = 2 * (n:ℝ) := by
    exact_mod_cast (show k.rev.val + k.val + 2 = 2*n by simp only [Fin.val_rev]; omega)
  unfold tick tickRight
  have R : k.rev.val < n + h := by simp only [Fin.val_rev]; omega
  by_cases a : n ≤ k.val
  · have b : ¬ n ≤ k.rev.val := by simp only [Fin.val_rev]; omega
    rw [if_pos ⟨a,hr⟩,if_neg (by tauto),sub_zero]
  by_cases b : n ≤ k.rev.val
  · rw [if_neg (by tauto),if_pos ⟨b,R⟩]
    linarith
  have c : (k.val:ℝ) + 1 = n := by
    exact_mod_cast (show k.val + 1 = n by simp only [Fin.val_rev] at b; omega)
  rw [if_neg (by tauto),if_neg (by tauto)]
  linarith

private theorem right_squared (hn : 2 ≤ n) (h : ℕ) (hh : h ≤ n-1) :
    (∑ k : Fin (2*n-1), (tickRight n h k.val)^2) = CloitreSharp.sqSum h := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (tickRight n h k)^2),
      show 2*n-1=n+(n-1) by omega,sum_range_add]
  have first : (∑ k ∈ range n, (tickRight n h k)^2) = 0 := by
    apply sum_eq_zero
    intro k hk
    simp [tickRight,not_le.mpr (mem_range.mp hk)]
  rw [first,zero_add,← sum_subset (range_mono hh) (f := fun k => (tickRight n h (n+k))^2) ?_]
  · apply sum_congr rfl
    intro k hk
    rw [tickRight,if_pos (show n ≤ n+k ∧ n+k<n+h by have := mem_range.mp hk; omega),Nat.cast_add]
    ring
  · intro k _ hk
    simp [tickRight,mem_range] at hk ⊢
    exact fun hk' => False.elim ((not_lt.mpr hk) hk')

private theorem tick_squared (hn : 2 ≤ n) (h : ℕ) (hh : h ≤ n-1) :
    (∑ k : Fin (2*n-1), (tick n h k)^2) = 2 * CloitreSharp.sqSum h := by
  have pair (k : Fin (2*n-1)) :
      tick n h k ^ 2 = tickRight n h k.val ^ 2 + tickRight n h k.rev.val ^ 2 := by
    unfold tick
    by_cases a : n ≤ k.val
    · have b : ¬ n ≤ k.rev.val := by simp only [Fin.val_rev]; omega
      have r : tickRight n h k.rev.val = 0 := if_neg (by tauto)
      rw [r,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
    simp [tickRight,a]
  simp_rw [pair]
  have e : (∑ k : Fin (2*n-1), (tickRight n h k.rev.val)^2) =
      ∑ k : Fin (2*n-1), (tickRight n h k.val)^2 :=
    Equiv.sum_comp Fin.revPerm (fun k => (tickRight n h k.val)^2)
  rw [sum_add_distrib,e,right_squared hn h hh,two_mul]

private def oddV (n h : ℕ) (sgn : ℝ) : Diag n → ℝ
  | .inl k => sgn * tick n h k
  | .inr k => tick n h k

private theorem odd_norm (hn : 2 ≤ n) (h : ℕ) (hh : h ≤ n-1) {s : ℝ} (hs : s^2 = 1) :
    oddV n h s ⬝ᵥ oddV n h s = 4 * CloitreSharp.sqSum h := by
  simp only [dotProduct,Diag,Fintype.sum_sum_type,oddV,← sq,mul_pow,hs,one_mul,
    tick_squared hn h hh]
  ring

private theorem odd_pair (x : Label n → ℝ) (v : Diag n → ℝ) (l : Label n) :
    (∑ j : Diag n, neighbour (support univ) (prices x) l (.inr j) * v j) =
      ∑ i, ∑ j, if l ∈ labels (i,j) then prices x (labels (i,j)) *
        (v (.inl (diff (i,j))) + v (.inr (plus (i,j))) - Sum.elim (fun _ => 0) v l) else 0 := by
  let z : Label n → ℝ := Sum.elim (fun _ => 0) v
  have E := neighbourEval (support univ) (prices x) l z
  have A (b : Finset (Label n)) (_hb : b ∈ support univ) :
      (if l ∈ b then prices x b * (∑ k ∈ b.erase l, z k) else 0) =
      (if l ∈ b then prices x b * ((∑ k ∈ b, z k) - z l) else 0) := by
    by_cases h : l ∈ b
    · rw [sum_erase_eq_sub h]
    · rw [if_neg h,if_neg h]
  rw [star,sum_filter,sum_congr rfl A,cells] at E
  have B (i j : Fin n) : (∑ k ∈ labels (i,j), z k) =
      v (.inl (diff (i,j))) + v (.inr (plus (i,j))) := by
    simp [labels,z]
  simp only [B,Label,Fintype.sum_sum_type,z,Sum.elim_inl,Sum.elim_inr,mul_zero,
    sum_const_zero,zero_add] at E
  rw [Fintype.sum_sum_type]
  exact E

private theorem fixed_diff (x : Label n → ℝ) (h : ℕ) (s : ℝ) (l : Fin (2*n-1)) :
    (offD x *ᵥ oddV n h s) (.inl l) =
      ∑ i, ∑ j, if l = diff (i,j) then prices x (labels (i,j)) * tick n h (plus (i,j)) else 0 := by
  simp only [offD,mulVec,dotProduct,of_apply,odd_pair]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases a : l = diff (i,j)
  · subst l
    simp [labels,oddV]
  · simp [labels,a]

private theorem fixed_plus (x : Label n → ℝ) (h : ℕ) (s : ℝ) (l : Fin (2*n-1)) :
    (offD x *ᵥ oddV n h s) (.inr l) =
      ∑ i, ∑ j, if l = plus (i,j) then prices x (labels (i,j)) * (s * tick n h (diff (i,j))) else 0 := by
  simp only [offD,mulVec,dotProduct,of_apply,odd_pair]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases a : l = plus (i,j)
  · subst l
    simp [labels,oddV]
  · simp [labels,a]

private theorem odd_fixed (hn : 2 ≤ n) {x : Label n → ℝ} (hx : Fitted x) (h : ℕ) (s : ℝ) :
    (1+offD x) *ᵥ oddV n h s = oddV n h s := by
  suffices z : offD x *ᵥ oddV n h s = 0 by rw [add_mulVec,one_mulVec,z,add_zero]
  have sym := sym_prices (by omega : 0 < n) hx
  funext l
  rcases l with l|l
  · rw [Pi.zero_apply,fixed_diff]
    let F (i j : Fin n) :=
      if l = diff (i,j) then prices x (labels (i,j)) * tick n h (plus (i,j)) else 0
    have pair (i j : Fin n) : F i j = -F j.rev i.rev := by
      have d : diff (i,j) = diff (j.rev,i.rev) := by
        ext
        simp only [diff,Fin.val_rev]
        omega
      have p : (plus (i,j)).rev = plus (j.rev,i.rev) := by
        ext
        simp only [plus,Fin.val_rev]
        omega
      unfold F
      rw [←d,←p,tick_rev,(sym i j).2]
      split <;> ring
    have e : (∑ i, ∑ j, F i j) = -∑ i, ∑ j, F i j := by
      conv_lhs => rw [sum_comm]
      rw [←sum_neg_distrib]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
      rw [←sum_neg_distrib]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun i => pair i j
    change (∑ i, ∑ j, F i j) = 0
    linarith
  · rw [Pi.zero_apply,fixed_plus]
    let F (i j : Fin n) :=
      if l = plus (i,j) then prices x (labels (i,j)) * (s * tick n h (diff (i,j))) else 0
    have pair (i j : Fin n) : F i j = -F j i := by
      have d : (diff (i,j)).rev = diff (j,i) := by
        ext
        simp only [diff,Fin.val_rev]
        omega
      have p : plus (i,j) = plus (j,i) := by
        ext
        simp only [plus]
        omega
      unfold F
      rw [←d,←p,tick_rev,(sym i j).1]
      split <;> ring
    have e : (∑ i, ∑ j, F i j) = -∑ i, ∑ j, F i j := by
      conv_lhs => rw [sum_comm]
      rw [←sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [←sum_neg_distrib]
      exact sum_congr rfl fun i _ => pair i j
    change (∑ i, ∑ j, F i j) = 0
    linarith

private theorem odd_row (i j : Fin n) (h : ℕ) (hi : h = max i.val (n-1-i.val)) :
    oddV n h 1 (.inl (diff (i,j))) + oddV n h 1 (.inr (plus (i,j))) =
      2 * CloitreSharp.x n i.val := by
  simp only [oddV,one_mul]
  rw [tick_on h _ (by simp only [diff]; omega) (by simp only [diff]; omega),
      tick_on h _ (by simp only [plus]; omega) (by simp only [plus]; omega)]
  simp only [diff,plus,CloitreSharp.x,Nat.cast_add,Nat.cast_sub (show j.val ≤ n-1 by omega),
    Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
  ring

private theorem odd_col (i j : Fin n) (h : ℕ) (hj : h = max j.val (n-1-j.val)) :
    oddV n h (-1) (.inl (diff (i,j))) + oddV n h (-1) (.inr (plus (i,j))) =
      2 * CloitreSharp.x n j.val := by
  simp only [oddV]
  rw [tick_on h _ (by simp only [diff]; omega) (by simp only [diff]; omega),
      tick_on h _ (by simp only [plus]; omega) (by simp only [plus]; omega)]
  simp only [diff,plus,CloitreSharp.x,Nat.cast_add,Nat.cast_sub (show j.val ≤ n-1 by omega),
    Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
  ring

private theorem odd_moment {x : Label n → ℝ} (hx : Fitted x) (a : Ax n)
    (v : Diag n → ℝ) (t : ℝ)
    (he : ∀ i j : Fin n, Sum.inl a ∈ labels (i,j) →
      v (.inl (diff (i,j))) + v (.inr (plus (i,j))) = t) :
    (crossB x a) ⬝ᵥ v = t := by
  have E : load (support univ) (prices x) (.inl a) = 1 := by
    simpa [slacks] using hx.balanced (.inl a)
  simp only [dotProduct,crossB,of_apply,odd_pair,Sum.elim_inl,sub_zero]
  refine Eq.trans ?_ (show load (support univ) (prices x) (.inl a) * t = t by rw [E,one_mul])
  rw [load_xy,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : Sum.inl a ∈ labels (i,j)
  · rw [if_pos e,if_pos e,he i j e]
  · rw [if_neg e,if_neg e,zero_mul]

theorem odd_data (hn : 2 ≤ n) {x : Label n → ℝ} (hx : Fitted x) (a : Ax n) :
    ∃ v : Diag n → ℝ, (1 + offD x) *ᵥ v = v ∧ (crossB x a) ⬝ᵥ v =
      2 * CloitreSharp.x n (Sum.elim Fin.val Fin.val a) ∧
      v ⬝ᵥ v = 4 * CloitreSharp.d n (Sum.elim Fin.val Fin.val a) := by
  rcases a with a|a
  · let h := max a.val (n-1-a.val)
    refine ⟨oddV n h 1,odd_fixed hn hx _ _,odd_moment hx _ _ _ ?_,
      odd_norm hn h (by unfold h; omega) (by norm_num)⟩
    intro i j e
    simp [labels] at e
    subst i
    exact odd_row a j h rfl
  · let h := max a.val (n-1-a.val)
    refine ⟨oddV n h (-1),odd_fixed hn hx _ _,odd_moment hx _ _ _ ?_,
      odd_norm hn h (by unfold h; omega) (by norm_num)⟩
    intro i j e
    simp [labels] at e
    subst j
    exact odd_col i a h rfl

end QD.Queens.StartFit
end
end PartGainOdd

-- GainCongr.lean
section PartGainCongr
/-! A determinant-preserving congruence before applying the trace bound. -/

noncomputable section
namespace QD.LogGain
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem congr_bound (M J : Matrix ι ι ℝ) (sym : Mᵀ = M)
    (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)) (unit : J.det = 1) :
    Real.log M.det ≤ (J * M * Jᵀ).trace - (Fintype.card ι : ℝ) := by
  have inv : IsUnit Jᵀ := (isUnit_iff_isUnit_det _).mpr (by rw [det_transpose,unit]; exact isUnit_one)
  have S : (J * M * Jᵀ)ᵀ = J * M * Jᵀ := by
    rw [transpose_mul,transpose_mul,transpose_transpose,sym,Matrix.mul_assoc]
  have P (x : ι → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ ((J * M * Jᵀ) *ᵥ x) := by
    have ne : Jᵀ *ᵥ x ≠ 0 := by
      intro h
      exact hx (mulVec_injective_iff_isUnit.mpr inv (h.trans (mulVec_zero _).symm))
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    exact pos _ ne
  have h := trace_bound _ S P
  rwa [det_mul,det_mul,det_transpose,unit,one_mul,mul_one] at h

end QD.LogGain
end
end PartGainCongr

-- GainShear.lean
section PartGainShear
/-! A triangular congruence with an explicit row-by-row trace reduction.
The two diagonal families are treated by a second application of the same identity. -/

noncomputable section
namespace QD.LogGain
open Matrix Finset

variable {α ι : Type} [Fintype α] [Fintype ι]

private lemma trace_blocks (A : Matrix α α ℝ) (B : Matrix α ι ℝ)
    (C : Matrix ι α ℝ) (D : Matrix ι ι ℝ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  rw [Matrix.trace, Fintype.sum_sum_type]
  rfl

private lemma trace_pair (B W : Matrix α ι ℝ) :
    (B * Wᵀ).trace = ∑ a, (B a) ⬝ᵥ (W a) := by
  rfl

private lemma trace_quad (W : Matrix α ι ℝ) (D : Matrix ι ι ℝ) :
    (W * D * Wᵀ).trace = ∑ a, (W a) ⬝ᵥ (D *ᵥ W a) := by
  rw [Matrix.mul_assoc]
  rfl

variable [DecidableEq α]

private lemma block_shear (A : Matrix α α ℝ) (B W : Matrix α ι ℝ) (D H : Matrix ι ι ℝ) :
    let T := fromBlocks 1 (-W) 0 H
    (T * fromBlocks A B Bᵀ D * Tᵀ).trace =
      A.trace + (H * D * Hᵀ).trace -
        ∑ a, (2 * ((B a) ⬝ᵥ (W a)) - ((W a) ⬝ᵥ (D *ᵥ W a))) := by
  dsimp only
  simp only [fromBlocks_transpose, transpose_one, transpose_zero, transpose_neg,
    fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
    zero_add, trace_blocks, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
    trace_add, trace_neg, trace_quad]
  simp only [trace_pair, sum_sub_distrib, ← mul_sum]
  have h : (∑ a, W a ⬝ᵥ B a) = ∑ a, B a ⬝ᵥ W a :=
    sum_congr rfl fun a _ => dotProduct_comm (W a) (B a)
  rw [h]
  ring

variable [DecidableEq ι]

private lemma diag_shear (D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (K : Matrix ι ι ℝ)
    (hd : D = fromBlocks 1 K Kᵀ 1) :
    let H := fromBlocks 1 (-K) 0 1
    (H * D * Hᵀ).trace = D.trace - (∑ i, ∑ j, (K i j)^2) := by
  dsimp only
  rw [hd, block_shear, trace_blocks]
  simp only [transpose_one, Matrix.one_mul, one_mulVec]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show 2 * (K i ⬝ᵥ K i) - K i ⬝ᵥ K i = K i ⬝ᵥ K i by ring]
  simp only [dotProduct, sq]

theorem shear (M : Matrix (α ⊕ (ι ⊕ ι)) (α ⊕ (ι ⊕ ι)) ℝ) (A : Matrix α α ℝ)
    (B W : Matrix α (ι ⊕ ι) ℝ) (D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (K : Matrix ι ι ℝ)
    (hm : M = fromBlocks A B Bᵀ D) (hd : D = fromBlocks 1 K Kᵀ 1) :
    ∃ J : Matrix (α ⊕ (ι ⊕ ι)) (α ⊕ (ι ⊕ ι)) ℝ,
      J.det = 1 ∧ (J * M * Jᵀ).trace = M.trace - (∑ i, ∑ j, (K i j)^2) -
        ∑ a, (2 * ((B a) ⬝ᵥ (W a)) - ((W a) ⬝ᵥ (D *ᵥ W a))) := by
  refine ⟨fromBlocks 1 (-W) 0 (fromBlocks 1 (-K) 0 1), ?_, ?_⟩
  · rw [det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, det_one, one_mul, one_mul]
  · rw [hm, block_shear, diag_shear D K hd, trace_blocks]
    ring

end QD.LogGain
end
end PartGainShear

-- GainFull.lean
section PartGainFull
/-! No matrix estimate remains as a hypothesis on the fitted board. -/

noncomputable section
namespace QD.Queens.StartFit
open Finset Matrix Real
variable {n : ℕ} {x : Label n → ℝ}

theorem axis_saving (hn : 2 ≤ n) (hx : Fitted x) :
    ∃ W : Matrix (Ax n) (Diag n) ℝ,
      2 * sqMass (support univ) (prices x) + projectedSum n ≤
      ∑ a, (2 * ((crossB x a) ⬝ᵥ (W a)) - ((W a) ⬝ᵥ ((1 + offD x) *ᵥ W a))) := by
  let D := 1 + offD x
  have sym : Dᵀ = D := by rw [show D = 1 + offD x from rfl,transpose_add,transpose_one,off_sym]
  have step (a : Ax n) : ∃ w, crossB x a ⬝ᵥ crossB x a +
      (CloitreSharp.x n (Sum.elim Fin.val Fin.val a))^2 /
        CloitreSharp.d n (Sum.elim Fin.val Fin.val a) ≤
      2 * (2 * (crossB x a ⬝ᵥ w) - w ⬝ᵥ (D *ᵥ w)) := by
    obtain ⟨v,f,m,l⟩ := odd_data hn hx a
    exact LogGain.row_witness hn D sym (diag_upper hx) (crossB x a) v f m l
  obtain ⟨w,hw⟩ := Classical.axiomOfChoice step
  refine ⟨Matrix.of w,?_⟩
  have sum := sum_le_sum (s:=univ) (fun a _ => hw a)
  rw [sum_add_distrib,cross_mass,both_projections,← mul_sum] at sum
  change 2 * sqMass (support univ) (prices x) + projectedSum n ≤
      ∑ a, (2 * ((crossB x a) ⬝ᵥ (w a)) - ((w a) ⬝ᵥ (D *ᵥ w a)))
  linarith only [sum]

theorem projected_logdet (hn : 2 ≤ n) (hx : Fitted x) :
    Real.log (fullM x).det ≤ 1 - 3*sqMass (support univ) (prices x) - projectedSum n := by
  obtain ⟨W,hw⟩ := axis_saving hn hx
  obtain ⟨J,u,t⟩ := LogGain.shear (fullM x) (axisM x) (crossB x) W
    (1+offD x) (meetK x) (full_block hx) (diag_block x)
  have bound := LogGain.congr_bound (fullM x) J (full_symmetric hx) (full_positive hx) u
  rw [t,full_trace (by omega) hx,meet_mass] at bound
  linarith only [bound,hw]

theorem fitted_logdet (hn : 2 ≤ n) (hx : Fitted x) :
    Real.log (fullM x).det ≤ 3/5 - 3*sqMass (support univ) (prices x) := by
  have lower : (2:ℝ)/5 ≤ projectedSum n := CloitreSharp.projection hn
  linarith only [lower,projected_logdet hn hx]

end QD.Queens.StartFit
end
end PartGainFull

-- GainTarget.lean
section PartGainTarget
/-! The determinant gain is unconditional on the required sizes.
Only the upper estimate remains as an input to the negated catalogue limit. -/

noncomputable section
namespace Cloitre
open QD QD.Queens QD.Queens.StartFit Filter Real Topology OMA.S_oeis_a000170

/-- The actual determinant, including the original rank-one gauge. -/
theorem board_det {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    let f := fittedBoard n
    0 < gammaDet (support f.T) f.P f.s f.g f.m ∧
    log (gammaDet (support f.T) f.P f.s f.g f.m) ≤
      3/5 - 3*sqMass (support f.T) f.P := by
  dsimp only
  have hx := chosenFit hn h4
  have hn' : 2 ≤ n := by omega
  rw [show (fittedBoard n).m = n from hx.start.size]
  obtain ⟨_,_,R⟩ := full_regular hx
  exact ⟨R.gamma_pos, fitted_logdet hn' hx⟩

theorem board_gain {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    (log 2 - 3/5)/2 ≤ correction n := by
  have h := (board_det hn h4).2
  unfold correction
  dsimp only
  linarith only [h]

theorem determinant_gain {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    1/30 ≤ correction n := by
  have h : (2 : ℝ) / 3 ≤ log 2 := by
    convert Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
  linarith only [h,board_gain hn h4]

theorem sparse_gain : ∀ᶠ j in atTop, 1/30 ≤ correction (size (j*12)) := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with j hj
  apply determinant_gain (by unfold size; positivity)
  change 2^2 ∣ (2:ℕ)^(j*12)
  exact pow_dvd_pow _ (by omega)

theorem positive_surplus (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, 0 < a (size (j*12)) ∧
      1/30 - ε ≤ U (j*12) - reference (j*12) := by
  filter_upwards [sparse_gain,lower_surplus ε he] with j g h
  exact ⟨h.1,(sub_le_sub_right g ε).trans h.2⟩

theorem sharp_surplus (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, 0 < a (size (j*12)) ∧
      (log 2 - 3/5)/2 - ε ≤ U (j*12) - reference (j*12) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),lower_surplus ε he] with j hj h
  have div : 4 ∣ size (j*12) := pow_dvd_pow (2:ℕ) (show 2 ≤ j*12 by omega)
  have g := board_gain (by unfold size; positivity) div
  exact ⟨h.1,(sub_le_sub_right g ε).trans h.2⟩

/-- This lower bound is for the literal nonattacking permutation count.
It has no determinant or history hypothesis. -/
theorem surplus_count (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      ((size (j*12)).factorial : ℝ) * exp (reference (j*12) + (log 2 - 3/5)/2 - ε) ≤
        (a (size (j*12)) : ℝ) := by
  filter_upwards [sharp_surplus ε he] with j h
  have pos : 0 < (a (size (j*12)) : ℝ) := by exact_mod_cast h.1
  have f : 0 < ((size (j*12)).factorial : ℝ) := by positivity
  have low := h.2
  rw [U,u,log_div pos.ne' f.ne'] at low
  rw [← exp_log f,← exp_add]
  exact (exp_le_exp.mpr (by linarith only [low])).trans_eq (exp_log pos)

theorem upper_suffices (upper : Small (U - reference)) : TwoInputs :=
  ⟨upper,1/30,by norm_num,sparse_gain.frequently⟩

theorem conditionalUpper (upper : Small (U - reference)) : ¬ (
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / ((n.factorial : ℝ) / c ^ n)) atTop (nhds 1)) :=
  (upper_suffices upper).conditionalTarget

theorem conditionalMarkers (h : MarkerWitnesses) : ¬ Strong :=
  conditionalUpper h.upper

/-- Explicit quantifiers for the one remaining assumption. -/
theorem conditionalExplicit (upper :
    ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, ∃ j : ℕ, L ≤ j ∧
      log ((a (2^j) : ℝ) / ((2^j : ℕ).factorial : ℝ)) ≤ reference j + ε * ((2^j : ℕ) : ℝ)) :
    ¬ Strong := by
  apply conditionalUpper
  intro ε he
  refine frequently_atTop.2 fun L => ?_
  obtain ⟨j,hj,h⟩ := upper ε he L
  refine ⟨j,hj,?_⟩
  rw [Pi.sub_apply,sub_le_iff_le_add,add_comm]
  exact h

end Cloitre
end
end PartGainTarget

-- MarkDefs.lean
section PartMarkDefs
/-! A placement completed by singleton diagonal markers is a partition of the labels. -/

noncomputable section
namespace Cloitre.Mark
open Finset Real QD QD.Queens QD.Queens.StartFit CloitreUpper
open scoped Classical
variable {n : ℕ}

abbrev Obj (n : ℕ) := Square n ⊕ Diag n
abbrev Idx (n : ℕ) := Fin (slots n)
abbrev Order (n : ℕ) := Equiv.Perm (Idx n)

def foot : Obj n → Finset (Label n)
  | .inl a => labels a
  | .inr l => {Sum.inr l}

def isQ : Obj n → ℝ
  | .inl _ => 1
  | .inr _ => 0

structure Pack (n : ℕ) where
  obj : Sol n → Idx n → Obj n
  inj : ∀ s, Function.Injective (obj s)
  covers : ∀ s (l : Label n), ∃! q, l ∈ foot (obj s q)
  cell : ∀ s (a : Square n), (∃ q, obj s q = Sum.inl a) ↔ s.val a.1 = a.2

def free (P : Pack n) (s : Sol n) (rankPerm : Order n) (j : ℕ) (o : Obj n) : Prop :=
  ∀ q, j ≤ (rankPerm q).val → Disjoint (foot o) (foot (P.obj s q))

def action (P : Pack n) (hn : 0 < n) (i : ℕ) (h : Hist n) : Obj n :=
  if hi : i < slots n then P.obj h.1 (h.2.symm ⟨i,hi⟩) else Sum.inr (Sum.inl ⟨0, by omega⟩)

end Cloitre.Mark
end
end PartMarkDefs

-- MarkPath.lean
section PartMarkPath
/-! Reveal objects from the largest rank down. Each prefix stores objects in
their actual ranks. Empty entries can contain a fixed dummy marker, as
the number of remaining slots is always known. -/

noncomputable section
namespace Cloitre.Mark
open Finset Real QD QD.Queens QD.Queens.StartFit CloitreUpper
open scoped Classical
variable {n : ℕ}

private abbrev RecordAt (n : ℕ) := Idx n → Obj n

private def dummy (hn : 0 < n) : Obj n := .inr (.inl ⟨0, by omega⟩)

private def record (hn : 0 < n) (P : Pack n) (i : ℕ) (h : Hist n) : RecordAt n :=
  fun k => if i ≤ k.val then P.obj h.1 (h.2.symm k) else dummy hn

private def forgetRank (hn : 0 < n) (i : ℕ) (c : RecordAt n) : RecordAt n :=
  fun k => if k.val = i then dummy hn else c k

private def current (hn : 0 < n) (i : ℕ) (c : RecordAt n) : Obj n :=
  if hi : i < slots n then c ⟨i,hi⟩ else dummy hn

private def clearOf (j : ℕ) (b : RecordAt n) (o : Obj n) : Prop :=
  ∀ k, j ≤ k.val → Disjoint (foot o) (foot (b k))

private theorem recover (hn : 0 < n) (P : Pack n) :
    Function.Injective (record hn P 0) := by
  rintro ⟨s,rankPerm⟩ ⟨t,ρ⟩ h
  have E (k : Idx n) : P.obj s (rankPerm.symm k) = P.obj t (ρ.symm k) := by
    simpa [record] using congrFun h k
  have he : s = t := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    obtain ⟨q,hq⟩ := (P.cell s (i,s.val i)).mpr rfl
    have e := E (rankPerm q)
    rw [rankPerm.symm_apply_apply,hq] at e
    exact ((P.cell t (i,s.val i)).mp ⟨_,e.symm⟩).symm
  subst t
  have hr : rankPerm = ρ := by
    apply Equiv.ext
    intro k
    have e := P.inj s (E (rankPerm k))
    rw [rankPerm.symm_apply_apply] at e
    exact ((congrArg ρ e).trans (ρ.apply_symm_apply _)).symm
  rw [hr]

private theorem record_end (hn : 0 < n) (P : Pack n) (h l : Hist n) :
    record hn P (slots n) h = record hn P (slots n) l := by
  funext k
  simp [record,not_le.mpr k.isLt]

private theorem record_parent (hn : 0 < n) (P : Pack n) (i : ℕ) (h : Hist n) :
    forgetRank hn i (record hn P i h) = record hn P (i+1) h := by
  funext k
  unfold forgetRank record
  split_ifs <;> first | rfl | omega

private theorem current_action (hn : 0 < n) (P : Pack n) (i : ℕ) (h : Hist n) :
    current hn i (record hn P i h) = action P hn i h := by
  unfold current action
  split <;> simp [record,dummy]

private theorem clear_record (hn : 0 < n) (P : Pack n) (j : ℕ) (h : Hist n) (o : Obj n) :
    clearOf j (record hn P j h) o ↔ free P h.1 h.2 j o := by
  constructor
  · intro test q hq
    simpa [record,hq] using test (h.2 q) hq
  · intro test k hk
    simpa [record,hk] using test (h.2.symm k) (by simpa using hk)

private theorem free_action (hn : 0 < n) (P : Pack n) (i : ℕ) (hi : i < slots n)
    (h : Hist n) : free P h.1 h.2 (i+1) (action P hn i h) := by
  intro q hq
  rw [action,dif_pos hi]
  apply disjoint_left.mpr
  intro l hl hq'
  have e : h.2.symm ⟨i,hi⟩ = q := (P.covers h.1 l).unique hl hq'
  rw [← e,h.2.apply_symm_apply] at hq
  exact Nat.not_succ_le_self i hq

private theorem recover_child (hn : 0 < n) (i : ℕ) (hi : i < slots n)
    {c d : RecordAt n} (hg : forgetRank hn i c = forgetRank hn i d)
    (hc : current hn i c = current hn i d) : c = d := by
  funext k
  by_cases hk : k.val = i
  · have eq : k = ⟨i,hi⟩ := Fin.ext hk
    rw [eq]
    simpa [current,hi] using hc
  · simpa [forgetRank,hk] using congrFun hg k

private def budget (w : ℕ → Obj n → ℝ) (i : ℕ) (b : RecordAt n) :=
  ∑ o : Obj n, if clearOf (i+1) b o then w i o else 0

/-- Distinct children of a prefix yield distinct available objects. -/
private theorem next_mass (hn : 0 < n) (P : Pack n) (w : ℕ → Obj n → ℝ)
    (hw : ∀ i < slots n, ∀ o, 0 < w i o) (i : ℕ) (hi : i < slots n) (b : RecordAt n) :
    (∑ c ∈ univ.image (record hn P i) with forgetRank hn i c = b, w i (current hn i c)) ≤
       budget w i b := by
  let T := (univ.image (record hn P i)).filter (fun c => forgetRank hn i c = b)
  have inj : Set.InjOn (current hn i) (↑T : Set (RecordAt n)) := by
    intro c hc d hd eq
    exact recover_child hn i hi ((mem_filter.mp hc).2.trans (mem_filter.mp hd).2.symm) eq
  have sub : T.image (current hn i) ⊆ univ.filter (clearOf (i+1) b) := by
    intro o ho
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ho
    obtain ⟨hc,he⟩ := mem_filter.mp hc
    obtain ⟨h,_,rfl⟩ := mem_image.mp hc
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← he,record_parent,current_action,clear_record]
    exact free_action hn P i hi h
  unfold budget
  rw [← sum_filter]
  exact (sum_image (f:=w i) inj).symm.le.trans
    (sum_le_sum_of_subset_of_nonneg sub (fun o _ _ => (hw i hi o).le))

/-- The entropy bound for completed queen placements. The only required
estimate on the candidate weights is an unconditional sum over histories. -/
theorem path_total (hn : 0 < n) (P : Pack n) (hq : 0 < OMA.S_oeis_a000170.a n)
    (w : ℕ → Obj n → ℝ) (hw : ∀ i < slots n, ∀ o, 0 < w i o)
    (mean : ∀ i < slots n, (∑ h : Hist n, ∑ o : Obj n,
      if free P h.1 h.2 (i+1) o then w i o else 0) ≤
      (Fintype.card (Hist n) : ℝ) * ((i:ℝ)+1)) :
    (Fintype.card (Hist n) : ℝ) * Real.log (OMA.S_oeis_a000170.a n : ℝ) +
    (∑ i ∈ range (slots n), ∑ h : Hist n, Real.log (w i (action P hn i h))) ≤ 0 := by
  let : Nonempty (Hist n) := Fintype.card_pos_iff.mp
    (by rw [history_card]; exact Nat.mul_pos hq (Nat.factorial_pos _))
  have hb (i : ℕ) (hi : i < slots n) :
      (∑ h : Hist n, budget w i (record hn P (i+1) h)) ≤
      (Fintype.card (Hist n) : ℝ) * ((i:ℝ)+1) := by
    simp only [budget,clear_record]
    exact mean i hi
  have H := historyTotal (slots n) (OMA.S_oeis_a000170.a n) hq (history_card n) (record hn P)
    (forgetRank hn) (fun i c => w i (current hn i c)) (budget w)
    (recover hn P) (record_end hn P) (fun i _ h => record_parent hn P i h)
    (fun i hi c _ => hw i hi _) (fun i hi b _ => next_mass hn P w hw i hi b) hb
  simpa only [current_action] using H

end Cloitre.Mark
end
end PartMarkPath

-- MarkLabels.lean
section PartMarkLabels
/-! Exact partition sums and the uniform location of the n queens among the objects. -/

noncomputable section
namespace Cloitre.Mark
open Finset Real QD QD.Queens QD.Queens.StartFit CloitreUpper
open scoped Classical
variable {n : ℕ}

theorem pack_total (P : Pack n) (s : Sol n) (z : Label n → ℝ) :
    ∑ q, along z (foot (P.obj s q)) = ∑ l, z l := by
  have E (q : Idx n) : along z (foot (P.obj s q)) =
      ∑ l, if l ∈ foot (P.obj s q) then z l else 0 := by
    rw [sum_ite_mem,univ_inter,along]
  simp_rw [E]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  obtain ⟨q,hq,hu⟩ := P.covers s l
  rw [sum_eq_single q, if_pos hq]
  · intro j _ hj
    exact if_neg (fun h => hj (hu j h))
  · simp

theorem queen_total (P : Pack n) (s : Sol n) : ∑ q, isQ (P.obj s q) = n := by
  let z : Label n → ℝ := Sum.elim (Sum.elim (fun _ => 1) (fun _ => 0)) (fun _ => 0)
  have ws (o : Obj n) : isQ o = along z (foot o) := by
    rcases o with o|o <;> simp [isQ,along,foot,labels,z]
  simp_rw [ws]
  rw [pack_total]
  simp [z,Fintype.sum_sum_type]

theorem over_ranks (hn : 0 < n) (P : Pack n) (h : Hist n) (f : Obj n → ℝ) :
    ∑ i ∈ range (slots n), f (action P hn i h) = ∑ q, f (P.obj h.1 q) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Eq.trans ?_ (Equiv.sum_comp h.2.symm (fun q => f (P.obj h.1 q)))
  exact sum_congr rfl fun i _ => by simp [action,i.isLt]

theorem label_total (hn : 0 < n) (P : Pack n) (h : Hist n) (z : Label n → ℝ) :
    ∑ i ∈ range (slots n), along z (foot (action P hn i h)) = ∑ l, z l := by
  rw [over_ranks hn P h (fun o => along z (foot o)),pack_total]

private theorem uniform_rank (hn : 0 < n) (P : Pack n) (s : Sol n)
    (i j : Idx n) :
    (∑ rankPerm : Order n, isQ (action P hn i.val (s,rankPerm))) =
      ∑ rankPerm : Order n, isQ (action P hn j.val (s,rankPerm)) := by
  refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap i j)) _ _ ?_
  intro rankPerm
  have aux : ((Equiv.swap i j)*rankPerm).symm j = rankPerm.symm i := by
    apply ((Equiv.swap i j)*rankPerm).injective
    rw [Equiv.apply_symm_apply,Equiv.Perm.mul_apply,Equiv.apply_symm_apply,Equiv.swap_apply_left]
  simp [action,Equiv.coe_mulLeft,aux]

theorem freq (hn : 0 < n) (P : Pack n) (i : ℕ) (hi : i < slots n) :
    (∑ h : Hist n, isQ (action P hn i h)) =
      (Fintype.card (Hist n) : ℝ) * ((n:ℝ) / slots n) := by
  have size : (0:ℝ) < slots n := by exact_mod_cast (show 0 < slots n by omega)
  have E (j : ℕ) (hj : j ∈ range (slots n)) :
      (∑ h : Hist n, isQ (action P hn j h)) = ∑ h : Hist n, isQ (action P hn i h) := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    exact sum_congr rfl fun s _ => uniform_rank hn P s ⟨j,mem_range.mp hj⟩ ⟨i,hi⟩
  have count := sum_congr (s₁:=range (slots n)) rfl E
  rw [sum_comm, sum_const,card_range,nsmul_eq_mul] at count
  have all (h : Hist n) : (∑ j ∈ range (slots n), isQ (action P hn j h)) = n :=
    (over_ranks hn P h isQ).trans (queen_total P h.1)
  simp_rw [all] at count
  rw [sum_const,card_univ,nsmul_eq_mul] at count
  rw [← mul_div_assoc, eq_div_iff size.ne',mul_comm]
  exact count.symm

end Cloitre.Mark
end
end PartMarkLabels

-- MarkWeights.lean
section PartMarkWeights
/-! The adjusted cell weights and the exact label potential paid by each object. -/

noncomputable section
namespace Cloitre.Mark
open Finset Real QD QD.Queens QD.Queens.StartFit CloitreUpper
open scoped Classical
variable {n : ℕ}

def bound : ℝ := exp (4*76)

theorem bound_pos : 0 < bound := exp_pos _

def wt (x : Label n → ℝ) (k : ℝ) (i : ℕ) : Obj n → ℝ
  | .inl a => prices x (labels a) / adjusted (xrank n i) k
  | .inr l => exp (x (.inr l))

theorem cell_bound (hn : 2 ≤ n) (x : Label n → ℝ) (hx : Fitted x) (a : Square n) :
    prices x (labels a) ≤ bound / (n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h : |along x (labels a)| ≤ 4*76 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ labels a, (76:ℝ) := sum_le_sum (fun i _ => hx.bounded i)
      _ = 4*76 := by simp
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (abs_le.mp h).2) hp.le

theorem cell_sum (x : Label n → ℝ) (hx : Fitted x) :
    ∑ a : Square n, prices x (labels a) = n := by
  have h := cell_total x hx.balanced
  rw [support,sum_image labelsInjective.injOn] at h
  exact h

theorem wt_pos (hn : 0 < n) (x : Label n → ℝ) {k : ℝ} (hk : 1 ≤ k)
    (i : ℕ) (o : Obj n) : 0 < wt x k i o := by
  have h : 0 < k := by linarith
  rcases o with a|l
  · rw [wt,prices,adjusted,xrank]
    positivity
  · exact exp_pos _

theorem wt_log (hn : 0 < n) (x : Label n → ℝ) {k : ℝ} (hk : 1 ≤ k)
    (i : ℕ) (o : Obj n) :
    log (wt x k i o) = along (unscale x) (foot o) -
      isQ o * log (adjusted (xrank n i) k) := by
  rcases o with a|l
  · have h : 0 < k := by linarith
    have d : 0 < adjusted (xrank n i) k := by unfold adjusted xrank; positivity
    rw [wt,unscale_prices (by exact_mod_cast hn),log_div (exp_pos _).ne' d.ne',
      log_exp,isQ,one_mul,foot]
  · simp [wt,foot,isQ,along,unscale,axisHalf,signed,rows,cols,rowTag,colTag]

end Cloitre.Mark
end
end PartMarkWeights

-- MarkCost.lean
section PartMarkCost
/-! A weighted count for the actual ordering space, with the candidate
mass bound isolated. No coding of a prefix by a natural number is needed. -/

noncomputable section
namespace Cloitre.Mark
open Finset Real QD QD.Queens QD.Queens.StartFit CloitreUpper
open scoped Classical
variable {n : ℕ}
open OMA.S_oeis_a000170

theorem cost (hn : 0 < n) (P : Pack n) (hq : 0 < a n)
    (x : Label n → ℝ) {k : ℝ} (hk : 1 ≤ k) (ha : k^2 ≤ (slots n:ℝ))
    (mean : ∀ i < slots n, (∑ h : Hist n, ∑ o : Obj n,
      if free P h.1 h.2 (i+1) o then wt x k i o else 0) ≤
      (Fintype.card (Hist n) : ℝ) * ((i:ℝ)+1)) :
    log (a n : ℝ) - logT n (unscale x) ≤ 18*n/k := by
  let : Nonempty (Hist n) := Fintype.card_pos_iff.mp
    (by rw [history_card]; exact Nat.mul_pos hq (Nat.factorial_pos _))
  have tot := path_total hn P hq (wt x k) (fun i _ => wt_pos hn x hk i) mean
  have hc := weightedCount (slots n) (a n) (∑ l, unscale x l) ((n:ℝ) / slots n)
    (fun i => log (adjusted (xrank n i) k))
    (fun i h => log (wt x k i (action P hn i h)))
    (fun i h => along (unscale x) (foot (action P hn i h)))
    (fun i h => isQ (action P hn i h)) tot
    (fun i _ h => wt_log hn x hk i (action P hn i h))
    (fun h => label_total hn P h (unscale x)) (freq hn P)
  exact errorBound n (slots n) (a n) _ k (by exact_mod_cast hn) hk ha hc

end Cloitre.Mark
end
end PartMarkCost

-- MarkPack.lean
section PartMarkPack
/-! Complete a solution by adding one marker per unused diagonal. -/

noncomputable section
namespace Cloitre.Mark
open Finset QD QD.Queens QD.Queens.StartFit
open scoped Classical
variable {n : ℕ}

private def diagPair (s : Sol n) (i : Fin n) : Finset (Diag n) :=
  {Sum.inl (diff (i, s.val i)), Sum.inr (QD.Queens.plus (i, s.val i))}

private theorem mem_diagPair (s : Sol n) (i : Fin n) (l : Diag n) :
    l ∈ diagPair s i ↔ Sum.inr l ∈ labels (i, s.val i) := by
  cases l <;> simp [diagPair, labels]

private def unused (s : Sol n) : Finset (Diag n) := (univ.biUnion (diagPair s))ᶜ

private theorem mem_unused (s : Sol n) (l : Diag n) :
    l ∈ unused s ↔ ¬ ∃ i, Sum.inr l ∈ labels (i, s.val i) := by
  simp [unused, mem_diagPair]

private abbrev Pieces (s : Sol n) := Fin n ⊕ ↥(unused s)

private def enumerate (hn : 0 < n) (s : Sol n) : Idx n ≃ Pieces s := by
  refine (Fintype.equivFinOfCardEq ?_).symm
  have hd : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (diagPair s) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro l hi hj
    exact disjoint_left.mp ((permutationTest s.val).mpr s.property i j hij)
      ((mem_diagPair s i l).mp hi) ((mem_diagPair s j l).mp hj)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, unused, card_compl, card_biUnion hd]
  simp [Diag, diagPair, slots]
  omega

private def packed (s : Sol n) : Pieces s → Obj n
  | .inl i => .inl (i, s.val i)
  | .inr d => .inr d.val

private theorem packed_inj (s : Sol n) : Function.Injective (packed s) := by
  rintro (i|d) (j|e) <;> simp [packed]

private theorem packed_owns (s : Sol n) (l : Label n) : ∃! t, l ∈ foot (packed s t) := by
  by_cases h : ∃ i, l ∈ labels (i, s.val i)
  · obtain ⟨i, hi⟩ := h
    refine ⟨.inl i, hi, ?_⟩
    rintro (j|d) hj
    · congr 1
      by_contra hji
      exact disjoint_left.mp ((permutationTest s.val).mpr s.property j i hji) hj hi
    · have he : l = Sum.inr d.val := mem_singleton.mp hj
      subst l
      exact ((mem_unused s d.val).mp d.property ⟨i, hi⟩).elim
  · have hl : ∃ d : Diag n, l = Sum.inr d := by
      rcases l with (i|j)|d
      · exact (h ⟨i, by simp [labels]⟩).elim
      · exact (h ⟨s.val.symm j, by simp [labels]⟩).elim
      · exact ⟨d, rfl⟩
    obtain ⟨d, rfl⟩ := hl
    refine ⟨.inr ⟨d, (mem_unused s d).mpr h⟩, mem_singleton_self _, ?_⟩
    rintro (i|e) he
    · exact (h ⟨i, he⟩).elim
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (mem_singleton.mp he)).symm)

/-- Each placement has a labelling by the fixed index type, covering each label exactly once. -/
theorem pack_exists (hn : 0 < n) : Nonempty (Pack n) := by
  refine ⟨⟨fun s q => packed s (enumerate hn s q),
    fun s => (packed_inj s).comp (enumerate hn s).injective, ?_, ?_⟩⟩
  · intro s l
    exact ((enumerate hn s).existsUnique_congr (fun _ => Iff.rfl)).mpr (packed_owns s l)
  · rintro s ⟨i,j⟩
    constructor
    · rintro ⟨q, hq⟩
      cases he : enumerate hn s q with
      | inl k =>
        simp [he, packed] at hq
        exact hq.1 ▸ hq.2
      | inr d => simp [he, packed] at hq
    · intro h
      refine ⟨(enumerate hn s).symm (.inl i), ?_⟩
      simpa [packed] using h

end Cloitre.Mark
end
end PartMarkPack

-- MarkSurvive.lean
section PartMarkSurvive
/-! Availability under a uniformly ordered augmented placement.
For an absent square each incident label has a different owner. -/

noncomputable section
namespace Cloitre.Mark
open Finset QD QD.Queens CloitreUpper
open scoped Classical
variable {n : ℕ}

private theorem free_of_slots {k : ℕ} (hn : 0 < n) (P : Pack n) (s : Sol n)
    (j : ℕ) (hj : j ≤ slots n) (o : Obj n) (x : Fin k ↪ Idx n)
    (blocks : ∀ i, ¬Disjoint (foot o) (foot (P.obj s (x i)))) :
    (∑ rankPerm : Order n, if free P s rankPerm j o then (1:ℝ) else 0) ≤
       (Fintype.card (Order n) : ℝ) * ((j:ℝ) / slots n)^k := by
  have ha : 0 < (slots n : ℝ) := by
    exact_mod_cast (show 0 < slots n by unfold slots; omega)
  calc
    _ ≤ (trials j x : ℝ) := by
      unfold trials
      rw [Nat.cast_sum]
      refine sum_le_sum fun rankPerm _ => ?_
      by_cases h : free P s rankPerm j o
      · have hk : ∀ i, (rankPerm (x i)).val < j := fun i =>
          lt_of_not_ge (fun ge => blocks i (h (x i) ge))
        rw [if_pos h, if_pos hk, Nat.cast_one]
      · rw [if_neg h]
        exact Nat.cast_nonneg _
    _ ≤ _ := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos ha _)]
      simp only [Order,Idx,Fintype.card_perm,Fintype.card_fin]
      exact_mod_cast survival hj x

theorem single_free (hn : 0 < n) (P : Pack n) (s : Sol n) (j : ℕ) (hj : j ≤ slots n)
    (o : Obj n) :
    (∑ rankPerm : Order n, if free P s rankPerm j o then (1:ℝ) else 0) ≤
      (Fintype.card (Order n) : ℝ) * ((j:ℝ) / slots n) := by
  have h : (foot o).Nonempty := by
    cases o <;> simp [foot,labels]
  obtain ⟨l,hl⟩ := h
  obtain ⟨q,hq,_⟩ := P.covers s l
  let x : Fin 1 ↪ Idx n := ⟨fun _ => q,fun _ _ _ => Subsingleton.elim _ _⟩
  have block (i : Fin 1) : ¬Disjoint (foot o) (foot (P.obj s (x i))) :=
    fun d => disjoint_left.mp d hl hq
  simpa only [pow_one] using free_of_slots hn P s j hj o x block

private theorem meets_one (P : Pack n) (s : Sol n) (a : Square n) (ha : s.val a.1 ≠ a.2)
    (q : Idx n) : (labels a ∩ foot (P.obj s q)).card ≤ 1 := by
  cases h : P.obj s q with
  | inl b =>
    have hne : a ≠ b := by
      rintro rfl
      exact ha ((P.cell s a).mp ⟨q,h⟩)
    exact intersection hne
  | inr l =>
    exact (card_le_card inter_subset_right).trans (by simp [foot])

theorem four_free (hn : 0 < n) (P : Pack n) (s : Sol n) (j : ℕ) (hj : j ≤ slots n)
    (a : Square n) (ha : s.val a.1 ≠ a.2) :
    (∑ rankPerm : Order n, if free P s rankPerm j (Sum.inl a) then (1:ℝ) else 0) ≤
      (Fintype.card (Order n) : ℝ) * ((j:ℝ) / slots n)^4 := by
  let v : Fin 4 ≃ ↥(labels a) := (Fintype.equivFinOfCardEq (by simp)).symm
  have existsQ : ∀ i : Fin 4, ∃ q, (v i).val ∈ foot (P.obj s q) :=
    fun i => (P.covers s _).exists
  obtain ⟨q,hq⟩ := Classical.axiomOfChoice existsQ
  have inj : Function.Injective q := by
    intro i l h
    apply v.injective
    apply Subtype.ext
    apply card_le_one.mp (meets_one P s a ha (q i))
    · exact mem_inter.mpr ⟨(v i).property,hq i⟩
    · exact mem_inter.mpr ⟨(v l).property,h.symm ▸ hq l⟩
  apply free_of_slots hn P s j hj (.inl a) ⟨q,inj⟩
  intro i d
  exact disjoint_left.mp d (v i).property (hq i)

end Cloitre.Mark
end
end PartMarkSurvive

-- MarkMean.lean
section PartMarkMean
/-! Board-square and diagonal-marker contributions to the mean budget. -/

noncomputable section
namespace Cloitre.Mark
open Finset Real QD QD.Queens QD.Queens.StartFit CloitreUpper
open scoped Classical
variable {n : ℕ}

private def avail (P : Pack n) (s : Sol n) (i : ℕ) (o : Obj n) : ℝ :=
  ∑ rankPerm : Order n, if free P s rankPerm (i+1) o then (1:ℝ) else 0

private theorem avail_single (hn : 0 < n) (P : Pack n) (s : Sol n) (i : ℕ)
    (hi : i < slots n) (o : Obj n) :
    avail P s i o ≤ (Fintype.card (Order n) : ℝ) * xrank n i := by
  simpa only [avail, xrank, Nat.cast_add, Nat.cast_one] using single_free hn P s (i+1) hi o

private theorem avail_split (P : Pack n) (s : Sol n) (i : ℕ) (w : Obj n → ℝ) :
    (∑ rankPerm : Order n, ∑ o : Obj n, if free P s rankPerm (i+1) o then w o else 0) =
    (∑ a : Square n, avail P s i (.inl a) * w (.inl a)) +
    (∑ l : Diag n, avail P s i (.inr l) * w (.inr l)) := by
  rw [sum_comm]
  refine Eq.trans (b := ∑ o : Obj n, avail P s i o * w o) ?_ (Fintype.sum_sum_type _)
  exact sum_congr rfl fun o _ => by simp only [avail,sum_mul,ite_mul,one_mul,zero_mul]

private theorem mean_markers (hn : 2 ≤ n) (P : Pack n) (s : Sol n)
    (x : Label n → ℝ) (hx : Fitted x) (i : ℕ) (hi : i < slots n) :
    (∑ l : Diag n, avail P s i (.inr l) * exp (x (.inr l))) ≤
      (Fintype.card (Order n) : ℝ) * xrank n i * (2*(n:ℝ)-2) := by
  rw [← diag_total hn x hx.balanced, mul_sum]
  exact sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (avail_single (by omega) P s i hi _) (exp_pos _).le

private theorem placed_sum (s : Sol n) (z : ℝ) :
    (∑ a : Square n, if s.val a.1 = a.2 then z else 0) = n*z := by
  simp [Fintype.sum_prod_type, nsmul_eq_mul]

/-- A chosen square pays at most the single-owner cost times the maximum
price. For absent squares, the four-owner cost times the actual price
suffices. Extending this second sum to all squares only increases it. -/
private theorem before_adjust (hn : 2 ≤ n) (P : Pack n) (s : Sol n)
    (x : Label n → ℝ) (hx : Fitted x) (i : ℕ) (hi : i < slots n) :
    (∑ a : Square n, avail P s i (.inl a) * prices x (labels a)) ≤
      (Fintype.card (Order n) : ℝ) * (xrank n i * bound + (xrank n i)^4*n) := by
  let c : ℝ := Fintype.card (Order n)
  let r := xrank n i
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hr : 0 ≤ r := by unfold r xrank; positivity
  calc
    _ ≤ ∑ a : Square n, ((if s.val a.1 = a.2 then c*r*(bound/n) else 0) +
         c*r^4*prices x (labels a)) := by
      refine sum_le_sum fun a _ => ?_
      have hp : 0 ≤ prices x (labels a) := by unfold prices; positivity
      by_cases ha : s.val a.1 = a.2
      · rw [if_pos ha]
        refine le_add_of_le_of_nonneg ?_ (by positivity)
        exact mul_le_mul (avail_single (by omega) P s i hi _) (cell_bound hn x hx a)
          hp (mul_nonneg hc hr)
      · rw [if_neg ha, zero_add]
        apply mul_le_mul_of_nonneg_right _ hp
        simpa only [avail,c,r,xrank,Nat.cast_add,Nat.cast_one] using
          four_free (by omega) P s (i+1) hi a ha
    _ = _ := by
      rw [sum_add_distrib,placed_sum,← mul_sum,cell_sum x hx]
      change (n:ℝ)*(c*r*(bound/n)) + c*r^4*n = c*(r*bound + r^4*n)
      field_simp

private theorem mean_squares (hn : 2 ≤ n) (P : Pack n) (s : Sol n)
    (x : Label n → ℝ) (hx : Fitted x) {k : ℝ} (hk : 1 ≤ k)
    (hb : bound * k^6 ≤ (n:ℝ)) (i : ℕ) (hi : i < slots n) :
    (∑ a : Square n, avail P s i (.inl a) * wt x k i (.inl a)) ≤
      (Fintype.card (Order n) : ℝ) * ((n:ℝ) * xrank n i) := by
  have h : 0 < k := by linarith
  have hr : 0 ≤ xrank n i := by unfold xrank; positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 ≤ adjusted (xrank n i) k := by unfold adjusted; positivity
  simp only [wt, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  rw [← div_eq_mul_inv]
  refine (div_le_div_of_nonneg_right (before_adjust hn P s x hx i hi) hd).trans ?_
  rw [mul_div_assoc, mul_assoc (Fintype.card (Order n):ℝ) (n:ℝ)]
  exact mul_le_mul_of_nonneg_left (admissible hr hk hn' hb) (Nat.cast_nonneg _)

private theorem mean_orders (hn : 2 ≤ n) (P : Pack n) (s : Sol n)
    (x : Label n → ℝ) (hx : Fitted x) {k : ℝ} (hk : 1 ≤ k)
    (hb : bound * k^6 ≤ (n:ℝ)) (i : ℕ) (hi : i < slots n) :
    (∑ rankPerm : Order n, ∑ o : Obj n, if free P s rankPerm (i+1) o then wt x k i o else 0) ≤
      (Fintype.card (Order n) : ℝ) * ((i:ℝ)+1) := by
  rw [avail_split]
  refine (add_le_add (mean_squares hn P s x hx hk hb i hi)
    (mean_markers hn P s x hx i hi)).trans_eq ?_
  have h : 0 < (slots n:ℝ) := by exact_mod_cast (show 0 < slots n by omega)
  have hxi : xrank n i * slots n = (i:ℝ)+1 := div_mul_cancel₀ _ h.ne'
  rw [← hxi]
  unfold slots
  rw [Nat.cast_sub (show 2 ≤ 3*n by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  ring

theorem mean_total (hn : 2 ≤ n) (P : Pack n) (x : Label n → ℝ) (hx : Fitted x)
    {k : ℝ} (hk : 1 ≤ k) (hb : bound * k^6 ≤ (n:ℝ)) (i : ℕ) (hi : i < slots n) :
    (∑ h : Hist n, ∑ o : Obj n, if free P h.1 h.2 (i+1) o then wt x k i o else 0) ≤
      (Fintype.card (Hist n) : ℝ) * ((i:ℝ)+1) := by
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum (s:=univ) (fun s _ => mean_orders hn P s x hx hk hb i hi)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  simp only [Hist,Order,Idx,Fintype.card_prod,Nat.cast_mul]

end Cloitre.Mark
end
end PartMarkMean

-- MarkTarget.lean
section PartMarkTarget
/-! The finite entropy bound, its sparse consequence and the disproof. -/

noncomputable section
namespace Cloitre
open Finset Real QD QD.Queens QD.Queens.StartFit OMA.S_oeis_a000170 Filter Topology
open scoped Classical
variable {n : ℕ}

theorem entropyFinite (hn : 0 < n) (div : 4 ∣ n) (hq : 0 < a n)
    {k : ℝ} (hk : 1 ≤ k) (hb : Mark.bound * k^6 ≤ (n:ℝ)) :
    u n - refValue n ≤ 18*n/k := by
  have hn₂ : 2 ≤ n := by omega
  have ha : k^2 ≤ (slots n:ℝ) := by
    have hc : 1 ≤ Mark.bound := one_le_exp_iff.mpr (by norm_num)
    calc
      _ ≤ k^6 := pow_le_pow_right₀ hk (by decide)
      _ ≤ Mark.bound * k^6 := le_mul_of_one_le_left (by positivity) hc
      _ ≤ (n:ℝ) := hb
      _ ≤ _ := by exact_mod_cast (show n ≤ slots n by unfold slots; omega)
  obtain ⟨P⟩ := Mark.pack_exists hn
  have hx := chosenFit hn div
  have main := Mark.cost hn P hq (chosen n) hk ha (Mark.mean_total hn₂ P _ hx hk hb)
  rw [u,refValue,← hx.value,log_div (by positivity) (by positivity)]
  linarith only [main]

/-- For every positive multiple of four large enough for k. This bound
on the count also covers boards with no solutions. -/
theorem entropyCount (hn : 0 < n) (div : 4 ∣ n) {k : ℝ} (hk : 1 ≤ k)
    (hb : Mark.bound * k^6 ≤ (n:ℝ)) :
    (a n : ℝ) ≤ (n.factorial:ℝ) * exp (refValue n + 18*n/k) := by
  by_cases q : 0 < a n
  · have h := entropyFinite hn div q hk hb
    have pos : 0 < (a n : ℝ) := by exact_mod_cast q
    have f : 0 < (n.factorial:ℝ) := by positivity
    rw [u,log_div pos.ne' f.ne'] at h
    rw [← exp_log f,← exp_add]
    exact (exp_log pos).symm.trans_le (exp_le_exp.mpr (by linarith only [h]))
  · rw [Nat.eq_zero_of_not_pos q,Nat.cast_zero]
    positivity

/-- At fixed precision the bound holds eventually along the entire
sparse sequence used in the lower bound. -/
theorem entropySparse (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, U (j*12) - reference (j*12) ≤ ε * w (j*12) := by
  have hc : Tendsto (fun k : ℕ => 18 / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 18
  obtain ⟨k,hk,hε⟩ := ((eventually_ge_atTop 1).and (hc.eventually_le_const he)).exists
  have hi : Tendsto (fun j : ℕ => j*12) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun j h => by omega
  filter_upwards [lower_count 1 zero_lt_one, eventually_ge_atTop 1,
    (w_top.comp hi).eventually (eventually_ge_atTop (Mark.bound * (k:ℝ)^6))] with j hq hj hb
  have div : 4 ∣ size (j*12) := pow_dvd_pow 2 (show 2 ≤ j*12 by omega)
  have main := entropyFinite (by unfold size; positivity) div hq.1
    (by exact_mod_cast hk : 1 ≤ (k:ℝ)) hb
  apply main.trans
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)

theorem entropyUpper : Small (U - reference) := by
  intro ε he
  apply frequently_atTop.2
  intro l
  obtain ⟨j,hj,h⟩ := ((eventually_ge_atTop l).and (entropySparse ε he)).exists
  exact ⟨j*12,by omega,h⟩

/-- The negation of the exact catalogue statement. -/
theorem disproof : ¬ (
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / ((n.factorial : ℝ) / c ^ n)) atTop (nhds 1)) :=
  conditionalUpper entropyUpper

theorem local_incompatible :
    ¬ (OMA.R_oeis_a000170_R1_H2_R1.H1 ∧ OMA.R_oeis_a000170_R1_H2_R1.H2) :=
  (upper_suffices entropyUpper).conditionalLocal

end Cloitre
end
end PartMarkTarget

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a000170.main) :=
  Cloitre.disproof
