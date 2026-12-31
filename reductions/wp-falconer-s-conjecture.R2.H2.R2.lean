import OMAReductions.R_wp_falconer_s_conjecture_R2
/-!
-- Source: https://github.com/openai/math/tree/main/lean/OAI/MeasureTheory/Falconer (Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean v4.33.1 skeleton block B00 R: F00+F01)
-/
section
open scoped Classical BigOperators
section
namespace OAI
namespace Falconer
open MeasureTheory Set
open scoped ENNReal
public abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
public def distanceSet {X : Type*} [PseudoMetricSpace X] (E : Set X) : Set ℝ :=
  {r | ∃ x ∈ E, ∃ y ∈ E, dist x y = r}
public def MainTarget : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ E : Set (Space d), IsCompact E →
    (d : ℝ≥0∞) / 2 < dimH E → 0 < volume (distanceSet E)
section Geometry
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
end Geometry
section Measures
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
public noncomputable def distanceWeight (a : ℝ) (z : X × X) : ℝ≥0∞ :=
  ENNReal.ofReal ((dist z.1 z.2) ^ (-a))
end Measures
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public structure DyadicCube (d : ℕ) where
  origin : Space d
  side : ℝ
public def DyadicCube.carrier {d : ℕ} (Q : DyadicCube d) : Set (Space d) :=
  {x | ∀ i, Q.origin i ≤ x i ∧ x i < Q.origin i + Q.side}
public noncomputable def DyadicCube.child {d : ℕ} (Q : DyadicCube d) (b : Fin d → Bool) : DyadicCube d where
  origin := WithLp.toLp 2 (fun i => Q.origin i + if b i then Q.side / 2 else 0)
  side := Q.side / 2
public noncomputable def DyadicCube.center {d : ℕ} (Q : DyadicCube d) : Space d :=
  WithLp.toLp 2 (fun i => Q.origin i + Q.side / 2)
theorem DyadicCube.child_subset {d : ℕ} (Q : DyadicCube d)
    (b : Fin d → Bool) : (Q.child b).carrier ⊆ Q.carrier := by
  intro x hx i
  have hh := hx i
  cases h : b i <;> simp only [child, PiLp.toLp_apply, h, Bool.false_eq_true,
    ite_false, ite_true, add_zero] at hh <;>
    constructor <;> linarith
theorem DyadicCube.cover_children {d : ℕ} (Q : DyadicCube d) :
    Q.carrier = ⋃ b : Fin d → Bool, (Q.child b).carrier := by
  classical
  apply subset_antisymm
  · intro x hx
    let b : Fin d → Bool := fun i => decide (Q.origin i + Q.side / 2 ≤ x i)
    apply mem_iUnion.mpr
    refine ⟨b, ?_⟩
    intro i
    have hi := hx i
    by_cases h : Q.origin i + Q.side / 2 ≤ x i
    · simp only [child, b, h, decide_true, ite_true, PiLp.toLp_apply]
      exact ⟨trivial, by linarith⟩
    · simp only [child, b, h, decide_false, Bool.false_eq_true, ite_false,
        PiLp.toLp_apply, add_zero]
      exact ⟨hi.1, lt_of_not_ge h⟩
  · exact iUnion_subset fun b => Q.child_subset b
theorem DyadicCube.children_disjoint {d : ℕ} (Q : DyadicCube d)
    {b b' : Fin d → Bool} (hne : b ≠ b') :
    Disjoint (Q.child b).carrier (Q.child b').carrier := by
  classical
  have hex : ∃ i, b i ≠ b' i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  apply Set.disjoint_left.mpr
  intro x hx hx'
  have h0 := hx i
  have h1 := hx' i
  cases hb : b i <;> cases hb' : b' i <;>
    simp_all only [child, PiLp.toLp_apply, Bool.false_eq_true,
      ite_false, ite_true, add_zero, ne_eq, not_true_eq_false] <;> linarith
theorem DyadicCube.center_mem {d : ℕ} (Q : DyadicCube d) (hQ : 0 < Q.side) :
    Q.center ∈ Q.carrier := by
  intro i
  change Q.origin i ≤ Q.origin i + Q.side / 2 ∧
    Q.origin i + Q.side / 2 < Q.origin i + Q.side
  constructor <;> linarith
theorem DyadicCube.dist_le {d : ℕ} (Q : DyadicCube d) (hQ : 0 ≤ Q.side)
    {x y : Space d} (hx : x ∈ Q.carrier) (hy : y ∈ Q.carrier) :
    dist x y ≤ Real.sqrt d * Q.side := by
  have hc (i : Fin d) : |x i - y i| ≤ Q.side := by
    have hxi := hx i
    have hyi := hy i
    rw [abs_le]
    constructor <;> linarith
  have hs := EuclideanSpace.dist_sq_eq x y
  have hb : ∑ i : Fin d, dist (x i) (y i)^2 ≤ (d : ℝ) * Q.side^2 := by
    calc
      _ ≤ ∑ _i : Fin d, Q.side^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.dist_eq]
        exact (sq_le_sq₀ (abs_nonneg _) hQ).mpr (hc i)
      _ = _ := by simp
  have hroot := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
  rw [← hs] at hb
  have hprod : 0 ≤ Real.sqrt (d : ℝ) * Q.side := mul_nonneg (Real.sqrt_nonneg _) hQ
  nlinarith [dist_nonneg (x := x) (y := y)]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public noncomputable def cubePaths (d : ℕ) : ℕ → Finset (List (Fin d → Bool))
  | 0 => {[]}
  | n + 1 => Finset.univ.biUnion fun b => (cubePaths d n).image (List.cons b)
@[simp] theorem mem_cubePaths (d n : ℕ) (p : List (Fin d → Bool)) :
    p ∈ cubePaths d n ↔ p.length = n := by
  induction n generalizing p with
  | zero => simp [cubePaths]
  | succ n ih =>
    cases p with
    | nil => simp [cubePaths]
    | cons b p => simp [cubePaths, ih]
public noncomputable def DyadicCube.descendant {d : ℕ} (Q : DyadicCube d) :
    List (Fin d → Bool) → DyadicCube d
  | [] => Q
  | b :: p => (Q.child b).descendant p
theorem DyadicCube.descendant_append {d : ℕ} (Q : DyadicCube d)
    (p q : List (Fin d → Bool)) :
    Q.descendant (p ++ q) = (Q.descendant p).descendant q := by
  induction p generalizing Q with
  | nil => rfl
  | cons b p ih => exact ih (Q.child b)
theorem DyadicCube.descendant_side {d : ℕ} (Q : DyadicCube d)
    (p : List (Fin d → Bool)) :
    (Q.descendant p).side = Q.side / (2 : ℝ)^p.length := by
  induction p generalizing Q with
  | nil => simp [descendant]
  | cons b p ih =>
    simp only [descendant, ih, child, List.length_cons, pow_succ]
    ring
theorem DyadicCube.descendant_side_pos {d : ℕ} (Q : DyadicCube d)
    (hQ : 0 < Q.side) (p : List (Fin d → Bool)) :
    0 < (Q.descendant p).side := by
  rw [Q.descendant_side]
  positivity
theorem DyadicCube.descendant_subset {d : ℕ} (Q : DyadicCube d)
    (p : List (Fin d → Bool)) : (Q.descendant p).carrier ⊆ Q.carrier := by
  induction p generalizing Q with
  | nil => exact Subset.rfl
  | cons b p ih => exact (ih (Q.child b)).trans (Q.child_subset b)
theorem DyadicCube.descendants_disjoint {d : ℕ} (Q : DyadicCube d)
    {p q : List (Fin d → Bool)} (hlen : p.length = q.length) (hne : p ≠ q) :
    Disjoint (Q.descendant p).carrier (Q.descendant q).carrier := by
  induction p generalizing Q q with
  | nil =>
    have hq : q = [] := by cases q <;> simp_all
    exact (hne hq.symm).elim
  | cons b p ih =>
    cases q with
    | nil => simp at hlen
    | cons c q =>
      by_cases hbc : b = c
      · subst c
        exact ih (Q.child b) (by simpa using hlen)
          (fun he => hne (he ▸ rfl))
      · exact (Q.children_disjoint hbc).mono
          ((Q.child b).descendant_subset p) ((Q.child c).descendant_subset q)
theorem DyadicCube.mem_descendant_at_depth {d : ℕ} (Q : DyadicCube d) (n : ℕ)
    {x : Space d} (hx : x ∈ Q.carrier) :
    ∃ p ∈ cubePaths d n, x ∈ (Q.descendant p).carrier := by
  induction n generalizing Q with
  | zero => exact ⟨[], by simp, hx⟩
  | succ n ih =>
    rw [Q.cover_children] at hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp hx
    obtain ⟨p, hp, hxp⟩ := ih (Q.child b) hb
    exact ⟨b :: p, by simpa using hp, hxp⟩
public noncomputable def DyadicCube.occupiedPaths {d : ℕ} (Q : DyadicCube d)
    (μ : Measure (Space d)) (n : ℕ) : Finset (List (Fin d → Bool)) :=
  (cubePaths d n).filter fun p => 0 < μ (Q.descendant p).carrier
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
public abbrev CellPath (d : ℕ) := List (Fin d → Bool)
variable {d : ℕ}
public noncomputable def labeledChildren (L : Finset (CellPath d)) (f : CellPath d → List ℕ)
    (a b : ℕ) (p : CellPath d) : Finset (CellPath d) := by
  classical
  exact (L.filter fun q => q.take a = p.take a ∧ f q = f p).image (List.take b)
public noncomputable def extendLabel (L : Finset (CellPath d)) (a b : ℕ)
    (f : CellPath d → List ℕ) (p : CellPath d) : List ℕ :=
  Nat.log 2 (labeledChildren L f a b p).card :: f p
theorem take_eq_of_take_eq {p q : CellPath d} {a c : ℕ}
    (hc : c ≤ a) (h : p.take a = q.take a) : p.take c = q.take c := by
  have := congrArg (List.take c) h
  simpa only [List.take_take, Nat.min_eq_left hc] using this
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def leafUnion (Q : DyadicCube d) (L : Finset (CellPath d)) : Set (Space d) :=
  ⋃ p ∈ L, (Q.descendant p).carrier
public noncomputable def retainedLeaves (Q : DyadicCube d) (μ : Measure (Space d)) (N : ℕ)
    (t : ℝ≥0∞) : Finset (CellPath d) := by
  classical
  exact (cubePaths d N).filter fun p => t ≤ μ (Q.descendant p).carrier
public noncomputable def classLeaves (L : Finset (CellPath d))
    (f : CellPath d → List ℕ) (T : List ℕ) : Finset (CellPath d) := by
  classical
  exact L.filter fun p => f p = T
public noncomputable def classMeasure (Q : DyadicCube d) (μ : Measure (Space d))
    (L : Finset (CellPath d)) (f : CellPath d → List ℕ) (T : List ℕ) :
    Measure (Space d) := μ.restrict (leafUnion Q (classLeaves L f T))
public noncomputable def normalizedClass (Q : DyadicCube d) (μ : Measure (Space d))
    (L : Finset (CellPath d)) (f : CellPath d → List ℕ) (T : List ℕ) :
    Measure (Space d) := (classMeasure Q μ L f T univ)⁻¹ • classMeasure Q μ L f T
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
public noncomputable def prefixFiber (C : Finset (CellPath d)) (a : ℕ) (P : CellPath d) : Finset (CellPath d) := by
  classical
  exact C.filter fun q => q.take a = P
public noncomputable def prefixChildren (C : Finset (CellPath d)) (a b : ℕ) (P : CellPath d) :
    Finset (CellPath d) := (prefixFiber C a P).image (List.take b)
theorem prefixChildren_mem_image {C : Finset (CellPath d)} {a b : ℕ} {P q : CellPath d}
    (hq : q ∈ prefixChildren C a b P) : q ∈ C.image (List.take b) := by
  classical
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
  exact Finset.mem_image.mpr ⟨r,(Finset.mem_filter.mp hr).1,rfl⟩
theorem prefixFiber_parent_filter {C : Finset (CellPath d)} {a b : ℕ} (hab : a ≤ b)
    {P c : CellPath d} (hc : c ∈ prefixChildren C a b P) :
    (prefixFiber C a P).filter (fun q => q.take b = c) = prefixFiber C b c := by
  classical
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hc
  have hr := (Finset.mem_filter.mp hr).2
  ext q
  simp only [prefixFiber, Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hq,he⟩
    exact ⟨⟨hq,(take_eq_of_take_eq hab he).trans hr⟩,he⟩
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
open MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def massBinCandidates (d N : ℕ) (w : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range ((d+2)*N+1)).filter fun k => (2:ℝ)^k ≤ (2:ℝ)^((d+2)*N)*w
public noncomputable def leafMassBin (d N : ℕ) (w : ℝ) : ℕ :=
  if h : (massBinCandidates d N w).Nonempty then (massBinCandidates d N w).max' h else 0
public noncomputable def leafBinEndpoint (d N k : ℕ) : ℝ := (2:ℝ)^k / (2:ℝ)^((d+2)*N)
public noncomputable def sourceLeafLabel (Q : DyadicCube d) (μ : Measure (Space d)) (N : ℕ)
    (p : CellPath d) : List ℕ := [leafMassBin d N (μ (Q.descendant p).carrier).toReal]
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
public abbrev blockDepth (N B i : ℕ) : ℕ := N-i*B
public noncomputable def blockLabel (L : Finset (CellPath d)) (N B : ℕ)
    (f : CellPath d → List ℕ) : ℕ → CellPath d → List ℕ
  | 0 => f
  | i+1 => extendLabel L (blockDepth N B (i+1)) (blockDepth N B i) (blockLabel L N B f i)
public noncomputable def regularizationLeaves (Q : DyadicCube d) (μ : MeasureTheory.Measure (Space d))
    (N : ℕ) : Finset (CellPath d) := retainedLeaves Q μ N ((2:ENNReal)^((d+2)*N))⁻¹
public noncomputable def regularizationLabel (Q : DyadicCube d) (μ : MeasureTheory.Measure (Space d))
    (N B : ℕ) : CellPath d → List ℕ :=
  blockLabel (regularizationLeaves Q μ N) N B (sourceLeafLabel Q μ N) (N/B+1)
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
public noncomputable def blockBin (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B i : ℕ) (p : CellPath d) : ℕ :=
  2 ^ Nat.log 2 (labeledChildren L F (blockDepth N B (i+1)) (blockDepth N B i) p).card
public noncomputable def blockProduct (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B i : ℕ) (p : CellPath d) : ℕ := ∏ j ∈ Finset.range i, blockBin L F N B j p
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
public noncomputable def intervalRamp (a b u : ℝ) : ℝ := min u b - min u a
public noncomputable def finiteRampProfile (d c : ℕ → ℝ) (K : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range K, c i * intervalRamp (d (i+1)) (d i) u
public noncomputable def blockSlope (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B i : ℕ) (p : CellPath d) : ℝ :=
  (Nat.log 2 (labeledChildren L F (blockDepth N B (i+1)) (blockDepth N B i) p).card : ℝ) /
    (N:ℝ) / ((blockDepth N B i : ℝ)-(blockDepth N B (i+1) : ℝ))
public noncomputable def regularizedProfile (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B K : ℕ) (p : CellPath d) : ℝ → ℝ :=
  finiteRampProfile (fun i => (blockDepth N B i : ℝ)) (fun i => blockSlope L F N B i p) K
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def intervalSecantSlope (f : ℝ → ℝ) (a h : ℝ) : ℝ :=
  (f (a+h)-f a)/h
public noncomputable def dyadicSlopeEnergy (f : ℝ → ℝ) (a h : ℝ) : ℕ → ℝ
  | 0 => (intervalSecantSlope f a h)^2
  | n+1 => (dyadicSlopeEnergy f a (h/2) n + dyadicSlopeEnergy f (a+h/2) (h/2) n)/2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
public noncomputable def dyadicSlopeVariance (f : ℝ → ℝ) (a h c : ℝ) : ℕ → ℝ
  | 0 => (intervalSecantSlope f a h-c)^2
  | n+1 => (dyadicSlopeVariance f a (h/2) c n + dyadicSlopeVariance f (a+h/2) (h/2) c n)/2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def dyadicAverage (g : ℝ → ℝ → ℝ) (a h : ℝ) : ℕ → ℝ
  | 0 => g a h
  | n+1 => (dyadicAverage g a (h/2) n+dyadicAverage g (a+h/2) (h/2) n)/2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
public noncomputable def dyadicCells (a h : ℝ) : ℕ → List (ℝ × ℝ)
  | 0 => [(a,h)]
  | n+1 => dyadicCells a (h/2) n ++ dyadicCells (a+h/2) (h/2) n
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
public noncomputable def intervalSecantError (f : ℝ → ℝ) (a h x : ℝ) : ℝ :=
  f x-f a-intervalSecantSlope f a h*(x-a)
public def dyadicEndpoints (a h : ℝ) : ℕ → Set ℝ
  | 0 => {a,a+h}
  | n+1 => dyadicEndpoints a (h/2) n ∪ dyadicEndpoints (a+h/2) (h/2) n
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
public noncomputable def dyadicLinearPieces (f : ℝ → ℝ) (a h η : ℝ) (n m : ℕ) : List (ℝ × ℝ) := by
  classical
  exact (dyadicCells a h n).filter fun c =>
    dyadicSlopeVariance f c.1 c.2 (intervalSecantSlope f c.1 c.2) m ≤ η^2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public def FiniteSeparatedAt (δ : ℝ) (P : Finset (Space 2)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y
public def NormalizedFiniteBallBound (δ s K : ℝ) (P : Finset (Space 2)) : Prop := by
  classical
  exact ∀ z : Space 2, ∀ r : ℝ, δ ≤ r → r ≤ 1 →
    ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ K * r ^ s * (P.card : ℝ)
public def InBoundedLineChart (P : Finset (Space 2)) : Prop :=
  ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1
public def TubeIncident (δ : ℝ) (x l : Space 2) : Prop :=
  |x 1 - l 0 * x 0 - l 1| / Real.sqrt (1 + (l 0) ^ 2) ≤ δ
public def PublishedPlanarFurstenberg : Prop := by
  classical
  exact ∀ b f : ℝ, 0 < b → b ≤ 1 / 2 → b < f → f < 1 →
    ∃ ε δ₀ : ℝ, 0 < ε ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ P : Finset (Space 2), P.Nonempty → InBoundedLineChart P →
      FiniteSeparatedAt δ P → NormalizedFiniteBallBound δ f (δ ^ (-ε)) P →
    ∀ T : Space 2 → Finset (Space 2),
      (∀ x ∈ P, (T x).Nonempty ∧ InBoundedLineChart (T x) ∧
        FiniteSeparatedAt δ (T x) ∧ NormalizedFiniteBallBound δ b (δ ^ (-ε)) (T x) ∧
        ∀ l ∈ T x, TubeIncident δ x l) →
      δ ^ (-2 * b - ε) ≤ ((P.biUnion T).card : ℝ)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def perpendicularPart (w v : E) : E := v - inner ℝ w v • w
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def scaledGridPoint {d : ℕ} (s : ℝ) (z : Fin d → ℤ) : Space d :=
  WithLp.toLp 2 (fun i => (z i : ℝ) / s)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public def dyadicCode {d : ℕ} : List (Fin d → Bool) → Fin d → ℤ
  | [] => fun _ => 0
  | b :: p => fun i => (if b i then (2 : ℤ)^p.length else 0) + dyadicCode p i
theorem DyadicCube.descendant_origin {d : ℕ} (Q : DyadicCube d)
    (p : List (Fin d → Bool)) (i : Fin d) :
    (Q.descendant p).origin i =
      Q.origin i + (Q.side / (2 : ℝ)^p.length) * (dyadicCode p i : ℝ) := by
  induction p generalizing Q with
  | nil => simp [DyadicCube.descendant, dyadicCode]
  | cons b p ih =>
    rw [DyadicCube.descendant, ih]
    simp only [DyadicCube.child, PiLp.toLp_apply, dyadicCode, List.length_cons, pow_succ]
    cases b i <;> simp only [Bool.false_eq_true, ite_false, ite_true, add_zero]
    · push_cast
      ring
    · push_cast
      field_simp
      ring
theorem DyadicCube.descendant_center {d : ℕ} (Q : DyadicCube d)
    (p : List (Fin d → Bool)) (i : Fin d) :
    (Q.descendant p).center i =
      Q.origin i + (Q.side / (2 : ℝ)^p.length)/2 +
        (Q.side / (2 : ℝ)^p.length) * (dyadicCode p i : ℝ) := by
  change (Q.descendant p).origin i + (Q.descendant p).side / 2 = _
  rw [Q.descendant_origin, Q.descendant_side]
  ring
theorem dyadicCode_injective_at_depth {d n : ℕ} {p q : List (Fin d → Bool)}
    (hp : p.length = n) (hq : q.length = n) (heq : dyadicCode p = dyadicCode q) : p = q := by
  classical
  let Q : DyadicCube d := ⟨0,1⟩
  have hQ : 0 < Q.side := by norm_num [Q]
  by_contra hne
  have hc : (Q.descendant p).center = (Q.descendant q).center := by
    ext i
    rw [Q.descendant_center, Q.descendant_center, hp, hq, heq]
  have hleft := (Q.descendant p).center_mem (Q.descendant_side_pos hQ p)
  have hright := (Q.descendant q).center_mem (Q.descendant_side_pos hQ q)
  rw [← hc] at hright
  exact Set.disjoint_left.mp (Q.descendants_disjoint (hp.trans hq.symm) hne) hleft hright
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
public noncomputable def cubeBallHits {d : ℕ} (Q : DyadicCube d) (n : ℕ)
    (x : Space d) (r : ℝ) : Finset (List (Fin d → Bool)) := by
  classical
  exact (cubePaths d n).filter fun p => ((Q.descendant p).carrier ∩ ball x r).Nonempty
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric Regularization
public noncomputable def pointPrefixFiber {d : ℕ} (P : Finset (Space d))
    (l : Space d → CellPath d) (n : ℕ) (q : CellPath d) : Finset (Space d) := by
  classical
  exact P.filter fun x => (l x).take n = q
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem DyadicCube.centers_separated {d n : ℕ} (Q : DyadicCube d) (hQ : 0 < Q.side)
    {p q : List (Fin d → Bool)} (hp : p.length = n) (hq : q.length = n) (hpq : p ≠ q) :
    Q.side/(2:ℝ)^n ≤ dist (Q.descendant p).center (Q.descendant q).center := by
  classical
  have hcode : dyadicCode p ≠ dyadicCode q := fun h => hpq (dyadicCode_injective_at_depth hp hq h)
  have hex : ∃ i, dyadicCode p i ≠ dyadicCode q i := by
    by_contra h
    push Not at h
    exact hcode (funext h)
  obtain ⟨i,hi⟩ := hex
  have hz : (1:ℤ) ≤ |dyadicCode p i-dyadicCode q i| := by
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hi) with h | h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  have hr : (1:ℝ) ≤ |(dyadicCode p i:ℝ)-(dyadicCode q i:ℝ)| := by exact_mod_cast hz
  have hs : 0 < Q.side/(2:ℝ)^n := by positivity
  have hcoord : (Q.descendant p).center i-(Q.descendant q).center i =
      (Q.side/(2:ℝ)^n)*((dyadicCode p i:ℝ)-(dyadicCode q i:ℝ)) := by
    rw [Q.descendant_center,Q.descendant_center,hp,hq]
    ring
  have hb := PiLp.norm_apply_le ((Q.descendant p).center-(Q.descendant q).center) i
  change |(Q.descendant p).center i-(Q.descendant q).center i| ≤
    ‖(Q.descendant p).center-(Q.descendant q).center‖ at hb
  rw [hcoord,abs_mul,abs_of_pos hs] at hb
  rw [dist_eq_norm]
  nlinarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
public noncomputable def tubeDegree (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (l : Space 2) : ℝ :=
  ∑ x ∈ P, if l ∈ T x then 1 else 0
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public abbrev Sphere (d : ℕ) := Metric.sphere (0 : Space d) 1
public noncomputable def sphereMeasure (d : ℕ) : Measure (Sphere d) :=
  (volume : Measure (Space d)).toSphere
public instance sphereMeasure_finite (d : ℕ) : IsFiniteMeasure (sphereMeasure d) := by
  unfold sphereMeasure
  infer_instance
@[simp] theorem sphere_norm {d : ℕ} (w : Sphere d) : ‖(w : Space d)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using w.property
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
private theorem volume_real_ball {d : ℕ} (x : Space d) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (Space d)).real (ball x r) =
      r^d*(volume : Measure (Space d)).real (ball 0 1) := by
  simp only [measureReal_def,Measure.addHaar_ball_of_pos volume x hr,ENNReal.toReal_mul,
    finrank_euclideanSpace,Fintype.card_fin,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
theorem separated_ball_card {d : ℕ} (S : Finset (Space d)) (x₀ : Space d)
    {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → s ≤ dist x y)
    (hball : ∀ x ∈ S, dist x x₀ ≤ r) :
    (S.card : ℝ) ≤ (2*r/s+1)^d := by
  have ht : 0 < s/2 := half_pos hs
  have hbig : 0 < r+s/2 := by linarith
  have hd : PairwiseDisjoint (S : Set (Space d)) (fun x => ball x (s/2)) := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hdist := dist_triangle x z y
    have h₁ := mem_ball.mp hz
    have h₂ := mem_ball.mp hz'
    rw [dist_comm z x] at h₁
    have hh := hsep x hx y hy hxy
    linarith
  have hsub : (⋃ x ∈ S, ball x (s/2)) ⊆ ball x₀ (r+s/2) := by
    intro z hz
    obtain ⟨x,hx,hzx⟩ := mem_iUnion₂.mp hz
    apply mem_ball.mpr
    have h₁ := mem_ball.mp hzx
    have h₂ := hball x hx
    have h₃ := dist_triangle z x x₀
    linarith
  have hm := measureReal_mono (μ := (volume : Measure (Space d))) hsub
    (measure_ball_lt_top.ne)
  rw [measureReal_biUnion_finset hd (fun _ _ => isOpen_ball.measurableSet)] at hm
  simp_rw [volume_real_ball _ ht] at hm
  rw [Finset.sum_const, nsmul_eq_mul, volume_real_ball _ hbig] at hm
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hV : 0 < V := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : Space d) zero_lt_one).ne' measure_ball_lt_top.ne
  have he : r+s/2 = (2*r/s+1)*(s/2) := by field_simp
  rw [he,mul_pow] at hm
  have hp : 0 < (s/2)^d*V := mul_pos (pow_pos ht d) hV
  apply (mul_le_mul_iff_right₀ hp).mp
  convert hm using 1 <;> (first | rfl | ring)
theorem separated_sphere_overlap {d : ℕ} (S : Finset (Sphere d))
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 ≤ dist x y) (w : Sphere d) :
    ((S.filter (fun c => dist w c ≤ δ)).card : ℝ) ≤ (5 : ℝ)^d := by
  classical
  let T := S.filter (fun c => dist w c ≤ δ)
  have hinj : Function.Injective (fun c : Sphere d => (c : Space d)) := Subtype.val_injective
  have he := separated_ball_card (T.image (fun c : Sphere d => (c : Space d))) (w : Space d)
    (half_pos hδ) hδ.le (by
      intro x hx y hy hxy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        (fun hab => hxy (congrArg Subtype.val hab))) (by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      simpa only [Subtype.dist_eq,dist_comm] using (Finset.mem_filter.mp ha).2)
  rw [Finset.card_image_of_injective T hinj] at he
  have hratio : 2*δ/(δ/2)+1 = (5 : ℝ) := by
    field_simp
    norm_num
  simpa only [hratio] using he
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
public noncomputable def lineParameterProjection (y : ℝ) (l : Space 2) : ℝ := y*l 0+l 1
public noncomputable def rowPoint (y x : ℝ) : Space 2 := WithLp.toLp 2 ![y,x]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def projectionCells (δ y : ℝ) (T : Finset (Space 2)) : Finset ℤ :=
  T.image fun l => ⌊lineParameterProjection y l/δ⌋
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped Pointwise
public noncomputable def scalarCells (δ : ℝ) (A : Finset ℝ) : Finset ℤ :=
  A.image fun x => ⌊x/δ⌋
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def familyDegree {α β : Type*} [DecidableEq β] (J : Finset α) (A : α → Finset β) (x : β) : ℝ :=
  ((J.filter fun j => x ∈ A j).card : ℝ)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def integerNeighbors (B : Finset ℤ) (e : ℤ → ℤ → Prop) (a : ℤ) : Finset ℤ :=
  B.filter fun b => e a b
public noncomputable def integerCommonNeighbors (A : Finset ℤ) (e : ℤ → ℤ → Prop)
    (b c : ℤ) : Finset ℤ := A.filter fun a => e a b ∧ e a c
public noncomputable def integerBadPairs (A B : Finset ℤ) (e : ℤ → ℤ → Prop) (L : ℝ) :
    Finset (ℤ × ℤ) := (B ×ˢ B).filter fun p => ((integerCommonNeighbors A e p.1 p.2).card : ℝ) < L
public noncomputable def integerBadPairsAt (A B : Finset ℤ) (e : ℤ → ℤ → Prop)
    (L : ℝ) (a : ℤ) : Finset (ℤ × ℤ) :=
  (integerBadPairs A B e L).filter fun p => e a p.1 ∧ e a p.2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public abbrev IntegerPath := Σ _v : ℤ, ℤ × ℤ
public noncomputable def integerFourPaths (A B : Finset ℤ) (e : ℤ → ℤ → Prop)
    (b c : ℤ) : Finset IntegerPath :=
  B.sigma fun v => integerCommonNeighbors A e b v ×ˢ integerCommonNeighbors A e c v
public def integerPathSums (b c : ℤ) (p : IntegerPath) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((p.2.1+b,p.2.1+p.1),(p.2.2+p.1,p.2.2+c))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def scalarProductPoints (X Y : Finset ℝ) : Finset (Space 2) :=
  (X ×ˢ Y).image fun p => rowPoint p.1 p.2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def scalarBallCandidates (δ : ℝ) (E : Finset ℝ) : Finset (ℝ × ℝ) :=
  (E ×ˢ E).image (fun p => (p.1,max δ |p.2-p.1|)) ∪ E.image (fun x => (x,2))
public noncomputable def scalarBallMass (E : Finset ℝ) (u r : ℝ) : ℝ :=
  ((E.filter fun x => |x-u| ≤ r).card : ℝ)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def scalarBadClusterCoefficients (B X Y : Finset ℝ) (R : ℝ) : Finset ℝ :=
  B.filter fun b => ∃ p ∈ X ×ˢ Y, ∃ q ∈ X ×ˢ Y,
    p ≠ q ∧ |(p.1+b*p.2)-(q.1+b*q.2)| ≤ R
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def scalarZoom (z R : ℝ) (E : Finset ℝ) : Finset ℝ :=
  E.image fun x => (x-z)/R
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public def retainedGridEdge {d : ℕ} (s : ℝ) (w₁ w₂ : Space d) (τ : ℝ)
    (row col : (Fin d → ℤ) × (Fin d → ℤ)) : Prop :=
  ‖perpendicularPart w₁ (scaledGridPoint s col.1 - scaledGridPoint s row.1)‖ ≤ τ ∧
  ‖perpendicularPart w₂ (scaledGridPoint s col.2 - scaledGridPoint s row.2)‖ ≤ τ ∧
  |inner ℝ w₁ (scaledGridPoint s col.1 - scaledGridPoint s row.1) +
    inner ℝ w₂ (scaledGridPoint s col.2 - scaledGridPoint s row.2)| ≤ τ
end Falconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def sourceAngularShellMeasure (v : ℝ) (Ψ : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity
    (fun r => ENNReal.ofReal (Ψ (r/(2:ℝ)^v)/(2:ℝ)^v))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public noncomputable def sphereMoment {d : ℕ} (U : ℝ × Sphere d → ℂ) (r : ℝ) : ℝ :=
  ∫ w, ‖U (r,w)‖^2 ∂sphereMeasure d
public noncomputable def independentAngularEnergy {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ)
    (U V : ℝ × Sphere d → ℂ) : ℝ :=
  (2 : ℝ)^((d : ℝ)*(v-a)) *
    ∫ r, sphereMoment U r * sphereMoment V r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal BigOperators
public noncomputable def scalarCountingMeasure (I : Finset ℝ) : Measure ℝ :=
  ∑ c ∈ I, Measure.dirac c
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal BigOperators
public noncomputable def planarCountingMeasure (P : Finset (Space 2)) : Measure (Space 2) :=
  ∑ x ∈ P, Measure.dirac x
public noncomputable def planarPotentialConstant (b f : ℝ) : ℝ :=
  1+(2:ℝ)^b*(1+(2:ℝ)^b/(1-(2:ℝ)^(b-f)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped BigOperators
public noncomputable def planarProjectionEnergy (N : ℕ) (s c : ℝ) (P : Finset (Space 2)) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P,
    (1/max |lineParameterProjection c p-lineParameterProjection c q| (1/(2:ℝ)^N))^s
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
public noncomputable def projectionEnergyBudget (N : ℕ) (s t KI KP : ℝ) : ℝ :=
  1+((2:ℝ)^s*(1+(N:ℝ)*(2:ℝ)^s)*KI*(8:ℝ)^s)*KP*planarPotentialConstant s t
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory Real
open scoped BigOperators
public noncomputable def iidLaw {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (n : ℕ) : Measure (Fin n → X) :=
  Measure.pi (fun _ => (ν : Measure X))
public instance {X : Type*} [MeasurableSpace X] (ν : ProbabilityMeasure X) (n : ℕ) :
    IsProbabilityMeasure (iidLaw ν n) := by
  unfold iidLaw
  infer_instance
public noncomputable def iidCount {X : Type*} (A : Set X) {n : ℕ} (ω : Fin n → X) : ℝ :=
  ∑ i : Fin n, A.indicator (fun _ => (1 : ℝ)) (ω i)
public noncomputable def iidAverage {X : Type*} (f : X → ℝ) {n : ℕ} (ω : Fin n → X) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f (ω i)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
public noncomputable def planarMesh (δ : ℝ) (z : Fin 2 → ℤ) : Space 2 :=
  WithLp.toLp 2 (fun i => δ * (z i : ℝ))
public noncomputable def planarGrid (L : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(L : ℤ)) (L : ℤ))
public noncomputable def planarQueries (L H : ℕ) : Finset ((Fin 2 → ℤ) × ℤ) :=
  planarGrid L ×ˢ Finset.Icc 1 (H : ℤ)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped BigOperators
public noncomputable def lineGridRound (δ a : ℝ) : ℝ := δ * (round (a / δ) : ℝ)
public noncomputable def roundedIncidentLine (δ : ℝ) (x : Space 2) (m : ℝ) : Space 2 :=
  WithLp.toLp 2 ![lineGridRound δ m,
    lineGridRound δ (x 1 - lineGridRound δ m * x 0)]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
public noncomputable def gridLine (δ : ℝ) (p : ℤ × ℤ) : Space 2 :=
  WithLp.toLp 2 ![δ * (p.1 : ℝ), δ * (p.2 : ℝ)]
public noncomputable def roundedStripCandidates (δ m a : ℝ) (L : ℕ) : Finset (Space 2) :=
  (Finset.Icc (round (a / δ) - (L : ℤ)) (round (a / δ) + (L : ℤ))).image
    (fun j => gridLine δ (round (m / δ), j))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped BigOperators
public noncomputable def roundedLineFamily {ι : Type*} [DecidableEq ι]
    (δ : ℝ) (x : Space 2) (m : ι → ℝ) (S : Finset ι) : Finset (Space 2) :=
  S.image (fun i => roundedIncidentLine δ x (m i))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public noncomputable def slopePoint (m : ℝ) : Space 2 := WithLp.toLp 2 ![m,0]
public noncomputable def incidentLabels {X W : Type*} (E : X → W → Prop)
    {n : ℕ} (ω : Fin n → W) (x : X) : Finset (Fin n) :=
  Finset.univ.filter (fun i => E x (ω i))
public noncomputable def stripLineCandidates (δ m : ℝ) (A : Finset ℝ) (L : ℕ) :
    Finset (Space 2) := A.biUnion (fun a => roundedStripCandidates δ m a L)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory Real
public noncomputable def samplingBallLoss (K B s : ℝ) : ℝ := ((exp 1-1)*K+B)*8^s
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def projectedSubsetSampleConstant
    (N : ℕ) (s t KI KP ρ : ℝ) : ℝ :=
  let C := (2*(2*projectionEnergyBudget N s t KI KP)/ρ)*(2/ρ)*(2:ℝ)^s
  let γ := (1/(2:ℝ)^N)/4
  2*(2*(((Real.exp 1-1)*(C*(4:ℝ)^s)+(1-10*Real.log γ))*(8:ℝ)^s))^2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def rowUnquarter (y a : ℝ) (p : Space 2) : Space 2 :=
  rowPoint y (a+4*p 1)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def localPacketPoint (Δ y a : ℝ) (p : Space 2) : Space 2 :=
  rowPoint ((p 0-y)/Δ) ((p 1-a)/Δ)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
theorem DyadicCube.center_mem_ancestor {d : ℕ} (Q : DyadicCube d)
    (hQ : 0 < Q.side) (p : List (Fin d → Bool)) (g : ℕ) :
    (Q.descendant p).center ∈ (Q.descendant (p.take g)).carrier := by
  have he : Q.descendant p = (Q.descendant (p.take g)).descendant (p.drop g) := by
    rw [← Q.descendant_append, List.take_append_drop]
  rw [he]
  exact (Q.descendant (p.take g)).descendant_subset (p.drop g)
    (((Q.descendant (p.take g)).descendant (p.drop g)).center_mem
      ((Q.descendant (p.take g)).descendant_side_pos (Q.descendant_side_pos hQ _) _))
theorem DyadicCube.same_ancestor_center_dist {d n g : ℕ} (Q : DyadicCube d)
    (hQ : 0 < Q.side) (p q : List (Fin d → Bool))
    (hp : p.length = n) (hg : g ≤ n) (heq : p.take g = q.take g) :
    dist (Q.descendant p).center (Q.descendant q).center ≤
      Real.sqrt d * (Q.side / (2 : ℝ)^g) := by
  have hcp := Q.center_mem_ancestor hQ p g
  have hcq := Q.center_mem_ancestor hQ q g
  rw [← heq] at hcq
  have hh := (Q.descendant (p.take g)).dist_le (Q.descendant_side_pos hQ _).le hcp hcq
  simpa only [Q.descendant_side, List.length_take, hp, min_eq_left hg] using hh
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
public noncomputable def blockLogProduct (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B i : ℕ) (p : CellPath d) : ℕ :=
  ∑ j ∈ Finset.range i,
    Nat.log 2 (labeledChildren L F (blockDepth N B (j+1)) (blockDepth N B j) p).card
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public abbrev CellPath := List (Bool × Bool)
public noncomputable def labeledChildren (L : Finset CellPath) (f : CellPath → List ℕ)
    (a b : ℕ) (p : CellPath) : Finset CellPath := by
  classical
  exact (L.filter fun q => q.take a = p.take a ∧ f q = f p).image (List.take b)
public noncomputable def extendLabel (L : Finset CellPath) (a b : ℕ)
    (f : CellPath → List ℕ) (p : CellPath) : List ℕ :=
  Nat.log 2 (labeledChildren L f a b p).card :: f p
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
public abbrev Plane := EuclideanSpace ℝ (Fin 2)
public def distanceSet (E : Set Plane) : Set ℝ :=
  {r | ∃ x ∈ E, ∃ y ∈ E, dist x y = r}
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
public structure DyadicSquare where
  x : ℝ
  y : ℝ
  side : ℝ
public def DyadicSquare.carrier (Q : DyadicSquare) : Set Plane :=
  {z | Q.x ≤ z 0 ∧ z 0 < Q.x + Q.side ∧
       Q.y ≤ z 1 ∧ z 1 < Q.y + Q.side}
public noncomputable def DyadicSquare.child (Q : DyadicSquare) (i j : Bool) : DyadicSquare :=
  ⟨Q.x + (if i then Q.side / 2 else 0),
   Q.y + (if j then Q.side / 2 else 0), Q.side / 2⟩
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Metric
open scoped ENNReal NNReal
public noncomputable def hausdorffContent {X : Type*} [EMetricSpace X] (s : ℝ) (E : Set X) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set X) (_ : E ⊆ ⋃ n, U n), ∑' n, (Metric.ediam (U n))^s
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public inductive CapacityTree where
  | leaf (cap : ℝ)
  | node (cap : ℝ) (t₀ t₁ t₂ t₃ : CapacityTree)
public def CapacityTree.rootCapacity : CapacityTree → ℝ
  | .leaf c => c
  | .node c _ _ _ _ => c
public def CapacityTree.nonnegative : CapacityTree → Prop
  | .leaf c => 0 ≤ c
  | .node c t₀ t₁ t₂ t₃ =>
      0 ≤ c ∧ t₀.nonnegative ∧ t₁.nonnegative ∧ t₂.nonnegative ∧ t₃.nonnegative
public noncomputable def CapacityTree.effective : CapacityTree → ℝ
  | .leaf c => c
  | .node c t₀ t₁ t₂ t₃ => min c (t₀.effective+t₁.effective+t₂.effective+t₃.effective)
public inductive Routes : CapacityTree → ℝ → Prop where
  | leaf {c m} (hm : 0 ≤ m) (hc : m ≤ c) : Routes (.leaf c) m
  | node {c t₀ t₁ t₂ t₃ m m₀ m₁ m₂ m₃}
      (hm : 0 ≤ m) (hc : m ≤ c) (hsum : m₀+m₁+m₂+m₃=m)
      (h₀ : Routes t₀ m₀) (h₁ : Routes t₁ m₁)
      (h₂ : Routes t₂ m₂) (h₃ : Routes t₃ m₃) :
      Routes (.node c t₀ t₁ t₂ t₃) m
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal NNReal
public noncomputable def contentOuter {X : Type*} [EMetricSpace X]
    (s : ℝ) (hs : 0 < s) : OuterMeasure X :=
  OuterMeasure.ofFunction (fun U => (ediam U)^s)
    (by simp [ENNReal.zero_rpow_of_pos hs])
public noncomputable def occupiedCapacity (E : Set Plane) (s : ℝ) (Q : DyadicSquare) : ℝ := by
  classical
  exact if (E ∩ Q.carrier).Nonempty then Q.side ^ s else 0
public noncomputable def geometricTree (E : Set Plane) (s : ℝ) (Q : DyadicSquare) :
    ℕ → CapacityTree
  | 0 => .leaf (occupiedCapacity E s Q)
  | K+1 => .node (occupiedCapacity E s Q)
      (geometricTree E s (Q.child false false) K)
      (geometricTree E s (Q.child false true) K)
      (geometricTree E s (Q.child true false) K)
      (geometricTree E s (Q.child true true) K)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal NNReal
public noncomputable def DyadicSquare.descendant (Q : DyadicSquare) :
    List (Bool × Bool) → DyadicSquare
  | [] => Q
  | (i,j) :: p => (Q.child i j).descendant p
public def DyadicMassBounds (s : ℝ) (Q : DyadicSquare) (K : ℕ) (μ : Measure Plane) : Prop :=
  ∀ p : List (Bool × Bool), p.length ≤ K →
    μ (Q.descendant p).carrier ≤ ENNReal.ofReal ((Q.descendant p).side ^ s)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal NNReal
public def dyadicPaths : ℕ → Finset (List (Bool × Bool))
  | 0 => {[]}
  | n+1 => Finset.univ.biUnion fun a : Bool × Bool =>
      (dyadicPaths n).image (List.cons a)
public def DyadicSquare.box (Q : DyadicSquare) : Set (ℝ × ℝ) :=
  Ico Q.x (Q.x+Q.side) ×ˢ Ico Q.y (Q.y+Q.side)
public def pairToPlane (z : ℝ × ℝ) : Plane := WithLp.toLp 2 ![z.1,z.2]
public noncomputable def cellsMeeting (Q : DyadicSquare) (n : ℕ) (x : Plane) (r : ℝ) :
    Finset (List (Bool × Bool)) := by
  classical
  exact (dyadicPaths n).filter fun p =>
    ((Q.descendant p).carrier ∩ ball x r).Nonempty
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def leafUnion (Q : DyadicSquare) (L : Finset (List (Bool × Bool))) : Set Plane :=
  ⋃ p ∈ L, (Q.descendant p).carrier
public noncomputable def retainedLeaves (Q : DyadicSquare) (μ : Measure Plane) (N : ℕ)
    (t : ℝ≥0∞) : Finset (List (Bool × Bool)) := by
  classical
  exact (dyadicPaths N).filter fun p => t ≤ μ (Q.descendant p).carrier
public noncomputable def classLeaves (L : Finset (List (Bool × Bool)))
    (f : List (Bool × Bool) → List ℕ) (T : List ℕ) : Finset (List (Bool × Bool)) := by
  classical
  exact L.filter fun p => f p = T
public noncomputable def classMeasure (Q : DyadicSquare) (μ : Measure Plane)
    (L : Finset (List (Bool × Bool))) (f : List (Bool × Bool) → List ℕ) (T : List ℕ) :
    Measure Plane := μ.restrict (leafUnion Q (classLeaves L f T))
public noncomputable def normalizedClass (Q : DyadicSquare) (μ : Measure Plane)
    (L : Finset (List (Bool × Bool))) (f : List (Bool × Bool) → List ℕ) (T : List ℕ) :
    Measure Plane := (classMeasure Q μ L f T univ)⁻¹ • classMeasure Q μ L f T
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ENNReal
public noncomputable def massBinCandidates (N : ℕ) (w : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (4*N+1)).filter fun k => (2:ℝ)^k ≤ (2:ℝ)^(4*N)*w
public noncomputable def leafMassBin (N : ℕ) (w : ℝ) : ℕ :=
  if h : (massBinCandidates N w).Nonempty then (massBinCandidates N w).max' h else 0
public noncomputable def leafBinEndpoint (N k : ℕ) : ℝ := (2:ℝ)^k / (2:ℝ)^(4*N)
public noncomputable def sourceLeafLabel (Q : DyadicSquare) (μ : Measure Plane) (N : ℕ)
    (p : List (Bool × Bool)) : List ℕ := [leafMassBin N (μ (Q.descendant p).carrier).toReal]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public abbrev blockDepth (N B i : ℕ) : ℕ := N-i*B
public noncomputable def blockLabel (L : Finset CellPath) (N B : ℕ)
    (f : CellPath → List ℕ) : ℕ → CellPath → List ℕ
  | 0 => f
  | i+1 => extendLabel L (blockDepth N B (i+1)) (blockDepth N B i) (blockLabel L N B f i)
public noncomputable def regularizationLeaves (Q : DyadicSquare) (μ : MeasureTheory.Measure Plane)
    (N : ℕ) : Finset CellPath := retainedLeaves Q μ N ((2:ENNReal)^(4*N))⁻¹
public noncomputable def regularizationLabel (Q : DyadicSquare) (μ : MeasureTheory.Measure Plane)
    (N B : ℕ) : CellPath → List ℕ :=
  blockLabel (regularizationLeaves Q μ N) N B (sourceLeafLabel Q μ N) (N/B+1)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
open MeasureTheory
open scoped ENNReal
public noncomputable def sourceProfile (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (p : CellPath d) : ℝ → ℝ :=
  regularizedProfile (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) N B (N/B+1) p
public noncomputable def sourceClass (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (p : CellPath d) : Measure (Space d) :=
  normalizedClass Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
    (regularizationLabel Q μ N B p)
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def regularizationIndex (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (t : ℝ≥0∞) : Finset (List ℕ) :=
  ((regularizationLeaves Q μ N).image (regularizationLabel Q μ N B)).filter
    (fun T => t ≤ classMeasure Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T univ)
public noncomputable def regularizationSet (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (T : List ℕ) : Set (Space d) :=
  leafUnion Q (classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T)
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
theorem fixed_constant_absorbed {lam : ℝ} (hlam : 0 < lam) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, C ≤ ((2:ℝ)^N)^lam := by
  have ht : Filter.Tendsto (fun N : ℕ => ((2:ℝ)^N)^lam) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hlam).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  exact Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_ge_atTop C))
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
open Set
variable {d : ℕ}
public noncomputable def unitProfile (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B : ℕ) (p : CellPath d) (u : ℝ) : ℝ :=
  regularizedProfile L F N B (N/B+1) p ((N : ℝ)*u)
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
open MeasureTheory Set
variable {d : ℕ}
public noncomputable def sourceUnitProfile (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (p : CellPath d) : ℝ → ℝ :=
  unitProfile (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) N B p
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
public structure RegularizedProfileData (Q : DyadicCube d) (ρ : Measure (Space d))
    (N : ℕ) (s lam : ℝ) (m : ℝ → ℝ) : Prop where
  probability : IsProbabilityMeasure ρ
  continuous : Continuous m
  zero : m 0 = 0
  monotone : MonotoneOn m (Icc 0 1)
  lipschitz : LipschitzOnWith (d : NNReal) m (Icc 0 1)
  range : ∀ u ∈ Icc (0:ℝ) 1, m u ∈ Icc (0:ℝ) d
  cells : ∀ j ≤ N, ∀ P : CellPath d, P.length = j → 0 < ρ (Q.descendant P).carrier →
    ((2:ℝ)^N)^(-((d:ℝ)+1)*lam)*((2:ℝ)^N)^(-m ((j:ℝ)/N)) ≤
        (ρ (Q.descendant P).carrier).toReal ∧
      (ρ (Q.descendant P).carrier).toReal ≤
        ((2:ℝ)^N)^(((d:ℝ)+1)*lam)*((2:ℝ)^N)^(-m ((j:ℝ)/N))
  envelope : ∀ u ∈ Icc (0:ℝ) 1, s*u-((d:ℝ)+4)*lam ≤ m u
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
public noncomputable def occupiedCenterCells (Q : DyadicCube d) (ν : Measure (Space d))
    (p : ℕ) (x : Space d) (r : ℝ) : Finset (CellPath d) := by
  classical
  exact (cubePaths d p).filter fun q => 0 < ν (Q.descendant q).carrier ∧
    (Q.descendant q).center ∈ ball x r
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
open MeasureTheory Set Metric
open scoped ENNReal
variable {d : ℕ}
public noncomputable def cellsMeetingBall (Q : DyadicCube d) (n : ℕ) (x : Space d) (r : ℝ) :
    Finset (CellPath d) := by
  classical
  exact (cubePaths d n).filter fun p => ∃ y ∈ (Q.descendant p).carrier, y ∈ ball x r
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
public noncomputable def cellScaleMap (p : ℕ) (c : Space d) (z : Space d) : Space d :=
  (2:ℝ)^p • (z-c)
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def coarsePlanarRound (Δ : ℝ) (p : Space 2) : Space 2 :=
  rowPoint (lineGridRound Δ (p 0)) (lineGridRound Δ (p 1))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
public noncomputable def blockEndpointSet (Q : DyadicCube 2) (C : Finset (CellPath 2))
    (a b : ℕ) (p₀ : CellPath 2) : Finset (Space 2) :=
  ((prefixChildren C a b p₀).image (fun r => (Q.descendant r).center)).image
    (localPacketPoint (1/(2:ℝ)^a) ((Q.descendant p₀).center 0) ((Q.descendant p₀).center 1))
section Retained
variable {N : ℕ} {L L' : Finset (CellPath 2)}
    (hL : L ⊆ cubePaths 2 N) (hL' : L' ⊆ cubePaths 2 N)
    (B : ℕ) (f g : CellPath 2 → List ℕ) (K : ℕ) (p q : CellPath 2)
    (hsub : classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q) ⊆
      classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p))
    {M : ℝ} (hM : 0 ≤ M)
    (hmass : ((classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)).card:ℝ) ≤
      M*((classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).card:ℝ))
    (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) {p₀ : CellPath 2}
    (hp₀ : p₀ ∈ (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).image
      (List.take (blockDepth N B i)))
end Retained
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def planarProjectionCoordinates (a b : ℝ) (l : Space 2) : Space 2 :=
  rowPoint (lineParameterProjection a l) (lineParameterProjection b l)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def planarProjectionInverse (a b : ℝ) (z : Space 2) : Space 2 :=
  rowPoint ((z 1-z 0)/(b-a)) ((b*z 0-a*z 1)/(b-a))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def planarQuarter (p : Space 2) : Space 2 := (1/4:ℝ) • p
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
public noncomputable def quarterEndpointPoint (Q : DyadicCube 2) (a : ℕ)
    (p₀ r : CellPath 2) : Space 2 :=
  localPacketPoint (4/(2:ℝ)^a) ((Q.descendant p₀).center 0) ((Q.descendant p₀).center 1)
    (Q.descendant r).center
public noncomputable def quarterEndpointSet (Q : DyadicCube 2) (C : Finset (CellPath 2))
    (a b : ℕ) (p₀ : CellPath 2) : Finset (Space 2) :=
  (prefixChildren C a b p₀).image (quarterEndpointPoint Q a p₀)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
public noncomputable def coarsePencilWeight (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (q : Space 2 → Space 2) (a : Space 2) : ℕ :=
  ∑ x ∈ P, ((T x).filter fun l => q l = a).card
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal BigOperators
public noncomputable def planarCriticalConstant (N : ℕ) (t : ℝ) : ℝ :=
  1+(2:ℝ)^t*(1+(N:ℝ)*(2:ℝ)^t)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
public noncomputable def truncatedPlanarDistance (δ : ℝ) (x y : Space 2) : ℝ :=
  max δ (min 1 (dist x y))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
public noncomputable def pencilFiberEnergy (N : ℕ) (τ : ℝ) (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (l : Space 2) : ℝ :=
  ∑ x ∈ P, ∑ y ∈ P, if l ∈ T x ∧ l ∈ T y then
    (1/max (dist x y) (1/(2:ℝ)^N))^τ else 0
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
public noncomputable def pencilFiber (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (l : Space 2) : Finset (Space 2) :=
  P.filter fun x => l ∈ T x
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
public noncomputable def fineCoarsePacket (Δ : ℝ) (C : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (a : Space 2) : Finset (Space 2) :=
  (C.biUnion T).filter fun l =>
    ∃ c ∈ C, l ∈ T c ∧ roundedIncidentLine Δ c (l 0) = a
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def projectionGapConstant (κ : ℝ) : ℝ :=
  1+2*(1+2/(1-(2:ℝ)^(-κ)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def localCellLine (Δ y a : ℝ) (l : Space 2) : Space 2 :=
  rowPoint (l 0) ((l 0*y+l 1-a)/Δ)
public noncomputable def unlocalCellLine (Δ y a : ℝ) (l : Space 2) : Space 2 :=
  rowPoint (l 0) (Δ*l 1-l 0*y+a)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
public structure RegularRefinementData (n : ℕ) (s t D : ℝ)
    (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2)) where
  cells : Finset (Space 2)
  pencils : Space 2 → Finset (Space 2)
  points : Space 2 → Finset (Space 2)
  fine : Space 2 → Finset (Space 2)
  packets : Space 2 → Finset (Space 2)
  width : ℝ
  level : ℕ
  width_pos : 0 < width
  cells_nonempty : cells.Nonempty
  cells_chart : InBoundedLineChart cells
  cells_regular : NormalizedFiniteBallBound (1/(2:ℝ)^(n+3)) t D cells
  pencil_data : ∀ c ∈ cells, width/D ≤ ((pencils c).card:ℝ) ∧
    ((pencils c).card:ℝ) ≤ D*width ∧ InBoundedLineChart (pencils c) ∧
    FiniteSeparatedAt (1/(2:ℝ)^(n+3)) (pencils c) ∧
    NormalizedFiniteBallBound (1/(2:ℝ)^(n+3)) s D (pencils c) ∧
    ∀ l ∈ pencils c, TubeIncident (1/(2:ℝ)^(n+3)) c l
  point_data : ∀ c ∈ cells, points c ⊆ P.filter (fun p => coarsePlanarRound (1/(2:ℝ)^(n+3)) p = c) ∧
    (points c).Nonempty ∧
    (∀ p ∈ points c, |p 0-c 0| ≤ (1/(2:ℝ)^n)/4 ∧ |p 1-c 1| ≤ (1/(2:ℝ)^n)/4) ∧
    NormalizedFiniteBallBound (1/(2:ℝ)^n) t D
      ((points c).image (localPacketPoint (1/(2:ℝ)^n) (c 0) (c 1)))
  point_mass : (P.card:ℝ) ≤ D*((cells.biUnion points).card:ℝ)
  fine_data : ∀ c ∈ cells, ∀ p ∈ points c, fine p ⊆ V p ∧
    1/(D*((1/(2:ℝ)^n)^s)^2) ≤ ((fine p).card:ℝ) ∧
    ((fine p).card:ℝ) ≤ D/((1/(2:ℝ)^n)^s)^2 ∧
    NormalizedFiniteBallBound ((1/(2:ℝ)^n)^2) s D (fine p)
  packet_cover : ∀ c ∈ cells, ∀ p ∈ points c, ∀ l ∈ fine p, ∃ a ∈ pencils c, l ∈ packets a
  packet_sum : (∑ a ∈ cells.biUnion pencils, ((packets a).card:ℝ)) ≤ 13*((P.biUnion V).card:ℝ)
  packet_band : ∀ a ∈ cells.biUnion pencils, 2^level ≤ (packets a).card ∧ (packets a).card < 2^(level+1)
  coarse_cover : ((((cells.biUnion points).biUnion fine).image
    (coarsePlanarRound (1/(2:ℝ)^(n+3)))).card:ℝ) ≤ 13*((cells.biUnion pencils).card:ℝ)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
public noncomputable def pencilEnergyBudget (N : ℕ) (s t K M : ℝ)
    (P : Finset (Space 2)) : ℝ :=
  (K*(80*(1/(2:ℝ)^N))^s*M)*(1+2*K*planarCriticalConstant N t)*(P.card:ℝ)^2
public noncomputable def pencilMomentBudget (N : ℕ) (s t K M : ℝ)
    (P : Finset (Space 2)) : ℝ :=
  (K*(80*(1/(2:ℝ)^N))^s*M)*(1+K*planarPotentialConstant s t)*(P.card:ℝ)^2
public noncomputable def pencilEnergyCutoff (N : ℕ) (s t K M m : ℝ)
    (P : Finset (Space 2)) : ℝ :=
  16*pencilEnergyBudget N s t K M P*pencilMomentBudget N s t K M P /
    (m*(P.card:ℝ))^2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def packetCenterPoint (c b : ℝ) (p : Space 2) : Space 2 :=
  rowPoint (p 0) (p 1+c*p 0-b)
public noncomputable def packetCenterLine (c b : ℝ) (l : Space 2) : Space 2 :=
  rowPoint (l 0+c) (l 1-b)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def packetLineDilate (Δ : ℝ) (l : Space 2) : Space 2 := Δ⁻¹ • l
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def scalarGridFloor (δ x : ℝ) : ℝ := δ*(⌊x/δ⌋:ℝ)
public noncomputable def planarGridFloor (δ : ℝ) (x : Space 2) : Space 2 :=
  rowPoint (scalarGridFloor δ (x 0)) (scalarGridFloor δ (x 1))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def rowAdjustedRaw (δ : ℝ) (p l : Space 2) : Space 2 :=
  rowPoint (l 0) (p 1-scalarGridFloor δ (l 0)*p 0)
public noncomputable def rowAdjustedLine (δ : ℝ) (p l : Space 2) : Space 2 :=
  planarGridFloor δ (rowAdjustedRaw δ p l)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def verticalQuarter (p : Space 2) : Space 2 := rowPoint (p 0) (p 1/4)
public noncomputable def verticalFour (p : Space 2) : Space 2 := rowPoint (p 0) (4*p 1)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def normalizedPencil (δ : ℝ) (p : Space 2) (S : Finset (Space 2)) :
    Finset (Space 2) := (S.image (rowAdjustedLine δ p)).image planarQuarter
public noncomputable def normalizedRowPencils (δ : ℝ) (T : Space 2 → Finset (Space 2))
    (p : Space 2) : Finset (Space 2) :=
  normalizedPencil δ (verticalFour p) (T (verticalFour p))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped Pointwise
public noncomputable def scalarCoefficientClosure (S : Finset ℝ) : ℕ → Finset ℝ
  | 0 => S
  | n+1 => let T := scalarCoefficientClosure S n
    (T ∪ -T) ∪ ((T+T) ∪ (T*T))
public def scalarCoefficientRadius (M : ℕ) : ℕ → ℕ
  | 0 => M+1
  | n+1 => 2*(scalarCoefficientRadius M n)^2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public def scalarCoefficientBudget (M : ℕ) (K : ℝ) : ℕ → ℝ
  | 0 => K
  | n+1 => 32768*((scalarCoefficientRadius M n : ℝ)+4)*(scalarCoefficientBudget M K n)^8
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def scalarPartialSum (d : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, d i
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped Pointwise
public noncomputable def scalarSwitchSum {ι : Type*} (I F : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ i ∈ I, if i ∈ F then q i else p i
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped Pointwise
public def ScalarBinaryTail {N : ℕ} (n : ℕ) (w : Fin N → Bool) : Prop :=
  ∀ j : Fin N, n ≤ (j:ℕ) → w j = false
public noncomputable def scalarBinaryStep {N k : ℕ} (c : Fin k → Fin N → Bool)
    (n : Fin N) (F : Finset (Fin k)) : Fin k → Fin N → Bool :=
  fun i => if i ∈ F then Function.update (c i) n true else c i
public noncomputable def scalarBinarySum {N k : ℕ} (f : (Fin N → Bool) → ℝ)
    (c : Fin k → Fin N → Bool) : ℝ := ∑ i, f (c i)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def scalarPathCenter (p : List (Fin 1 → Bool)) : ℝ :=
  ((⟨0,1⟩ : DyadicCube 1).descendant p).center 0
 theorem scalar_space_dist (x y : Space 1) : dist x y = |x 0-y 0| := by
  rw [PiLp.dist_eq_of_L2]
  simp [Real.dist_eq,Real.sqrt_sq_eq_abs]
 theorem scalarPathCenter_separated {b : ℕ} {p q : List (Fin 1 → Bool)}
    (hp : p.length = b) (hq : q.length = b) (hne : p ≠ q) :
    (1/2:ℝ)^b ≤ |scalarPathCenter p-scalarPathCenter q| := by
  have hh := (⟨0,1⟩ : DyadicCube 1).centers_separated (by norm_num) hp hq hne
  simpa only [scalar_space_dist,scalarPathCenter,div_pow,one_pow] using hh
 theorem scalarPathCenter_injOn {b : ℕ} (C : Finset (List (Fin 1 → Bool)))
    (hlen : ∀ p ∈ C, p.length = b) : Set.InjOn scalarPathCenter (C : Set (List (Fin 1 → Bool))) := by
  intro p hp q hq heq
  by_contra hne
  have hh := scalarPathCenter_separated (hlen p hp) (hlen q hq) hne
  rw [heq,sub_self,abs_zero] at hh
  exact (not_le_of_gt (pow_pos (by norm_num : (0:ℝ) < 1/2) b)) hh
 theorem scalarPathCenter_same_parent {a b : ℕ} {p q : List (Fin 1 → Bool)}
    (hp : p.length = b) (hab : a ≤ b) (heq : p.take a = q.take a) :
    |scalarPathCenter p-scalarPathCenter q| ≤ (1/2:ℝ)^a := by
  have hh := (⟨0,1⟩ : DyadicCube 1).same_ancestor_center_dist (by norm_num) p q hp hab heq
  simpa only [scalar_space_dist,scalarPathCenter,Nat.cast_one,Real.sqrt_one,one_mul,
    div_pow,one_pow] using hh
namespace Regularization
 theorem scalar_prefix_children_length {N a b : ℕ} {L : Finset (CellPath 1)}
    (hL : L ⊆ cubePaths 1 N) (hb : b ≤ N) (p : CellPath 1) :
    ∀ q ∈ prefixChildren L a b p, q.length = b := by
  classical
  intro q hq
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
  have hrN := (mem_cubePaths 1 N r).mp (hL (Finset.mem_filter.mp hr).1)
  simp only [List.length_take,hrN,min_eq_left hb]
end Regularization
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
public noncomputable def scalarPruneLeaves (L : Finset (CellPath 1)) (a b : ℕ)
    (K : CellPath 1 → Finset (CellPath 1)) : Finset (CellPath 1) := by
  classical
  exact L.filter fun q => q.take b ∈ K (q.take a)
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
public def ScalarChildChoice (L : Finset (CellPath 1)) (a b : ℕ) (p : CellPath 1)
    (K : Finset (CellPath 1)) (k n : ℕ) : Prop :=
  K ⊆ prefixChildren L a b p ∧ K.card = 2^k ∧ k ≤ b-a ∧ a ≤ n ∧ n ≤ b ∧
    (prefixChildren L a b p).card ≤ 2050*K.card ∧
    (k = 0 ∨ (a+3 < n ∧ n+6 ≤ b ∧
      (∀ q ∈ K, ∀ r ∈ K, q ≠ r → 8*(1/2:ℝ)^n < |scalarPathCenter q-scalarPathCenter r|) ∧
      ∃ q ∈ K, ∃ r ∈ K, q ≠ r ∧ |scalarPathCenter q-scalarPathCenter r| ≤ 16*(1/2:ℝ)^n))
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
public structure ScalarBranchingLevel (L : Finset (CellPath 1)) (a b k n : ℕ) : Prop where
  exponent_le : k ≤ b-a
  level_lo : a ≤ n
  level_hi : n ≤ b
  children_card : ∀ p ∈ L.image (List.take a), (prefixChildren L a b p).card = 2^k
  fork_geometry : ∀ p ∈ L.image (List.take a), k = 0 ∨
    (a+3 < n ∧ n+6 ≤ b ∧
      (∀ q ∈ prefixChildren L a b p, ∀ r ∈ prefixChildren L a b p,
        q ≠ r → 8*(1/2:ℝ)^n < |scalarPathCenter q-scalarPathCenter r|) ∧
      ∃ q ∈ prefixChildren L a b p, ∃ r ∈ prefixChildren L a b p,
        q ≠ r ∧ |scalarPathCenter q-scalarPathCenter r| ≤ 16*(1/2:ℝ)^n)
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_prefix_leaf_center_dist {N b : ℕ} {L : Finset (CellPath 1)}
    (hL : L ⊆ cubePaths 1 N) (hb : b ≤ N) {c u : CellPath 1}
    (hu : u ∈ prefixFiber L b c) :
    |scalarPathCenter u-scalarPathCenter c| ≤ (1/2:ℝ)^b := by
  classical
  have huL := (Finset.mem_filter.mp hu).1
  have huc := (Finset.mem_filter.mp hu).2
  have huN := (mem_cubePaths 1 N u).mp (hL huL)
  have hcc : c.take b = c := by rw [← huc,List.take_take,min_self]
  exact scalarPathCenter_same_parent huN hb (huc.trans hcc.symm)
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
 theorem prefixFiber_child_subset {L : Finset (CellPath 1)} {a b : ℕ}
    (hab : a ≤ b) {p c : CellPath 1} (hc : c ∈ prefixChildren L a b p) :
    prefixFiber L b c ⊆ prefixFiber L a p := by
  classical
  rw [← prefixFiber_parent_filter hab hc]
  exact Finset.filter_subset _ _
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
public noncomputable def scalarSelectedScale (B : ℕ) (g : ℕ → ℕ) (i : ℕ) : ℝ :=
  if i = 0 then (1/2:ℝ)^(B*g 0) else (1/2:ℝ)^(B*(g (i-1)+1))
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
open scoped Pointwise
public noncomputable def scalarNonporousLevels (M B C : ℕ) (branch n : ℕ → ℕ) : Finset ℕ :=
  (Finset.range M).filter fun i => branch i ≠ 0 ∧ B*(i+1) ≤ n i+C
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
public noncomputable def scalarPrefixPath (Q : Finset (CellPath 1)) (d : ℕ) (x : ℝ) : CellPath 1 :=
  Function.invFunOn scalarPathCenter (Q.image (List.take d) : Set (CellPath 1)) x
public noncomputable def scalarPrefixPoints (Q : Finset (CellPath 1)) (d : ℕ) (x : ℝ) : Finset ℝ :=
  (prefixFiber Q d (scalarPrefixPath Q d x)).image scalarPathCenter
public noncomputable def scalarPrefixChildren (Q : Finset (CellPath 1)) (a b : ℕ) (x : ℝ) : Finset ℝ :=
  (prefixChildren Q a b (scalarPrefixPath Q a x)).image scalarPathCenter
 theorem scalar_prefix_path_eq {N d : ℕ} {Q : Finset (CellPath 1)}
    (hQ : Q ⊆ cubePaths 1 N) (hd : d ≤ N) {p : CellPath 1}
    (hp : p ∈ Q.image (List.take d)) : scalarPrefixPath Q d (scalarPathCenter p) = p := by
  have hlen : ∀ q ∈ Q.image (List.take d), q.length = d := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    have hrN := (mem_cubePaths 1 N r).mp (hQ hr)
    simp only [List.length_take,hrN,min_eq_left hd]
  exact (scalarPathCenter_injOn _ hlen).leftInvOn_invFunOn hp
 theorem scalar_prefix_points_eq {N d : ℕ} {Q : Finset (CellPath 1)}
    (hQ : Q ⊆ cubePaths 1 N) (hd : d ≤ N) {p : CellPath 1}
    (hp : p ∈ Q.image (List.take d)) :
    scalarPrefixPoints Q d (scalarPathCenter p) = (prefixFiber Q d p).image scalarPathCenter := by
  unfold scalarPrefixPoints
  rw [scalar_prefix_path_eq hQ hd hp]
 theorem scalar_prefix_children_eq {N a b : ℕ} {Q : Finset (CellPath 1)}
    (hQ : Q ⊆ cubePaths 1 N) (ha : a ≤ N) {p : CellPath 1}
    (hp : p ∈ Q.image (List.take a)) :
    scalarPrefixChildren Q a b (scalarPathCenter p) = (prefixChildren Q a b p).image scalarPathCenter := by
  unfold scalarPrefixChildren
  rw [scalar_prefix_path_eq hQ ha hp]
 theorem scalar_prefix_points_children {N a b : ℕ} {Q : Finset (CellPath 1)}
    (hQ : Q ⊆ cubePaths 1 N) (hab : a ≤ b) (hb : b ≤ N)
    (x : ℝ) :
    scalarPrefixPoints Q a x =
      (scalarPrefixChildren Q a b x).biUnion (scalarPrefixPoints Q b) := by
  classical
  let p := scalarPrefixPath Q a x
  ext y
  constructor
  · intro hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    have hc : u.take b ∈ prefixChildren Q a b p := Finset.mem_image_of_mem _ hu
    have hcm := prefixChildren_mem_image hc
    apply Finset.mem_biUnion.mpr
    refine ⟨scalarPathCenter (u.take b),Finset.mem_image_of_mem _ hc,?_⟩
    rw [scalar_prefix_points_eq hQ hb hcm]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,rfl⟩)
  · intro hy
    obtain ⟨z,hz,hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
    rw [scalar_prefix_points_eq hQ hb (prefixChildren_mem_image hc)] at hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem _ (prefixFiber_child_subset hab hc hu)
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def scalarCollisionWeight {β : Type*} (L : ℝ) (G : Finset β) (b : β) : ℝ :=
  if b ∈ G then L⁻¹ else 1
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def scalarAverage {β : Type*} (B : Finset β) (f : β → ℝ) : ℝ :=
  (∑ b ∈ B, f b)/(B.card : ℝ)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
public structure ScalarPathLevel (Q : Finset (CellPath 1)) (a b K : ℕ) (g : ℝ) : Prop where
  order : a ≤ b
  card : ∀ p ∈ Q.image (List.take a), (prefixChildren Q a b p).card = K
  separated : ∀ p ∈ Q.image (List.take a), ∀ u ∈ prefixChildren Q a b p,
    ∀ v ∈ prefixChildren Q a b p, u ≠ v → g ≤ |scalarPathCenter u-scalarPathCenter v|
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def scalarGridFiber (η z : ℝ) (E : Finset ℝ) (k : ℤ) : Finset ℝ :=
  E.filter fun x => ⌊(x-z)/η⌋ = k
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public def scalarBunchTrim (r : ℕ) : ℕ := if r ≤ 1000 then 0 else r/100
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public structure ScalarBunch where
  start : ℕ
  cut : ℕ
  stop : ℕ
  start_lt_cut : start < cut
  cut_le_stop : cut ≤ stop
public inductive ScalarBunchChain : ℕ → ℕ → List ScalarBunch → Prop
  | nil (n : ℕ) : ScalarBunchChain n n []
  | cons (b : ScalarBunch) {lo : ℕ} {bs : List ScalarBunch}
      (h : ScalarBunchChain b.start lo bs) : ScalarBunchChain b.stop lo (b :: bs)
public structure ScalarBunchGood (w : ℕ → ℝ) (theta : ℝ) (b : ScalarBunch) : Prop where
  loss : (∑ i ∈ Finset.Ico b.cut b.stop, w i) ≤ theta*((b.stop-b.start:ℕ):ℝ)/100
  retained : (99/100:ℝ)*theta*((b.stop-b.start:ℕ):ℝ) ≤ ∑ i ∈ Finset.Ico b.start b.cut, w i
  trim_budget : 100*(b.stop-b.cut) ≤ b.stop-b.start
  gap : (b.stop = b.cut ∧ b.stop-b.start ≤ 1000) ∨ b.stop-b.start ≤ 200*(b.stop-b.cut)
 theorem ScalarBunchChain.start_le {N lo : ℕ} {bs : List ScalarBunch}
    (h : ScalarBunchChain N lo bs) : lo ≤ N := by
  induction h with
  | nil n => exact le_rfl
  | cons b h ih => exact ih.trans (b.start_lt_cut.le.trans b.cut_le_stop)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
 theorem ScalarBunchChain.mem_bounds {N lo : ℕ} {bs : List ScalarBunch}
    (h : ScalarBunchChain N lo bs) :
    ∀ b ∈ bs, lo ≤ b.start ∧ b.stop ≤ N := by
  induction h with
  | nil n => simp
  | @cons b lo bs h ih =>
    intro c hc
    rcases List.mem_cons.mp hc with heq | hc
    · subst c
      exact ⟨h.start_le,le_rfl⟩
    · have hh := ih c hc
      exact ⟨hh.1,hh.2.trans (b.start_lt_cut.le.trans b.cut_le_stop)⟩
namespace Regularization
end Regularization
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public def scalarBunchBoundary (lo : ℕ) (bs : List ScalarBunch) (i : ℕ) : ℕ :=
  (bs.map ScalarBunch.stop).getD i lo
 theorem ScalarBunchChain.boundary_zero {top lo : ℕ} {bs : List ScalarBunch}
    (h : ScalarBunchChain top lo bs) : scalarBunchBoundary lo bs 0 = top := by
  cases h <;> simp [scalarBunchBoundary]
 theorem ScalarBunchChain.boundary_edges {top lo : ℕ} {bs : List ScalarBunch}
    (h : ScalarBunchChain top lo bs) : ∀ i (hi : i < bs.length),
    scalarBunchBoundary lo bs i = (bs[i]).stop ∧
      scalarBunchBoundary lo bs (i+1) = (bs[i]).start := by
  induction h with
  | nil n => simp
  | @cons b lo bs h ih =>
    intro i hi
    cases i with
    | zero =>
      constructor
      · simp [scalarBunchBoundary]
      · simpa only [scalarBunchBoundary,List.map_cons,List.getD_cons_succ,List.getElem_cons_zero]
          using h.boundary_zero
    | succ i =>
      simpa only [scalarBunchBoundary,List.map_cons,List.getD_cons_succ,List.getElem_cons_succ]
        using ih i (show i < bs.length by simpa using hi)
 theorem ScalarBunchChain.boundary_bounds {top lo : ℕ} {bs : List ScalarBunch}
    (h : ScalarBunchChain top lo bs) (i : ℕ) :
    lo ≤ scalarBunchBoundary lo bs i ∧ scalarBunchBoundary lo bs i ≤ top := by
  by_cases hi : i < bs.length
  · rw [(h.boundary_edges i hi).1]
    have hb := h.mem_bounds bs[i] (List.getElem_mem hi)
    exact ⟨hb.1.trans ((bs[i]).start_lt_cut.le.trans (bs[i]).cut_le_stop),hb.2⟩
  · have hx : (bs.map ScalarBunch.stop).length ≤ i := by simpa using Nat.le_of_not_gt hi
    simp only [scalarBunchBoundary,List.getD_eq_default _ _ hx]
    exact ⟨le_rfl,h.start_le⟩
 theorem scalarBunchValue_at {α : Type*} (f : ScalarBunch → α) (z : α)
    {bs : List ScalarBunch} {i : ℕ} (hi : i < bs.length) :
    (bs.map f).getD i z = f bs[i] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_map]
namespace Regularization
end Regularization
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
public def scalarCompressedBranch (e k : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico (e j) (e (j+1)), k i
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer
public def scalarBunchGroup (P : ℕ) (b : ScalarBunch) : ℕ := 2^(P*(b.stop-b.start))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
public def scalarEffectiveLevel (B : ℕ) (k n : ℕ → ℕ) (i : ℕ) : ℕ :=
  if k i = 0 then B*i else n i
public noncomputable def scalarPorousLevels (M B C : ℕ) (k n : ℕ → ℕ) : Finset ℕ :=
  (Finset.range M).filter fun i => k i = 0 ∨ n i+C < B*(i+1)
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer
public structure ScalarClusterTree (δ : ℝ) (N : ℕ) where
  nodes : ℕ → Finset ℝ
  children : ℕ → ℝ → Finset ℝ
  points : ℕ → ℝ → Finset ℝ
  branching : ℕ → ℕ
  radius : ℕ → ℝ
  gap : ℕ → ℝ
  branch_pos : ∀ n < N, 0 < branching n
  radius_ge : ∀ n < N, δ ≤ radius n
  gap_pos : ∀ n < N, 0 < gap n
  gap_gt : ∀ n < N, 5*radius n < gap n
  child_subset : ∀ n < N, ∀ x ∈ nodes (n+1), children n x ⊆ nodes n
  child_card : ∀ n < N, ∀ x ∈ nodes (n+1), (children n x).card = branching n
  child_sep : ∀ n < N, ∀ x ∈ nodes (n+1), ∀ y ∈ children n x,
    ∀ z ∈ children n x, y ≠ z → gap n ≤ |y-z|
  child_bound : ∀ n < N, ∀ x ∈ nodes (n+1), ∀ y ∈ children n x,
    ∀ a ∈ points n y, |a-y| ≤ radius n
  parent_eq : ∀ n < N, ∀ x ∈ nodes (n+1), points (n+1) x = (children n x).biUnion (points n)
  leaf_size : ℕ
  leaf_pos : 0 < leaf_size
  leaf_card : ∀ x ∈ nodes 0, (points 0 x).card = leaf_size
  leaf_sep : ∀ x ∈ nodes 0, ∀ u ∈ points 0 x, ∀ v ∈ points 0 x,
    u ≠ v → δ ≤ |u-v|
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_prefix_points_separated {N : ℕ} {Q : Finset (CellPath 1)}
    (hQ : Q ⊆ cubePaths 1 N) (a : ℕ) (x : ℝ) :
    ∀ u ∈ scalarPrefixPoints Q a x, ∀ v ∈ scalarPrefixPoints Q a x,
      u ≠ v → (1/2:ℝ)^N ≤ |u-v| := by
  classical
  intro u hu v hv huv
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
  have hpN := (mem_cubePaths 1 N p).mp (hQ (Finset.mem_filter.mp hp).1)
  have hqN := (mem_cubePaths 1 N q).mp (hQ (Finset.mem_filter.mp hq).1)
  exact scalarPathCenter_separated hpN hqN (fun he => huv (congrArg scalarPathCenter he))
public noncomputable def scalarClusterPathTreeOfLevels {N K m : ℕ} (Q : Finset (CellPath 1))
    (hQ : Q ⊆ cubePaths 1 N) (d branch : ℕ → ℕ) (gap : ℕ → ℝ)
    (hd : ∀ i ≤ K, d i ≤ N) (hm : 0 < m)
    (hbranch : ∀ i < K, 0 < branch i)
    (hlevel : ∀ i < K, ScalarPathLevel Q (d (i+1)) (d i) (branch i) (gap i))
    (hgap : ∀ i < K, 5*(1/2:ℝ)^(d i) < gap i)
    (hleaf : ∀ p ∈ Q.image (List.take (d 0)), (prefixFiber Q (d 0) p).card = m) :
    ScalarClusterTree ((1/2:ℝ)^N) K := by
  classical
  refine {
    nodes := fun i => (Q.image (List.take (d i))).image scalarPathCenter
    children := fun i x => scalarPrefixChildren Q (d (i+1)) (d i) x
    points := fun i x => scalarPrefixPoints Q (d i) x
    branching := branch
    radius := fun i => (1/2:ℝ)^(d i)
    gap := gap
    branch_pos := hbranch
    radius_ge := fun i hi => pow_le_pow_of_le_one (by norm_num) (by norm_num) (hd i hi.le)
    gap_pos := fun i hi => lt_trans (by positivity) (hgap i hi)
    gap_gt := hgap
    child_subset := ?_
    child_card := ?_
    child_sep := ?_
    child_bound := ?_
    parent_eq := ?_
    leaf_size := m
    leaf_pos := hm
    leaf_card := ?_
    leaf_sep := fun x _ => scalar_prefix_points_separated hQ (d 0) x
  }
  · intro i hi x hx y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [scalar_prefix_children_eq hQ (hd (i+1) (by omega)) hp] at hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem _ (prefixChildren_mem_image hc)
  · intro i hi x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [scalar_prefix_children_eq hQ (hd (i+1) (by omega)) hp]
    rw [Finset.card_image_of_injOn (scalarPathCenter_injOn _
      (scalar_prefix_children_length (a := d (i+1)) hQ (hd i hi.le) p))]
    exact (hlevel i hi).card p hp
  · intro i hi x hx y hy z hz hyz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [scalar_prefix_children_eq hQ (hd (i+1) (by omega)) hp] at hy hz
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
    exact (hlevel i hi).separated p hp c hc e he (fun hce => hyz (congrArg scalarPathCenter hce))
  · intro i hi x hx y hy z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [scalar_prefix_children_eq hQ (hd (i+1) (by omega)) hp] at hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    rw [scalar_prefix_points_eq hQ (hd i hi.le) (prefixChildren_mem_image hc)] at hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    exact scalar_prefix_leaf_center_dist hQ (hd i hi.le) hu
  · intro i hi x _
    exact scalar_prefix_points_children hQ (hlevel i hi).order (hd i hi.le) x
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [scalar_prefix_points_eq hQ (hd 0 (Nat.zero_le K)) hp]
    rw [Finset.card_image_of_injOn (scalarPathCenter_injOn (prefixFiber Q (d 0) p) (fun q hq =>
      (mem_cubePaths 1 N q).mp (hQ (Finset.mem_filter.mp hq).1)))]
    exact hleaf p hp
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
public noncomputable def scalarBunchClusterTree {N top lo m : ℕ} {bs : List ScalarBunch}
    (hchain : ScalarBunchChain top lo bs) (Q : Finset (CellPath 1))
    (hQ : Q ⊆ cubePaths 1 N) (d k : ℕ → ℕ) (hd : Monotone d) (hdtop : d top ≤ N) (hm : 0 < m)
    (g : ScalarBunch → ℝ)
    (hlevels : ∀ b ∈ bs, ScalarPathLevel Q (d b.start) (d b.stop)
      (2^(∑ i ∈ Finset.Ico b.start b.cut, k i)) (g b))
    (hgap : ∀ b ∈ bs, 5*(1/2:ℝ)^(d b.stop) < g b)
    (hleaf : ∀ p ∈ Q.image (List.take (d top)), (prefixFiber Q (d top) p).card = m) :
    ScalarClusterTree ((1/2:ℝ)^N) bs.length := by
  let depth := fun i => d (scalarBunchBoundary lo bs i)
  let branch := fun i => (bs.map (fun b => 2^(∑ j ∈ Finset.Ico b.start b.cut, k j))).getD i 1
  let gap := fun i => (bs.map g).getD i 1
  apply scalarClusterPathTreeOfLevels Q hQ depth branch gap
  · intro i _
    exact (hd (hchain.boundary_bounds i).2).trans hdtop
  · exact hm
  · intro i hi
    dsimp [branch]
    rw [scalarBunchValue_at _ _ hi]
    positivity
  · intro i hi
    have he := hchain.boundary_edges i hi
    dsimp [depth,branch,gap]
    rw [he.1,he.2,scalarBunchValue_at _ _ hi,scalarBunchValue_at _ _ hi]
    exact hlevels bs[i] (List.getElem_mem hi)
  · intro i hi
    have he := hchain.boundary_edges i hi
    dsimp [depth,gap]
    rw [he.1,scalarBunchValue_at _ _ hi]
    exact hgap bs[i] (List.getElem_mem hi)
  · dsimp [depth]
    rw [hchain.boundary_zero]
    exact hleaf
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer
public def scalarBinaryBranchCount (B C : ℕ) : ℕ := 2^(B-2*C)
public def scalarBinaryCopyBound (B C : ℕ) : ℕ := 72*scalarBinaryBranchCount B C*2^C
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped Pointwise
public def scalarNormalizedBaseBudget (M : ℕ) (K : ℝ) : ℝ :=
  1+K+45*(2*K)^7+(2*(M:ℝ)+3)*scalarCoefficientBudget 1 K 3
public def scalarNormalizedProjectionBudget (M : ℕ) (K : ℝ) : ℝ :=
  scalarCoefficientBudget (M+2) (scalarNormalizedBaseBudget M K) 5
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public def scalarNormalizedBaseConstant : ℝ := 5762+2*scalarCoefficientBudget 1 1 3
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def scalarNormalizationRadius (κ K : ℝ) : ℕ := ⌈2*K^(1/κ)⌉₊
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped Pointwise
public def scalarBinaryCopies (B C : ℕ) : ℕ :=
  (2*scalarBinaryCopyBound B C+1)*scalarBinaryBranchCount B C
namespace Regularization
end Regularization
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
public noncomputable def scalarUnitPoint (x : ℝ) : Space 1 := WithLp.toLp 2 (fun _ => x)
 theorem scalar_point_has_path (N : ℕ) {x : ℝ} (hx : 0 ≤ x ∧ x < 1) :
    ∃ p ∈ cubePaths 1 N, scalarUnitPoint x ∈ ((⟨0,1⟩ : DyadicCube 1).descendant p).carrier := by
  apply (⟨0,1⟩ : DyadicCube 1).mem_descendant_at_depth N
  intro i
  simpa only [DyadicCube.carrier,scalarUnitPoint,PiLp.toLp_apply,PiLp.zero_apply,zero_add] using hx
public noncomputable def scalarPointPath (N : ℕ) (x : ℝ) : CellPath 1 :=
  if hx : 0 ≤ x ∧ x < 1 then Classical.choose (scalar_point_has_path N hx)
  else List.replicate N (fun _ => false)
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
public noncomputable def scalarPointLeaves (N : ℕ) (X : Finset ℝ) : Finset (CellPath 1) :=
  X.image (scalarPointPath N)
public noncomputable def scalarRoundedPoints (N : ℕ) (X : Finset ℝ) : Finset ℝ :=
  (scalarPointLeaves N X).image scalarPathCenter
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def cartesianProjection (c : ℝ) (p : Space 2) : ℝ := p 0+c*p 1
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def boundedProjectionCoordinates (a b : ℝ) (p : Space 2) : Space 2 :=
  planarQuarter (planarProjectionCoordinates a b p)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def roundedProjectionCoordinates (σ a b : ℝ) (p : Space 2) : Space 2 :=
  planarGridFloor σ (boundedProjectionCoordinates a b p)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped Pointwise
public abbrev IntegerFivePath := Σ _b : ℤ, IntegerPath
public noncomputable def integerFivePaths (A B G : Finset ℤ) (e : ℤ → ℤ → Prop)
    (a c : ℤ) : Finset IntegerFivePath :=
  (G.filter fun b => e a b).sigma fun b => integerFourPaths A B e b c
public def integerFiveSums (a c : ℤ) (p : IntegerFivePath) : ℤ × ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (a+p.1,integerPathSums p.1 c p.2)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def regularGraphCost (M : ℕ) : ℝ :=
  1+1024*(2*(M:ℝ)+3)^2+4096*(2*(M:ℝ)^2+3)*(2*(M:ℝ)+3)^2+
    2*(1+4*(M:ℝ))^2+2*(M:ℝ)^2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def projectionRatio (a b y : ℝ) : ℝ := (y-a)/(b-y)
end Falconer
end OAI
end

open MeasureTheory Set Filter Real
open scoped ENNReal BigOperators ContDiff FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate
open OAI.Falconer OAI.PlanarFalconer OAI.Falconer.Regularization
public class FalcCut0 : Prop where
  t0 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (n : ℕ), (Q.occupiedPaths μ n).card ≤ (2 : ℕ) ^ (d * n)
  t1 : ∀ (Q : OAI.Falconer.DyadicCube (2 : ℕ)) {x : OAI.Falconer.Space (2 : ℕ)}, x ∈ Q.carrier → ∀ (i : Fin (2 : ℕ)), |x.ofLp i - Q.center.ofLp i| ≤ Q.side / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) i)
  t2 : ∀ {d n : ℕ} (Q : OAI.Falconer.DyadicCube d) (p q : List (Fin d → Bool)), p.length = n → q.length = n → (Q.descendant p).center - (Q.descendant q).center = OAI.Falconer.scaledGridPoint ((2 : ℝ) ^ n / Q.side) (OAI.Falconer.dyadicCode p) - OAI.Falconer.scaledGridPoint ((2 : ℝ) ^ n / Q.side) (OAI.Falconer.dyadicCode q)
  t3 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), MeasurableSet Q.carrier
  t4 : ∀ {d n g C : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (A : Finset (List (Fin d → Bool))), (∀ p ∈ A, p.length = n) → g ≤ n → ∀ (w₀ base : OAI.Falconer.Space d), ‖w₀‖ = (1 : ℝ) → ∀ {τ δ W : ℝ}, (0 : ℝ) ≤ δ → (2 : ℝ) * τ + (2 : ℝ) * δ * (√(↑d : ℝ) * (Q.side / (2 : ℝ) ^ g)) ≤ W → (∀ a ∈ A, ∃ (w : OAI.Falconer.Space d), ‖w‖ = (1 : ℝ) ∧ ‖w - w₀‖ ≤ δ ∧ {z ∈ A | List.take g z = List.take g a ∧ ‖(Q.descendant z).center - (Q.descendant a).center‖ ≤ √(↑d : ℝ) * (Q.side / (2 : ℝ) ^ g) ∧ ‖OAI.Falconer.perpendicularPart w ((Q.descendant z).center - (Q.descendant a).center)‖ ≤ W}.card ≤ C) → {z ∈ A | ‖OAI.Falconer.perpendicularPart w₀ ((Q.descendant z).center - base)‖ ≤ τ}.card ≤ C * (2 : ℕ) ^ (d * g)
  t5 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (n : ℕ), μ.restrict Q.carrier = ∑ p ∈ Q.occupiedPaths μ n, μ.restrict (Q.descendant p).carrier
  t6 : ∀ {n : ℕ} {s t D : ℝ} {P : Finset (OAI.Falconer.Space (2 : ℕ))} {V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))} (self : OAI.Falconer.RegularRefinementData n s t D P V), OAI.Falconer.InBoundedLineChart self.cells
  t7 : ∀ {n : ℕ} {s t D : ℝ} {P : Finset (OAI.Falconer.Space (2 : ℕ))} {V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))} (self : OAI.Falconer.RegularRefinementData n s t D P V), self.cells.Nonempty
  t8 : ∀ {n : ℕ} {s t D : ℝ} {P : Finset (OAI.Falconer.Space (2 : ℕ))} {V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))} (self : OAI.Falconer.RegularRefinementData n s t D P V), OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ (n + (3 : ℕ))) t D self.cells
  t9 : ∀ {n : ℕ} {s t D : ℝ} {P : Finset (OAI.Falconer.Space (2 : ℕ))} {V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))} (self : OAI.Falconer.RegularRefinementData n s t D P V), (↑(Finset.image (OAI.Falconer.coarsePlanarRound ((1 : ℝ) / (2 : ℝ) ^ (n + (3 : ℕ)))) ((self.cells.biUnion self.points).biUnion self.fine)).card : ℝ) ≤ (13 : ℝ) * (↑(self.cells.biUnion self.pencils).card : ℝ)
  t10 : ∀ {n : ℕ} {s t D : ℝ} {P : Finset (OAI.Falconer.Space (2 : ℕ))} {V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))} (self : OAI.Falconer.RegularRefinementData n s t D P V), ∀ c ∈ self.cells, ∀ p ∈ self.points c, self.fine p ⊆ V p ∧ (1 : ℝ) / (D * (((1 : ℝ) / (2 : ℝ) ^ n) ^ s) ^ (2 : ℕ)) ≤ (↑(self.fine p).card : ℝ) ∧ (↑(self.fine p).card : ℝ) ≤ D / (((1 : ℝ) / (2 : ℝ) ^ n) ^ s) ^ (2 : ℕ) ∧ OAI.Falconer.NormalizedFiniteBallBound (((1 : ℝ) / (2 : ℝ) ^ n) ^ (2 : ℕ)) s D (self.fine p)
  t11 : ∀ {n : ℕ} {s t D : ℝ} {P : Finset (OAI.Falconer.Space (2 : ℕ))} {V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))} (self : OAI.Falconer.RegularRefinementData n s t D P V), ∀ a ∈ self.cells.biUnion self.pencils, (2 : ℕ) ^ self.level ≤ (self.packets a).card ∧ (self.packets a).card < (2 : ℕ) ^ (self.level + (1 : ℕ))
  t12 : ∀ {n : ℕ} {s t D : ℝ} {P : Finset (OAI.Falconer.Space (2 : ℕ))} {V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))} (self : OAI.Falconer.RegularRefinementData n s t D P V), ∀ c ∈ self.cells, ∀ p ∈ self.points c, ∀ l ∈ self.fine p, ∃ a ∈ self.pencils c, l ∈ self.packets a
  t13 : ∀ {n : ℕ} {s t D : ℝ} {P : Finset (OAI.Falconer.Space (2 : ℕ))} {V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))} (self : OAI.Falconer.RegularRefinementData n s t D P V), ∑ a ∈ self.cells.biUnion self.pencils, (↑(self.packets a).card : ℝ) ≤ (13 : ℝ) * (↑(P.biUnion V).card : ℝ)
  t14 : ∀ {n : ℕ} {s t D : ℝ} {P : Finset (OAI.Falconer.Space (2 : ℕ))} {V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))} (self : OAI.Falconer.RegularRefinementData n s t D P V), ∀ c ∈ self.cells, self.width / D ≤ (↑(self.pencils c).card : ℝ) ∧ (↑(self.pencils c).card : ℝ) ≤ D * self.width ∧ OAI.Falconer.InBoundedLineChart (self.pencils c) ∧ OAI.Falconer.FiniteSeparatedAt ((1 : ℝ) / (2 : ℝ) ^ (n + (3 : ℕ))) (self.pencils c) ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ (n + (3 : ℕ))) s D (self.pencils c) ∧ ∀ l ∈ self.pencils c, OAI.Falconer.TubeIncident ((1 : ℝ) / (2 : ℝ) ^ (n + (3 : ℕ))) c l
  t15 : ∀ {n : ℕ} {s t D : ℝ} {P : Finset (OAI.Falconer.Space (2 : ℕ))} {V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))} (self : OAI.Falconer.RegularRefinementData n s t D P V), ∀ c ∈ self.cells, self.points c ⊆ {p ∈ P | OAI.Falconer.coarsePlanarRound ((1 : ℝ) / (2 : ℝ) ^ (n + (3 : ℕ))) p = c} ∧ (self.points c).Nonempty ∧ (∀ p ∈ self.points c, |p.ofLp (0 : Fin (2 : ℕ)) - c.ofLp (0 : Fin (2 : ℕ))| ≤ (1 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) / (2 : ℝ) ^ n / (4 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ |p.ofLp (1 : Fin (2 : ℕ)) - c.ofLp (1 : Fin (2 : ℕ))| ≤ (1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) / (2 : ℝ) ^ n / (4 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))) ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ n) t D (Finset.image (OAI.Falconer.localPacketPoint ((1 : ℝ) / (2 : ℝ) ^ n) (c.ofLp (0 : Fin (2 : ℕ))) (c.ofLp (1 : Fin (2 : ℕ)))) (self.points c))
  t16 : ∀ {n : ℕ} {s t D : ℝ} {P : Finset (OAI.Falconer.Space (2 : ℕ))} {V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))} (self : OAI.Falconer.RegularRefinementData n s t D P V), (↑P.card : ℝ) ≤ D * (↑(self.cells.biUnion self.points).card : ℝ)
  t17 : ∀ {n : ℕ} {s t D : ℝ} {P : Finset (OAI.Falconer.Space (2 : ℕ))} {V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))} (self : OAI.Falconer.RegularRefinementData n s t D P V), (0 : ℝ) < self.width
  t18 : ∀ {d : ℕ} {Q : OAI.Falconer.DyadicCube d} {ρ : MeasureTheory.Measure (OAI.Falconer.Space d)} {N : ℕ} {s lam : ℝ} {m : ℝ → ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → ∀ j ≤ N, ∀ (P : OAI.Falconer.Regularization.CellPath d), List.length P = j → (0 : ENNReal) < (ρ : Set (OAI.Falconer.Space d) → ENNReal) (Q.descendant P).carrier → ((2 : ℝ) ^ N) ^ (-((↑d : ℝ) + (1 : ℝ)) * lam) * ((2 : ℝ) ^ N) ^ (-m ((↑j : ℝ) / (↑N : ℝ))) ≤ ((ρ : Set (OAI.Falconer.Space d) → ENNReal) (Q.descendant P).carrier).toReal ∧ ((ρ : Set (OAI.Falconer.Space d) → ENNReal) (Q.descendant P).carrier).toReal ≤ ((2 : ℝ) ^ N) ^ (((↑d : ℝ) + (1 : ℝ)) * lam) * ((2 : ℝ) ^ N) ^ (-m ((↑j : ℝ) / (↑N : ℝ)))
  t19 : ∀ {d : ℕ} {Q : OAI.Falconer.DyadicCube d} {ρ : MeasureTheory.Measure (OAI.Falconer.Space d)} {N : ℕ} {s lam : ℝ} {m : ℝ → ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → ∀ u ∈ Set.Icc (0 : ℝ) (1 : ℝ), s * u - ((↑d : ℝ) + (4 : ℝ)) * lam ≤ m u
  t20 : ∀ {d : ℕ} {Q : OAI.Falconer.DyadicCube d} {ρ : MeasureTheory.Measure (OAI.Falconer.Space d)} {N : ℕ} {s lam : ℝ} {m : ℝ → ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → LipschitzOnWith (↑d : NNReal) m (Set.Icc (0 : ℝ) (1 : ℝ))
  t21 : ∀ {d : ℕ} {Q : OAI.Falconer.DyadicCube d} {ρ : MeasureTheory.Measure (OAI.Falconer.Space d)} {N : ℕ} {s lam : ℝ} {m : ℝ → ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → MonotoneOn m (Set.Icc (0 : ℝ) (1 : ℝ))
  t22 : ∀ {d : ℕ} {Q : OAI.Falconer.DyadicCube d} {ρ : MeasureTheory.Measure (OAI.Falconer.Space d)} {N : ℕ} {s lam : ℝ} {m : ℝ → ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → MeasureTheory.IsProbabilityMeasure ρ
  t23 : ∀ {d : ℕ} {Q : OAI.Falconer.DyadicCube d} {ρ : MeasureTheory.Measure (OAI.Falconer.Space d)} {N : ℕ} {s lam : ℝ} {m : ℝ → ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → ∀ u ∈ Set.Icc (0 : ℝ) (1 : ℝ), m u ∈ Set.Icc (0 : ℝ) (↑d : ℝ)
  t24 : ∀ {d : ℕ} {Q : OAI.Falconer.DyadicCube d} {ρ : MeasureTheory.Measure (OAI.Falconer.Space d)} {N : ℕ} {s lam : ℝ} {m : ℝ → ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → m (0 : ℝ) = (0 : ℝ)
  t25 :     ∀ {d N : ℕ} {L : Finset (OAI.Falconer.Regularization.CellPath d)},
      L ⊆ OAI.Falconer.cubePaths d N →
        ∀ (B : ℕ) (f : OAI.Falconer.Regularization.CellPath d → List ℕ) (K : ℕ) (p : OAI.Falconer.Regularization.CellPath d) {i : ℕ},
          i ≤ K →
            ∀ {P : OAI.Falconer.Regularization.CellPath d},
              P ∈ Finset.image (List.take (OAI.Falconer.Regularization.blockDepth N B i)) (OAI.Falconer.Regularization.classLeaves L (OAI.Falconer.Regularization.blockLabel L N B f K) (OAI.Falconer.Regularization.blockLabel L N B f K p)) →
                have F := OAI.Falconer.Regularization.blockLabel L N B f K;
                have C := OAI.Falconer.Regularization.classLeaves L F (F p);
                OAI.Falconer.Regularization.blockProduct L F N B i p ≤ (OAI.Falconer.Regularization.prefixFiber C (OAI.Falconer.Regularization.blockDepth N B i) P).card ∧ (OAI.Falconer.Regularization.prefixFiber C (OAI.Falconer.Regularization.blockDepth N B i) P).card ≤ (2 : ℕ) ^ i * OAI.Falconer.Regularization.blockProduct L F N B i p
  t26 :     ∀ {d N : ℕ} {L : Finset (OAI.Falconer.Regularization.CellPath d)},
      L ⊆ OAI.Falconer.cubePaths d N →
        ∀ {B : ℕ},
          (0 : ℕ) < B →
            ∀ (f : OAI.Falconer.Regularization.CellPath d → List ℕ) {p : OAI.Falconer.Regularization.CellPath d},
              p ∈ L →
                have K := N / B + (1 : ℕ);
                have F := OAI.Falconer.Regularization.blockLabel L N B f K;
                have C := OAI.Falconer.Regularization.classLeaves L F (F p);
                OAI.Falconer.Regularization.blockProduct L F N B K p ≤ C.card ∧ C.card ≤ (2 : ℕ) ^ K * OAI.Falconer.Regularization.blockProduct L F N B K p
  t27 : ∀ (N B : ℕ), Antitone (OAI.Falconer.Regularization.blockDepth N B)
  t28 : ∀ (N : ℕ) {B : ℕ}, (0 : ℕ) < B → OAI.Falconer.Regularization.blockDepth N B (N / B + (1 : ℕ)) = (0 : ℕ)
  t29 : ∀ {d : ℕ} (L : Finset (OAI.Falconer.Regularization.CellPath d)) (F : OAI.Falconer.Regularization.CellPath d → List ℕ) (N B i : ℕ) (p : OAI.Falconer.Regularization.CellPath d), (0 : ℕ) < OAI.Falconer.Regularization.blockProduct L F N B i p
  t30 : ∀ {d : ℕ} (p : ℕ) (c : OAI.Falconer.Space d), Continuous (OAI.Falconer.Regularization.cellScaleMap p c)
  t31 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) {N : ℕ} {L : Finset (OAI.Falconer.Regularization.CellPath d)}, L ⊆ OAI.Falconer.cubePaths d N → ∀ (f : OAI.Falconer.Regularization.CellPath d → List ℕ), ∑ T ∈ Finset.image f L, (OAI.Falconer.Regularization.classMeasure Q μ L f T : Set (OAI.Falconer.Space d) → ENNReal) Set.univ = (μ : Set (OAI.Falconer.Space d) → ENNReal) (OAI.Falconer.Regularization.leafUnion Q L)
  t32 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (p : OAI.Falconer.Regularization.CellPath d) (a : ℕ), (Q.descendant p).carrier ⊆ (Q.descendant (List.take a p)).carrier
  t33 : ∀ {d : ℕ}, (0 : ℕ) < d → ∀ (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] {s C : ℝ}, (0 : ℝ) ≤ C → (∀ (x : OAI.Falconer.Space d), ∀ r > (0 : ℝ), (μ : Set (OAI.Falconer.Space d) → ENNReal) (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)) → ∀ {N : ℕ}, (0 : ℕ) < N → ∀ (p : OAI.Falconer.Regularization.CellPath d), ((μ : Set (OAI.Falconer.Space d) → ENNReal) (Q.descendant p).carrier).toReal ≤ C * ((2 : ℝ) * √(↑d : ℝ) * Q.side) ^ s * ((2 : ℝ) ^ N) ^ (-s * (↑(List.length p) : ℝ) / (↑N : ℝ))
  t34 : ∀ {m : ℕ} {r : ℝ}, (1 : ℝ) / (2 : ℝ) ^ m ≤ r → r ≤ (1 : ℝ) → ∃ j ≤ m, r ≤ (1 : ℝ) / (2 : ℝ) ^ j ∧ (1 : ℝ) / (2 : ℝ) ^ j ≤ (2 : ℝ) * r
  t35 : ∀ {N : ℕ}, (0 : ℕ) < N → ∀ (j : ℕ) (s : ℝ), ((2 : ℝ) ^ N) ^ (-s * (↑j : ℝ) / (↑N : ℝ)) = (((2 : ℝ) ^ j) ^ s)⁻¹
  t36 :     ∀ {L : Finset (OAI.Falconer.Regularization.CellPath (2 : ℕ))} {N : ℕ},
      L ⊆ OAI.Falconer.cubePaths (2 : ℕ) N →
        L.Nonempty →
          ∀ (B K : ℕ),
            have F := OAI.Falconer.Regularization.blockLabel L N B (fun (x : OAI.Falconer.Regularization.CellPath (2 : ℕ)) => []) K;
            ∃ p ∈ L, L.card ≤ ((2 : ℕ) * B + (1 : ℕ)) ^ K * (OAI.Falconer.Regularization.classLeaves L F (F p)).card
  t37 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (L : Finset (OAI.Falconer.Regularization.CellPath d)), OAI.Falconer.Regularization.leafUnion Q L ⊆ Q.carrier
  t38 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (L : Finset (OAI.Falconer.Regularization.CellPath d)) (f : OAI.Falconer.Regularization.CellPath d → List ℕ) (T : List ℕ) (S : Set (OAI.Falconer.Space d)), (OAI.Falconer.Regularization.normalizedClass Q μ L f T : Set (OAI.Falconer.Space d) → ENNReal) S = ((μ : Set (OAI.Falconer.Space d) → ENNReal) (OAI.Falconer.Regularization.leafUnion Q (OAI.Falconer.Regularization.classLeaves L f T)))⁻¹ * (μ : Set (OAI.Falconer.Space d) → ENNReal) (S ∩ OAI.Falconer.Regularization.leafUnion Q (OAI.Falconer.Regularization.classLeaves L f T))
  t39 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] (L : Finset (OAI.Falconer.Regularization.CellPath d)) (f : OAI.Falconer.Regularization.CellPath d → List ℕ) (T : List ℕ), (OAI.Falconer.Regularization.classMeasure Q μ L f T : Set (OAI.Falconer.Space d) → ENNReal) Set.univ ≠ (0 : ENNReal) → MeasureTheory.IsProbabilityMeasure (OAI.Falconer.Regularization.normalizedClass Q μ L f T)
  t40 : ∀ {N : ℕ}, (0 : ℕ) < N → ∀ {L : Finset (OAI.Falconer.Regularization.CellPath (2 : ℕ))}, L ⊆ OAI.Falconer.cubePaths (2 : ℕ) N → ∀ (F : OAI.Falconer.Regularization.CellPath (2 : ℕ) → List ℕ) (B K : ℕ) (p : OAI.Falconer.Regularization.CellPath (2 : ℕ)), LipschitzWith (2 : NNReal) fun (x : ℝ) => OAI.Falconer.Regularization.regularizedProfile L F N B K p ((↑N : ℝ) * x)
  t41 : ∀ {d : ℕ} {C : Finset (OAI.Falconer.Regularization.CellPath d)} {a : ℕ} {P : OAI.Falconer.Regularization.CellPath d}, P ∈ Finset.image (List.take a) C → (OAI.Falconer.Regularization.prefixFiber C a P).Nonempty
  t42 : ∀ {d : ℕ} (C : Finset (OAI.Falconer.Regularization.CellPath d)), OAI.Falconer.Regularization.prefixFiber C (0 : ℕ) [] = C
  t43 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (N B : ℕ) {T U : List ℕ}, T ≠ U → Disjoint (OAI.Falconer.Regularization.regularizationSet Q μ N B T) (OAI.Falconer.Regularization.regularizationSet Q μ N B U)
  t44 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (N B : ℕ) (t : ENNReal) {T : List ℕ}, T ∈ OAI.Falconer.Regularization.regularizationIndex Q μ N B t → t ≤ (μ : Set (OAI.Falconer.Space d) → ENNReal) (OAI.Falconer.Regularization.regularizationSet Q μ N B T)
  t45 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (N B : ℕ) (T : List ℕ), MeasurableSet (OAI.Falconer.Regularization.regularizationSet Q μ N B T)
  t46 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsProbabilityMeasure μ] (N B : ℕ) {p : OAI.Falconer.Regularization.CellPath d}, p ∈ OAI.Falconer.Regularization.regularizationLeaves Q μ N → MeasureTheory.IsProbabilityMeasure (OAI.Falconer.Regularization.normalizedClass Q μ (OAI.Falconer.Regularization.regularizationLeaves Q μ N) (OAI.Falconer.Regularization.regularizationLabel Q μ N B) (OAI.Falconer.Regularization.regularizationLabel Q μ N B p))
  t47 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) {N H : ℕ}, (0 : ℕ) < H → H ≤ N → d + (3 : ℕ) ≤ N → ∀ (t : ENNReal), (OAI.Falconer.Regularization.regularizationIndex Q μ N (N / H) t).card ≤ N ^ ((4 : ℕ) * H + (2 : ℕ))
  t48 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)), (μ : Set (OAI.Falconer.Space d) → ENNReal) Q.carrierᶜ = (0 : ENNReal) → ∀ {N H : ℕ}, (0 : ℕ) < H → H ≤ N → d + (3 : ℕ) ≤ N → ∀ (t : ENNReal), (μ : Set (OAI.Falconer.Space d) → ENNReal) (⋃ T ∈ OAI.Falconer.Regularization.regularizationIndex Q μ N (N / H) t, OAI.Falconer.Regularization.regularizationSet Q μ N (N / H) T)ᶜ ≤ ((2 : ENNReal) ^ ((2 : ℕ) * N))⁻¹ + (↑(N ^ ((4 : ℕ) * H + (2 : ℕ))) : ENNReal) * t
  t49 : ∀ {d N : ℕ}, (0 : ℕ) < N → ∀ {L : Finset (OAI.Falconer.Regularization.CellPath d)}, L ⊆ OAI.Falconer.cubePaths d N → ∀ (F : OAI.Falconer.Regularization.CellPath d → List ℕ) {B : ℕ}, (0 : ℕ) < B → ∀ (p : OAI.Falconer.Regularization.CellPath d) {u v : ℝ}, (0 : ℝ) ≤ u → u ≤ v → v ≤ (↑N : ℝ) → (0 : ℝ) ≤ OAI.Falconer.Regularization.regularizedProfile L F N B (N / B + (1 : ℕ)) p v - OAI.Falconer.Regularization.regularizedProfile L F N B (N / B + (1 : ℕ)) p u ∧ OAI.Falconer.Regularization.regularizedProfile L F N B (N / B + (1 : ℕ)) p v - OAI.Falconer.Regularization.regularizedProfile L F N B (N / B + (1 : ℕ)) p u ≤ (↑d : ℝ) * (v - u) / (↑N : ℝ)
  t50 : ∀ {d N : ℕ}, (0 : ℕ) < N → ∀ {L : Finset (OAI.Falconer.Regularization.CellPath d)}, L ⊆ OAI.Falconer.cubePaths d N → ∀ (F : OAI.Falconer.Regularization.CellPath d → List ℕ) {B : ℕ}, (0 : ℕ) < B → ∀ (p : OAI.Falconer.Regularization.CellPath d) {i : ℕ}, i ≤ N / B + (1 : ℕ) → ∀ {t A : ℝ}, (↑(OAI.Falconer.Regularization.blockProduct L F N B i p) : ℝ) / (↑(OAI.Falconer.Regularization.blockProduct L F N B (N / B + (1 : ℕ)) p) : ℝ) ≤ (2 : ℝ) ^ (A - t * (↑(OAI.Falconer.Regularization.blockDepth N B i) : ℝ)) → t * (↑(OAI.Falconer.Regularization.blockDepth N B i) : ℝ) - A ≤ (↑N : ℝ) * OAI.Falconer.Regularization.regularizedProfile L F N B (N / B + (1 : ℕ)) p (↑(OAI.Falconer.Regularization.blockDepth N B i) : ℝ)
  t51 : ∀ {d : ℕ} (L : Finset (OAI.Falconer.Regularization.CellPath d)) (F : OAI.Falconer.Regularization.CellPath d → List ℕ) (N B K : ℕ) (p : OAI.Falconer.Regularization.CellPath d), OAI.Falconer.Regularization.regularizedProfile L F N B K p (0 : ℝ) = (0 : ℝ)
  t52 : ∀ {d : ℕ} (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (p : ℕ) (c : OAI.Falconer.Space d) (P : Set (OAI.Falconer.Space d)) (x : OAI.Falconer.Space d) (r : ℝ), (MeasureTheory.Measure.map (OAI.Falconer.Regularization.cellScaleMap p c) ρ[|P] : Set (OAI.Falconer.Space d) → ENNReal) (Metric.ball x r) = ρ[Metric.ball (c + ((2 : ℝ) ^ p)⁻¹ • x) (r / (2 : ℝ) ^ p) | P]
  t53 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] {N B : ℕ} {p : OAI.Falconer.Regularization.CellPath d} {lam : ℝ}, OAI.Falconer.Regularization.regularizationLabel Q μ N B p ∈ OAI.Falconer.Regularization.regularizationIndex Q μ N B (ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-lam))) → ((2 : ℝ) ^ N) ^ (-lam) ≤ ((OAI.Falconer.Regularization.classMeasure Q μ (OAI.Falconer.Regularization.regularizationLeaves Q μ N) (OAI.Falconer.Regularization.regularizationLabel Q μ N B) (OAI.Falconer.Regularization.regularizationLabel Q μ N B p) : Set (OAI.Falconer.Space d) → ENNReal) Set.univ).toReal
  t54 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsProbabilityMeasure μ] {N B : ℕ}, (0 : ℕ) < N → (0 : ℕ) < B → ∀ {lam : ℝ}, (↑B : ℝ) ≤ lam * (↑N : ℝ) → (2 : ℝ) ^ (N / B + (2 : ℕ)) ≤ ((2 : ℝ) ^ N) ^ lam → ∀ {p₀ : OAI.Falconer.Regularization.CellPath d}, p₀ ∈ OAI.Falconer.Regularization.regularizationLeaves Q μ N → ∀ {p n : ℕ}, p ≤ N → n ≤ N → ∀ {P : OAI.Falconer.Regularization.CellPath d}, List.length P = p → (0 : ENNReal) < (OAI.Falconer.Regularization.sourceClass Q μ N B p₀ : Set (OAI.Falconer.Space d) → ENNReal) (Q.descendant P).carrier → ∀ (x : OAI.Falconer.Space d) {C : ℝ}, (0 : ℝ) ≤ C → (OAI.Falconer.Regularization.sourceClass Q μ N B p₀)[Metric.ball x (C * (Q.side / (2 : ℝ) ^ n)) | (Q.descendant P).carrier].toReal ≤ (↑(((2 : ℕ) * ⌈(2 : ℝ) * C + (4 : ℝ) * √(↑d : ℝ)⌉₊ + (1 : ℕ)) ^ d) : ℝ) * ((2 : ℝ) ^ N) ^ (OAI.Falconer.Regularization.sourceProfile Q μ N B p₀ (↑p : ℝ) - OAI.Falconer.Regularization.sourceProfile Q μ N B p₀ (↑n : ℝ) + (2 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * lam)
  t55 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsProbabilityMeasure μ] (N B : ℕ) {p₀ : OAI.Falconer.Regularization.CellPath d}, p₀ ∈ OAI.Falconer.Regularization.regularizationLeaves Q μ N → ∀ (P : OAI.Falconer.Regularization.CellPath d), (0 : ENNReal) < (OAI.Falconer.Regularization.sourceClass Q μ N B p₀ : Set (OAI.Falconer.Space d) → ENNReal) (Q.descendant P).carrier → MeasureTheory.IsProbabilityMeasure (OAI.Falconer.Regularization.sourceClass Q μ N B p₀)[|(Q.descendant P).carrier]
  t56 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsProbabilityMeasure μ] {N B : ℕ}, (0 : ℕ) < N → (0 : ℕ) < B → ∀ {lam : ℝ}, (↑B : ℝ) ≤ lam * (↑N : ℝ) → (2 : ℝ) ^ (N / B + (2 : ℕ)) ≤ ((2 : ℝ) ^ N) ^ lam → ∀ {p₀ : OAI.Falconer.Regularization.CellPath d}, p₀ ∈ OAI.Falconer.Regularization.regularizationLeaves Q μ N → ∀ {g p : ℕ}, g ≤ p → p ≤ N → ∀ (x : OAI.Falconer.Space d) {C : ℝ}, (0 : ℝ) ≤ C → (↑(OAI.Falconer.Regularization.occupiedCenterCells Q (OAI.Falconer.Regularization.sourceClass Q μ N B p₀) p x (C / (2 : ℝ) ^ g)).card : ℝ) ≤ (↑(((2 : ℕ) * ⌈(2 : ℝ) * (C / Q.side) + (2 : ℝ) * √(↑d : ℝ)⌉₊ + (1 : ℕ)) ^ d) : ℝ) * ((2 : ℝ) ^ N) ^ (OAI.Falconer.Regularization.sourceProfile Q μ N B p₀ (↑p : ℝ) - OAI.Falconer.Regularization.sourceProfile Q μ N B p₀ (↑g : ℝ) + (2 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * lam)
  t57 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsProbabilityMeasure μ] {N B : ℕ}, (0 : ℕ) < N → (0 : ℕ) < B → ∀ {s lam : ℝ}, (0 : ℝ) ≤ s → s / (↑N : ℝ) ≤ lam → (↑B : ℝ) ≤ lam * (↑N : ℝ) → (2 : ℝ) ^ (N / B + (2 : ℕ)) ≤ ((2 : ℝ) ^ N) ^ lam → ∀ {p : OAI.Falconer.Regularization.CellPath d}, p ∈ OAI.Falconer.Regularization.regularizationLeaves Q μ N → (∀ j ≤ N, s * (↑j : ℝ) / (↑N : ℝ) - ((↑d : ℝ) + (3 : ℝ)) * lam ≤ OAI.Falconer.Regularization.sourceProfile Q μ N B p (↑j : ℝ)) → OAI.Falconer.Regularization.RegularizedProfileData Q (OAI.Falconer.Regularization.sourceClass Q μ N B p) N s lam (OAI.Falconer.Regularization.sourceUnitProfile Q μ N B p)
  t58 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsProbabilityMeasure μ] {N B : ℕ}, (0 : ℕ) < N → (0 : ℕ) < B → ∀ {lam : ℝ}, (↑B : ℝ) ≤ lam * (↑N : ℝ) → (2 : ℝ) ^ (N / B + (2 : ℕ)) ≤ ((2 : ℝ) ^ N) ^ lam → ∀ {p₀ : OAI.Falconer.Regularization.CellPath d}, p₀ ∈ OAI.Falconer.Regularization.regularizationLeaves Q μ N → ∀ {p n : ℕ}, p ≤ n → n ≤ N → ∀ {P : OAI.Falconer.Regularization.CellPath d}, List.length P = p → (0 : ENNReal) < (OAI.Falconer.Regularization.sourceClass Q μ N B p₀ : Set (OAI.Falconer.Space d) → ENNReal) (Q.descendant P).carrier → ∀ (x : OAI.Falconer.Space d) {C : ℝ}, (0 : ℝ) ≤ C → ((MeasureTheory.Measure.map (OAI.Falconer.Regularization.cellScaleMap p (Q.descendant P).center) (OAI.Falconer.Regularization.sourceClass Q μ N B p₀)[|(Q.descendant P).carrier] : Set (OAI.Falconer.Space d) → ENNReal) (Metric.ball x (C / (2 : ℝ) ^ (n - p)))).toReal ≤ (↑(((2 : ℕ) * ⌈(2 : ℝ) * C + (4 : ℝ) * √(↑d : ℝ)⌉₊ + (1 : ℕ)) ^ d) : ℝ) * ((2 : ℝ) ^ N) ^ (OAI.Falconer.Regularization.sourceProfile Q μ N B p₀ (↑p : ℝ) - OAI.Falconer.Regularization.sourceProfile Q μ N B p₀ (↑n : ℝ) + (2 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * lam)
  t59 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (N B : ℕ) (p : OAI.Falconer.Regularization.CellPath d), (OAI.Falconer.Regularization.sourceClass Q μ N B p : Set (OAI.Falconer.Space d) → ENNReal) Q.carrierᶜ = (0 : ENNReal)
  t60 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsProbabilityMeasure μ] {N B : ℕ}, (0 : ℕ) < N → (0 : ℕ) < B → ∀ {lam s : ℝ}, (↑B : ℝ) ≤ lam * (↑N : ℝ) → (2 : ℝ) ^ (N / B + (2 : ℕ)) ≤ ((2 : ℝ) ^ N) ^ lam → ∀ {p : OAI.Falconer.Regularization.CellPath d}, p ∈ OAI.Falconer.Regularization.regularizationLeaves Q μ N → ((2 : ℝ) ^ N) ^ (-lam) ≤ ((OAI.Falconer.Regularization.classMeasure Q μ (OAI.Falconer.Regularization.regularizationLeaves Q μ N) (OAI.Falconer.Regularization.regularizationLabel Q μ N B) (OAI.Falconer.Regularization.regularizationLabel Q μ N B p) : Set (OAI.Falconer.Space d) → ENNReal) Set.univ).toReal → (∀ n ≤ N, ∀ (P : OAI.Falconer.Regularization.CellPath d), List.length P = n → ((μ : Set (OAI.Falconer.Space d) → ENNReal) (Q.descendant P).carrier).toReal ≤ ((2 : ℝ) ^ N) ^ lam * ((2 : ℝ) ^ N) ^ (-s * (↑n : ℝ) / (↑N : ℝ))) → ∀ {n : ℕ}, n ≤ N → s * (↑n : ℝ) / (↑N : ℝ) - ((↑d : ℝ) + (3 : ℝ)) * lam ≤ OAI.Falconer.Regularization.sourceProfile Q μ N B p (↑n : ℝ)
  t61 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) {N : ℕ}, (0 : ℕ) < N → ∀ (B : ℕ) (p : OAI.Falconer.Regularization.CellPath d) (j : ℕ), OAI.Falconer.Regularization.sourceUnitProfile Q μ N B p ((↑j : ℝ) / (↑N : ℝ)) = OAI.Falconer.Regularization.sourceProfile Q μ N B p (↑j : ℝ)
  t62 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) {N B : ℕ}, (0 : ℕ) < N → (0 : ℕ) < B → ∀ (p : OAI.Falconer.Regularization.CellPath d) {s E : ℝ}, (0 : ℝ) ≤ s → (∀ j ≤ N, s * (↑j : ℝ) / (↑N : ℝ) - E ≤ OAI.Falconer.Regularization.sourceProfile Q μ N B p (↑j : ℝ)) → ∀ {u : ℝ}, u ∈ Set.Icc (0 : ℝ) (1 : ℝ) → s * u - E - s / (↑N : ℝ) ≤ OAI.Falconer.Regularization.sourceUnitProfile Q μ N B p u
  t63 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) {N B : ℕ}, (0 : ℕ) < N → (0 : ℕ) < B → ∀ (p : OAI.Falconer.Regularization.CellPath d), Continuous (OAI.Falconer.Regularization.sourceUnitProfile Q μ N B p) ∧ OAI.Falconer.Regularization.sourceUnitProfile Q μ N B p (0 : ℝ) = (0 : ℝ) ∧ MonotoneOn (OAI.Falconer.Regularization.sourceUnitProfile Q μ N B p) (Set.Icc (0 : ℝ) (1 : ℝ)) ∧ LipschitzOnWith (↑d : NNReal) (OAI.Falconer.Regularization.sourceUnitProfile Q μ N B p) (Set.Icc (0 : ℝ) (1 : ℝ)) ∧ ∀ u ∈ Set.Icc (0 : ℝ) (1 : ℝ), OAI.Falconer.Regularization.sourceUnitProfile Q μ N B p u ∈ Set.Icc (0 : ℝ) (↑d : ℝ)
  t64 :     ∀ {N a₀ : ℕ},
      (0 : ℕ) < N →
        ∀ {L L' : Finset (OAI.Falconer.Regularization.CellPath (2 : ℕ))},
          L ⊆ OAI.Falconer.cubePaths (2 : ℕ) N →
            L' ⊆ OAI.Falconer.cubePaths (2 : ℕ) N →
              ∀ (B : ℕ) (f g : OAI.Falconer.Regularization.CellPath (2 : ℕ) → List ℕ) (K : ℕ) (p q r₀ : OAI.Falconer.Regularization.CellPath (2 : ℕ)),
                OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q) ⊆ OAI.Falconer.Regularization.prefixFiber (OAI.Falconer.Regularization.classLeaves L (OAI.Falconer.Regularization.blockLabel L N B f K) (OAI.Falconer.Regularization.blockLabel L N B f K p)) a₀ r₀ →
                  ∀ {M : ℝ},
                    (0 : ℝ) ≤ M →
                      (↑(OAI.Falconer.Regularization.prefixFiber (OAI.Falconer.Regularization.classLeaves L (OAI.Falconer.Regularization.blockLabel L N B f K) (OAI.Falconer.Regularization.blockLabel L N B f K p)) a₀ r₀).card : ℝ) ≤ M * (↑(OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q)).card : ℝ) →
                        ∀ (Q : OAI.Falconer.DyadicCube (2 : ℕ)),
                          Q.side = (1 : ℝ) →
                            ∀ {i j : ℕ},
                              j ≤ i →
                                i ≤ K →
                                  a₀ ≤ OAI.Falconer.Regularization.blockDepth N B i →
                                    ∀ {p₀ : OAI.Falconer.Regularization.CellPath (2 : ℕ)},
                                      p₀ ∈ Finset.image (List.take (OAI.Falconer.Regularization.blockDepth N B i)) (OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q)) →
                                        ∀ {s A : ℝ},
                                          (0 : ℝ) ≤ s →
                                            (0 : ℝ) ≤ A →
                                              (∀ (k : ℕ),
                                                  j ≤ k →
                                                    k ≤ i →
                                                      have F := OAI.Falconer.Regularization.blockLabel L N B f K;
                                                      s * ((↑(OAI.Falconer.Regularization.blockDepth N B k) : ℝ) - (↑(OAI.Falconer.Regularization.blockDepth N B i) : ℝ)) - A ≤ (↑N : ℝ) * (OAI.Falconer.Regularization.regularizedProfile L F N B K p (↑(OAI.Falconer.Regularization.blockDepth N B k) : ℝ) - OAI.Falconer.Regularization.regularizedProfile L F N B K p (↑(OAI.Falconer.Regularization.blockDepth N B i) : ℝ))) →
                                                have S := OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q);
                                                have C := (49 : ℝ) * ((2 : ℝ) ^ (i + j) * (2 : ℝ) ^ A * ((2 : ℝ) ^ B) ^ s) * (4 : ℝ) ^ s * (M * (2 : ℝ) ^ ((2 : ℕ) * i + (2 : ℕ) * j));
                                                have Z := OAI.Falconer.blockEndpointSet Q S (OAI.Falconer.Regularization.blockDepth N B i) (OAI.Falconer.Regularization.blockDepth N B j) p₀;
                                                Z.Nonempty ∧ OAI.Falconer.InBoundedLineChart Z ∧ OAI.Falconer.FiniteSeparatedAt ((1 : ℝ) / (2 : ℝ) ^ (OAI.Falconer.Regularization.blockDepth N B j - OAI.Falconer.Regularization.blockDepth N B i)) Z ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ (OAI.Falconer.Regularization.blockDepth N B j - OAI.Falconer.Regularization.blockDepth N B i)) s C Z ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ (OAI.Falconer.Regularization.blockDepth N B j - OAI.Falconer.Regularization.blockDepth N B i + (2 : ℕ))) s (Max.max (1 : ℝ) C * (4 : ℝ) ^ s) (OAI.Falconer.quarterEndpointSet Q S (OAI.Falconer.Regularization.blockDepth N B i) (OAI.Falconer.Regularization.blockDepth N B j) p₀)
  t65 :     ∀ {N a₀ : ℕ} {L L' : Finset (OAI.Falconer.Regularization.CellPath (2 : ℕ))},
      L ⊆ OAI.Falconer.cubePaths (2 : ℕ) N →
        L' ⊆ OAI.Falconer.cubePaths (2 : ℕ) N →
          ∀ (B : ℕ) (f g : OAI.Falconer.Regularization.CellPath (2 : ℕ) → List ℕ) (K : ℕ) (p q r₀ : OAI.Falconer.Regularization.CellPath (2 : ℕ)),
            OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q) ⊆ OAI.Falconer.Regularization.prefixFiber (OAI.Falconer.Regularization.classLeaves L (OAI.Falconer.Regularization.blockLabel L N B f K) (OAI.Falconer.Regularization.blockLabel L N B f K p)) a₀ r₀ →
              ∀ {M : ℝ},
                (0 : ℝ) ≤ M →
                  (↑(OAI.Falconer.Regularization.prefixFiber (OAI.Falconer.Regularization.classLeaves L (OAI.Falconer.Regularization.blockLabel L N B f K) (OAI.Falconer.Regularization.blockLabel L N B f K p)) a₀ r₀).card : ℝ) ≤ M * (↑(OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q)).card : ℝ) →
                    ∀ (Q : OAI.Falconer.DyadicCube (2 : ℕ)),
                      Q.side = (1 : ℝ) →
                        ∀ {i j : ℕ},
                          j ≤ i →
                            i ≤ K →
                              a₀ ≤ OAI.Falconer.Regularization.blockDepth N B i →
                                ∀ p₀ ∈ Finset.image (List.take (OAI.Falconer.Regularization.blockDepth N B i)) (OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q)),
                                  ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))),
                                    P.Nonempty →
                                      P ⊆ OAI.Falconer.quarterEndpointSet Q (OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q)) (OAI.Falconer.Regularization.blockDepth N B i) (OAI.Falconer.Regularization.blockDepth N B j) p₀ →
                                        ∀ {H : ℝ},
                                          (0 : ℝ) ≤ H →
                                            (↑(OAI.Falconer.quarterEndpointSet Q (OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q)) (OAI.Falconer.Regularization.blockDepth N B i) (OAI.Falconer.Regularization.blockDepth N B j) p₀).card : ℝ) ≤ H * (↑P.card : ℝ) →
                                              have C := OAI.Falconer.Regularization.classLeaves L (OAI.Falconer.Regularization.blockLabel L N B f K) (OAI.Falconer.Regularization.blockLabel L N B f K p);
                                              have S := OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q);
                                              have M' := M * (2 : ℝ) ^ ((2 : ℕ) * i) * (H * (2 : ℝ) ^ j * (↑((2 : ℕ) * B + (1 : ℕ)) : ℝ) ^ K);
                                              ∃ E ⊆ OAI.Falconer.Regularization.prefixFiber S (OAI.Falconer.Regularization.blockDepth N B i) p₀,
                                                E ⊆ OAI.Falconer.cubePaths (2 : ℕ) N ∧
                                                  E ⊆ OAI.Falconer.Regularization.prefixFiber C (OAI.Falconer.Regularization.blockDepth N B i) p₀ ∧
                                                    ∃ u ∈ E,
                                                      have T := OAI.Falconer.Regularization.classLeaves E (OAI.Falconer.Regularization.blockLabel E N B (fun (x : OAI.Falconer.Regularization.CellPath (2 : ℕ)) => []) K) (OAI.Falconer.Regularization.blockLabel E N B (fun (x : OAI.Falconer.Regularization.CellPath (2 : ℕ)) => []) K u);
                                                      T ⊆ E ∧ T.Nonempty ∧ (↑(OAI.Falconer.Regularization.prefixFiber C (OAI.Falconer.Regularization.blockDepth N B i) p₀).card : ℝ) ≤ M' * (↑T.card : ℝ) ∧ OAI.Falconer.quarterEndpointSet Q T (OAI.Falconer.Regularization.blockDepth N B i) (OAI.Falconer.Regularization.blockDepth N B j) p₀ ⊆ P
  t66 :     ∀ {N : ℕ},
      (0 : ℕ) < N →
        ∀ {L L' : Finset (OAI.Falconer.Regularization.CellPath (2 : ℕ))},
          L ⊆ OAI.Falconer.cubePaths (2 : ℕ) N →
            ∀ (B : ℕ) (f g : OAI.Falconer.Regularization.CellPath (2 : ℕ) → List ℕ) (K : ℕ) (p q : OAI.Falconer.Regularization.CellPath (2 : ℕ)),
              OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q) ⊆ OAI.Falconer.Regularization.classLeaves L (OAI.Falconer.Regularization.blockLabel L N B f K) (OAI.Falconer.Regularization.blockLabel L N B f K p) →
                ∀ (Q : OAI.Falconer.DyadicCube (2 : ℕ)),
                  Q.side = (1 : ℝ) →
                    ∀ {i j : ℕ},
                      j ≤ i →
                        i ≤ K →
                          ∀ {p₀ : OAI.Falconer.Regularization.CellPath (2 : ℕ)},
                            p₀ ∈ Finset.image (List.take (OAI.Falconer.Regularization.blockDepth N B i)) (OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q)) →
                              ∀ {n : ℕ},
                                (3 : ℕ) ≤ n →
                                  OAI.Falconer.Regularization.blockDepth N B j - OAI.Falconer.Regularization.blockDepth N B i = (2 : ℕ) * n →
                                    ∀ {t A : ℝ},
                                      (0 : ℝ) ≤ t →
                                        (∀ (k : ℕ),
                                            j ≤ k →
                                              k ≤ i →
                                                have F := OAI.Falconer.Regularization.blockLabel L N B f K;
                                                (↑N : ℝ) * (OAI.Falconer.Regularization.regularizedProfile L F N B K p (↑(OAI.Falconer.Regularization.blockDepth N B k) : ℝ) - OAI.Falconer.Regularization.regularizedProfile L F N B K p (↑(OAI.Falconer.Regularization.blockDepth N B i) : ℝ)) ≤ t * ((↑(OAI.Falconer.Regularization.blockDepth N B k) : ℝ) - (↑(OAI.Falconer.Regularization.blockDepth N B i) : ℝ)) + A) →
                                          have S := OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q);
                                          have Z := OAI.Falconer.blockEndpointSet Q S (OAI.Falconer.Regularization.blockDepth N B i) (OAI.Falconer.Regularization.blockDepth N B j) p₀;
                                          (↑(Finset.image (OAI.Falconer.coarsePlanarRound ((1 : ℝ) / (2 : ℝ) ^ (n + (3 : ℕ)))) Z).card : ℝ) ≤ (49 : ℝ) * ((2 : ℝ) ^ i * (2 : ℝ) ^ (t * ((↑B : ℝ) + (3 : ℝ)) + A)) / ((1 : ℝ) / (2 : ℝ) ^ n) ^ t
  t67 : ∀ (d n : ℕ), (OAI.Falconer.cubePaths d n).card = (2 : ℕ) ^ (d * n)
  t68 :     ∀ {κ : ℝ},
      (0 : ℝ) < κ →
        κ ≤ (1 : ℝ) →
          ∃ (ε : ℝ) (η : ℝ) (N0 : ℕ),
            (0 : ℝ) < ε ∧
              (0 : ℝ) < η ∧
                (0 : ℕ) < N0 ∧
                  ∀ (N : ℕ),
                    N0 ≤ N →
                      have Δ := (4 : ℝ) * (1 / 2 : ℝ) ^ N;
                      have D := Real.exp (ε * (↑N : ℝ) * Real.log (2 : ℝ));
                      ∀ (s c b : ℝ) (Y : Finset ℝ) (P : ℝ → Finset (OAI.Falconer.Space (2 : ℕ))) (S : Finset (OAI.Falconer.Space (2 : ℕ))) (T : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))) (NP : ℕ),
                        have L := Real.exp ((s - ε) * (↑N : ℝ) * Real.log (2 : ℝ));
                        have U := Real.exp ((s + ε) * (↑N : ℝ) * Real.log (2 : ℝ));
                        κ ≤ s → s ≤ (1 : ℝ) - (8 : ℝ) * κ → Y.Nonempty → (0 : ℕ) < NP → (↑NP : ℝ) ≤ U → (∀ y ∈ Y, |y| ≤ (1 : ℝ) ∧ OAI.Falconer.FiniteSeparatedAt Δ (P y) ∧ OAI.Falconer.NormalizedFiniteBallBound Δ s D (P y) ∧ L ≤ (↑(P y).card : ℝ) ∧ (P y).card ≤ NP ∧ ∀ x ∈ P y, x.ofLp (0 : Fin (2 : ℕ)) = y) → (∀ y ∈ Y, ∀ x ∈ P y, ∃ p ∈ S, p.ofLp (1 : Fin (2 : ℕ)) + c * p.ofLp (0 : Fin (2 : ℕ)) - b = Δ * x.ofLp (1 : Fin (2 : ℕ)) ∧ |p.ofLp (0 : Fin (2 : ℕ)) - y| ≤ Δ) → (∀ p ∈ S, OAI.Falconer.FiniteSeparatedAt (Δ ^ (2 : ℕ)) (T p) ∧ OAI.Falconer.NormalizedFiniteBallBound (Δ ^ (2 : ℕ)) s (D / Δ ^ s) (T p) ∧ L ≤ (↑(T p).card : ℝ) ∧ (↑(T p).card : ℝ) ≤ U ∧ ∀ l ∈ T p, |l.ofLp (0 : Fin (2 : ℕ))| ≤ (1 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ |l.ofLp (0 : Fin (2 : ℕ)) + c| ≤ Δ ∧ |l.ofLp (1 : Fin (2 : ℕ)) - b| ≤ Δ ∧ OAI.Falconer.TubeIncident (Δ ^ (2 : ℕ)) p l) → (∀ (u r : ℝ), (1 / 2 : ℝ) ^ N ≤ r → r ≤ (1 : ℝ) → OAI.Falconer.scalarBallMass Y u r ≤ D * r ^ ((2 : ℝ) * κ) * (↑Y.card : ℝ)) → Real.exp (((2 : ℝ) * s + η) * (↑N : ℝ) * Real.log (2 : ℝ)) ≤ (↑(S.biUnion T).card : ℝ)
  t69 : ∀ {Δ : ℝ}, (0 : ℝ) < Δ → ∀ (p : OAI.Falconer.Space (2 : ℕ)), Dist.dist p (OAI.Falconer.coarsePlanarRound Δ p) ≤ Δ
  t70 : ∀ {Δ : ℝ}, (0 : ℝ) < Δ → ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))), OAI.Falconer.FiniteSeparatedAt Δ (Finset.image (OAI.Falconer.coarsePlanarRound Δ) P)
  t71 : ∀ (N : ℕ) {s t K m L : ℝ}, (0 : ℝ) ≤ s → s < t → (1 : ℝ) ≤ K → (0 : ℝ) < m → (0 : ℝ) ≤ L → ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (T : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), P.Nonempty → OAI.Falconer.InBoundedLineChart P → OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) t K P → (∀ x ∈ P, m ≤ (↑(T x).card : ℝ) ∧ (↑(T x).card : ℝ) ≤ (2 : ℝ) * m ∧ OAI.Falconer.InBoundedLineChart (T x) ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) s K (T x) ∧ ∀ l ∈ T x, OAI.Falconer.TubeIncident ((1 : ℝ) / (2 : ℝ) ^ N) x l) → (↑(P.biUnion T).card : ℝ) ≤ L → m ≤ (2 : ℝ) * L * K * ((80 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ N)) ^ s * ((1 : ℝ) + K * OAI.Falconer.planarPotentialConstant s t)
  t72 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (n : ℕ) (x : OAI.Falconer.Space d) {r : ℝ}, r ≤ Q.side / (2 : ℝ) ^ n → (OAI.Falconer.cubeBallHits Q n x r).card ≤ (7 : ℕ) ^ d
  t73 : ∀ {X : Type 0} [inst : PseudoMetricSpace X] {E : Set X}, IsCompact E → IsCompact (OAI.Falconer.distanceSet E)
  t74 : ∀ {X : Type 0} [inst : PseudoMetricSpace X] {E F : Set X}, E ⊆ F → OAI.Falconer.distanceSet E ⊆ OAI.Falconer.distanceSet F
  t75 : ∀ (n : ℕ) (s : ℝ), ((1 : ℝ) / (2 : ℝ) ^ n) ^ s = (2 : ℝ) ^ (-s * (↑n : ℝ))
  t76 : ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (T : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), P.Nonempty → ∀ {M : ℕ}, (∀ x ∈ P, (T x).Nonempty) → (∀ x ∈ P, (T x).card ≤ M) → ∃ (k : ℕ) (Q : Finset (OAI.Falconer.Space (2 : ℕ))) (U : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), Q.Nonempty ∧ Q ⊆ P ∧ (↑P.card : ℝ) ≤ (↑(Nat.log (2 : ℕ) M + (1 : ℕ)) : ℝ) * (↑Q.card : ℝ) ∧ ∀ x ∈ Q, U x ⊆ T x ∧ (U x).card = (2 : ℕ) ^ k ∧ (T x).card ≤ (2 : ℕ) * (U x).card
  t77 : ∀ {δ : ℝ} {P : Finset (OAI.Falconer.Space (2 : ℕ))}, OAI.Falconer.FiniteSeparatedAt δ P → ∀ (Q : OAI.Falconer.DyadicCube (2 : ℕ)), (0 : ℝ) < Q.side → (∀ x ∈ P, x ∈ Q.carrier) → ∀ (N : ℕ), √(2 : ℝ) * (Q.side / (2 : ℝ) ^ N) < δ → ∃ (l : OAI.Falconer.Space (2 : ℕ) → OAI.Falconer.Regularization.CellPath (2 : ℕ)), (∀ x ∈ P, l x ∈ OAI.Falconer.cubePaths (2 : ℕ) N ∧ x ∈ (Q.descendant (l x)).carrier) ∧ Set.InjOn l (↑P : Set (OAI.Falconer.Space (2 : ℕ)))
  t78 : ∀ (S : Finset (OAI.Falconer.Space (2 : ℕ))) {δ : ℝ}, (0 : ℝ) ≤ δ → ∃ P ⊆ S, OAI.Falconer.FiniteSeparatedAt δ P ∧ ∀ x ∈ S, ∃ y ∈ P, Dist.dist x y ≤ δ
  t79 : ∀ {δ : ℝ} {P S : Finset (OAI.Falconer.Space (2 : ℕ))}, S ⊆ P → OAI.Falconer.FiniteSeparatedAt δ P → OAI.Falconer.FiniteSeparatedAt δ S
  t80 : ∀ {δ s K : ℝ} {P : Finset (OAI.Falconer.Space (2 : ℕ))}, (0 : ℝ) < δ → δ ≤ (1 : ℝ) → P.Nonempty → OAI.Falconer.NormalizedFiniteBallBound δ s K P → (1 : ℝ) ≤ K * δ ^ s * (↑P.card : ℝ)
  t81 :     ∀ {δ s t K m M : ℝ},
      (0 : ℝ) < δ →
        (0 : ℝ) ≤ K →
          (0 : ℝ) < m →
            (0 : ℝ) < M →
              ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (T G : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))),
                P.Nonempty →
                  OAI.Falconer.NormalizedFiniteBallBound δ t K P →
                    (∀ x ∈ P, m ≤ (↑(T x).card : ℝ) ∧ (↑(T x).card : ℝ) ≤ M ∧ OAI.Falconer.InBoundedLineChart (T x) ∧ OAI.Falconer.FiniteSeparatedAt δ (T x) ∧ OAI.Falconer.NormalizedFiniteBallBound δ s K (T x) ∧ ∀ l ∈ T x, OAI.Falconer.TubeIncident δ x l) →
                      ∀ (D : ℕ),
                        (∀ a ∈ P.biUnion T, (G a).Nonempty ∧ (G a).card ≤ D) →
                          have J := Nat.log (2 : ℕ) D + (1 : ℕ);
                          have F := (2 : ℝ) * (↑J : ℝ) * M / m;
                          ∃ R ⊆ P, R.Nonempty ∧ (↑P.card : ℝ) ≤ F * (↑R.card : ℝ) ∧ OAI.Falconer.NormalizedFiniteBallBound δ t (K * F) R ∧ ∃ (U : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), (∀ x ∈ R, U x ⊆ T x ∧ (U x).Nonempty ∧ m / ((2 : ℝ) * (↑J : ℝ)) ≤ (↑(U x).card : ℝ) ∧ (↑(U x).card : ℝ) ≤ M ∧ OAI.Falconer.InBoundedLineChart (U x) ∧ OAI.Falconer.FiniteSeparatedAt δ (U x) ∧ OAI.Falconer.NormalizedFiniteBallBound δ s (K * F) (U x) ∧ ∀ l ∈ U x, OAI.Falconer.TubeIncident δ x l) ∧ R.biUnion U ⊆ P.biUnion T ∧ ∑ a ∈ R.biUnion U, (↑(G a).card : ℝ) ≤ ∑ a ∈ P.biUnion T, (↑(G a).card : ℝ) ∧ ∃ (k : ℕ), ∀ a ∈ R.biUnion U, (2 : ℕ) ^ k ≤ (G a).card ∧ (G a).card < (2 : ℕ) ^ (k + (1 : ℕ))
  t82 : ∀ (N : ℕ) {s t K KP m M L R τ : ℝ}, (0 : ℝ) ≤ s → s < t → τ ≤ (1 : ℝ) → τ ≤ t - s → (1 : ℝ) ≤ K → (1 : ℝ) ≤ KP → (0 : ℝ) < m → (0 : ℝ) < L → (1 : ℝ) ≤ R → ∀ (C : Finset (OAI.Falconer.Space (2 : ℕ))) (T Q : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), C.Nonempty → OAI.Falconer.InBoundedLineChart C → OAI.Falconer.FiniteSeparatedAt ((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) C → OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) t K C → (∀ x ∈ C, m ≤ (↑(T x).card : ℝ) ∧ (↑(T x).card : ℝ) ≤ M ∧ OAI.Falconer.InBoundedLineChart (T x) ∧ OAI.Falconer.FiniteSeparatedAt ((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) (T x) ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) s K (T x) ∧ ∀ l ∈ T x, OAI.Falconer.TubeIncident ((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) x l) → (∀ x ∈ C, (Q x).Nonempty ∧ OAI.Falconer.InBoundedLineChart (Q x) ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) t KP (Q x)) → (↑(C.biUnion T).card : ℝ) ≤ L → (4 : ℝ) * OAI.Falconer.pencilEnergyCutoff (N + (3 : ℕ)) s t ((50 : ℝ) * K) M (m / (50 : ℝ)) C * ((4 : ℝ) * L / (m / (50 : ℝ) * (↑C.card : ℝ))) ^ (2 : ℕ) * (2 : ℝ) ^ (t - s) ≤ R → ∃ l ∈ C.biUnion T, ∃ (Y : Finset ℝ), Y.Nonempty ∧ m * (↑C.card : ℝ) / ((10000 : ℝ) * L) ≤ (↑Y.card : ℝ) ∧ (∀ (u r : ℝ), (1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ)) ≤ r → r ≤ (1 : ℝ) → OAI.Falconer.scalarBallMass Y u r ≤ (100 : ℝ) * R * r ^ τ * (↑Y.card : ℝ)) ∧ ∃ (c : ℝ → OAI.Falconer.Space (2 : ℕ)), ∀ y ∈ Y, c y ∈ C ∧ (c y).ofLp (0 : Fin (2 : ℕ)) = y ∧ |y| ≤ (1 : ℝ) ∧ l ∈ T (c y) ∧ OAI.Falconer.planarProjectionEnergy N s (-l.ofLp (0 : Fin (2 : ℕ))) (Q (c y)) ≤ (2 : ℝ) * OAI.Falconer.projectionEnergyBudget N s t ((25 : ℝ) * K * (4 : ℝ) ^ s) KP * (↑(Q (c y)).card : ℝ) ^ (2 : ℕ)
  t83 : ∀ {d L : ℕ} {s r : ℝ}, (0 : ℝ) < s → r * s ≤ (↑L : ℝ) → ∀ (S : Finset (Fin d → ℤ)) (w : Fin d → ℤ), (∀ z ∈ S, ‖OAI.Falconer.scaledGridPoint s z - OAI.Falconer.scaledGridPoint s w‖ ≤ r) → S.card ≤ ((2 : ℕ) * L + (1 : ℕ)) ^ d
  t84 : ∀ {d : ℕ} {ι : Type 0} {κ : Type 0} (a v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)] (S : Finset ι) (K : Finset κ) (G : κ → ι → ι → Prop) (U V : ι → ℝ × (↑(OAI.Falconer.Sphere d) : Type) → ℂ), (∀ i ∈ S, Measurable (U i)) → (∀ i ∈ S, Measurable (V i)) → ∀ (C D : ι → ℝ), (∀ i ∈ S, (0 : ℝ) ≤ C i) → (∀ i ∈ S, (0 : ℝ) ≤ D i) → (∀ i ∈ S, ∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖U i z‖ ≤ C i) → (∀ i ∈ S, ∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖V i z‖ ≤ D i) → ∀ (weight : κ → ℝ × (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type) → ℝ) (degree : ℝ), (∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type)), ∀ k ∈ K, (0 : ℝ) ≤ weight k z) → (∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type)), ∑ k ∈ K, weight k z = (1 : ℝ)) → (∀ k ∈ K, ∀ i ∈ S, (↑(Finset.filter (G k i) S).card : ℝ) ≤ degree) → (∀ k ∈ K, ∀ j ∈ S, (↑{i ∈ S | G k i j}.card : ℝ) ≤ degree) → (2 : ℝ) ^ ((↑d : ℝ) * (v - a)) * ‖∫ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type)), ∑ k ∈ K, weight k z • ∑ i ∈ S, ∑ j ∈ S, if G k i j then U i (z.1, z.2.1) * V i (z.1, z.2.2) * Star.star (U j (z.1, z.2.1) * V j (z.1, z.2.2)) else (0 : ℂ) ∂(OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ).prod ((OAI.Falconer.sphereMeasure d).prod (OAI.Falconer.sphereMeasure d))‖ ≤ degree * ∑ i ∈ S, OAI.Falconer.independentAngularEnergy a v Ψ (U i) (V i)
  t85 : ∀ {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ) (U V : ℝ × (↑(OAI.Falconer.Sphere d) : Type) → ℂ), (0 : ℝ) ≤ OAI.Falconer.independentAngularEnergy a v Ψ U V
  t86 : ∀ {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)] (U V : ℝ × (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable U → Measurable V → ∀ {C D : ℝ}, (0 : ℝ) ≤ C → (0 : ℝ) ≤ D → (∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖U z‖ ≤ C) → (∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖V z‖ ≤ D) → OAI.Falconer.independentAngularEnergy a v Ψ U V = (2 : ℝ) ^ ((↑d : ℝ) * (v - a)) * ∫ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type)), ‖U (z.1, z.2.1) * V (z.1, z.2.2)‖ ^ (2 : ℕ) ∂(OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ).prod ((OAI.Falconer.sphereMeasure d).prod (OAI.Falconer.sphereMeasure d))
  t87 : ∀ {f : ℝ → ℝ}, LipschitzWith (2 : NNReal) f → ∀ (a : ℝ) {h : ℝ}, (0 : ℝ) < h → ∀ (x y : ℝ), |OAI.Falconer.intervalSecantError f a h x - OAI.Falconer.intervalSecantError f a h y| ≤ (4 : ℝ) * |x - y|
  t88 : ∀ {f : ℝ → ℝ}, LipschitzWith (2 : NNReal) f → ∀ (a : ℝ) {h : ℝ}, (0 : ℝ) < h → |OAI.Falconer.intervalSecantSlope f a h| ≤ (2 : ℝ)
  t89 : ∀ {δ s K r : ℝ}, (0 : ℝ) < δ → (0 : ℝ) ≤ K → ∀ {P : Finset (OAI.Falconer.Space (2 : ℕ))}, OAI.Falconer.NormalizedFiniteBallBound δ s K P → ∀ (Q : OAI.Falconer.DyadicCube (2 : ℕ)), (0 : ℝ) < Q.side → ∀ {N k : ℕ}, k ≤ N → ∀ {l : OAI.Falconer.Space (2 : ℕ) → OAI.Falconer.Regularization.CellPath (2 : ℕ)}, Set.InjOn l (↑P : Set (OAI.Falconer.Space (2 : ℕ))) → (∀ x ∈ P, l x ∈ OAI.Falconer.cubePaths (2 : ℕ) N ∧ x ∈ (Q.descendant (l x)).carrier) → δ ≤ r → r ≤ (1 : ℝ) → √(2 : ℝ) * (Q.side / (2 : ℝ) ^ k) ≤ r → ∀ (p : OAI.Falconer.Regularization.CellPath (2 : ℕ)), (↑(OAI.Falconer.Regularization.prefixFiber (Finset.image l P) k p).card : ℝ) ≤ K * r ^ s * (↑(Finset.image l P).card : ℝ)
  t90 : ∀ {δ Δ : ℝ}, (0 : ℝ) < Δ → ∀ (y a : ℝ) (p l : OAI.Falconer.Space (2 : ℕ)), OAI.Falconer.TubeIncident δ p l → OAI.Falconer.TubeIncident (δ / Δ) (OAI.Falconer.localPacketPoint Δ y a p) (OAI.Falconer.localCellLine Δ y a l)
  t91 : ∀ {Δ : ℝ}, (0 : ℝ) < Δ → ∀ (y a : ℝ), Function.Injective (OAI.Falconer.localCellLine Δ y a)
  t92 : ∀ {Δ : ℝ}, (0 : ℝ) < Δ → ∀ (y a : ℝ), Function.LeftInverse (OAI.Falconer.unlocalCellLine Δ y a) (OAI.Falconer.localCellLine Δ y a)
  t93 : ∀ {Δ y a : ℝ}, (0 : ℝ) < Δ → ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))), (∀ p ∈ P, |p.ofLp (0 : Fin (2 : ℕ)) - y| ≤ Δ ∧ |p.ofLp (1 : Fin (2 : ℕ)) - a| ≤ Δ) → OAI.Falconer.InBoundedLineChart (Finset.image (OAI.Falconer.localPacketPoint Δ y a) P)
  t94 : ∀ {Δ : ℝ}, (0 : ℝ) < Δ → ∀ (y a : ℝ), Function.Injective (OAI.Falconer.localPacketPoint Δ y a)
  t95 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w z : E}, ‖w‖ = (1 : ℝ) → ∀ (u v : E), |Inner.inner ℝ w u - Inner.inner ℝ z v| ≤ ‖u - v‖ + ‖w - z‖ * ‖v‖
  t96 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (n : ℕ) (x : OAI.Falconer.Space d) (r : ℝ) (p : List (Fin d → Bool)), p ∈ OAI.Falconer.cubeBallHits Q n x r ↔ p.length = n ∧ ((Q.descendant p).carrier ∩ Metric.ball x r).Nonempty
  t97 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w : E}, ‖w‖ = (1 : ℝ) → ∀ (v : E), ‖OAI.Falconer.perpendicularPart w v‖ ≤ ‖v‖
  t98 : ∀ {δ s A B : ℝ} {P : Finset (OAI.Falconer.Space (2 : ℕ))}, (0 : ℝ) ≤ δ → A ≤ B → OAI.Falconer.NormalizedFiniteBallBound δ s A P → OAI.Falconer.NormalizedFiniteBallBound δ s B P
  t99 : ∀ {δ t K : ℝ} {G : Finset (OAI.Falconer.Space (2 : ℕ))}, (0 : ℝ) ≤ t → (1 : ℝ) ≤ K → OAI.Falconer.NormalizedFiniteBallBound δ t K G → ∀ (z : OAI.Falconer.Space (2 : ℕ)) (r : ℝ), δ ≤ r → (↑{p ∈ G | Dist.dist p z ≤ r}.card : ℝ) ≤ K * r ^ t * (↑G.card : ℝ)
  t100 : ∀ {δ s K C : ℝ} {P S : Finset (OAI.Falconer.Space (2 : ℕ))}, (0 : ℝ) ≤ δ → (0 : ℝ) ≤ K → S ⊆ P → (↑P.card : ℝ) ≤ C * (↑S.card : ℝ) → OAI.Falconer.NormalizedFiniteBallBound δ s K P → OAI.Falconer.NormalizedFiniteBallBound δ s (K * C) S
  t101 : ∀ (N : ℕ) {s t K m M n B : ℝ}, (0 : ℝ) ≤ s → s < t → (1 : ℝ) ≤ K → (0 : ℝ) ≤ m → (0 : ℝ) ≤ M → (0 : ℝ) ≤ n → ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (T : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), P.Nonempty → OAI.Falconer.InBoundedLineChart P → OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) t K P → (∀ x ∈ P, m ≤ (↑(T x).card : ℝ) ∧ (↑(T x).card : ℝ) ≤ M ∧ OAI.Falconer.InBoundedLineChart (T x) ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) s K (T x) ∧ ∀ l ∈ T x, OAI.Falconer.TubeIncident ((1 : ℝ) / (2 : ℝ) ^ N) x l) → ∀ (b : OAI.Falconer.Space (2 : ℕ) → ℕ), (∀ l ∈ P.biUnion T, n ≤ (↑(b l) : ℝ)) → ∑ l ∈ P.biUnion T, (↑(b l) : ℝ) ≤ B → n * m ^ (2 : ℕ) ≤ B * (K * ((80 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ N)) ^ s * M * ((1 : ℝ) + K * OAI.Falconer.planarPotentialConstant s t))
  t102 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w z : E}, ‖w‖ = (1 : ℝ) → ‖z‖ = (1 : ℝ) → ∀ (v : E), ‖OAI.Falconer.perpendicularPart w v - OAI.Falconer.perpendicularPart z v‖ ≤ (2 : ℝ) * ‖w - z‖ * ‖v‖
  t103 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] (w v : E), OAI.Falconer.perpendicularPart w (-v) = -OAI.Falconer.perpendicularPart w v
  t104 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] (w u v : E), OAI.Falconer.perpendicularPart w (u - v) = OAI.Falconer.perpendicularPart w u - OAI.Falconer.perpendicularPart w v
  t105 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w z : E}, ‖w‖ = (1 : ℝ) → ‖z‖ = (1 : ℝ) → ∀ (u v : E), ‖OAI.Falconer.perpendicularPart w u - OAI.Falconer.perpendicularPart z v‖ ≤ ‖u - v‖ + (2 : ℝ) * ‖w - z‖ * ‖v‖
  t106 : ∀ {κ s t : ℝ}, (0 : ℝ) < κ → s ≤ (1 : ℝ) → κ ≤ t - s → OAI.Falconer.planarPotentialConstant s t ≤ OAI.Falconer.projectionGapConstant κ
  t107 : ∀ {b f : ℝ}, b < f → (0 : ℝ) < OAI.Falconer.planarPotentialConstant b f
  t108 : ∀ (p : OAI.Falconer.Space (2 : ℕ)) (i : Fin (2 : ℕ)), (OAI.Falconer.planarQuarter p).ofLp i = p.ofLp i / (4 : (fun (x : Fin (2 : ℕ)) => ℝ) i)
  t109 : ∀ (p q : OAI.Falconer.Space (2 : ℕ)), Dist.dist (OAI.Falconer.planarQuarter p) (OAI.Falconer.planarQuarter q) = Dist.dist p q / (4 : ℝ)
  t110 : ∀ {δ t K : ℝ}, (0 : ℝ) < δ → (0 : ℝ) ≤ t → (1 : ℝ) ≤ K → ∀ (G : Finset (OAI.Falconer.Space (2 : ℕ))), OAI.Falconer.NormalizedFiniteBallBound δ t K G → OAI.Falconer.NormalizedFiniteBallBound (δ / (4 : ℝ)) t (K * (4 : ℝ) ^ t) (Finset.image OAI.Falconer.planarQuarter G)
  t111 : ∀ {δ : ℝ} (G : Finset (OAI.Falconer.Space (2 : ℕ))), OAI.Falconer.FiniteSeparatedAt δ G → OAI.Falconer.FiniteSeparatedAt (δ / (4 : ℝ)) (Finset.image OAI.Falconer.planarQuarter G)
  t112 : ∀ (N : ℕ) {s K m R : ℝ}, (0 : ℝ) ≤ s → (1 : ℝ) ≤ K → (0 : ℝ) < m → ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (T : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), P.Nonempty → OAI.Falconer.InBoundedLineChart P → OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) s K P → (∀ x ∈ P, m ≤ (↑(T x).card : ℝ) ∧ (↑(T x).card : ℝ) ≤ R * m ∧ OAI.Falconer.InBoundedLineChart (T x) ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) s K (T x) ∧ ∀ l ∈ T x, OAI.Falconer.TubeIncident ((1 : ℝ) / (2 : ℝ) ^ N) x l) → ((1 : ℝ) / (2 : ℝ) ^ N) ^ (-s) ≤ R * K * (80 : ℝ) ^ s * ((1 : ℝ) + K * OAI.Falconer.planarCriticalConstant N s) * ((↑(P.biUnion T).card : ℝ) / m)
  t113 : ∀ (x y : OAI.Falconer.Space (2 : ℕ)), Dist.dist x y ≤ |x.ofLp (0 : Fin (2 : ℕ)) - y.ofLp (0 : Fin (2 : ℕ))| + |x.ofLp (1 : Fin (2 : ℕ)) - y.ofLp (1 : Fin (2 : ℕ))|
  t114 : ∀ (N : ℕ) {s t u θ K m M : ℝ}, (0 : ℝ) ≤ s → (0 : ℝ) ≤ u → u < t → (1 : ℝ) ≤ K → (0 : ℝ) ≤ m → (0 : ℝ) < θ → θ < (1 : ℝ) → s * θ + (2 : ℝ) * ((1 : ℝ) - θ) = u → ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (T : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), P.Nonempty → OAI.Falconer.InBoundedLineChart P → OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) t K P → (∀ x ∈ P, m ≤ (↑(T x).card : ℝ) ∧ (↑(T x).card : ℝ) ≤ M ∧ OAI.Falconer.InBoundedLineChart (T x) ∧ OAI.Falconer.FiniteSeparatedAt ((1 : ℝ) / (2 : ℝ) ^ N) (T x) ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) s K (T x) ∧ ∀ l ∈ T x, OAI.Falconer.TubeIncident ((1 : ℝ) / (2 : ℝ) ^ N) x l) → m ^ (2 : ℕ) ≤ (↑(P.biUnion T).card : ℝ) * ((K * ((80 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ N)) ^ s * M) ^ θ * (25921 : ℝ) ^ ((1 : ℝ) - θ) * ((1 : ℝ) + K * OAI.Falconer.planarPotentialConstant u t))
  t115 : ∀ (hpublished : PublishedPlanarFurstenberg) {b f : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/2) (hbf : b < f) (hf : f < 1),
    ∃ ε δ₀ : ℝ, 0 < ε ∧ 0 < δ₀ ∧ δ₀ ≤ 1/2 ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (X W : Type) [MeasurableSpace X] [MeasurableSpace W]
      (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure W)
      (p : X → Space 2) (m : W → ℝ) (E : X → W → Prop),
      Measurable p → Measurable m → MeasurableSet {z : X × W | E z.1 z.2} →
      (∀ x, |p x 0| ≤ 1/4 ∧ |p x 1| ≤ 1/4) → (∀ w, |m w| ≤ 1/2) →
    ∀ (K B I : ℝ) (n l L H J : ℕ) (A : W → Finset ℝ),
      0 ≤ K → 1 ≤ B → 0 < I → 0 < n → 0 < l →
      δ⁻¹+1 ≤ L → δ⁻¹ ≤ H →
      1 ≤ (n : ℝ)*δ^b → (n : ℝ)*δ^b ≤ 2 →
      1 ≤ (l : ℝ)*δ^f → (l : ℝ)*δ^f ≤ 2 →
      (∀ c r, δ ≤ r → (μ : Measure X).real {x | dist (p x) c ≤ r} ≤ K*r^f) →
      (∀ a r, δ ≤ r → (ν : Measure W).real {w | |m w-a| ≤ r} ≤ K*r^b) →
      I ≤ (∫ w, ∫ x, if E x w then (1 : ℝ) else 0 ∂(μ : Measure X) ∂(ν : Measure W)) →
      (((2*L+1)^2*H : ℕ) : ℝ)*exp (-B) ≤ I/16 →
      2*(8*samplingBallLoss K B f/I)^2 ≤ δ^(-ε) →
      8*2^b*(samplingBallLoss K B b)^2/I ≤ δ^(-ε) →
      (n : ℝ) ≤ δ^(-b-ε/4) →
      (∀ w, ((A w).card * (2*J+1) : ℕ) ≤ δ^(-b-ε/4)) →
      (∀ x w, E x w → ∃ a ∈ A w, |p x 1-m w*p x 0-a| ≤ ((J : ℝ)-2)*δ) →
      False
  t116 : ∀ {X : Type 0} {Y : Type 0} [inst : PseudoMetricSpace X] [inst_1 : PseudoMetricSpace Y] {E : Set X} {F : Set Y} {f : Y → X}, Isometry f → f '' F ⊆ E → (0 : ENNReal) < (MeasureTheory.MeasureSpace.volume : Set ℝ → ENNReal) (OAI.Falconer.distanceSet F) → (0 : ENNReal) < (MeasureTheory.MeasureSpace.volume : Set ℝ → ENNReal) (OAI.Falconer.distanceSet E)
  t117 : ∀ (D : Set ℝ) (τ : MeasureTheory.Measure ℝ), (0 : ENNReal) < (τ : Set ℝ → ENNReal) Set.univ → (τ : Set ℝ → ENNReal) Dᶜ = (0 : ENNReal) → τ.AbsolutelyContinuous MeasureTheory.MeasureSpace.volume → (0 : ENNReal) < (MeasureTheory.MeasureSpace.volume : Set ℝ → ENNReal) D
  t118 : ∀ (N : ℕ) {s t KI KP ρ D H : ℝ}, s < t → s ≤ (1 : ℝ) → (0 : ℝ) ≤ KI → (0 : ℝ) ≤ KP → (1 : ℝ) ≤ D → KI ≤ D → KP ≤ D → (0 : ℝ) < ρ → (1 : ℝ) / D ≤ ρ → (0 : ℝ) ≤ H → OAI.Falconer.planarPotentialConstant s t ≤ H → OAI.Falconer.projectedSubsetSampleConstant N s t KI KP ρ ≤ (512 : ℝ) * ((64 : ℝ) * Real.exp (1 : ℝ) * ((1 : ℝ) + (32 : ℝ) * H) + (100 : ℝ)) ^ (2 : ℕ) * ((↑N : ℝ) + (1 : ℝ)) ^ (2 : ℕ) * D ^ (8 : ℕ)
  t119 : ∀ {Δ y a s K : ℝ}, (0 : ℝ) < Δ → ∀ (S Q : Finset (OAI.Falconer.Space (2 : ℕ))), Q.Nonempty → Q ⊆ Finset.image (fun (p : OAI.Falconer.Space (2 : ℕ)) => OAI.Falconer.rowPoint (0 : ℝ) ((p.ofLp (1 : Fin (2 : ℕ)) - a) / ((4 : ℝ) * Δ))) S → (∀ p ∈ S, |p.ofLp (0 : Fin (2 : ℕ)) - y| ≤ Δ) → OAI.Falconer.FiniteSeparatedAt (Δ / (4 : ℝ)) Q → OAI.Falconer.NormalizedFiniteBallBound (Δ / (4 : ℝ)) s K Q → ∃ (R : Finset (OAI.Falconer.Space (2 : ℕ))), R.Nonempty ∧ R.card = Q.card ∧ OAI.Falconer.FiniteSeparatedAt Δ R ∧ OAI.Falconer.NormalizedFiniteBallBound Δ s (K / (4 : ℝ) ^ s) R ∧ ∀ x ∈ R, x.ofLp (0 : Fin (2 : ℕ)) = y ∧ ∃ p ∈ S, p.ofLp (1 : Fin (2 : ℕ)) = Δ * x.ofLp (1 : Fin (2 : ℕ)) ∧ |p.ofLp (0 : Fin (2 : ℕ)) - x.ofLp (0 : Fin (2 : ℕ))| ≤ Δ
  t120 : ∀ {κ : ℝ}, (0 : ℝ) < κ → (0 : ℝ) < OAI.Falconer.projectionGapConstant κ
  t121 :     ∀ {δ Δ s K m M J B : ℝ},
      (0 : ℝ) < δ →
        (0 : ℝ) < Δ →
          δ ≤ Δ →
            (0 : ℝ) ≤ s →
              (1 : ℝ) ≤ K →
                (0 : ℝ) < m →
                  (0 : ℝ) < M →
                    (0 : ℝ) < J →
                      (0 : ℝ) < B →
                        ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (T : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))),
                          P.Nonempty →
                            ∀ (q : OAI.Falconer.Space (2 : ℕ) → OAI.Falconer.Space (2 : ℕ)) (a : OAI.Falconer.Space (2 : ℕ)),
                              (∀ x ∈ P, ∀ l ∈ T x, Dist.dist l (q l) ≤ Δ) →
                                (∀ x ∈ P, m ≤ (↑(T x).card : ℝ) ∧ (↑(T x).card : ℝ) ≤ M ∧ OAI.Falconer.FiniteSeparatedAt δ (T x) ∧ OAI.Falconer.NormalizedFiniteBallBound δ s K (T x) ∧ ∀ l ∈ T x, |l.ofLp (0 : Fin (2 : ℕ))| ≤ (1 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ OAI.Falconer.TubeIncident δ x l) →
                                  ∑ x ∈ P, (↑(T x).card : ℝ) ≤ (2 : ℝ) * J * B * (↑(OAI.Falconer.coarsePencilWeight P T q a) : ℝ) →
                                    ∃ A ⊆ P,
                                      A.Nonempty ∧
                                        m / ((4 : ℝ) * J * B * (K * Δ ^ s * M)) * (↑P.card : ℝ) ≤ (↑A.card : ℝ) ∧
                                          ∀ x ∈ A,
                                            have U := {l ∈ T x | q l = a};
                                            U.Nonempty ∧ m / ((4 : ℝ) * J * B) ≤ (↑U.card : ℝ) ∧ (↑U.card : ℝ) ≤ K * Δ ^ s * M ∧ OAI.Falconer.FiniteSeparatedAt δ U ∧ OAI.Falconer.NormalizedFiniteBallBound δ s (K * ((4 : ℝ) * J * B * M / m)) U ∧ ∀ l ∈ U, |l.ofLp (0 : Fin (2 : ℕ))| ≤ (1 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ |l.ofLp (0 : Fin (2 : ℕ)) - a.ofLp (0 : Fin (2 : ℕ))| ≤ Δ ∧ |l.ofLp (1 : Fin (2 : ℕ)) - a.ofLp (1 : Fin (2 : ℕ))| ≤ Δ ∧ OAI.Falconer.TubeIncident δ x l
  t122 : ∀ {ε : ℝ}, (0 : ℝ) < ε → ∃ (τ : ℝ), (0 : ℝ) < τ ∧ ∀ (f : ℝ → ℝ), LipschitzWith (2 : NNReal) f → ∀ (a h : ℝ), (0 : ℝ) < h → ∃ (S : List (ℝ × ℝ)), (∃ (H : ℝ), (0 : ℝ) < H ∧ H ≤ h ∧ τ * h ≤ H ∧ ∀ c ∈ S, c.2 = H) ∧ List.Pairwise (fun (c d : ℝ × ℝ) => c.1 + c.2 ≤ d.1) S ∧ h * ((1 : ℝ) - ε) ≤ (List.map Prod.snd S).sum ∧ ∀ c ∈ S, a ≤ c.1 ∧ c.1 + c.2 ≤ a + h ∧ τ * h ≤ c.2 ∧ ∀ x ∈ Set.Icc c.1 (c.1 + c.2), |OAI.Falconer.intervalSecantError f c.1 c.2 x| ≤ ε * c.2
  t123 : ∀ (Q : OAI.Falconer.DyadicCube (2 : ℕ)) (C : Finset (OAI.Falconer.Regularization.CellPath (2 : ℕ))) (a b : ℕ) (p₀ : OAI.Falconer.Regularization.CellPath (2 : ℕ)), OAI.Falconer.quarterEndpointSet Q C a b p₀ = Finset.image OAI.Falconer.planarQuarter (OAI.Falconer.blockEndpointSet Q C a b p₀)
  t124 : ∀ {N a b : ℕ} (Q : OAI.Falconer.DyadicCube (2 : ℕ)), Q.side = (1 : ℝ) → ∀ C ⊆ OAI.Falconer.cubePaths (2 : ℕ) N, a ≤ b → b ≤ N → ∀ (p₀ : OAI.Falconer.Regularization.CellPath (2 : ℕ)), (OAI.Falconer.quarterEndpointSet Q C a b p₀).card = (OAI.Falconer.Regularization.prefixChildren C a b p₀).card ∧ (∀ x ∈ OAI.Falconer.quarterEndpointSet Q C a b p₀, |x.ofLp (0 : Fin (2 : ℕ))| ≤ (1 / 4 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ |x.ofLp (1 : Fin (2 : ℕ))| ≤ (1 / 4 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))) ∧ OAI.Falconer.FiniteSeparatedAt ((1 : ℝ) / (2 : ℝ) ^ (b - a + (2 : ℕ))) (OAI.Falconer.quarterEndpointSet Q C a b p₀)
  t125 : ∀ {N a b c : ℕ} (hac : a ≤ c) (hcb : c ≤ b)
    (Q : DyadicCube 2) (hQ : Q.side = 1) (C : Finset (CellPath 2))
    (hC : C ⊆ cubePaths 2 N) (hbN : b ≤ N) (p₀ : CellPath 2)
    (hp₀ : p₀ ∈ C.image (List.take a)) {s t K KP m M : ℝ}
    (hs : 0 ≤ s) (hK : 1 ≤ K) (hKP : 0 ≤ KP) (hm : 0 < m) (hM : 0 < M)
    (hball : ∀ r ∈ prefixChildren C a c p₀,
      NormalizedFiniteBallBound (1/(2:ℝ)^(b-c+2)) t KP (quarterEndpointSet Q C c b r))
    (V : Space 2 → Finset (Space 2))
    (hV : ∀ x ∈ quarterEndpointSet Q C a b p₀,
      m ≤ ((V x).card:ℝ) ∧ ((V x).card:ℝ) ≤ M ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^(b-a+2)) s K (V x) ∧
      ∀ l ∈ V x, |l 0| ≤ 1/2 ∧ TubeIncident (1/(2:ℝ)^(b-a+2)) x l),
    let P := quarterEndpointSet Q C a b p₀
    let D := quarterEndpointSet Q C a c p₀
    let ρ := 1/(2:ℝ)^(c-a+2)
    let δ' := 1/(2:ℝ)^(b-c+2)
    let Jv := Nat.log 2 (∑ x ∈ P, (V x).card)+1
    let Jg := Nat.log 2 (P.biUnion V).card+1
    ∃ L E F w : ℝ, 0 < L ∧ L ≤ 20*(Jg:ℝ)^2 ∧ E = 8*(Jv:ℝ)*(Jg:ℝ) ∧
      F = 2*E*M/m ∧ 0 < w ∧ ∃ R ⊆ D, R.Nonempty ∧ (D.card:ℝ) ≤ L*(R.card:ℝ) ∧
      ∃ U : Space 2 → Finset (Space 2),
        (∀ z ∈ R, w/(2*(Jg:ℝ)) ≤ ((U z).card:ℝ) ∧ ((U z).card:ℝ) ≤ 2*w ∧
          InBoundedLineChart (U z) ∧ FiniteSeparatedAt ρ (U z) ∧
          NormalizedFiniteBallBound ρ s ((2*(K*7^s)*(Jv:ℝ))*L) (U z) ∧
          ∀ l ∈ U z, |l 0| ≤ 1/2 ∧ TubeIncident ρ z l) ∧
        ∀ r ∈ prefixChildren C a c p₀, quarterEndpointPoint Q a p₀ r ∈ R →
          ∃ j : ℕ, ∃ P' ⊆ quarterEndpointSet Q C c b r,
            P'.Nonempty ∧ ((quarterEndpointSet Q C c b r).card:ℝ) ≤ (F*(Jg:ℝ))*(P'.card:ℝ) ∧
            (∀ x ∈ P', |x 0| ≤ 1/4 ∧ |x 1| ≤ 1/4) ∧ FiniteSeparatedAt δ' P' ∧
            NormalizedFiniteBallBound δ' t ((KP*F)*(Jg:ℝ)) P' ∧
            ∃ T : Space 2 → Finset (Space 2),
              (∀ x ∈ P', (T x).Nonempty ∧ InBoundedLineChart (T x) ∧
                FiniteSeparatedAt δ' (T x) ∧
                NormalizedFiniteBallBound δ' s (2*(((K*F)*3^s)*7^s)*(Jg:ℝ)) (T x) ∧
                (∀ l ∈ T x, |l 0| ≤ 1/2 ∧ TubeIncident δ' x l) ∧
                (m/(2*E))/(2*(Jg:ℝ)*(2:ℝ)^j) ≤ ((T x).card:ℝ) ∧
                ((T x).card:ℝ) ≤ M/(2:ℝ)^j) ∧
              (((R.biUnion U).card:ℝ)/(w/(2*(Jg:ℝ))))*
                (((P'.biUnion T).card:ℝ)/((m/(2*E))/(2*(Jg:ℝ)*(2:ℝ)^j))) ≤
                  (43264*(Jv:ℝ)*(Jg:ℝ)^3)*(((P.biUnion V).card:ℝ)/m)
  t126 :     ∀ (n : ℕ) {s t K D : ℝ},
      (3 : ℕ) ≤ n →
        (0 : ℝ) ≤ s →
          s ≤ (1 : ℝ) →
            (0 : ℝ) ≤ t →
              t ≤ (2 : ℝ) →
                (1 : ℝ) ≤ K →
                  K ≤ D →
                    (80 : ℝ) ≤ D →
                      (13 : ℝ) * K ≤ D →
                        ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))),
                          P.Nonempty →
                            (∀ p ∈ P, |p.ofLp (0 : Fin (2 : ℕ))| ≤ (1 / 8 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ |p.ofLp (1 : Fin (2 : ℕ))| ≤ (1 / 8 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))) →
                              OAI.Falconer.NormalizedFiniteBallBound (((1 : ℝ) / (2 : ℝ) ^ n) ^ (2 : ℕ)) t K P →
                                (∀ p ∈ P, (V p).Nonempty ∧ OAI.Falconer.NormalizedFiniteBallBound (((1 : ℝ) / (2 : ℝ) ^ n) ^ (2 : ℕ)) s K (V p) ∧ ∀ l ∈ V p, |l.ofLp (0 : Fin (2 : ℕ))| ≤ (1 / 2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ OAI.Falconer.TubeIncident (((1 : ℝ) / (2 : ℝ) ^ n) ^ (2 : ℕ)) p l) →
                                  (↑(Nat.log (2 : ℕ) P.card + (1 : ℕ)) : ℝ) ≤ D →
                                    (↑(Nat.log (2 : ℕ) (∑ p ∈ P, (V p).card) + (1 : ℕ)) : ℝ) ≤ D →
                                      (↑(Finset.image (OAI.Falconer.coarsePlanarRound ((1 : ℝ) / (2 : ℝ) ^ (n + (3 : ℕ)))) P).card : ℝ) ≤ K / ((1 : ℝ) / (2 : ℝ) ^ n) ^ t →
                                        (↑(Finset.image (OAI.Falconer.coarsePlanarRound ((1 : ℝ) / (2 : ℝ) ^ (n + (3 : ℕ)))) (P.biUnion V)).card : ℝ) ≤ K / (((1 : ℝ) / (2 : ℝ) ^ (n + (3 : ℕ))) ^ s) ^ (2 : ℕ) →
                                          (↑(P.biUnion V).card : ℝ) ≤ K / (((1 : ℝ) / (2 : ℝ) ^ n) ^ s) ^ (4 : ℕ) →
                                            have Δ := (1 : ℝ) / (2 : ℝ) ^ n;
                                            have ρ := (1 : ℝ) / (2 : ℝ) ^ (n + (3 : ℕ));
                                            have S := fun (c : OAI.Falconer.Space (2 : ℕ)) => {p ∈ P | OAI.Falconer.coarsePlanarRound ρ p = c};
                                            have J := Nat.log (2 : ℕ) (∑ p ∈ P, (V p).card) + (1 : ℕ);
                                            ∃ C ⊆ Finset.image (OAI.Falconer.coarsePlanarRound ρ) P,
                                              C.Nonempty ∧
                                                OAI.Falconer.InBoundedLineChart C ∧
                                                  OAI.Falconer.FiniteSeparatedAt ρ C ∧
                                                    OAI.Falconer.NormalizedFiniteBallBound ρ t (D ^ (5 : ℕ)) C ∧
                                                      (∀ c ∈ C, (S c).Nonempty ∧ (∀ p ∈ S c, |p.ofLp (0 : Fin (2 : ℕ)) - c.ofLp (0 : Fin (2 : ℕ))| ≤ Δ ∧ |p.ofLp (1 : Fin (2 : ℕ)) - c.ofLp (1 : Fin (2 : ℕ))| ≤ Δ) ∧ OAI.Falconer.NormalizedFiniteBallBound Δ t (D ^ (5 : ℕ)) (Finset.image (OAI.Falconer.localPacketPoint Δ (c.ofLp (0 : Fin (2 : ℕ))) (c.ofLp (1 : Fin (2 : ℕ)))) (S c))) ∧
                                                        ∃ (T : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))),
                                                          (∀ c ∈ C, (T c).Nonempty ∧ OAI.Falconer.InBoundedLineChart (T c) ∧ OAI.Falconer.FiniteSeparatedAt ρ (T c) ∧ OAI.Falconer.NormalizedFiniteBallBound ρ s (D ^ (5 : ℕ)) (T c) ∧ ∀ a ∈ T c, OAI.Falconer.TubeIncident ρ c a ∧ ∑ p ∈ S c, (↑(V p).card : ℝ) ≤ (2 : ℝ) * (↑J : ℝ) * (↑(T c).card : ℝ) * (↑(OAI.Falconer.coarsePencilWeight (S c) V (fun (l : OAI.Falconer.Space (2 : ℕ)) => OAI.Falconer.roundedIncidentLine ρ c (l.ofLp (0 : Fin (2 : ℕ)))) a) : ℝ)) ∧
                                                            (↑(C.biUnion T).card : ℝ) ≤ D / (ρ ^ s) ^ (2 : ℕ) ∧
                                                              (↑(C.biUnion T).card : ℝ) ≤ (13 : ℝ) * (↑(P.biUnion V).card : ℝ) ∧
                                                                have G := OAI.Falconer.fineCoarsePacket ρ C fun (c : OAI.Falconer.Space (2 : ℕ)) => (S c).biUnion V;
                                                                (∀ a ∈ C.biUnion T, (G a).Nonempty ∧ (G a).card ≤ (P.biUnion V).card) ∧ ∑ a ∈ C.biUnion T, (↑(G a).card : ℝ) ≤ D / (Δ ^ s) ^ (4 : ℕ) ∧ (∀ c ∈ C, ∀ p ∈ S c, ∀ l ∈ V p, l ∈ G (OAI.Falconer.roundedIncidentLine ρ c (l.ofLp (0 : Fin (2 : ℕ))))) ∧ ∀ c ∈ C, ∀ p ∈ S c, ∀ l ∈ V p, Dist.dist l (OAI.Falconer.roundedIncidentLine ρ c (l.ofLp (0 : Fin (2 : ℕ)))) ≤ Δ
  t127 : ∀ (N k : ℕ) {s t u β D m : ℝ}, (3 : ℕ) ≤ N → (80 : ℝ) ≤ D → (0 : ℝ) < m → (0 : ℝ) ≤ s → s ≤ (1 : ℝ) → s < t → (0 : ℝ) ≤ u → u < t → (0 : ℝ) < β → β < (1 : ℝ) → u = s * ((1 : ℝ) - β) + (2 : ℝ) * β → OAI.Falconer.planarPotentialConstant s t ≤ D → OAI.Falconer.planarPotentialConstant u t ≤ D → ∀ (C P U₀ : Finset (OAI.Falconer.Space (2 : ℕ))) (T V G : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), ∀ c ∈ C, P.Nonempty → OAI.Falconer.InBoundedLineChart C → OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) t D C → (∀ x ∈ C, m / D ≤ (↑(T x).card : ℝ) ∧ (↑(T x).card : ℝ) ≤ D * m ∧ OAI.Falconer.InBoundedLineChart (T x) ∧ OAI.Falconer.FiniteSeparatedAt ((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) (T x) ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) s D (T x) ∧ ∀ l ∈ T x, OAI.Falconer.TubeIncident ((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) x l) → (∀ p ∈ P, |p.ofLp (0 : Fin (2 : ℕ)) - c.ofLp (0 : Fin (2 : ℕ))| ≤ (1 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) / (2 : ℝ) ^ N / (4 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ |p.ofLp (1 : Fin (2 : ℕ)) - c.ofLp (1 : Fin (2 : ℕ))| ≤ (1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) / (2 : ℝ) ^ N / (4 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))) → OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) t D (Finset.image (OAI.Falconer.localPacketPoint ((1 : ℝ) / (2 : ℝ) ^ N) (c.ofLp (0 : Fin (2 : ℕ))) (c.ofLp (1 : Fin (2 : ℕ)))) P) → (∀ p ∈ P, (1 : ℝ) / (D * (((1 : ℝ) / (2 : ℝ) ^ N) ^ s) ^ (2 : ℕ)) ≤ (↑(V p).card : ℝ) ∧ (↑(V p).card : ℝ) ≤ D / (((1 : ℝ) / (2 : ℝ) ^ N) ^ s) ^ (2 : ℕ) ∧ OAI.Falconer.NormalizedFiniteBallBound (((1 : ℝ) / (2 : ℝ) ^ N) ^ (2 : ℕ)) s D (V p) ∧ ∀ l ∈ V p, |l.ofLp (0 : Fin (2 : ℕ))| ≤ (1 / 2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ OAI.Falconer.TubeIncident (((1 : ℝ) / (2 : ℝ) ^ N) ^ (2 : ℕ)) p l) → (∀ p ∈ P, ∀ l ∈ V p, ∃ a ∈ T c, l ∈ G a) → (∀ a ∈ C.biUnion T, (2 : ℕ) ^ k ≤ (G a).card ∧ (G a).card < (2 : ℕ) ^ (k + (1 : ℕ))) → ∑ a ∈ C.biUnion T, (↑(G a).card : ℝ) ≤ (13 : ℝ) * (↑U₀.card : ℝ) → (↑U₀.card : ℝ) ≤ D / (((1 : ℝ) / (2 : ℝ) ^ N) ^ s) ^ (4 : ℕ) → ((↑(C.biUnion T).card : ℝ) * (((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) ^ s) ^ (2 : ℕ)) ^ β ≤ D ^ (37 : ℕ)
  t128 : ∀ (n : ℕ) {s t K D : ℝ}, (3 : ℕ) ≤ n → (0 : ℝ) ≤ s → s ≤ (1 : ℝ) → (0 : ℝ) ≤ t → t ≤ (2 : ℝ) → (1 : ℝ) ≤ K → K ≤ D → (80 : ℝ) ≤ D → ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), P.Nonempty → (∀ p ∈ P, |p.ofLp (0 : Fin (2 : ℕ))| ≤ (1 / 8 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ |p.ofLp (1 : Fin (2 : ℕ))| ≤ (1 / 8 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))) → OAI.Falconer.NormalizedFiniteBallBound (((1 : ℝ) / (2 : ℝ) ^ n) ^ (2 : ℕ)) t K P → (∀ p ∈ P, (1 : ℝ) / (D * (((1 : ℝ) / (2 : ℝ) ^ n) ^ s) ^ (2 : ℕ)) ≤ (↑(V p).card : ℝ) ∧ (↑(V p).card : ℝ) ≤ D / (((1 : ℝ) / (2 : ℝ) ^ n) ^ s) ^ (2 : ℕ) ∧ OAI.Falconer.NormalizedFiniteBallBound (((1 : ℝ) / (2 : ℝ) ^ n) ^ (2 : ℕ)) s K (V p) ∧ ∀ l ∈ V p, |l.ofLp (0 : Fin (2 : ℕ))| ≤ (1 / 2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ OAI.Falconer.TubeIncident (((1 : ℝ) / (2 : ℝ) ^ n) ^ (2 : ℕ)) p l) → (↑(Nat.log (2 : ℕ) P.card + (1 : ℕ)) : ℝ) ≤ D → (↑(Nat.log (2 : ℕ) (∑ p ∈ P, (V p).card) + (1 : ℕ)) : ℝ) ≤ D → (↑(Nat.log (2 : ℕ) ((13 : ℕ) * (P.biUnion V).card) + (1 : ℕ)) : ℝ) ≤ D → (↑(Finset.image (OAI.Falconer.coarsePlanarRound ((1 : ℝ) / (2 : ℝ) ^ (n + (3 : ℕ)))) P).card : ℝ) ≤ K / ((1 : ℝ) / (2 : ℝ) ^ n) ^ t → Nonempty (OAI.Falconer.RegularRefinementData n s t (D ^ (40 : ℕ)) P V)
  t129 : ∀ {X : Type 0} [inst : PseudoMetricSpace X] [inst_1 : MeasurableSpace X] [OpensMeasurableSpace X] (μ : MeasureTheory.Measure X) (x : X) {K s q : ℝ}, (0 : ℝ) ≤ K → (0 : ℝ) ≤ s → s < q → ∀ (g k : ℕ), (∀ n ≤ g + k, (μ : Set X → ENNReal) (Metric.ball x ((1 : ℝ) / (2 : ℝ) ^ n)) ≤ ENNReal.ofReal (K * ((1 : ℝ) / (2 : ℝ) ^ n) ^ q)) → ∫⁻ (y : X) in Metric.ball x ((1 : ℝ) / (2 : ℝ) ^ g), ENNReal.ofReal (((1 : ℝ) / (Dist.dist x y + (1 : ℝ) / (2 : ℝ) ^ (g + k))) ^ s) ∂μ ≤ ENNReal.ofReal (K * ((2 : ℝ) ^ g) ^ (s - q) * ((1 : ℝ) + (2 : ℝ) ^ s / ((1 : ℝ) - (2 : ℝ) ^ (s - q))))
  t130 : ∀ {X : Type 0} [inst : PseudoMetricSpace X] [inst_1 : MeasurableSpace X] [OpensMeasurableSpace X] (μ : MeasureTheory.Measure X) (x : X) {K s q : ℝ}, (0 : ℝ) ≤ K → (0 : ℝ) ≤ s → s < q → ∀ (k : ℕ), (μ : Set X → ENNReal) Set.univ ≤ (1 : ENNReal) → (∀ n ≤ k, (μ : Set X → ENNReal) (Metric.ball x ((1 : ℝ) / (2 : ℝ) ^ n)) ≤ ENNReal.ofReal (K * ((1 : ℝ) / (2 : ℝ) ^ n) ^ q)) → ∫⁻ (y : X), ENNReal.ofReal (((1 : ℝ) / (Dist.dist x y + (1 : ℝ) / (2 : ℝ) ^ k)) ^ s) ∂μ ≤ ENNReal.ofReal (K * ((1 : ℝ) + (2 : ℝ) ^ s / ((1 : ℝ) - (2 : ℝ) ^ (s - q)))) + (1 : ENNReal)
  t131 : ∀ {d L C₁ C₂ : ℕ} {s τ : ℝ}, (0 : ℝ) < s → (4 : ℝ) * τ * s ≤ (↑L : ℝ) → ∀ (A B : Finset (Fin d → ℤ)) (w₁ w₂ : OAI.Falconer.Space d), ‖w₁‖ = (1 : ℝ) → ‖w₂‖ = (1 : ℝ) → ∀ (row : (Fin d → ℤ) × (Fin d → ℤ)), {z ∈ A | ‖OAI.Falconer.perpendicularPart w₁ (OAI.Falconer.scaledGridPoint s z - OAI.Falconer.scaledGridPoint s row.1)‖ ≤ τ}.card ≤ C₁ → {z ∈ B | ‖OAI.Falconer.perpendicularPart w₂ (OAI.Falconer.scaledGridPoint s z - OAI.Falconer.scaledGridPoint s row.2)‖ ≤ τ}.card ≤ C₂ → (Finset.filter (OAI.Falconer.retainedGridEdge s w₁ w₂ τ row) (A ×ˢ B)).card ≤ ((2 : ℕ) * L + (1 : ℕ)) ^ d * Min.min C₁ C₂
  t132 :     ∀ (N : ℕ) {s t KI KP c ρ : ℝ},
      (0 : ℝ) ≤ s →
        s < t →
          (0 : ℝ) ≤ KI →
            (0 : ℝ) ≤ KP →
              |c| ≤ (1 : ℝ) →
                (0 : ℝ) < ρ →
                  ∀ (P A : Finset (OAI.Falconer.Space (2 : ℕ))),
                    P.Nonempty →
                      OAI.Falconer.InBoundedLineChart P →
                        A ⊆ P →
                          ρ * (↑P.card : ℝ) ≤ (↑A.card : ℝ) →
                            OAI.Falconer.planarProjectionEnergy N s c P ≤ (2 : ℝ) * OAI.Falconer.projectionEnergyBudget N s t KI KP * (↑P.card : ℝ) ^ (2 : ℕ) →
                              have γ := (1 : ℝ) / (2 : ℝ) ^ N / (4 : ℝ);
                              have K := OAI.Falconer.projectedSubsetSampleConstant N s t KI KP ρ;
                              ∃ (Q : Finset (OAI.Falconer.Space (2 : ℕ))), Q.Nonempty ∧ Q ⊆ Finset.image (fun (x : OAI.Falconer.Space (2 : ℕ)) => OAI.Falconer.rowPoint (0 : ℝ) (OAI.Falconer.lineParameterProjection c x / (4 : ℝ))) A ∧ OAI.Falconer.FiniteSeparatedAt γ Q ∧ OAI.Falconer.NormalizedFiniteBallBound γ s K Q ∧ (1 : ℝ) ≤ K * γ ^ s * (↑Q.card : ℝ) ∧ Q.card ≤ ⌈γ ^ (-s)⌉₊ ∧ ∀ x ∈ Q, x.ofLp (0 : Fin (2 : ℕ)) = (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ |x.ofLp (1 : Fin (2 : ℕ))| ≤ (1 / 2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  t133 : ∀ {K B s : ℝ}, (0 : ℝ) ≤ K → (1 : ℝ) ≤ B → (0 : ℝ) < OAI.Falconer.samplingBallLoss K B s
  t134 : ∀ {δ s : ℝ}, (0 : ℝ) < δ → δ ≤ (1 : ℝ) → (0 : ℝ) ≤ s → (0 : ℕ) < ⌈δ ^ (-s)⌉₊ ∧ (1 : ℝ) ≤ (↑⌈δ ^ (-s)⌉₊ : ℝ) * δ ^ s ∧ (↑⌈δ ^ (-s)⌉₊ : ℝ) * δ ^ s ≤ (2 : ℝ)
  t135 : ∀ {δ : ℝ}, (0 : ℝ) < δ → δ ≤ (1 / 4 : ℝ) → (↑(((2 : ℕ) * ⌈δ⁻¹ + (1 : ℝ)⌉₊ + (1 : ℕ)) ^ (2 : ℕ) * ⌈δ⁻¹⌉₊) : ℝ) * Real.exp (-((-10 : ℝ) * Real.log δ)) ≤ δ / (16 : ℝ)
  t136 : ∀ {η : ℝ}, (0 : ℝ) < η → ∀ᶠ (δ : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), (-10 : ℝ) * Real.log δ ≤ δ ^ (-η)
  t137 : ∀ {ι : Type 0} [DecidableEq ι] (D : Finset ι) (p : ι → OAI.Falconer.Space (2 : ℕ)) (P : Finset (OAI.Falconer.Space (2 : ℕ))) {δ L : ℝ}, (∀ i ∈ D, ∃ x ∈ P, Dist.dist (p i) x ≤ δ) → (∀ x ∈ P, (↑{i ∈ D | Dist.dist (p i) x ≤ δ}.card : ℝ) ≤ L) → (↑D.card : ℝ) ≤ (↑P.card : ℝ) * L
  t138 : ∀ (d : ℕ), MeasureTheory.IsFiniteMeasure (OAI.Falconer.sphereMeasure d)
  t139 : ∀ {d : ℕ} (U : ℝ × (↑(OAI.Falconer.Sphere d) : Type) → ℂ) {C : ℝ}, (0 : ℝ) ≤ C → (∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖U z‖ ≤ C) → ∀ (r : ℝ), OAI.Falconer.sphereMoment U r ≤ C ^ (2 : ℕ) * (OAI.Falconer.sphereMeasure d).real Set.univ
  t140 : ∀ {d : ℕ} (U : ℝ × (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable U → Measurable (OAI.Falconer.sphereMoment U)
  t141 : ∀ {d : ℕ} (U : ℝ × (↑(OAI.Falconer.Sphere d) : Type) → ℂ) (r : ℝ), (0 : ℝ) ≤ OAI.Falconer.sphereMoment U r
  t142 : ∀ {d : ℕ} (U : (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable U → ∀ {C : ℝ}, (0 : ℝ) ≤ C → (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖U w‖ ≤ C) → MeasureTheory.Integrable (fun (w : (↑(OAI.Falconer.Sphere d) : Type)) => ‖U w‖ ^ (2 : ℕ)) (OAI.Falconer.sphereMeasure d)
  t143 : ∀ {ι : Type 0} (S : Finset ι) (r : ι → ℝ) {s : ℝ}, (0 : ℝ) ≤ s → ∀ (g k : ℕ), (∀ i ∈ S, (0 : ℝ) < r i) → (∀ i ∈ S, (1 : ℝ) / (2 : ℝ) ^ (g + k) ≤ r i) → ∑ i ∈ S, ((1 : ℝ) / r i) ^ s ≤ (↑S.card : ℝ) * ((2 : ℝ) ^ g) ^ s + ∑ j ∈ Finset.range k, (↑{i ∈ S | r i < (1 : ℝ) / (2 : ℝ) ^ (g + j)}.card : ℝ) * ((2 : ℝ) ^ (g + j + (1 : ℕ))) ^ s
  t144 : ∀ {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) (a : X → ℝ), Measurable a → (∀ (x : X), (0 : ℝ) ≤ a x) → ∀ {K s q : ℝ}, (0 : ℝ) ≤ K → (0 : ℝ) ≤ s → s < q → ∀ (g k : ℕ), (∀ j ≤ g + k, (μ : Set X → ENNReal) {x : X | a x < (1 : ℝ) / (2 : ℝ) ^ j} ≤ ENNReal.ofReal (K * ((1 : ℝ) / (2 : ℝ) ^ j) ^ q)) → ∫⁻ (x : X) in {x : X | a x < (1 : ℝ) / (2 : ℝ) ^ g}, ENNReal.ofReal (((1 : ℝ) / Max.max (a x) ((1 : ℝ) / (2 : ℝ) ^ (g + k))) ^ s) ∂μ ≤ ENNReal.ofReal ((2 : ℝ) ^ s * (K * ((2 : ℝ) ^ g) ^ (s - q) * ((1 : ℝ) + (2 : ℝ) ^ s / ((1 : ℝ) - (2 : ℝ) ^ (s - q)))))
  t145 : ∀ {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) (a : X → ℝ), Measurable a → (∀ (x : X), (0 : ℝ) ≤ a x) → ∀ {K q : ℝ}, (0 : ℝ) ≤ q → ∀ (g k : ℕ), (∀ j ≤ g + k, (μ : Set X → ENNReal) {x : X | a x < (1 : ℝ) / (2 : ℝ) ^ j} ≤ ENNReal.ofReal (K * ((1 : ℝ) / (2 : ℝ) ^ j) ^ q)) → ∫⁻ (x : X) in {x : X | a x < (1 : ℝ) / (2 : ℝ) ^ g}, ENNReal.ofReal (((1 : ℝ) / Max.max (a x) ((1 : ℝ) / (2 : ℝ) ^ (g + k))) ^ q) ∂μ ≤ ENNReal.ofReal ((2 : ℝ) ^ q) * (ENNReal.ofReal K + (↑k : ENNReal) * ENNReal.ofReal (K * (2 : ℝ) ^ q))
  t146 : ∀ {δ : ℝ}, (0 : ℝ) ≤ δ → ∀ {x l : OAI.Falconer.Space (2 : ℕ)}, |l.ofLp (0 : Fin (2 : ℕ))| ≤ (1 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) → OAI.Falconer.TubeIncident δ x l → |x.ofLp (1 : Fin (2 : ℕ)) - l.ofLp (0 : Fin (2 : ℕ)) * x.ofLp (0 : Fin (2 : ℕ)) - l.ofLp (1 : Fin (2 : ℕ))| ≤ (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) * δ
  t147 :     ∀ {δ t K : ℝ},
      (0 : ℝ) ≤ δ →
        (0 : ℝ) ≤ K →
          ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (T : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))),
            P.Nonempty →
              OAI.Falconer.NormalizedFiniteBallBound δ t K P →
                (∀ x ∈ P, (T x).Nonempty) →
                  have J := Nat.log (2 : ℕ) (P.biUnion T).card + (1 : ℕ);
                  ∃ (k : ℕ), ∃ R ⊆ P, R.Nonempty ∧ (↑P.card : ℝ) ≤ (↑J : ℝ) * (↑R.card : ℝ) ∧ OAI.Falconer.NormalizedFiniteBallBound δ t (K * (↑J : ℝ)) R ∧ ∀ x ∈ R, (2 : ℝ) ^ k ≤ (↑(T x).card : ℝ) ∧ (↑(T x).card : ℝ) ≤ (2 : ℝ) * (2 : ℝ) ^ k
  t148 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (MeasureTheory.MeasureSpace.volume.prod MeasureTheory.MeasureSpace.volume : Set (ℝ × ℝ) → ENNReal) Q.box = ENNReal.ofReal Q.side * ENNReal.ofReal Q.side
  t149 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), MeasurableSet Q.box
  t150 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ {p q : List (Bool × Bool)}, p.length = q.length → p ≠ q → Disjoint (Q.descendant p).box (Q.descendant q).box
  t151 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (p : List (Bool × Bool)), (Q.descendant p).side = Q.side / (2 : ℝ) ^ p.length
  t152 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (p : List (Bool × Bool)), (0 : ℝ) < (Q.descendant p).side
  t153 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (p : List (Bool × Bool)), (Q.descendant p).carrier ⊆ Q.carrier
  t154 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ {p q : List (Bool × Bool)}, p.length = q.length → p ≠ q → Disjoint (Q.descendant p).carrier (Q.descendant q).carrier
  t155 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) ≤ Q.side → ∀ {z w : OAI.PlanarFalconer.Plane}, z ∈ Q.carrier → w ∈ Q.carrier → Dist.dist z w ≤ (2 : ℝ) * Q.side
  t156 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), MeasurableSet Q.carrier
  t157 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (n : ℕ) {z : OAI.PlanarFalconer.Plane}, z ∈ Q.carrier → ∃ p ∈ OAI.PlanarFalconer.dyadicPaths n, z ∈ (Q.descendant p).carrier
  t158 : ∀ (N B : ℕ), Antitone (OAI.PlanarFalconer.blockDepth N B)
  t159 :     ∀ {N n B : ℕ},
      n ≤ N →
        (0 : ℕ) < B →
          have i := (N - n) / B;
          i < N / B + (1 : ℕ) ∧ OAI.PlanarFalconer.blockDepth N B (i + (1 : ℕ)) ≤ n ∧ n ≤ OAI.PlanarFalconer.blockDepth N B i ∧ OAI.PlanarFalconer.blockDepth N B i - n ≤ B ∧ n - OAI.PlanarFalconer.blockDepth N B (i + (1 : ℕ)) ≤ B
  t160 : ∀ (N : ℕ) {B : ℕ}, (0 : ℕ) < B → OAI.PlanarFalconer.blockDepth N B (N / B + (1 : ℕ)) = (0 : ℕ)
  t161 : ∀ (L : Finset OAI.PlanarFalconer.CellPath) (N B : ℕ) (f : OAI.PlanarFalconer.CellPath → List ℕ) {i K : ℕ}, i < K → ∀ {p q : OAI.PlanarFalconer.CellPath}, OAI.PlanarFalconer.blockLabel L N B f K p = OAI.PlanarFalconer.blockLabel L N B f K q → Nat.log (2 : ℕ) (OAI.PlanarFalconer.labeledChildren L (OAI.PlanarFalconer.blockLabel L N B f K) (OAI.PlanarFalconer.blockDepth N B (i + (1 : ℕ))) (OAI.PlanarFalconer.blockDepth N B i) p).card = Nat.log (2 : ℕ) (OAI.PlanarFalconer.labeledChildren L (OAI.PlanarFalconer.blockLabel L N B f K) (OAI.PlanarFalconer.blockDepth N B (i + (1 : ℕ))) (OAI.PlanarFalconer.blockDepth N B i) q).card
  t162 : ∀ {N a b : ℕ}, a ≤ b → b ≤ N → ∀ {L : Finset OAI.PlanarFalconer.CellPath}, L ⊆ OAI.PlanarFalconer.dyadicPaths N → ∀ (f : OAI.PlanarFalconer.CellPath → List ℕ) (p : OAI.PlanarFalconer.CellPath), Nat.log (2 : ℕ) (OAI.PlanarFalconer.labeledChildren L f a b p).card ≤ (2 : ℕ) * (b - a)
  t163 : ∀ (L : Finset (List (Bool × Bool))) (f : List (Bool × Bool) → List ℕ) {T U : List ℕ}, T ≠ U → Disjoint (OAI.PlanarFalconer.classLeaves L f T) (OAI.PlanarFalconer.classLeaves L f U)
  t164 : ∀ {X : Type 0} [inst : EMetricSpace X] {s : ℝ} (hs : (0 : ℝ) < s) (U : Set X), (OAI.PlanarFalconer.contentOuter s hs : Set X → ENNReal) U = OAI.PlanarFalconer.hausdorffContent s U
  t165 : ∀ {X : Type 0} [inst : EMetricSpace X] {s : ℝ}, (0 : ℝ) < s → OAI.PlanarFalconer.hausdorffContent s (∅ : Set X) = (0 : ENNReal)
  t166 : ∀ {X : Type 0} [inst : MetricSpace X] {s : ℝ}, (0 : ℝ) < s → ∀ {E : Set X}, Bornology.IsBounded E → OAI.PlanarFalconer.hausdorffContent s E < ⊤
  t167 : ∀ {X : Type 0} [inst : EMetricSpace X] {s : ℝ}, (0 : ℝ) < s → ∀ (E : Set X), OAI.PlanarFalconer.hausdorffContent s E ≤ Metric.ediam E ^ s
  t168 : ∀ {X : Type 0} [inst : EMetricSpace X] (E : Set X) {s : NNReal}, (0 : NNReal) < s → (↑s : ENNReal) < dimH E → (0 : ENNReal) < OAI.PlanarFalconer.hausdorffContent (↑s : ℝ) E
  t169 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (L : Finset (List (Bool × Bool))) (f : List (Bool × Bool) → List ℕ) (t : ENNReal), (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (⋃ T ∈ {T ∈ Finset.image f L | (OAI.PlanarFalconer.classMeasure Q μ L f T : Set OAI.PlanarFalconer.Plane → ENNReal) Set.univ < t}, OAI.PlanarFalconer.leafUnion Q (OAI.PlanarFalconer.classLeaves L f T)) ≤ (↑(Finset.image f L).card : ENNReal) * t
  t170 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (N : ℕ) (t : ENNReal), (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (OAI.PlanarFalconer.leafUnion Q (OAI.PlanarFalconer.dyadicPaths N \ OAI.PlanarFalconer.retainedLeaves Q μ N t)) ≤ (4 : ENNReal) ^ N * t
  t171 : ∀ {E : Set OAI.PlanarFalconer.Plane}, IsCompact E → MeasurableSet (OAI.PlanarFalconer.distanceSet E)
  t172 : ∀ (E : Set OAI.PlanarFalconer.Plane) (τ : MeasureTheory.Measure ℝ), (0 : ENNReal) < (τ : Set ℝ → ENNReal) Set.univ → (τ : Set ℝ → ENNReal) (OAI.PlanarFalconer.distanceSet E)ᶜ = (0 : ENNReal) → τ.AbsolutelyContinuous MeasureTheory.MeasureSpace.volume → (0 : ENNReal) < (MeasureTheory.MeasureSpace.volume : Set ℝ → ENNReal) (OAI.PlanarFalconer.distanceSet E)
  t173 : ∀ (N : ℕ), (OAI.PlanarFalconer.dyadicPaths N).card ≤ (4 : ℕ) ^ N
  t174 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane), (μ : Set OAI.PlanarFalconer.Plane → ENNReal) Q.carrierᶜ = (0 : ENNReal) → ∀ (s C : ℝ), (0 : ℝ) ≤ C → ∀ (n : ℕ), (∀ (p : List (Bool × Bool)), p.length = n → (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (Q.descendant p).carrier ≤ ENNReal.ofReal (C * (Q.descendant p).side ^ s)) → ∀ (x : OAI.PlanarFalconer.Plane) {r : ℝ}, r ≤ Q.side / (2 : ℝ) ^ n → (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (Metric.ball x r) ≤ ENNReal.ofReal ((16 : ℝ) * C * (Q.side / (2 : ℝ) ^ n) ^ s)
  t175 : ∀ {lam : ℝ}, (0 : ℝ) < lam → ∃ (H : ℕ) (N₀ : ℕ), (0 : ℕ) < H ∧ (↑H : ℝ) ≤ (1 : ℝ) / lam + (2 : ℝ) ∧ ∀ N ≥ N₀, (0 : ℕ) < N ∧ (0 : ℕ) < N / H ∧ N / (N / H) + (1 : ℕ) ≤ (2 : ℕ) * H ∧ (↑(N / H) : ℝ) ≤ lam * (↑N : ℝ) ∧ (2 : ℝ) ^ (N / (N / H) + (2 : ℕ)) ≤ ((2 : ℝ) ^ N) ^ lam
  t176 : ∀ (E : Set OAI.PlanarFalconer.Plane), IsCompact E → ∀ {s : NNReal}, (0 : NNReal) < s → (↑s : ENNReal) < dimH E → ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → E ⊆ Q.carrier → ∃ (c : ℝ), (0 : ℝ) < c ∧ ∃ (ζ : ℕ → MeasureTheory.ProbabilityMeasure OAI.PlanarFalconer.Plane), ∀ (K : ℕ), ((↑(ζ K) : MeasureTheory.Measure OAI.PlanarFalconer.Plane) : Set OAI.PlanarFalconer.Plane → ENNReal) Eᶜ = (0 : ENNReal) ∧ ∀ (p : List (Bool × Bool)), p.length ≤ K → ((↑(ζ K) : MeasureTheory.Measure OAI.PlanarFalconer.Plane) : Set OAI.PlanarFalconer.Plane → ENNReal) (Q.descendant p).carrier ≤ ENNReal.ofReal (c⁻¹ * (Q.descendant p).side ^ (↑s : ℝ))
  t177 : ∀ {lam : ℝ}, (0 : ℝ) < lam → ∃ (H : ℕ) (N₀ : ℕ), (0 : ℕ) < H ∧ ∀ N ≥ N₀, (0 : ℕ) < N ∧ (0 : ℕ) < N / H ∧ N / (N / H) + (1 : ℕ) ≤ (2 : ℕ) * H ∧ (↑(N / H) : ℝ) ≤ lam * (↑N : ℝ) ∧ (2 : ℝ) ^ (N / (N / H) + (2 : ℕ)) ≤ ((2 : ℝ) ^ N) ^ lam
  t178 : ∀ {α : Type 0} {β : Type 0} (A : Finset α) (B : Finset β) (G : α → β → Prop) [inst : DecidableRel G] (u : α → ℝ) (v : β → ℝ) (d : ℝ), (∀ a ∈ A, (↑(Finset.filter (G a) B).card : ℝ) ≤ d) → (∀ b ∈ B, (↑{a ∈ A | G a b}.card : ℝ) ≤ d) → (∑ a ∈ A, ∑ b ∈ B, if G a b then u a * v b else (0 : ℝ)) ≤ d / (2 : ℝ) * (∑ a ∈ A, u a ^ (2 : ℕ) + ∑ b ∈ B, v b ^ (2 : ℕ))
  t179 : ∀ {L : Finset OAI.PlanarFalconer.CellPath} (f : OAI.PlanarFalconer.CellPath → List ℕ) (a b : ℕ) {p : OAI.PlanarFalconer.CellPath}, p ∈ L → (OAI.PlanarFalconer.labeledChildren L f a b p).Nonempty
  t180 : ∀ (N k : ℕ), (0 : ℝ) < OAI.PlanarFalconer.leafBinEndpoint N k
  t181 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ {N : ℕ} {L T : Finset (List (Bool × Bool))}, L ⊆ OAI.PlanarFalconer.dyadicPaths N → T ⊆ OAI.PlanarFalconer.dyadicPaths N → Disjoint L T → Disjoint (OAI.PlanarFalconer.leafUnion Q L) (OAI.PlanarFalconer.leafUnion Q T)
  t182 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (L : Finset (List (Bool × Bool))), MeasurableSet (OAI.PlanarFalconer.leafUnion Q L)
  t183 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (L : Finset (List (Bool × Bool))), OAI.PlanarFalconer.leafUnion Q L ⊆ Q.carrier
  t184 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) {N : ℕ} {L : Finset (List (Bool × Bool))}, L ⊆ OAI.PlanarFalconer.dyadicPaths N → (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (OAI.PlanarFalconer.leafUnion Q L) = ∑ p ∈ L, (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (Q.descendant p).carrier
  t185 : ∀ (n : ℕ) (p : List (Bool × Bool)), p ∈ OAI.PlanarFalconer.dyadicPaths n ↔ p.length = n
  t186 : ∀ (n : ℕ) (p : List (Bool × Bool)), (p ∈ OAI.PlanarFalconer.dyadicPaths n) = (p.length = n)
  t187 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (L : Finset (List (Bool × Bool))) (f : List (Bool × Bool) → List ℕ) (T : List ℕ) (S : Set OAI.PlanarFalconer.Plane), (OAI.PlanarFalconer.normalizedClass Q μ L f T : Set OAI.PlanarFalconer.Plane → ENNReal) S = ((μ : Set OAI.PlanarFalconer.Plane → ENNReal) (OAI.PlanarFalconer.leafUnion Q (OAI.PlanarFalconer.classLeaves L f T)))⁻¹ * (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (S ∩ OAI.PlanarFalconer.leafUnion Q (OAI.PlanarFalconer.classLeaves L f T))
  t188 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure μ] (L : Finset (List (Bool × Bool))) (f : List (Bool × Bool) → List ℕ) (T : List ℕ), (OAI.PlanarFalconer.classMeasure Q μ L f T : Set OAI.PlanarFalconer.Plane → ENNReal) Set.univ ≠ (0 : ENNReal) → MeasureTheory.IsProbabilityMeasure (OAI.PlanarFalconer.normalizedClass Q μ L f T)
  t189 : ∀ (z x : OAI.PlanarFalconer.Plane) (i : Fin (2 : ℕ)), |z.ofLp i - x.ofLp i| ≤ Dist.dist z x
  t190 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (N B : ℕ), (Finset.image (OAI.PlanarFalconer.regularizationLabel Q μ N B) (OAI.PlanarFalconer.regularizationLeaves Q μ N)).card ≤ ((2 : ℕ) * N + (1 : ℕ)) ^ (N / B + (1 : ℕ)) * ((4 : ℕ) * N + (1 : ℕ))
  t191 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (N B : ℕ) {p q : OAI.PlanarFalconer.CellPath}, OAI.PlanarFalconer.regularizationLabel Q μ N B p = OAI.PlanarFalconer.regularizationLabel Q μ N B q → OAI.PlanarFalconer.leafMassBin N ((μ : Set OAI.PlanarFalconer.Plane → ENNReal) (Q.descendant p).carrier).toReal = OAI.PlanarFalconer.leafMassBin N ((μ : Set OAI.PlanarFalconer.Plane → ENNReal) (Q.descendant q).carrier).toReal
  t192 :     ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsProbabilityMeasure μ] (N : ℕ) {p : List (Bool × Bool)},
      p ∈ OAI.PlanarFalconer.retainedLeaves Q μ N ((2 : ENNReal) ^ ((4 : ℕ) * N))⁻¹ →
        have w := ((μ : Set OAI.PlanarFalconer.Plane → ENNReal) (Q.descendant p).carrier).toReal;
        OAI.PlanarFalconer.leafBinEndpoint N (OAI.PlanarFalconer.leafMassBin N w) ≤ w ∧ w < (2 : ℝ) * OAI.PlanarFalconer.leafBinEndpoint N (OAI.PlanarFalconer.leafMassBin N w)
  t193 : ∀ (v : ℝ) (Ψ : ℝ → ℝ) {B : ℝ}, (0 : ℝ) ≤ B → (∀ (t : ℝ), Ψ t ≤ B) → (∀ (t : ℝ), (4 : ℝ) < t → Ψ t = (0 : ℝ)) → MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)
  t194 : ∀ (v : ℝ) (Ψ : ℝ → ℝ) {B : ℝ}, (0 : ℝ) ≤ B → (∀ (t : ℝ), Ψ t ≤ B) → (∀ (t : ℝ), (4 : ℝ) < t → Ψ t = (0 : ℝ)) → (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ).real Set.univ ≤ (4 : ℝ) * B
  t195 : ∀ {p q : OAI.PlanarFalconer.CellPath} {a c : ℕ}, c ≤ a → List.take a p = List.take a q → List.take c p = List.take c q
end

section
namespace OMA.R_wp_falconer_s_conjecture_R2_H2_R2
def H1 : Prop := FalcCut0
def H2 : Prop := FalcCut0 → ∀ d : ℕ, 2 ≤ d → ∀ μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)), MeasureTheory.IsProbabilityMeasure μ → IsCompact μ.support → ∀ s C : ℝ, (d : ℝ) / 2 < s → 0 < C → (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 0 < t → μ (Metric.ball x t) ≤ ENNReal.ofReal (C * t ^ s)) → 0 < MeasureTheory.volume {r : ℝ | ∃ x ∈ μ.support, ∃ y ∈ μ.support, dist x y = r}
theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R2.H2 :=
  fun h1 h2 => h2 h1
end OMA.R_wp_falconer_s_conjecture_R2_H2_R2
end
