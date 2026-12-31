import OMAReductions.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Finset Filter
open scoped Classical ComplexConjugate Topology
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
set_option maxHeartbeats 1600000 in
lemma good_bound_exists : ∃ F : ℝ → ℝ → (ℝ → ℕ → ℕ → ℝ) → Prop,
  ∀ (W L:ℝ) (limit:(ℝ → ℕ → ℕ → ℝ)),
  let residueAvg (U:Finset ℕ) (B:ℕ) (f:(↥U→Fin B)→ℝ) :=
    ∑ x, (∏ p : U, if (x p).val < p.val then (p.val:ℝ)⁻¹ else 0) * f x
  let SignedStep := Bool × ℕ × ℕ
  ∀ (flip : (∀ (a : SignedStep), SignedStep)), @flip = (fun (a : SignedStep) => ⟨!a.1, a.2.1, a.2.2⟩) →
  ∀ (displacement : (∀ (h : ℕ) (a : SignedStep), ℤ)), @displacement = (fun (h : ℕ) (a : SignedStep) => (if a.1 then 1 else -1) * (h : ℤ) * a.2.2 * a.2.1) →
  ∀ (wordDisplacement : (∀ (h : ℕ) (w : List SignedStep), ℤ)), @wordDisplacement = (fun (h : ℕ) (w : List SignedStep) => (w.map (displacement h)).sum) →
  ∀ (reverseWord : (∀ (w : List SignedStep), List SignedStep)), @reverseWord = (fun (w : List SignedStep) => w.reverse.map flip) →
  ∀ (OrientedInfix : (∀ (u w : List SignedStep), Prop)), @OrientedInfix = (fun (u w : List SignedStep) => u <:+: w ∨ u <:+: reverseWord w) →
  ∀ (MinimalWord : (∀ (P : List SignedStep → Prop) (w : List SignedStep), Prop)), @MinimalWord = (fun (P : List SignedStep → Prop) (w : List SignedStep) => P w ∧ ∀ u, OrientedInfix u w → u.length < w.length → ¬P u) →
  ∀ (TuplePrimeAt : (∀ (w : List SignedStep) (p i : ℕ), Prop)), @TuplePrimeAt = (fun (w : List SignedStep) (p i : ℕ) => p.Prime ∧ ∃ a, w[i]? = some a ∧ p ∣ a.2.1) →
  ∀ (TuplePrimeIntervals : (∀ (w : List SignedStep), Prop)), @TuplePrimeIntervals = (fun (w : List SignedStep) => ∀ p i j k, i ≤ j → j ≤ k → k < w.length →
      TuplePrimeAt w p i → TuplePrimeAt w p k → TuplePrimeAt w p j) →
  ∀ (ForwardProhibited : (∀ (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep), Prop)), @ForwardProhibited = (fun (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep) => 3 ≤ w.length ∧ w.length ≤ s ∧
    (∀ a ∈ w, supply a.2.1 a.2.2) ∧
    w.IsChain (fun a b => a.2.1 ≠ b.2.1) ∧ TuplePrimeIntervals w ∧
    ∃ p, TuplePrimeAt w p 0 ∧ ¬TuplePrimeAt w p (w.length - 1) ∧
      ∃ a, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ wordDisplacement h (w.drop a)) →
  let StepAlphabet (pairs : Finset (ℕ × ℕ)) := Bool × pairs
  ∀ (decodeStep : (∀ {pairs : Finset (ℕ × ℕ)} (a : StepAlphabet pairs), SignedStep)), @decodeStep = (fun {pairs : Finset (ℕ × ℕ)} (a : StepAlphabet pairs) => ⟨a.1, a.2.val.1, a.2.val.2⟩) →
  let BoundedStepWords (pairs : Finset (ℕ × ℕ)) (s : ℕ) :=
    (m : Fin (s + 1)) × (Fin m.val → StepAlphabet pairs)
  ∀ (decodeStepWord : (∀ {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : BoundedStepWords pairs s), List SignedStep)), @decodeStepWord = (fun {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : BoundedStepWords pairs s) => List.ofFn (fun i => decodeStep (c.2 i))) →
  let ProhibitedCatalog (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :=
    {c : BoundedStepWords pairs s //
      MinimalWord (ForwardProhibited h s (fun d q => (d, q) ∈ pairs)) (decodeStepWord c)}
  ∀ (AttachedResiduePositiveWord : (∀ {ι : Type} (p : ι → ℕ) (h : ℕ)
      (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B), Prop)), @AttachedResiduePositiveWord = (fun {ι : Type} (p : ι → ℕ) (h : ℕ)
      (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B) => ∀ (k : Fin w.length) (i : ι),
      p i ∈ ((w.get k).2.2 * (w.get k).2.1).primeFactors →
        ((x i).val : ZMod (p i)) =
          -((attachment + wordDisplacement h (w.take k.val) : ℤ) : ZMod (p i))) →
  ∀ (witnessAvoidance : (∀ {ι W A:Type} [Fintype W] (I : W → (ι → A) → Bool) (x : ι → A), ℝ)), @witnessAvoidance = (fun {ι W A:Type} [Fintype W] (I : W → (ι → A) → Bool) (x : ι → A) => ∏ w : W, (1 - if I w x then 1 else 0)) →
  have attachedCatalogAvoidance (h:ℕ) (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ)) (s B D : ℕ) (main : List SignedStep)
      (x : ↥(dP ∪ dQ) → Fin B) : ℝ :=
    witnessAvoidance
      (fun a : Fin (D + 1) × ProhibitedCatalog dpairs h s => fun z => @decide
        (AttachedResiduePositiveWord (fun p : ↥(dP ∪ dQ) => p.val) h
          (decodeStepWord a.2.val) (wordDisplacement h (main.take (min a.1.val main.length))) B z) (Classical.propDecidable _)) x
  ∀ (MainPaddingTests : (∀ {ι : Type} (p : ι → ℕ) (h B : ℕ)
      (main : List SignedStep) (x : ι → Fin B), Prop)), @MainPaddingTests = (fun {ι : Type} (p : ι → ℕ) (h B : ℕ)
      (main : List SignedStep) (x : ι → Fin B) => ∀ (k : Fin main.length) (i : ι), p i ∈ (main.get k).2.2.primeFactors →
      ((x i).val : ZMod (p i)) = -((wordDisplacement h (main.take k.val) : ℤ) : ZMod (p i))) →
  ∀ (primeHarmonicMass : (∀ (P : Finset ℕ), ℝ)), @primeHarmonicMass = (fun (P : Finset ℕ) => ∑ p : P, (p.val : ℝ)⁻¹) →
  let ColumnPrimeAssignment (J R : ℕ) (P : Fin J → Finset ℕ) :=
    (j : Fin J) → Fin R → P j
  ∀ (columnTuple : (∀ {J R : ℕ} {P : Fin J → Finset ℕ}
      (w : ColumnPrimeAssignment J R P) (i : Fin R), ℕ)), @columnTuple = (fun {J R : ℕ} {P : Fin J → Finset ℕ}
      (w : ColumnPrimeAssignment J R P) (i : Fin R) => ∏ j, (w j i).val) →
  ∀ (columnTupleWord : (∀ {J R : ℕ} {P : Fin J → Finset ℕ}
      (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ), List SignedStep)), @columnTupleWord = (fun {J R : ℕ} {P : Fin J → Finset ℕ}
      (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ) => List.ofFn (fun i => ⟨forward i, columnTuple w i, padding i⟩)) →
  let labelOccurrences {ι τ:Type} [Fintype τ] [DecidableEq ι] (label : τ → ι) (i : ι) : Finset τ :=
    univ.filter (fun t => label t = i)
  let singletonLabels {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) : Finset ι :=
    univ.filter (fun i => (labelOccurrences label i).card = 1)
  ∀ (singletonSlots : (∀ {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι), Finset τ)), @singletonSlots = (fun {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) => univ.filter (fun t => label t ∈ singletonLabels label)) →
  ∀ (nonsingletonLabels : (∀ {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι), Finset ι)), @nonsingletonLabels = (fun {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) => univ.filter (fun i => 2 ≤ (labelOccurrences label i).card)) →
  ∀ (nonsingletonSlots : (∀ {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι), Finset τ)), @nonsingletonSlots = (fun {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) => univ.filter (fun t => label t ∈ nonsingletonLabels label)) →
  ∀ (perfectRows : (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {R J : ℕ}
      (label : Fin R × Fin J → ι) (U : Finset (Fin R × Fin J)), Finset (Fin R))), @perfectRows = (fun {ι : Type} [Fintype ι] [DecidableEq ι] {R J : ℕ}
      (label : Fin R × Fin J → ι) (U : Finset (Fin R × Fin J)) => ((singletonSlots label ∪ U).image Prod.fst)ᶜ) →
  let EqualLabelPairs {ι α:Type} (label : ι → α) :=
    {p : α × ι × ι // label p.2.1 = p.1 ∧ label p.2.2 = p.1}
  have labelPairVectors {ι α:Type} [Fintype α] [DecidableEq α] (label : ι → α) (offset : ι → α → ℝ)
      (p : EqualLabelPairs label) : Fin 2 → (α → ℝ) :=
    ![offset p.val.2.1 - offset p.val.2.2, Pi.basisFun ℝ α p.val.1]
  ∀ (pairFamily : (∀ {κ V:Type} (v : κ → Fin 2 → V) (S : Finset κ), S × Fin 2 → V)), @pairFamily = (fun {κ V:Type} (v : κ → Fin 2 → V) (S : Finset κ) => fun z => v z.1 z.2) →
  have formalDeparture {α:Type} [Fintype α] [DecidableEq α] (label : ℕ → α) (coefficient : ℕ → ℝ) (n : ℕ) : α → ℝ :=
    ∑ i ∈ range n, coefficient i • Pi.basisFun ℝ α (label i)
  ∀ (columnNatLabel : (∀ {α:Type} {n:ℕ} (label : Fin n → α) (hn : 0 < n) (t : ℕ), α)), @columnNatLabel = (fun {α:Type} {n:ℕ} (label : Fin n → α) (hn : 0 < n) (t : ℕ) => if ht : t < n then label ⟨t, ht⟩ else label ⟨0, hn⟩) →
  let ColumnWordPattern (α:Type) := ℕ × (ℕ → α) × (ℕ → Bool) × (ℕ → ℕ) × (ℕ → ℕ)
  let coefficient {α:Type} (w : ColumnWordPattern α) (h j : ℕ) : ℤ :=
    (if w.2.2.1 j then 1 else -1) * (h : ℤ) * w.2.2.2.1 j * w.2.2.2.2 j
  let cyclicIndex (R : ℕ) (hR : 0 < R) (t : ℕ) : Fin R :=
    ⟨t % R, Nat.mod_lt _ hR⟩
  let tupleColumnPattern {J R : ℕ} {P : Fin J → Finset ℕ}
      (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
      (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) : ColumnWordPattern (P j) :=
    ⟨R, fun t => w j (cyclicIndex R hR t), fun t => forward (cyclicIndex R hR t),
      fun t => padding (cyclicIndex R hR t), fun t => ∏ l ∈ univ.erase j, (w l (cyclicIndex R hR t)).val⟩
  have ColumnLowRank {α : Type} [Fintype α] [DecidableEq α]
      (w : ColumnWordPattern α) (hn : 0 < w.1) (h : ℕ)
      (perfect : Finset (Fin w.1)) (cut : Fin w.1) (r : ℕ) : Prop :=
    ∀ S : Finset (EqualLabelPairs (fun i : perfect.erase cut => w.2.1 i.val.val)), S.card = r →
      ¬LinearIndependent ℝ (pairFamily (labelPairVectors
        (fun i : perfect.erase cut => w.2.1 i.val.val)
        (fun i => formalDeparture (columnNatLabel (fun i : Fin w.1 => w.2.1 i.val) hn)
          (fun t => (coefficient w h t : ℝ)) i.val.val)) S)
  ∀ (LitConsistent : (∀ {ι τ A:Type} (L : Finset τ) (label : τ → ι) (target : τ → A), Prop)), @LitConsistent = (fun {ι τ A:Type} (L : Finset τ) (label : τ → ι) (target : τ → A) => ∀ t ∈ L, ∀ u ∈ L, label t = label u → target t = target u) →
  ∀ (designatedReciprocal : (∀ {ι τ:Type} [DecidableEq ι] (p : ι → ℕ) (S : Finset ι)
      (L U : Finset τ) (label : τ → ι), ℝ)), @designatedReciprocal = (fun {ι τ:Type} [DecidableEq ι] (p : ι → ℕ) (S : Finset ι)
      (L U : Finset τ) (label : τ → ι) => (∏ t ∈ U, (p (label t) : ℝ)⁻¹) *
      (∏ i ∈ L.image label, (p i : ℝ)⁻¹) * (∏ i ∈ S, (p i : ℝ)⁻¹)) →
  ∀ (forceCoordinates : (∀ {ι A:Type} [DecidableEq ι] (S : Finset ι) (a x : ι → A), ι → A)), @forceCoordinates = (fun {ι A:Type} [DecidableEq ι] (S : Finset ι) (a x : ι → A) => S.piecewise a x) →
  ∀ (joinCoordinates : (∀ {ι A:Type} [DecidableEq ι] (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A), ι → A)), @joinCoordinates = (fun {ι A:Type} [DecidableEq ι] (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A) => fun i => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩) →
  ∀ (mixedDifference : (∀ {ι A:Type} [Fintype ι] [DecidableEq ι] (a : ι → A) (F : (ι → A) → ℝ) (x : ι → A), ℝ)), @mixedDifference = (fun {ι A:Type} [Fintype ι] [DecidableEq ι] (a : ι → A) (F : (ι → A) → ℝ) (x : ι → A) => ∑ S : Finset ι, (-1 : ℝ) ^ Sᶜ.card * F (forceCoordinates S a x)) →
  ∀ (selectedMixedDifference : (∀ {ι A:Type} [DecidableEq ι] (S : Finset ι) (a : ι → A)
      (F : (ι → A) → ℝ) (x : ι → A), ℝ)), @selectedMixedDifference = (fun {ι A:Type} [DecidableEq ι] (S : Finset ι) (a : ι → A)
      (F : (ι → A) → ℝ) (x : ι → A) => mixedDifference (fun i : S => a i)
      (fun z : S → A => F (joinCoordinates S z (fun i : {i // i ∉ S} => x i)))
      (fun i : S => x i)) →
  ∀ (litForcedTarget : (∀ {ι τ A:Type} [DecidableEq ι] (L : Finset τ) (label : τ → ι) (target : τ → A)
      (base : ι → A) (i : ι), A)), @litForcedTarget = (fun {ι τ A:Type} [DecidableEq ι] (L : Finset τ) (label : τ → ι) (target : τ → A)
      (base : ι → A) (i : ι) => by
    classical
    exact if hi : ∃ t ∈ L, label t = i then target (Classical.choose hi) else base i) →
  let singleton_occurrence_exists {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (i : singletonLabels label) :
      ∃ t, label t = i.val := by
    have hc := (mem_filter.mp i.property).2
    have hn : (labelOccurrences label i.val).Nonempty := card_pos.mp (by omega)
    obtain ⟨t, ht⟩ := hn
    exact ⟨t, (mem_filter.mp ht).2⟩
  ∀ (singletonRepresentative : (∀ {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (i : singletonLabels label), τ)), @singletonRepresentative = (fun {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (i : singletonLabels label) => Classical.choose (singleton_occurrence_exists label i)) →
  ∀ (singletonTarget : (∀ {ι τ:Type} {A:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (target : τ → A) (base : ι → A), ι → A)), @singletonTarget = (fun {ι τ:Type} {A:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (target : τ → A) (base : ι → A) => fun i => if hi : i ∈ singletonLabels label
      then target (singletonRepresentative label ⟨i, hi⟩) else base i) →
  ∀ (forcedResidue : (∀ (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (offset : ℤ), Fin B)), @forcedResidue = (fun (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (offset : ℤ) => letI : NeZero p := ⟨hp.ne'⟩
    ⟨(- (offset : ZMod p)).val, (ZMod.val_lt _).trans_le hpB⟩) →
  have tupleForcedTarget (h J : ℕ) {R B : ℕ}
      (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
      (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
      (word : List SignedStep) (label : Fin R × Fin J → ↥(dP ∪ dQ))
      (t : Fin R × Fin J) : Fin B :=
    forcedResidue B (label t).val (by rcases mem_union.mp (label t).property with hp | hp; exact (hprimeP _ hp).pos; exact (hprimeQ _ hp).pos) (hB _ (label t).property)
      (wordDisplacement h (word.take t.1.val))
  have prohibitedWordDifference (h J : ℕ) {R B : ℕ}
      (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
      (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
      (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(dP ∪ dQ))
      (base : ↥(dP ∪ dQ) → Fin B) (U : Finset (Fin R × Fin J))
      (x : ↥(dP ∪ dQ) → Fin B) : ℝ :=
    selectedMixedDifference (singletonLabels label)
      (singletonTarget label (tupleForcedTarget h J dP dQ dpairs hprimeP hprimeQ hB word label) base)
      (fun y => attachedCatalogAvoidance h dP dQ dpairs s B D word
        (forceCoordinates ((nonsingletonSlots label \ U).image label)
          (litForcedTarget (nonsingletonSlots label \ U) label
            (tupleForcedTarget h J dP dQ dpairs hprimeP hprimeQ hB word label) base) y)) x
  have prohibitedDesignatedTerm (h J : ℕ) {R B : ℕ}
      (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
      (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
      (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(dP ∪ dQ))
      (base : ↥(dP ∪ dQ) → Fin B)
      (weight : (↥(dP ∪ dQ) → Fin B) → ℝ) (U : Finset (Fin R × Fin J)) : ℝ :=
    @ite ℝ (LitConsistent (nonsingletonSlots label \ U) label (tupleForcedTarget h J dP dQ dpairs hprimeP hprimeQ hB word label)) (Classical.propDecidable _) (
      designatedReciprocal (fun p : ↥(dP ∪ dQ) => p.val)
        (singletonLabels label) (nonsingletonSlots label \ U) U label *
          residueAvg (dP ∪ dQ) B
            (fun x => weight x * |prohibitedWordDifference h J dP dQ dpairs hprimeP hprimeQ hB s D word label base U x|)
    ) 0
  ∀ (paddingDensity : (∀ (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ℕ → Prop) (g : ℤ → ℝ) (n : ℤ), ℝ)), @paddingDensity = (fun (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ℕ → Prop) (g : ℤ → ℝ) (n : ℤ) => by
    classical
    exact (∑ q ∈ Q, if eligible q ∧ (q : ℤ) ∣ n then u q else 0) / (g n) ^ 2) →
  ∀ (integerEdgeKeep : (∀ (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (n : ℤ), Prop)), @integerEdgeKeep = (fun (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (n : ℤ) => paddingDensity Q u eligible g n ≤ K / L ∧ extra n) →
  ∀ (retainedPaddingAtom : (∀ (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
      (extra : ℤ → Prop) (n : ℤ) (q : ℕ), ℝ)), @retainedPaddingAtom = (fun (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
      (extra : ℤ → Prop) (n : ℤ) (q : ℕ) => by
    classical
    exact if eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n
      then L * u q / (g n) ^ 2 else 0) →
  ∀ (paddingWordWeight : (∀ (Q : Finset ℕ) (weight : ℕ → ℤ → ℕ → ℝ)
      (next : ℕ → ℤ → ℕ → ℤ) {m:ℕ}, ℕ → ℤ → (Fin m → Q) → ℝ)), @paddingWordWeight = (fun (Q : Finset ℕ) (weight : ℕ → ℤ → ℕ → ℝ)
      (next : ℕ → ℤ → ℕ → ℤ) {m:ℕ} => Nat.rec (motive := fun r => ℕ → ℤ → (Fin r → Q) → ℝ) (fun _ _ _ => 1)
      (fun _ prev i n q => weight i n (q 0).val * prev (i+1) (next i n (q 0).val) (Fin.tail q)) m) →
  ∀ (retainedColumnPaddingWeight : (∀ {J k : ℕ} {P : Fin J → Finset ℕ}
      (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
      (g : ℤ → ℝ) (L K : ℝ)
      (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
      (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
      (n : ℤ) (w : ColumnPrimeAssignment J (2 * k) P) (q : Fin (2 * k) → Q), ℝ)), @retainedColumnPaddingWeight = (fun {J k : ℕ} {P : Fin J → Finset ℕ}
      (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
      (g : ℤ → ℝ) (L K : ℝ)
      (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
      (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
      (n : ℤ) (w : ColumnPrimeAssignment J (2 * k) P) (q : Fin (2 * k) → Q) => paddingWordWeight Q
      (fun i n q => retainedPaddingAtom Q u (eligible w i) g L K (extra w i) n q)
      (next w) 0 n q) →
  ∀ (columnSingletonCount : (∀ {J R : ℕ} {P : Fin J → Finset ℕ}
      (w : ColumnPrimeAssignment J R P), ℕ)), @columnSingletonCount = (fun {J R : ℕ} {P : Fin J → Finset ℕ}
      (w : ColumnPrimeAssignment J R P) => ∑ j, (singletonLabels (w j)).card) →
  F W L limit = (fun (W L:ℝ) (limit:(ℝ → ℕ → ℕ → ℝ)) =>
    ∀ (h J M B s D k S : ℕ)
        (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
        (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime)
        (hdis : Disjoint dP dQ) (hexc : ∀ p ∈ dP, ¬p ∣ h)
        (hts : ∀ dq ∈ dpairs, Squarefree dq.1) (hps : ∀ dq ∈ dpairs, Squarefree dq.2)
        (htc : ∀ dq ∈ dpairs, dq.1.primeFactors.card = J)
        (hpc : ∀ dq ∈ dpairs, dq.2.primeFactors.card ≤ M)
        (htp : ∀ dq ∈ dpairs, dq.1.primeFactors ⊆ dP)
        (hpp : ∀ dq ∈ dpairs, dq.2.primeFactors ⊆ dQ) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
        (P : Fin J → Finset ℕ) (Q : Finset ℕ)
        (F : Finset (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)))
        (hR : 0 < 2 * k) (forward : Fin (2 * k) → Bool)
        (label : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) →
          Fin (2 * k) × Fin J → ↥(dP ∪ dQ))
        (base : ↥(dP ∪ dQ) → Fin B)
        (weight : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) →
          (↥(dP ∪ dQ) → Fin B) → ℝ)
        (cut : Fin (2 * k))
        (u : ℕ → ℝ) (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
        (g : ℤ → ℝ) (K : ℝ)
        (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
        (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
        (origin : (↥(dP ∪ dQ) → Fin B) → ℤ),
        1 ≤ J → L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L → (S : ℝ) ≤ L ^ (1 / 4 : ℝ) →
        (∀ j, ∀ p ∈ P j, p.Prime) →
        (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
        (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ dpairs) →
        2 * k ≤ D → (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
        (∀ a ∈ F, ∀ y z, (∀ i, i ∉ univ.image (label a) → y i = z i) → weight a y = weight a z) →
        (∀ a ∈ F, ∀ x, weight a x ≠ 0 → MainPaddingTests Subtype.val h B
          (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
        0 < h → 0 < s → L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ) →
        (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take cut.val).IsChain
          (fun a b => a.2.1 ≠ b.2.1)) →
        (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop cut.val).IsChain
          (fun a b => a.2.1 ≠ b.2.1)) →
        0 ≤ K → (∀ q, 0 ≤ u q) → (∀ j, primeHarmonicMass (P j) ≤ 2 * W) →
        (∀ a ∈ F, columnSingletonCount a.1 ≤ S) →
        (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
        (∀ a ∈ F, ∀ x, weight a x ≤
          retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2) →
        Real.exp (108 * L) *
          (∑ a ∈ F, ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
            (fun U => U.card ≤ ⌊L ^ (1 / 50 : ℝ)⌋₊ ∧ ∀ j, ColumnLowRank
              (tupleColumnPattern a.1 hR forward (fun i => (a.2 i).val) j)
              hR h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊),
            prohibitedDesignatedTerm h J dP dQ dpairs hprimeP hprimeQ hB s D
              (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) base (weight a) U) ≤ limit K J k) W L limit := by
  refine ⟨?_,?_⟩
  · exact (by
      let residueAvg (U:Finset ℕ) (B:ℕ) (f:(↥U→Fin B)→ℝ) :=
        ∑ x, (∏ p : U, if (x p).val < p.val then (p.val:ℝ)⁻¹ else 0) * f x
      let SignedStep := Bool × ℕ × ℕ
      have flip : (∀ (a : SignedStep), SignedStep) := (fun (a : SignedStep) => ⟨!a.1, a.2.1, a.2.2⟩)
      have displacement : (∀ (h : ℕ) (a : SignedStep), ℤ) := (fun (h : ℕ) (a : SignedStep) => (if a.1 then 1 else -1) * (h : ℤ) * a.2.2 * a.2.1)
      have wordDisplacement : (∀ (h : ℕ) (w : List SignedStep), ℤ) := (fun (h : ℕ) (w : List SignedStep) => (w.map (displacement h)).sum)
      have reverseWord : (∀ (w : List SignedStep), List SignedStep) := (fun (w : List SignedStep) => w.reverse.map flip)
      have OrientedInfix : (∀ (u w : List SignedStep), Prop) := (fun (u w : List SignedStep) => u <:+: w ∨ u <:+: reverseWord w)
      have MinimalWord : (∀ (P : List SignedStep → Prop) (w : List SignedStep), Prop) := (fun (P : List SignedStep → Prop) (w : List SignedStep) => P w ∧ ∀ u, OrientedInfix u w → u.length < w.length → ¬P u)
      have TuplePrimeAt : (∀ (w : List SignedStep) (p i : ℕ), Prop) := (fun (w : List SignedStep) (p i : ℕ) => p.Prime ∧ ∃ a, w[i]? = some a ∧ p ∣ a.2.1)
      have TuplePrimeIntervals : (∀ (w : List SignedStep), Prop) := (fun (w : List SignedStep) => ∀ p i j k, i ≤ j → j ≤ k → k < w.length →
          TuplePrimeAt w p i → TuplePrimeAt w p k → TuplePrimeAt w p j)
      have ForwardProhibited : (∀ (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep), Prop) := (fun (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep) => 3 ≤ w.length ∧ w.length ≤ s ∧
        (∀ a ∈ w, supply a.2.1 a.2.2) ∧
        w.IsChain (fun a b => a.2.1 ≠ b.2.1) ∧ TuplePrimeIntervals w ∧
        ∃ p, TuplePrimeAt w p 0 ∧ ¬TuplePrimeAt w p (w.length - 1) ∧
          ∃ a, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ wordDisplacement h (w.drop a))
      let StepAlphabet (pairs : Finset (ℕ × ℕ)) := Bool × pairs
      have decodeStep : (∀ {pairs : Finset (ℕ × ℕ)} (a : StepAlphabet pairs), SignedStep) := (fun {pairs : Finset (ℕ × ℕ)} (a : StepAlphabet pairs) => ⟨a.1, a.2.val.1, a.2.val.2⟩)
      let BoundedStepWords (pairs : Finset (ℕ × ℕ)) (s : ℕ) :=
        (m : Fin (s + 1)) × (Fin m.val → StepAlphabet pairs)
      have decodeStepWord : (∀ {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : BoundedStepWords pairs s), List SignedStep) := (fun {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : BoundedStepWords pairs s) => List.ofFn (fun i => decodeStep (c.2 i)))
      let ProhibitedCatalog (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :=
        {c : BoundedStepWords pairs s //
          MinimalWord (ForwardProhibited h s (fun d q => (d, q) ∈ pairs)) (decodeStepWord c)}
      have AttachedResiduePositiveWord : (∀ {ι : Type} (p : ι → ℕ) (h : ℕ)
          (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B), Prop) := (fun {ι : Type} (p : ι → ℕ) (h : ℕ)
          (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B) => ∀ (k : Fin w.length) (i : ι),
          p i ∈ ((w.get k).2.2 * (w.get k).2.1).primeFactors →
            ((x i).val : ZMod (p i)) =
              -((attachment + wordDisplacement h (w.take k.val) : ℤ) : ZMod (p i)))
      have witnessAvoidance : (∀ {ι W A:Type} [Fintype W] (I : W → (ι → A) → Bool) (x : ι → A), ℝ) := (fun {ι W A:Type} [Fintype W] (I : W → (ι → A) → Bool) (x : ι → A) => ∏ w : W, (1 - if I w x then 1 else 0))
      have attachedCatalogAvoidance (h:ℕ) (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ)) (s B D : ℕ) (main : List SignedStep)
          (x : ↥(dP ∪ dQ) → Fin B) : ℝ :=
        witnessAvoidance
          (fun a : Fin (D + 1) × ProhibitedCatalog dpairs h s => fun z => @decide
            (AttachedResiduePositiveWord (fun p : ↥(dP ∪ dQ) => p.val) h
              (decodeStepWord a.2.val) (wordDisplacement h (main.take (min a.1.val main.length))) B z) (Classical.propDecidable _)) x
      have MainPaddingTests : (∀ {ι : Type} (p : ι → ℕ) (h B : ℕ)
          (main : List SignedStep) (x : ι → Fin B), Prop) := (fun {ι : Type} (p : ι → ℕ) (h B : ℕ)
          (main : List SignedStep) (x : ι → Fin B) => ∀ (k : Fin main.length) (i : ι), p i ∈ (main.get k).2.2.primeFactors →
          ((x i).val : ZMod (p i)) = -((wordDisplacement h (main.take k.val) : ℤ) : ZMod (p i)))
      have primeHarmonicMass : (∀ (P : Finset ℕ), ℝ) := (fun (P : Finset ℕ) => ∑ p : P, (p.val : ℝ)⁻¹)
      let ColumnPrimeAssignment (J R : ℕ) (P : Fin J → Finset ℕ) :=
        (j : Fin J) → Fin R → P j
      have columnTuple : (∀ {J R : ℕ} {P : Fin J → Finset ℕ}
          (w : ColumnPrimeAssignment J R P) (i : Fin R), ℕ) := (fun {J R : ℕ} {P : Fin J → Finset ℕ}
          (w : ColumnPrimeAssignment J R P) (i : Fin R) => ∏ j, (w j i).val)
      have columnTupleWord : (∀ {J R : ℕ} {P : Fin J → Finset ℕ}
          (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ), List SignedStep) := (fun {J R : ℕ} {P : Fin J → Finset ℕ}
          (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ) => List.ofFn (fun i => ⟨forward i, columnTuple w i, padding i⟩))
      let labelOccurrences {ι τ:Type} [Fintype τ] [DecidableEq ι] (label : τ → ι) (i : ι) : Finset τ :=
        univ.filter (fun t => label t = i)
      let singletonLabels {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) : Finset ι :=
        univ.filter (fun i => (labelOccurrences label i).card = 1)
      have singletonSlots : (∀ {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι), Finset τ) := (fun {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) => univ.filter (fun t => label t ∈ singletonLabels label))
      have nonsingletonLabels : (∀ {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι), Finset ι) := (fun {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) => univ.filter (fun i => 2 ≤ (labelOccurrences label i).card))
      have nonsingletonSlots : (∀ {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι), Finset τ) := (fun {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) => univ.filter (fun t => label t ∈ nonsingletonLabels label))
      have perfectRows : (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {R J : ℕ}
          (label : Fin R × Fin J → ι) (U : Finset (Fin R × Fin J)), Finset (Fin R)) := (fun {ι : Type} [Fintype ι] [DecidableEq ι] {R J : ℕ}
          (label : Fin R × Fin J → ι) (U : Finset (Fin R × Fin J)) => ((singletonSlots label ∪ U).image Prod.fst)ᶜ)
      let EqualLabelPairs {ι α:Type} (label : ι → α) :=
        {p : α × ι × ι // label p.2.1 = p.1 ∧ label p.2.2 = p.1}
      have labelPairVectors {ι α:Type} [Fintype α] [DecidableEq α] (label : ι → α) (offset : ι → α → ℝ)
          (p : EqualLabelPairs label) : Fin 2 → (α → ℝ) :=
        ![offset p.val.2.1 - offset p.val.2.2, Pi.basisFun ℝ α p.val.1]
      have pairFamily : (∀ {κ V:Type} (v : κ → Fin 2 → V) (S : Finset κ), S × Fin 2 → V) := (fun {κ V:Type} (v : κ → Fin 2 → V) (S : Finset κ) => fun z => v z.1 z.2)
      have formalDeparture {α:Type} [Fintype α] [DecidableEq α] (label : ℕ → α) (coefficient : ℕ → ℝ) (n : ℕ) : α → ℝ :=
        ∑ i ∈ range n, coefficient i • Pi.basisFun ℝ α (label i)
      have columnNatLabel : (∀ {α:Type} {n:ℕ} (label : Fin n → α) (hn : 0 < n) (t : ℕ), α) := (fun {α:Type} {n:ℕ} (label : Fin n → α) (hn : 0 < n) (t : ℕ) => if ht : t < n then label ⟨t, ht⟩ else label ⟨0, hn⟩)
      let ColumnWordPattern (α:Type) := ℕ × (ℕ → α) × (ℕ → Bool) × (ℕ → ℕ) × (ℕ → ℕ)
      let coefficient {α:Type} (w : ColumnWordPattern α) (h j : ℕ) : ℤ :=
        (if w.2.2.1 j then 1 else -1) * (h : ℤ) * w.2.2.2.1 j * w.2.2.2.2 j
      let cyclicIndex (R : ℕ) (hR : 0 < R) (t : ℕ) : Fin R :=
        ⟨t % R, Nat.mod_lt _ hR⟩
      let tupleColumnPattern {J R : ℕ} {P : Fin J → Finset ℕ}
          (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
          (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) : ColumnWordPattern (P j) :=
        ⟨R, fun t => w j (cyclicIndex R hR t), fun t => forward (cyclicIndex R hR t),
          fun t => padding (cyclicIndex R hR t), fun t => ∏ l ∈ univ.erase j, (w l (cyclicIndex R hR t)).val⟩
      have ColumnLowRank {α : Type} [Fintype α] [DecidableEq α]
          (w : ColumnWordPattern α) (hn : 0 < w.1) (h : ℕ)
          (perfect : Finset (Fin w.1)) (cut : Fin w.1) (r : ℕ) : Prop :=
        ∀ S : Finset (EqualLabelPairs (fun i : perfect.erase cut => w.2.1 i.val.val)), S.card = r →
          ¬LinearIndependent ℝ (pairFamily (labelPairVectors
            (fun i : perfect.erase cut => w.2.1 i.val.val)
            (fun i => formalDeparture (columnNatLabel (fun i : Fin w.1 => w.2.1 i.val) hn)
              (fun t => (coefficient w h t : ℝ)) i.val.val)) S)
      have LitConsistent : (∀ {ι τ A:Type} (L : Finset τ) (label : τ → ι) (target : τ → A), Prop) := (fun {ι τ A:Type} (L : Finset τ) (label : τ → ι) (target : τ → A) => ∀ t ∈ L, ∀ u ∈ L, label t = label u → target t = target u)
      have designatedReciprocal : (∀ {ι τ:Type} [DecidableEq ι] (p : ι → ℕ) (S : Finset ι)
          (L U : Finset τ) (label : τ → ι), ℝ) := (fun {ι τ:Type} [DecidableEq ι] (p : ι → ℕ) (S : Finset ι)
          (L U : Finset τ) (label : τ → ι) => (∏ t ∈ U, (p (label t) : ℝ)⁻¹) *
          (∏ i ∈ L.image label, (p i : ℝ)⁻¹) * (∏ i ∈ S, (p i : ℝ)⁻¹))
      have forceCoordinates : (∀ {ι A:Type} [DecidableEq ι] (S : Finset ι) (a x : ι → A), ι → A) := (fun {ι A:Type} [DecidableEq ι] (S : Finset ι) (a x : ι → A) => S.piecewise a x)
      have joinCoordinates : (∀ {ι A:Type} [DecidableEq ι] (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A), ι → A) := (fun {ι A:Type} [DecidableEq ι] (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A) => fun i => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩)
      have mixedDifference : (∀ {ι A:Type} [Fintype ι] [DecidableEq ι] (a : ι → A) (F : (ι → A) → ℝ) (x : ι → A), ℝ) := (fun {ι A:Type} [Fintype ι] [DecidableEq ι] (a : ι → A) (F : (ι → A) → ℝ) (x : ι → A) => ∑ S : Finset ι, (-1 : ℝ) ^ Sᶜ.card * F (forceCoordinates S a x))
      have selectedMixedDifference : (∀ {ι A:Type} [DecidableEq ι] (S : Finset ι) (a : ι → A)
          (F : (ι → A) → ℝ) (x : ι → A), ℝ) := (fun {ι A:Type} [DecidableEq ι] (S : Finset ι) (a : ι → A)
          (F : (ι → A) → ℝ) (x : ι → A) => mixedDifference (fun i : S => a i)
          (fun z : S → A => F (joinCoordinates S z (fun i : {i // i ∉ S} => x i)))
          (fun i : S => x i))
      have litForcedTarget : (∀ {ι τ A:Type} [DecidableEq ι] (L : Finset τ) (label : τ → ι) (target : τ → A)
          (base : ι → A) (i : ι), A) := (fun {ι τ A:Type} [DecidableEq ι] (L : Finset τ) (label : τ → ι) (target : τ → A)
          (base : ι → A) (i : ι) => by
        classical
        exact if hi : ∃ t ∈ L, label t = i then target (Classical.choose hi) else base i)
      let singleton_occurrence_exists {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (i : singletonLabels label) :
          ∃ t, label t = i.val := by
        have hc := (mem_filter.mp i.property).2
        have hn : (labelOccurrences label i.val).Nonempty := card_pos.mp (by omega)
        obtain ⟨t, ht⟩ := hn
        exact ⟨t, (mem_filter.mp ht).2⟩
      have singletonRepresentative : (∀ {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (i : singletonLabels label), τ) := (fun {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (i : singletonLabels label) => Classical.choose (singleton_occurrence_exists label i))
      have singletonTarget : (∀ {ι τ:Type} {A:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (target : τ → A) (base : ι → A), ι → A) := (fun {ι τ:Type} {A:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (target : τ → A) (base : ι → A) => fun i => if hi : i ∈ singletonLabels label
          then target (singletonRepresentative label ⟨i, hi⟩) else base i)
      have forcedResidue : (∀ (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (offset : ℤ), Fin B) := (fun (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (offset : ℤ) => letI : NeZero p := ⟨hp.ne'⟩
        ⟨(- (offset : ZMod p)).val, (ZMod.val_lt _).trans_le hpB⟩)
      have tupleForcedTarget (h J : ℕ) {R B : ℕ}
          (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
          (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
          (word : List SignedStep) (label : Fin R × Fin J → ↥(dP ∪ dQ))
          (t : Fin R × Fin J) : Fin B :=
        forcedResidue B (label t).val (by rcases mem_union.mp (label t).property with hp | hp; exact (hprimeP _ hp).pos; exact (hprimeQ _ hp).pos) (hB _ (label t).property)
          (wordDisplacement h (word.take t.1.val))
      have prohibitedWordDifference (h J : ℕ) {R B : ℕ}
          (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
          (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
          (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(dP ∪ dQ))
          (base : ↥(dP ∪ dQ) → Fin B) (U : Finset (Fin R × Fin J))
          (x : ↥(dP ∪ dQ) → Fin B) : ℝ :=
        selectedMixedDifference (singletonLabels label)
          (singletonTarget label (tupleForcedTarget h J dP dQ dpairs hprimeP hprimeQ hB word label) base)
          (fun y => attachedCatalogAvoidance h dP dQ dpairs s B D word
            (forceCoordinates ((nonsingletonSlots label \ U).image label)
              (litForcedTarget (nonsingletonSlots label \ U) label
                (tupleForcedTarget h J dP dQ dpairs hprimeP hprimeQ hB word label) base) y)) x
      have prohibitedDesignatedTerm (h J : ℕ) {R B : ℕ}
          (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
          (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
          (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(dP ∪ dQ))
          (base : ↥(dP ∪ dQ) → Fin B)
          (weight : (↥(dP ∪ dQ) → Fin B) → ℝ) (U : Finset (Fin R × Fin J)) : ℝ :=
        @ite ℝ (LitConsistent (nonsingletonSlots label \ U) label (tupleForcedTarget h J dP dQ dpairs hprimeP hprimeQ hB word label)) (Classical.propDecidable _) (
          designatedReciprocal (fun p : ↥(dP ∪ dQ) => p.val)
            (singletonLabels label) (nonsingletonSlots label \ U) U label *
              residueAvg (dP ∪ dQ) B
                (fun x => weight x * |prohibitedWordDifference h J dP dQ dpairs hprimeP hprimeQ hB s D word label base U x|)
        ) 0
      have paddingDensity : (∀ (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ℕ → Prop) (g : ℤ → ℝ) (n : ℤ), ℝ) := (fun (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ℕ → Prop) (g : ℤ → ℝ) (n : ℤ) => by
        classical
        exact (∑ q ∈ Q, if eligible q ∧ (q : ℤ) ∣ n then u q else 0) / (g n) ^ 2)
      have integerEdgeKeep : (∀ (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (n : ℤ), Prop) := (fun (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (n : ℤ) => paddingDensity Q u eligible g n ≤ K / L ∧ extra n)
      have retainedPaddingAtom : (∀ (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
          (extra : ℤ → Prop) (n : ℤ) (q : ℕ), ℝ) := (fun (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
          (extra : ℤ → Prop) (n : ℤ) (q : ℕ) => by
        classical
        exact if eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n
          then L * u q / (g n) ^ 2 else 0)
      have paddingWordWeight : (∀ (Q : Finset ℕ) (weight : ℕ → ℤ → ℕ → ℝ)
          (next : ℕ → ℤ → ℕ → ℤ) {m:ℕ}, ℕ → ℤ → (Fin m → Q) → ℝ) := (fun (Q : Finset ℕ) (weight : ℕ → ℤ → ℕ → ℝ)
          (next : ℕ → ℤ → ℕ → ℤ) {m:ℕ} => Nat.rec (motive := fun r => ℕ → ℤ → (Fin r → Q) → ℝ) (fun _ _ _ => 1)
          (fun _ prev i n q => weight i n (q 0).val * prev (i+1) (next i n (q 0).val) (Fin.tail q)) m)
      have retainedColumnPaddingWeight : (∀ {J k : ℕ} {P : Fin J → Finset ℕ}
          (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
          (g : ℤ → ℝ) (L K : ℝ)
          (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
          (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
          (n : ℤ) (w : ColumnPrimeAssignment J (2 * k) P) (q : Fin (2 * k) → Q), ℝ) := (fun {J k : ℕ} {P : Fin J → Finset ℕ}
          (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
          (g : ℤ → ℝ) (L K : ℝ)
          (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
          (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
          (n : ℤ) (w : ColumnPrimeAssignment J (2 * k) P) (q : Fin (2 * k) → Q) => paddingWordWeight Q
          (fun i n q => retainedPaddingAtom Q u (eligible w i) g L K (extra w i) n q)
          (next w) 0 n q)
      have columnSingletonCount : (∀ {J R : ℕ} {P : Fin J → Finset ℕ}
          (w : ColumnPrimeAssignment J R P), ℕ) := (fun {J R : ℕ} {P : Fin J → Finset ℕ}
          (w : ColumnPrimeAssignment J R P) => ∑ j, (singletonLabels (w j)).card)
      exact fun (W L:ℝ) (limit:(ℝ → ℕ → ℕ → ℝ)) =>
        ∀ (h J M B s D k S : ℕ)
            (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
            (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime)
            (hdis : Disjoint dP dQ) (hexc : ∀ p ∈ dP, ¬p ∣ h)
            (hts : ∀ dq ∈ dpairs, Squarefree dq.1) (hps : ∀ dq ∈ dpairs, Squarefree dq.2)
            (htc : ∀ dq ∈ dpairs, dq.1.primeFactors.card = J)
            (hpc : ∀ dq ∈ dpairs, dq.2.primeFactors.card ≤ M)
            (htp : ∀ dq ∈ dpairs, dq.1.primeFactors ⊆ dP)
            (hpp : ∀ dq ∈ dpairs, dq.2.primeFactors ⊆ dQ) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
            (P : Fin J → Finset ℕ) (Q : Finset ℕ)
            (F : Finset (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)))
            (hR : 0 < 2 * k) (forward : Fin (2 * k) → Bool)
            (label : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) →
              Fin (2 * k) × Fin J → ↥(dP ∪ dQ))
            (base : ↥(dP ∪ dQ) → Fin B)
            (weight : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) →
              (↥(dP ∪ dQ) → Fin B) → ℝ)
            (cut : Fin (2 * k))
            (u : ℕ → ℝ) (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
            (g : ℤ → ℝ) (K : ℝ)
            (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
            (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
            (origin : (↥(dP ∪ dQ) → Fin B) → ℤ),
            1 ≤ J → L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L → (S : ℝ) ≤ L ^ (1 / 4 : ℝ) →
            (∀ j, ∀ p ∈ P j, p.Prime) →
            (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
            (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ dpairs) →
            2 * k ≤ D → (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
            (∀ a ∈ F, ∀ y z, (∀ i, i ∉ univ.image (label a) → y i = z i) → weight a y = weight a z) →
            (∀ a ∈ F, ∀ x, weight a x ≠ 0 → MainPaddingTests Subtype.val h B
              (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
            0 < h → 0 < s → L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ) →
            (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take cut.val).IsChain
              (fun a b => a.2.1 ≠ b.2.1)) →
            (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop cut.val).IsChain
              (fun a b => a.2.1 ≠ b.2.1)) →
            0 ≤ K → (∀ q, 0 ≤ u q) → (∀ j, primeHarmonicMass (P j) ≤ 2 * W) →
            (∀ a ∈ F, columnSingletonCount a.1 ≤ S) →
            (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
            (∀ a ∈ F, ∀ x, weight a x ≤
              retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2) →
            Real.exp (108 * L) *
              (∑ a ∈ F, ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
                (fun U => U.card ≤ ⌊L ^ (1 / 50 : ℝ)⌋₊ ∧ ∀ j, ColumnLowRank
                  (tupleColumnPattern a.1 hR forward (fun i => (a.2 i).val) j)
                  hR h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊),
                prohibitedDesignatedTerm h J dP dQ dpairs hprimeP hprimeQ hB s D
                  (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) base (weight a) U) ≤ limit K J k
    )
  · intro W L limit
    intro residueAvg
    intro SignedStep
    intro flip h_flip
    subst flip
    intro displacement h_displacement
    subst displacement
    intro wordDisplacement h_wordDisplacement
    subst wordDisplacement
    intro reverseWord h_reverseWord
    subst reverseWord
    intro OrientedInfix h_OrientedInfix
    subst OrientedInfix
    intro MinimalWord h_MinimalWord
    subst MinimalWord
    intro TuplePrimeAt h_TuplePrimeAt
    subst TuplePrimeAt
    intro TuplePrimeIntervals h_TuplePrimeIntervals
    subst TuplePrimeIntervals
    intro ForwardProhibited h_ForwardProhibited
    subst ForwardProhibited
    intro StepAlphabet
    intro decodeStep h_decodeStep
    subst decodeStep
    intro BoundedStepWords
    intro decodeStepWord h_decodeStepWord
    subst decodeStepWord
    intro ProhibitedCatalog
    intro AttachedResiduePositiveWord h_AttachedResiduePositiveWord
    subst AttachedResiduePositiveWord
    intro witnessAvoidance h_witnessAvoidance
    subst witnessAvoidance
    intro attachedCatalogAvoidance
    intro MainPaddingTests h_MainPaddingTests
    subst MainPaddingTests
    intro primeHarmonicMass h_primeHarmonicMass
    subst primeHarmonicMass
    intro ColumnPrimeAssignment
    intro columnTuple h_columnTuple
    subst columnTuple
    intro columnTupleWord h_columnTupleWord
    subst columnTupleWord
    intro labelOccurrences
    intro singletonLabels
    intro singletonSlots h_singletonSlots
    subst singletonSlots
    intro nonsingletonLabels h_nonsingletonLabels
    subst nonsingletonLabels
    intro nonsingletonSlots h_nonsingletonSlots
    subst nonsingletonSlots
    intro perfectRows h_perfectRows
    subst perfectRows
    intro EqualLabelPairs
    intro labelPairVectors
    intro pairFamily h_pairFamily
    subst pairFamily
    intro formalDeparture
    intro columnNatLabel h_columnNatLabel
    subst columnNatLabel
    intro ColumnWordPattern
    intro coefficient
    intro cyclicIndex
    intro tupleColumnPattern
    intro ColumnLowRank
    intro LitConsistent h_LitConsistent
    subst LitConsistent
    intro designatedReciprocal h_designatedReciprocal
    subst designatedReciprocal
    intro forceCoordinates h_forceCoordinates
    subst forceCoordinates
    intro joinCoordinates h_joinCoordinates
    subst joinCoordinates
    intro mixedDifference h_mixedDifference
    subst mixedDifference
    intro selectedMixedDifference h_selectedMixedDifference
    subst selectedMixedDifference
    intro litForcedTarget h_litForcedTarget
    subst litForcedTarget
    intro singleton_occurrence_exists
    intro singletonRepresentative h_singletonRepresentative
    subst singletonRepresentative
    intro singletonTarget h_singletonTarget
    subst singletonTarget
    intro forcedResidue h_forcedResidue
    subst forcedResidue
    intro tupleForcedTarget
    intro prohibitedWordDifference
    intro prohibitedDesignatedTerm
    intro paddingDensity h_paddingDensity
    subst paddingDensity
    intro integerEdgeKeep h_integerEdgeKeep
    subst integerEdgeKeep
    intro retainedPaddingAtom h_retainedPaddingAtom
    subst retainedPaddingAtom
    intro paddingWordWeight h_paddingWordWeight
    subst paddingWordWeight
    intro retainedColumnPaddingWeight h_retainedColumnPaddingWeight
    subst retainedColumnPaddingWeight
    intro columnSingletonCount h_columnSingletonCount
    subst columnSingletonCount
    rfl

set_option maxHeartbeats 1600000 in
lemma single_bound_exists : ∃ F : ℝ → ℝ → ℝ → ℝ → Prop,
  ∀ (Cs Cw L:ℝ) (limit:ℝ),
  let residueAvg (U:Finset ℕ) (B:ℕ) (f:(↥U→Fin B)→ℝ) :=
    ∑ x, (∏ p : U, if (x p).val < p.val then (p.val:ℝ)⁻¹ else 0) * f x
  let SignedStep := Bool × ℕ × ℕ
  ∀ (flip : (∀ (a : SignedStep), SignedStep)), @flip = (fun (a : SignedStep) => ⟨!a.1, a.2.1, a.2.2⟩) →
  ∀ (displacement : (∀ (h : ℕ) (a : SignedStep), ℤ)), @displacement = (fun (h : ℕ) (a : SignedStep) => (if a.1 then 1 else -1) * (h : ℤ) * a.2.2 * a.2.1) →
  ∀ (wordDisplacement : (∀ (h : ℕ) (w : List SignedStep), ℤ)), @wordDisplacement = (fun (h : ℕ) (w : List SignedStep) => (w.map (displacement h)).sum) →
  ∀ (reverseWord : (∀ (w : List SignedStep), List SignedStep)), @reverseWord = (fun (w : List SignedStep) => w.reverse.map flip) →
  ∀ (OrientedInfix : (∀ (u w : List SignedStep), Prop)), @OrientedInfix = (fun (u w : List SignedStep) => u <:+: w ∨ u <:+: reverseWord w) →
  ∀ (MinimalWord : (∀ (P : List SignedStep → Prop) (w : List SignedStep), Prop)), @MinimalWord = (fun (P : List SignedStep → Prop) (w : List SignedStep) => P w ∧ ∀ u, OrientedInfix u w → u.length < w.length → ¬P u) →
  ∀ (TuplePrimeAt : (∀ (w : List SignedStep) (p i : ℕ), Prop)), @TuplePrimeAt = (fun (w : List SignedStep) (p i : ℕ) => p.Prime ∧ ∃ a, w[i]? = some a ∧ p ∣ a.2.1) →
  ∀ (TuplePrimeIntervals : (∀ (w : List SignedStep), Prop)), @TuplePrimeIntervals = (fun (w : List SignedStep) => ∀ p i j k, i ≤ j → j ≤ k → k < w.length →
      TuplePrimeAt w p i → TuplePrimeAt w p k → TuplePrimeAt w p j) →
  ∀ (ForwardProhibited : (∀ (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep), Prop)), @ForwardProhibited = (fun (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep) => 3 ≤ w.length ∧ w.length ≤ s ∧
    (∀ a ∈ w, supply a.2.1 a.2.2) ∧
    w.IsChain (fun a b => a.2.1 ≠ b.2.1) ∧ TuplePrimeIntervals w ∧
    ∃ p, TuplePrimeAt w p 0 ∧ ¬TuplePrimeAt w p (w.length - 1) ∧
      ∃ a, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ wordDisplacement h (w.drop a)) →
  let StepAlphabet (pairs : Finset (ℕ × ℕ)) := Bool × pairs
  ∀ (decodeStep : (∀ {pairs : Finset (ℕ × ℕ)} (a : StepAlphabet pairs), SignedStep)), @decodeStep = (fun {pairs : Finset (ℕ × ℕ)} (a : StepAlphabet pairs) => ⟨a.1, a.2.val.1, a.2.val.2⟩) →
  let BoundedStepWords (pairs : Finset (ℕ × ℕ)) (s : ℕ) :=
    (m : Fin (s + 1)) × (Fin m.val → StepAlphabet pairs)
  ∀ (decodeStepWord : (∀ {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : BoundedStepWords pairs s), List SignedStep)), @decodeStepWord = (fun {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : BoundedStepWords pairs s) => List.ofFn (fun i => decodeStep (c.2 i))) →
  let ProhibitedCatalog (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :=
    {c : BoundedStepWords pairs s //
      MinimalWord (ForwardProhibited h s (fun d q => (d, q) ∈ pairs)) (decodeStepWord c)}
  ∀ (AttachedResiduePositiveWord : (∀ {ι : Type} (p : ι → ℕ) (h : ℕ)
      (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B), Prop)), @AttachedResiduePositiveWord = (fun {ι : Type} (p : ι → ℕ) (h : ℕ)
      (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B) => ∀ (k : Fin w.length) (i : ι),
      p i ∈ ((w.get k).2.2 * (w.get k).2.1).primeFactors →
        ((x i).val : ZMod (p i)) =
          -((attachment + wordDisplacement h (w.take k.val) : ℤ) : ZMod (p i))) →
  ∀ (witnessAvoidance : (∀ {ι W A:Type} [Fintype W] (I : W → (ι → A) → Bool) (x : ι → A), ℝ)), @witnessAvoidance = (fun {ι W A:Type} [Fintype W] (I : W → (ι → A) → Bool) (x : ι → A) => ∏ w : W, (1 - if I w x then 1 else 0)) →
  have attachedCatalogAvoidance (h:ℕ) (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ)) (s B D : ℕ) (main : List SignedStep)
      (x : ↥(dP ∪ dQ) → Fin B) : ℝ :=
    witnessAvoidance
      (fun a : Fin (D + 1) × ProhibitedCatalog dpairs h s => fun z => @decide
        (AttachedResiduePositiveWord (fun p : ↥(dP ∪ dQ) => p.val) h
          (decodeStepWord a.2.val) (wordDisplacement h (main.take (min a.1.val main.length))) B z) (Classical.propDecidable _)) x
  ∀ (MainPaddingTests : (∀ {ι : Type} (p : ι → ℕ) (h B : ℕ)
      (main : List SignedStep) (x : ι → Fin B), Prop)), @MainPaddingTests = (fun {ι : Type} (p : ι → ℕ) (h B : ℕ)
      (main : List SignedStep) (x : ι → Fin B) => ∀ (k : Fin main.length) (i : ι), p i ∈ (main.get k).2.2.primeFactors →
      ((x i).val : ZMod (p i)) = -((wordDisplacement h (main.take k.val) : ℤ) : ZMod (p i))) →
  ∀ (primeHarmonicMass : (∀ (P : Finset ℕ), ℝ)), @primeHarmonicMass = (fun (P : Finset ℕ) => ∑ p : P, (p.val : ℝ)⁻¹) →
  let ColumnPrimeAssignment (J R : ℕ) (P : Fin J → Finset ℕ) :=
    (j : Fin J) → Fin R → P j
  ∀ (columnTuple : (∀ {J R : ℕ} {P : Fin J → Finset ℕ}
      (w : ColumnPrimeAssignment J R P) (i : Fin R), ℕ)), @columnTuple = (fun {J R : ℕ} {P : Fin J → Finset ℕ}
      (w : ColumnPrimeAssignment J R P) (i : Fin R) => ∏ j, (w j i).val) →
  ∀ (columnTupleWord : (∀ {J R : ℕ} {P : Fin J → Finset ℕ}
      (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ), List SignedStep)), @columnTupleWord = (fun {J R : ℕ} {P : Fin J → Finset ℕ}
      (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ) => List.ofFn (fun i => ⟨forward i, columnTuple w i, padding i⟩)) →
  let labelOccurrences {ι τ:Type} [Fintype τ] [DecidableEq ι] (label : τ → ι) (i : ι) : Finset τ :=
    univ.filter (fun t => label t = i)
  let singletonLabels {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) : Finset ι :=
    univ.filter (fun i => (labelOccurrences label i).card = 1)
  have prohibitedCenteredAverage (h J : ℕ) {R B : ℕ}
      (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
      (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
      (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(dP ∪ dQ))
      (weight : (↥(dP ∪ dQ) → Fin B) → ℝ) : ℝ :=
    residueAvg (dP ∪ dQ) B (fun x => weight x * (∏ t,
      ((if ((label t).val : ℤ) ∣ (x (label t)).val + wordDisplacement h (word.take t.1.val)
        then (1 : ℝ) else 0) - ((label t).val : ℝ)⁻¹)) *
          attachedCatalogAvoidance h dP dQ dpairs s B D word x)
  F Cs Cw L limit = (fun (Cs Cw L:ℝ) (limit:ℝ) =>
    ∀ (h J M R B s n D K H Y : ℕ)
        (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
        (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime)
        (hdis : Disjoint dP dQ) (hexc : ∀ p ∈ dP, ¬p ∣ h)
        (hts : ∀ dq ∈ dpairs, Squarefree dq.1) (hps : ∀ dq ∈ dpairs, Squarefree dq.2)
        (htc : ∀ dq ∈ dpairs, dq.1.primeFactors.card = J)
        (hpc : ∀ dq ∈ dpairs, dq.2.primeFactors.card ≤ M)
        (htp : ∀ dq ∈ dpairs, dq.1.primeFactors ⊆ dP)
        (hpp : ∀ dq ∈ dpairs, dq.2.primeFactors ⊆ dQ) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
        (P : Fin J → Finset ℕ) (Q : Finset ℕ)
        (forward : Fin R → Bool)
        (F : Finset (ColumnPrimeAssignment J R P × (Fin R → Q)))
        (label : (ColumnPrimeAssignment J R P × (Fin R → Q)) →
          Fin R × Fin J → ↥(dP ∪ dQ))
        (_base : ↥(dP ∪ dQ) → Fin B)
        (weight : (ColumnPrimeAssignment J R P × (Fin R → Q)) →
          (↥(dP ∪ dQ) → Fin B) → ℝ)
        (cap : (ColumnPrimeAssignment J R P × (Fin R → Q)) → ℝ) (A : ℝ),
        (∀ j, ∀ p ∈ P j, p.Prime) →
        (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
        0 ≤ A → (∀ w ∈ F, 0 ≤ cap w) →
        (∀ w ∈ F, ∀ x, 0 ≤ weight w x) → (∀ w ∈ F, ∀ x, weight w x ≤ cap w) →
        (∀ w ∈ F, cap w * 2 ^ (R * J + (singletonLabels (label w)).card) ≤ A) →
        (∀ w ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label w) → x i = y i) → weight w x = weight w y) →
        (∀ w ∈ F, ∀ x, weight w x ≠ 0 → MainPaddingTests Subtype.val h B
          (columnTupleWord w.1 forward (fun i => (w.2 i).val)) x) →
        (∀ w ∈ F, ∀ i, (columnTuple w.1 i, (w.2 i).val) ∈ dpairs) →
        (∀ w ∈ F, ∀ i j, (label w (i, j)).val = (w.1 j i).val) →
        R + n * s ≤ D → (∀ w ∈ F, n * (s * J) < (singletonLabels (label w)).card) →
        (D : ℝ) ≤ 4 * L → ((J + M : ℕ) : ℝ) ≤ Cs * Real.log L →
        0 < n → (n : ℝ) ≤ 4 * L → 8 * K ≤ n →
        L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
        1 ≤ primeHarmonicMass dP →
        primeHarmonicMass dP ≤ L ^ (2 : ℕ) → primeHarmonicMass dQ ≤ L ^ (2 : ℕ) →
        1 ≤ Y → (Y : ℝ) ≤ Real.exp L →
        (∀ p ∈ dP, H ≤ p) → (∀ p ∈ dP, p ≤ Y) →
        Real.exp (L ^ (199 / 200 : ℝ)) ≤ H → A ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
        (∑ w ∈ F, |prohibitedCenteredAverage h J dP dQ dpairs hprimeP hprimeQ hB s D
          (columnTupleWord w.1 forward (fun i => (w.2 i).val)) (label w) (weight w)|) ≤ limit) Cs Cw L limit := by
  refine ⟨?_,?_⟩
  · exact (by
      let residueAvg (U:Finset ℕ) (B:ℕ) (f:(↥U→Fin B)→ℝ) :=
        ∑ x, (∏ p : U, if (x p).val < p.val then (p.val:ℝ)⁻¹ else 0) * f x
      let SignedStep := Bool × ℕ × ℕ
      have flip : (∀ (a : SignedStep), SignedStep) := (fun (a : SignedStep) => ⟨!a.1, a.2.1, a.2.2⟩)
      have displacement : (∀ (h : ℕ) (a : SignedStep), ℤ) := (fun (h : ℕ) (a : SignedStep) => (if a.1 then 1 else -1) * (h : ℤ) * a.2.2 * a.2.1)
      have wordDisplacement : (∀ (h : ℕ) (w : List SignedStep), ℤ) := (fun (h : ℕ) (w : List SignedStep) => (w.map (displacement h)).sum)
      have reverseWord : (∀ (w : List SignedStep), List SignedStep) := (fun (w : List SignedStep) => w.reverse.map flip)
      have OrientedInfix : (∀ (u w : List SignedStep), Prop) := (fun (u w : List SignedStep) => u <:+: w ∨ u <:+: reverseWord w)
      have MinimalWord : (∀ (P : List SignedStep → Prop) (w : List SignedStep), Prop) := (fun (P : List SignedStep → Prop) (w : List SignedStep) => P w ∧ ∀ u, OrientedInfix u w → u.length < w.length → ¬P u)
      have TuplePrimeAt : (∀ (w : List SignedStep) (p i : ℕ), Prop) := (fun (w : List SignedStep) (p i : ℕ) => p.Prime ∧ ∃ a, w[i]? = some a ∧ p ∣ a.2.1)
      have TuplePrimeIntervals : (∀ (w : List SignedStep), Prop) := (fun (w : List SignedStep) => ∀ p i j k, i ≤ j → j ≤ k → k < w.length →
          TuplePrimeAt w p i → TuplePrimeAt w p k → TuplePrimeAt w p j)
      have ForwardProhibited : (∀ (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep), Prop) := (fun (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep) => 3 ≤ w.length ∧ w.length ≤ s ∧
        (∀ a ∈ w, supply a.2.1 a.2.2) ∧
        w.IsChain (fun a b => a.2.1 ≠ b.2.1) ∧ TuplePrimeIntervals w ∧
        ∃ p, TuplePrimeAt w p 0 ∧ ¬TuplePrimeAt w p (w.length - 1) ∧
          ∃ a, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ wordDisplacement h (w.drop a))
      let StepAlphabet (pairs : Finset (ℕ × ℕ)) := Bool × pairs
      have decodeStep : (∀ {pairs : Finset (ℕ × ℕ)} (a : StepAlphabet pairs), SignedStep) := (fun {pairs : Finset (ℕ × ℕ)} (a : StepAlphabet pairs) => ⟨a.1, a.2.val.1, a.2.val.2⟩)
      let BoundedStepWords (pairs : Finset (ℕ × ℕ)) (s : ℕ) :=
        (m : Fin (s + 1)) × (Fin m.val → StepAlphabet pairs)
      have decodeStepWord : (∀ {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : BoundedStepWords pairs s), List SignedStep) := (fun {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : BoundedStepWords pairs s) => List.ofFn (fun i => decodeStep (c.2 i)))
      let ProhibitedCatalog (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :=
        {c : BoundedStepWords pairs s //
          MinimalWord (ForwardProhibited h s (fun d q => (d, q) ∈ pairs)) (decodeStepWord c)}
      have AttachedResiduePositiveWord : (∀ {ι : Type} (p : ι → ℕ) (h : ℕ)
          (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B), Prop) := (fun {ι : Type} (p : ι → ℕ) (h : ℕ)
          (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B) => ∀ (k : Fin w.length) (i : ι),
          p i ∈ ((w.get k).2.2 * (w.get k).2.1).primeFactors →
            ((x i).val : ZMod (p i)) =
              -((attachment + wordDisplacement h (w.take k.val) : ℤ) : ZMod (p i)))
      have witnessAvoidance : (∀ {ι W A:Type} [Fintype W] (I : W → (ι → A) → Bool) (x : ι → A), ℝ) := (fun {ι W A:Type} [Fintype W] (I : W → (ι → A) → Bool) (x : ι → A) => ∏ w : W, (1 - if I w x then 1 else 0))
      have attachedCatalogAvoidance (h:ℕ) (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ)) (s B D : ℕ) (main : List SignedStep)
          (x : ↥(dP ∪ dQ) → Fin B) : ℝ :=
        witnessAvoidance
          (fun a : Fin (D + 1) × ProhibitedCatalog dpairs h s => fun z => @decide
            (AttachedResiduePositiveWord (fun p : ↥(dP ∪ dQ) => p.val) h
              (decodeStepWord a.2.val) (wordDisplacement h (main.take (min a.1.val main.length))) B z) (Classical.propDecidable _)) x
      have MainPaddingTests : (∀ {ι : Type} (p : ι → ℕ) (h B : ℕ)
          (main : List SignedStep) (x : ι → Fin B), Prop) := (fun {ι : Type} (p : ι → ℕ) (h B : ℕ)
          (main : List SignedStep) (x : ι → Fin B) => ∀ (k : Fin main.length) (i : ι), p i ∈ (main.get k).2.2.primeFactors →
          ((x i).val : ZMod (p i)) = -((wordDisplacement h (main.take k.val) : ℤ) : ZMod (p i)))
      have primeHarmonicMass : (∀ (P : Finset ℕ), ℝ) := (fun (P : Finset ℕ) => ∑ p : P, (p.val : ℝ)⁻¹)
      let ColumnPrimeAssignment (J R : ℕ) (P : Fin J → Finset ℕ) :=
        (j : Fin J) → Fin R → P j
      have columnTuple : (∀ {J R : ℕ} {P : Fin J → Finset ℕ}
          (w : ColumnPrimeAssignment J R P) (i : Fin R), ℕ) := (fun {J R : ℕ} {P : Fin J → Finset ℕ}
          (w : ColumnPrimeAssignment J R P) (i : Fin R) => ∏ j, (w j i).val)
      have columnTupleWord : (∀ {J R : ℕ} {P : Fin J → Finset ℕ}
          (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ), List SignedStep) := (fun {J R : ℕ} {P : Fin J → Finset ℕ}
          (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ) => List.ofFn (fun i => ⟨forward i, columnTuple w i, padding i⟩))
      let labelOccurrences {ι τ:Type} [Fintype τ] [DecidableEq ι] (label : τ → ι) (i : ι) : Finset τ :=
        univ.filter (fun t => label t = i)
      let singletonLabels {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) : Finset ι :=
        univ.filter (fun i => (labelOccurrences label i).card = 1)
      have prohibitedCenteredAverage (h J : ℕ) {R B : ℕ}
          (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
          (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
          (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(dP ∪ dQ))
          (weight : (↥(dP ∪ dQ) → Fin B) → ℝ) : ℝ :=
        residueAvg (dP ∪ dQ) B (fun x => weight x * (∏ t,
          ((if ((label t).val : ℤ) ∣ (x (label t)).val + wordDisplacement h (word.take t.1.val)
            then (1 : ℝ) else 0) - ((label t).val : ℝ)⁻¹)) *
              attachedCatalogAvoidance h dP dQ dpairs s B D word x)
      exact fun (Cs Cw L:ℝ) (limit:ℝ) =>
        ∀ (h J M R B s n D K H Y : ℕ)
            (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
            (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime)
            (hdis : Disjoint dP dQ) (hexc : ∀ p ∈ dP, ¬p ∣ h)
            (hts : ∀ dq ∈ dpairs, Squarefree dq.1) (hps : ∀ dq ∈ dpairs, Squarefree dq.2)
            (htc : ∀ dq ∈ dpairs, dq.1.primeFactors.card = J)
            (hpc : ∀ dq ∈ dpairs, dq.2.primeFactors.card ≤ M)
            (htp : ∀ dq ∈ dpairs, dq.1.primeFactors ⊆ dP)
            (hpp : ∀ dq ∈ dpairs, dq.2.primeFactors ⊆ dQ) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
            (P : Fin J → Finset ℕ) (Q : Finset ℕ)
            (forward : Fin R → Bool)
            (F : Finset (ColumnPrimeAssignment J R P × (Fin R → Q)))
            (label : (ColumnPrimeAssignment J R P × (Fin R → Q)) →
              Fin R × Fin J → ↥(dP ∪ dQ))
            (_base : ↥(dP ∪ dQ) → Fin B)
            (weight : (ColumnPrimeAssignment J R P × (Fin R → Q)) →
              (↥(dP ∪ dQ) → Fin B) → ℝ)
            (cap : (ColumnPrimeAssignment J R P × (Fin R → Q)) → ℝ) (A : ℝ),
            (∀ j, ∀ p ∈ P j, p.Prime) →
            (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
            0 ≤ A → (∀ w ∈ F, 0 ≤ cap w) →
            (∀ w ∈ F, ∀ x, 0 ≤ weight w x) → (∀ w ∈ F, ∀ x, weight w x ≤ cap w) →
            (∀ w ∈ F, cap w * 2 ^ (R * J + (singletonLabels (label w)).card) ≤ A) →
            (∀ w ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label w) → x i = y i) → weight w x = weight w y) →
            (∀ w ∈ F, ∀ x, weight w x ≠ 0 → MainPaddingTests Subtype.val h B
              (columnTupleWord w.1 forward (fun i => (w.2 i).val)) x) →
            (∀ w ∈ F, ∀ i, (columnTuple w.1 i, (w.2 i).val) ∈ dpairs) →
            (∀ w ∈ F, ∀ i j, (label w (i, j)).val = (w.1 j i).val) →
            R + n * s ≤ D → (∀ w ∈ F, n * (s * J) < (singletonLabels (label w)).card) →
            (D : ℝ) ≤ 4 * L → ((J + M : ℕ) : ℝ) ≤ Cs * Real.log L →
            0 < n → (n : ℝ) ≤ 4 * L → 8 * K ≤ n →
            L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
            1 ≤ primeHarmonicMass dP →
            primeHarmonicMass dP ≤ L ^ (2 : ℕ) → primeHarmonicMass dQ ≤ L ^ (2 : ℕ) →
            1 ≤ Y → (Y : ℝ) ≤ Real.exp L →
            (∀ p ∈ dP, H ≤ p) → (∀ p ∈ dP, p ≤ Y) →
            Real.exp (L ^ (199 / 200 : ℝ)) ≤ H → A ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
            (∑ w ∈ F, |prohibitedCenteredAverage h J dP dQ dpairs hprimeP hprimeQ hB s D
              (columnTupleWord w.1 forward (fun i => (w.2 i).val)) (label w) (weight w)|) ≤ limit
    )
  · intro Cs Cw L limit
    intro residueAvg
    intro SignedStep
    intro flip h_flip
    subst flip
    intro displacement h_displacement
    subst displacement
    intro wordDisplacement h_wordDisplacement
    subst wordDisplacement
    intro reverseWord h_reverseWord
    subst reverseWord
    intro OrientedInfix h_OrientedInfix
    subst OrientedInfix
    intro MinimalWord h_MinimalWord
    subst MinimalWord
    intro TuplePrimeAt h_TuplePrimeAt
    subst TuplePrimeAt
    intro TuplePrimeIntervals h_TuplePrimeIntervals
    subst TuplePrimeIntervals
    intro ForwardProhibited h_ForwardProhibited
    subst ForwardProhibited
    intro StepAlphabet
    intro decodeStep h_decodeStep
    subst decodeStep
    intro BoundedStepWords
    intro decodeStepWord h_decodeStepWord
    subst decodeStepWord
    intro ProhibitedCatalog
    intro AttachedResiduePositiveWord h_AttachedResiduePositiveWord
    subst AttachedResiduePositiveWord
    intro witnessAvoidance h_witnessAvoidance
    subst witnessAvoidance
    intro attachedCatalogAvoidance
    intro MainPaddingTests h_MainPaddingTests
    subst MainPaddingTests
    intro primeHarmonicMass h_primeHarmonicMass
    subst primeHarmonicMass
    intro ColumnPrimeAssignment
    intro columnTuple h_columnTuple
    subst columnTuple
    intro columnTupleWord h_columnTupleWord
    subst columnTupleWord
    intro labelOccurrences
    intro singletonLabels
    intro prohibitedCenteredAverage
    rfl

set_option maxHeartbeats 1600000 in
lemma rank_bound_exists : ∃ F : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop,
  ∀ (h:ℕ) (Cj Cm Cw L:ℝ) (limit:ℝ),
  let residueAvg (U:Finset ℕ) (B:ℕ) (f:(↥U→Fin B)→ℝ) :=
    ∑ x, (∏ p : U, if (x p).val < p.val then (p.val:ℝ)⁻¹ else 0) * f x
  let SignedStep := Bool × ℕ × ℕ
  ∀ (flip : (∀ (a : SignedStep), SignedStep)), @flip = (fun (a : SignedStep) => ⟨!a.1, a.2.1, a.2.2⟩) →
  ∀ (displacement : (∀ (h : ℕ) (a : SignedStep), ℤ)), @displacement = (fun (h : ℕ) (a : SignedStep) => (if a.1 then 1 else -1) * (h : ℤ) * a.2.2 * a.2.1) →
  ∀ (wordDisplacement : (∀ (h : ℕ) (w : List SignedStep), ℤ)), @wordDisplacement = (fun (h : ℕ) (w : List SignedStep) => (w.map (displacement h)).sum) →
  ∀ (reverseWord : (∀ (w : List SignedStep), List SignedStep)), @reverseWord = (fun (w : List SignedStep) => w.reverse.map flip) →
  ∀ (OrientedInfix : (∀ (u w : List SignedStep), Prop)), @OrientedInfix = (fun (u w : List SignedStep) => u <:+: w ∨ u <:+: reverseWord w) →
  ∀ (MinimalWord : (∀ (P : List SignedStep → Prop) (w : List SignedStep), Prop)), @MinimalWord = (fun (P : List SignedStep → Prop) (w : List SignedStep) => P w ∧ ∀ u, OrientedInfix u w → u.length < w.length → ¬P u) →
  ∀ (TuplePrimeAt : (∀ (w : List SignedStep) (p i : ℕ), Prop)), @TuplePrimeAt = (fun (w : List SignedStep) (p i : ℕ) => p.Prime ∧ ∃ a, w[i]? = some a ∧ p ∣ a.2.1) →
  ∀ (TuplePrimeIntervals : (∀ (w : List SignedStep), Prop)), @TuplePrimeIntervals = (fun (w : List SignedStep) => ∀ p i j k, i ≤ j → j ≤ k → k < w.length →
      TuplePrimeAt w p i → TuplePrimeAt w p k → TuplePrimeAt w p j) →
  ∀ (ForwardProhibited : (∀ (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep), Prop)), @ForwardProhibited = (fun (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep) => 3 ≤ w.length ∧ w.length ≤ s ∧
    (∀ a ∈ w, supply a.2.1 a.2.2) ∧
    w.IsChain (fun a b => a.2.1 ≠ b.2.1) ∧ TuplePrimeIntervals w ∧
    ∃ p, TuplePrimeAt w p 0 ∧ ¬TuplePrimeAt w p (w.length - 1) ∧
      ∃ a, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ wordDisplacement h (w.drop a)) →
  let StepAlphabet (pairs : Finset (ℕ × ℕ)) := Bool × pairs
  ∀ (decodeStep : (∀ {pairs : Finset (ℕ × ℕ)} (a : StepAlphabet pairs), SignedStep)), @decodeStep = (fun {pairs : Finset (ℕ × ℕ)} (a : StepAlphabet pairs) => ⟨a.1, a.2.val.1, a.2.val.2⟩) →
  let BoundedStepWords (pairs : Finset (ℕ × ℕ)) (s : ℕ) :=
    (m : Fin (s + 1)) × (Fin m.val → StepAlphabet pairs)
  ∀ (decodeStepWord : (∀ {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : BoundedStepWords pairs s), List SignedStep)), @decodeStepWord = (fun {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : BoundedStepWords pairs s) => List.ofFn (fun i => decodeStep (c.2 i))) →
  let ProhibitedCatalog (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :=
    {c : BoundedStepWords pairs s //
      MinimalWord (ForwardProhibited h s (fun d q => (d, q) ∈ pairs)) (decodeStepWord c)}
  ∀ (AttachedResiduePositiveWord : (∀ {ι : Type} (p : ι → ℕ) (h : ℕ)
      (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B), Prop)), @AttachedResiduePositiveWord = (fun {ι : Type} (p : ι → ℕ) (h : ℕ)
      (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B) => ∀ (k : Fin w.length) (i : ι),
      p i ∈ ((w.get k).2.2 * (w.get k).2.1).primeFactors →
        ((x i).val : ZMod (p i)) =
          -((attachment + wordDisplacement h (w.take k.val) : ℤ) : ZMod (p i))) →
  ∀ (witnessAvoidance : (∀ {ι W A:Type} [Fintype W] (I : W → (ι → A) → Bool) (x : ι → A), ℝ)), @witnessAvoidance = (fun {ι W A:Type} [Fintype W] (I : W → (ι → A) → Bool) (x : ι → A) => ∏ w : W, (1 - if I w x then 1 else 0)) →
  have attachedCatalogAvoidance (h:ℕ) (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ)) (s B D : ℕ) (main : List SignedStep)
      (x : ↥(dP ∪ dQ) → Fin B) : ℝ :=
    witnessAvoidance
      (fun a : Fin (D + 1) × ProhibitedCatalog dpairs h s => fun z => @decide
        (AttachedResiduePositiveWord (fun p : ↥(dP ∪ dQ) => p.val) h
          (decodeStepWord a.2.val) (wordDisplacement h (main.take (min a.1.val main.length))) B z) (Classical.propDecidable _)) x
  ∀ (MainPaddingTests : (∀ {ι : Type} (p : ι → ℕ) (h B : ℕ)
      (main : List SignedStep) (x : ι → Fin B), Prop)), @MainPaddingTests = (fun {ι : Type} (p : ι → ℕ) (h B : ℕ)
      (main : List SignedStep) (x : ι → Fin B) => ∀ (k : Fin main.length) (i : ι), p i ∈ (main.get k).2.2.primeFactors →
      ((x i).val : ZMod (p i)) = -((wordDisplacement h (main.take k.val) : ℤ) : ZMod (p i))) →
  ∀ (primeHarmonicMass : (∀ (P : Finset ℕ), ℝ)), @primeHarmonicMass = (fun (P : Finset ℕ) => ∑ p : P, (p.val : ℝ)⁻¹) →
  let ColumnPrimeAssignment (J R : ℕ) (P : Fin J → Finset ℕ) :=
    (j : Fin J) → Fin R → P j
  ∀ (columnTuple : (∀ {J R : ℕ} {P : Fin J → Finset ℕ}
      (w : ColumnPrimeAssignment J R P) (i : Fin R), ℕ)), @columnTuple = (fun {J R : ℕ} {P : Fin J → Finset ℕ}
      (w : ColumnPrimeAssignment J R P) (i : Fin R) => ∏ j, (w j i).val) →
  ∀ (columnTupleWord : (∀ {J R : ℕ} {P : Fin J → Finset ℕ}
      (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ), List SignedStep)), @columnTupleWord = (fun {J R : ℕ} {P : Fin J → Finset ℕ}
      (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ) => List.ofFn (fun i => ⟨forward i, columnTuple w i, padding i⟩)) →
  let labelOccurrences {ι τ:Type} [Fintype τ] [DecidableEq ι] (label : τ → ι) (i : ι) : Finset τ :=
    univ.filter (fun t => label t = i)
  let singletonLabels {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) : Finset ι :=
    univ.filter (fun i => (labelOccurrences label i).card = 1)
  ∀ (singletonSlots : (∀ {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι), Finset τ)), @singletonSlots = (fun {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) => univ.filter (fun t => label t ∈ singletonLabels label)) →
  ∀ (nonsingletonLabels : (∀ {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι), Finset ι)), @nonsingletonLabels = (fun {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) => univ.filter (fun i => 2 ≤ (labelOccurrences label i).card)) →
  ∀ (nonsingletonSlots : (∀ {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι), Finset τ)), @nonsingletonSlots = (fun {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) => univ.filter (fun t => label t ∈ nonsingletonLabels label)) →
  ∀ (perfectRows : (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {R J : ℕ}
      (label : Fin R × Fin J → ι) (U : Finset (Fin R × Fin J)), Finset (Fin R))), @perfectRows = (fun {ι : Type} [Fintype ι] [DecidableEq ι] {R J : ℕ}
      (label : Fin R × Fin J → ι) (U : Finset (Fin R × Fin J)) => ((singletonSlots label ∪ U).image Prod.fst)ᶜ) →
  let EqualLabelPairs {ι α:Type} (label : ι → α) :=
    {p : α × ι × ι // label p.2.1 = p.1 ∧ label p.2.2 = p.1}
  have labelPairVectors {ι α:Type} [Fintype α] [DecidableEq α] (label : ι → α) (offset : ι → α → ℝ)
      (p : EqualLabelPairs label) : Fin 2 → (α → ℝ) :=
    ![offset p.val.2.1 - offset p.val.2.2, Pi.basisFun ℝ α p.val.1]
  ∀ (pairFamily : (∀ {κ V:Type} (v : κ → Fin 2 → V) (S : Finset κ), S × Fin 2 → V)), @pairFamily = (fun {κ V:Type} (v : κ → Fin 2 → V) (S : Finset κ) => fun z => v z.1 z.2) →
  have formalDeparture {α:Type} [Fintype α] [DecidableEq α] (label : ℕ → α) (coefficient : ℕ → ℝ) (n : ℕ) : α → ℝ :=
    ∑ i ∈ range n, coefficient i • Pi.basisFun ℝ α (label i)
  ∀ (columnNatLabel : (∀ {α:Type} {n:ℕ} (label : Fin n → α) (hn : 0 < n) (t : ℕ), α)), @columnNatLabel = (fun {α:Type} {n:ℕ} (label : Fin n → α) (hn : 0 < n) (t : ℕ) => if ht : t < n then label ⟨t, ht⟩ else label ⟨0, hn⟩) →
  let ColumnWordPattern (α:Type) := ℕ × (ℕ → α) × (ℕ → Bool) × (ℕ → ℕ) × (ℕ → ℕ)
  let coefficient {α:Type} (w : ColumnWordPattern α) (h j : ℕ) : ℤ :=
    (if w.2.2.1 j then 1 else -1) * (h : ℤ) * w.2.2.2.1 j * w.2.2.2.2 j
  let cyclicIndex (R : ℕ) (hR : 0 < R) (t : ℕ) : Fin R :=
    ⟨t % R, Nat.mod_lt _ hR⟩
  let tupleColumnPattern {J R : ℕ} {P : Fin J → Finset ℕ}
      (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
      (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) : ColumnWordPattern (P j) :=
    ⟨R, fun t => w j (cyclicIndex R hR t), fun t => forward (cyclicIndex R hR t),
      fun t => padding (cyclicIndex R hR t), fun t => ∏ l ∈ univ.erase j, (w l (cyclicIndex R hR t)).val⟩
  have ColumnLowRank {α : Type} [Fintype α] [DecidableEq α]
      (w : ColumnWordPattern α) (hn : 0 < w.1) (h : ℕ)
      (perfect : Finset (Fin w.1)) (cut : Fin w.1) (r : ℕ) : Prop :=
    ∀ S : Finset (EqualLabelPairs (fun i : perfect.erase cut => w.2.1 i.val.val)), S.card = r →
      ¬LinearIndependent ℝ (pairFamily (labelPairVectors
        (fun i : perfect.erase cut => w.2.1 i.val.val)
        (fun i => formalDeparture (columnNatLabel (fun i : Fin w.1 => w.2.1 i.val) hn)
          (fun t => (coefficient w h t : ℝ)) i.val.val)) S)
  ∀ (LitConsistent : (∀ {ι τ A:Type} (L : Finset τ) (label : τ → ι) (target : τ → A), Prop)), @LitConsistent = (fun {ι τ A:Type} (L : Finset τ) (label : τ → ι) (target : τ → A) => ∀ t ∈ L, ∀ u ∈ L, label t = label u → target t = target u) →
  ∀ (designatedReciprocal : (∀ {ι τ:Type} [DecidableEq ι] (p : ι → ℕ) (S : Finset ι)
      (L U : Finset τ) (label : τ → ι), ℝ)), @designatedReciprocal = (fun {ι τ:Type} [DecidableEq ι] (p : ι → ℕ) (S : Finset ι)
      (L U : Finset τ) (label : τ → ι) => (∏ t ∈ U, (p (label t) : ℝ)⁻¹) *
      (∏ i ∈ L.image label, (p i : ℝ)⁻¹) * (∏ i ∈ S, (p i : ℝ)⁻¹)) →
  ∀ (forceCoordinates : (∀ {ι A:Type} [DecidableEq ι] (S : Finset ι) (a x : ι → A), ι → A)), @forceCoordinates = (fun {ι A:Type} [DecidableEq ι] (S : Finset ι) (a x : ι → A) => S.piecewise a x) →
  ∀ (joinCoordinates : (∀ {ι A:Type} [DecidableEq ι] (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A), ι → A)), @joinCoordinates = (fun {ι A:Type} [DecidableEq ι] (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A) => fun i => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩) →
  ∀ (mixedDifference : (∀ {ι A:Type} [Fintype ι] [DecidableEq ι] (a : ι → A) (F : (ι → A) → ℝ) (x : ι → A), ℝ)), @mixedDifference = (fun {ι A:Type} [Fintype ι] [DecidableEq ι] (a : ι → A) (F : (ι → A) → ℝ) (x : ι → A) => ∑ S : Finset ι, (-1 : ℝ) ^ Sᶜ.card * F (forceCoordinates S a x)) →
  ∀ (selectedMixedDifference : (∀ {ι A:Type} [DecidableEq ι] (S : Finset ι) (a : ι → A)
      (F : (ι → A) → ℝ) (x : ι → A), ℝ)), @selectedMixedDifference = (fun {ι A:Type} [DecidableEq ι] (S : Finset ι) (a : ι → A)
      (F : (ι → A) → ℝ) (x : ι → A) => mixedDifference (fun i : S => a i)
      (fun z : S → A => F (joinCoordinates S z (fun i : {i // i ∉ S} => x i)))
      (fun i : S => x i)) →
  ∀ (litForcedTarget : (∀ {ι τ A:Type} [DecidableEq ι] (L : Finset τ) (label : τ → ι) (target : τ → A)
      (base : ι → A) (i : ι), A)), @litForcedTarget = (fun {ι τ A:Type} [DecidableEq ι] (L : Finset τ) (label : τ → ι) (target : τ → A)
      (base : ι → A) (i : ι) => by
    classical
    exact if hi : ∃ t ∈ L, label t = i then target (Classical.choose hi) else base i) →
  let singleton_occurrence_exists {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (i : singletonLabels label) :
      ∃ t, label t = i.val := by
    have hc := (mem_filter.mp i.property).2
    have hn : (labelOccurrences label i.val).Nonempty := card_pos.mp (by omega)
    obtain ⟨t, ht⟩ := hn
    exact ⟨t, (mem_filter.mp ht).2⟩
  ∀ (singletonRepresentative : (∀ {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (i : singletonLabels label), τ)), @singletonRepresentative = (fun {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (i : singletonLabels label) => Classical.choose (singleton_occurrence_exists label i)) →
  ∀ (singletonTarget : (∀ {ι τ:Type} {A:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (target : τ → A) (base : ι → A), ι → A)), @singletonTarget = (fun {ι τ:Type} {A:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (target : τ → A) (base : ι → A) => fun i => if hi : i ∈ singletonLabels label
      then target (singletonRepresentative label ⟨i, hi⟩) else base i) →
  ∀ (forcedResidue : (∀ (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (offset : ℤ), Fin B)), @forcedResidue = (fun (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (offset : ℤ) => letI : NeZero p := ⟨hp.ne'⟩
    ⟨(- (offset : ZMod p)).val, (ZMod.val_lt _).trans_le hpB⟩) →
  have tupleForcedTarget (h J : ℕ) {R B : ℕ}
      (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
      (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
      (word : List SignedStep) (label : Fin R × Fin J → ↥(dP ∪ dQ))
      (t : Fin R × Fin J) : Fin B :=
    forcedResidue B (label t).val (by rcases mem_union.mp (label t).property with hp | hp; exact (hprimeP _ hp).pos; exact (hprimeQ _ hp).pos) (hB _ (label t).property)
      (wordDisplacement h (word.take t.1.val))
  have prohibitedWordDifference (h J : ℕ) {R B : ℕ}
      (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
      (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
      (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(dP ∪ dQ))
      (base : ↥(dP ∪ dQ) → Fin B) (U : Finset (Fin R × Fin J))
      (x : ↥(dP ∪ dQ) → Fin B) : ℝ :=
    selectedMixedDifference (singletonLabels label)
      (singletonTarget label (tupleForcedTarget h J dP dQ dpairs hprimeP hprimeQ hB word label) base)
      (fun y => attachedCatalogAvoidance h dP dQ dpairs s B D word
        (forceCoordinates ((nonsingletonSlots label \ U).image label)
          (litForcedTarget (nonsingletonSlots label \ U) label
            (tupleForcedTarget h J dP dQ dpairs hprimeP hprimeQ hB word label) base) y)) x
  have prohibitedDesignatedTerm (h J : ℕ) {R B : ℕ}
      (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
      (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
      (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(dP ∪ dQ))
      (base : ↥(dP ∪ dQ) → Fin B)
      (weight : (↥(dP ∪ dQ) → Fin B) → ℝ) (U : Finset (Fin R × Fin J)) : ℝ :=
    @ite ℝ (LitConsistent (nonsingletonSlots label \ U) label (tupleForcedTarget h J dP dQ dpairs hprimeP hprimeQ hB word label)) (Classical.propDecidable _) (
      designatedReciprocal (fun p : ↥(dP ∪ dQ) => p.val)
        (singletonLabels label) (nonsingletonSlots label \ U) U label *
          residueAvg (dP ∪ dQ) B
            (fun x => weight x * |prohibitedWordDifference h J dP dQ dpairs hprimeP hprimeQ hB s D word label base U x|)
    ) 0
  F h Cj Cm Cw L limit = (fun (h:ℕ) (Cj Cm Cw L:ℝ) (limit:ℝ) =>
    ∀ (J R M Qmax D Y H B s N : ℕ)
        (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
        (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime)
        (hdis : Disjoint dP dQ) (hexc : ∀ p ∈ dP, ¬p ∣ h)
        (hts : ∀ dq ∈ dpairs, Squarefree dq.1) (hps : ∀ dq ∈ dpairs, Squarefree dq.2)
        (htc : ∀ dq ∈ dpairs, dq.1.primeFactors.card = J)
        (hpc : ∀ dq ∈ dpairs, dq.2.primeFactors.card ≤ M)
        (htp : ∀ dq ∈ dpairs, dq.1.primeFactors ⊆ dP)
        (hpp : ∀ dq ∈ dpairs, dq.2.primeFactors ⊆ dQ)
        (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
        (P : Fin J → Finset ℕ) (Q : Finset ℕ)
        (F : Finset (ColumnPrimeAssignment J R P × (Fin R → Q)))
        (forward : Fin R → Bool) (cut : Fin R)
        (label : (ColumnPrimeAssignment J R P × (Fin R → Q)) →
          Fin R × Fin J → ↥(dP ∪ dQ))
        (base : ↥(dP ∪ dQ) → Fin B)
        (weight : (ColumnPrimeAssignment J R P × (Fin R → Q)) →
          (↥(dP ∪ dQ) → Fin B) → ℝ)
        (cap : (ColumnPrimeAssignment J R P × (Fin R → Q)) → ℝ) (W : ℝ),
        (hR : 1 ≤ R) → (R : ℝ) ≤ 2 * L →
        (J : ℝ) ≤ Cj * Real.log L → (M : ℝ) ≤ Cm * Real.log L →
        ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
        (∀ l, P l ⊆ dP) →
        (∀ l, primeHarmonicMass (P l) ≤ L ^ (2 : ℕ)) →
        primeHarmonicMass dQ ≤ L ^ (2 : ℕ) → (∀ j, 1 ≤ primeHarmonicMass (P j)) →
        (∀ l, ∀ p ∈ P l, p.Prime) →
        (∀ l m, m ≠ l → Disjoint (P l) (P m)) →
        (∀ p ∈ dP, H ≤ p) → (∀ p ∈ dP, p ≤ Y) →
        (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
        (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
        (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ dpairs) →
        (∀ a ∈ F, ∀ i, (a.2 i).val ≤ Qmax) →
        (∀ a ∈ F, ∀ i j, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
        (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
        0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
        (∀ a ∈ F, 0 ≤ cap a) →
        (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
        (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
        (∀ a ∈ F, ∀ x, weight a x ≠ 0 →
          MainPaddingTests Subtype.val h B (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
        (∀ a ∈ F, cap a * 2 ^ (singletonLabels (label a)).card ≤ W) →
        (∑ a ∈ F, ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
          (fun U => ∃ j, ¬ColumnLowRank (tupleColumnPattern a.1 (by omega) forward (fun i => (a.2 i).val) j)
            (by change 0 < R; omega) h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊),
          prohibitedDesignatedTerm h J dP dQ dpairs hprimeP hprimeQ hB s N (columnTupleWord a.1 forward (fun i => (a.2 i).val))
            (label a) base (weight a) U) ≤ limit) h Cj Cm Cw L limit := by
  refine ⟨?_,?_⟩
  · exact (by
      let residueAvg (U:Finset ℕ) (B:ℕ) (f:(↥U→Fin B)→ℝ) :=
        ∑ x, (∏ p : U, if (x p).val < p.val then (p.val:ℝ)⁻¹ else 0) * f x
      let SignedStep := Bool × ℕ × ℕ
      have flip : (∀ (a : SignedStep), SignedStep) := (fun (a : SignedStep) => ⟨!a.1, a.2.1, a.2.2⟩)
      have displacement : (∀ (h : ℕ) (a : SignedStep), ℤ) := (fun (h : ℕ) (a : SignedStep) => (if a.1 then 1 else -1) * (h : ℤ) * a.2.2 * a.2.1)
      have wordDisplacement : (∀ (h : ℕ) (w : List SignedStep), ℤ) := (fun (h : ℕ) (w : List SignedStep) => (w.map (displacement h)).sum)
      have reverseWord : (∀ (w : List SignedStep), List SignedStep) := (fun (w : List SignedStep) => w.reverse.map flip)
      have OrientedInfix : (∀ (u w : List SignedStep), Prop) := (fun (u w : List SignedStep) => u <:+: w ∨ u <:+: reverseWord w)
      have MinimalWord : (∀ (P : List SignedStep → Prop) (w : List SignedStep), Prop) := (fun (P : List SignedStep → Prop) (w : List SignedStep) => P w ∧ ∀ u, OrientedInfix u w → u.length < w.length → ¬P u)
      have TuplePrimeAt : (∀ (w : List SignedStep) (p i : ℕ), Prop) := (fun (w : List SignedStep) (p i : ℕ) => p.Prime ∧ ∃ a, w[i]? = some a ∧ p ∣ a.2.1)
      have TuplePrimeIntervals : (∀ (w : List SignedStep), Prop) := (fun (w : List SignedStep) => ∀ p i j k, i ≤ j → j ≤ k → k < w.length →
          TuplePrimeAt w p i → TuplePrimeAt w p k → TuplePrimeAt w p j)
      have ForwardProhibited : (∀ (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep), Prop) := (fun (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep) => 3 ≤ w.length ∧ w.length ≤ s ∧
        (∀ a ∈ w, supply a.2.1 a.2.2) ∧
        w.IsChain (fun a b => a.2.1 ≠ b.2.1) ∧ TuplePrimeIntervals w ∧
        ∃ p, TuplePrimeAt w p 0 ∧ ¬TuplePrimeAt w p (w.length - 1) ∧
          ∃ a, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ wordDisplacement h (w.drop a))
      let StepAlphabet (pairs : Finset (ℕ × ℕ)) := Bool × pairs
      have decodeStep : (∀ {pairs : Finset (ℕ × ℕ)} (a : StepAlphabet pairs), SignedStep) := (fun {pairs : Finset (ℕ × ℕ)} (a : StepAlphabet pairs) => ⟨a.1, a.2.val.1, a.2.val.2⟩)
      let BoundedStepWords (pairs : Finset (ℕ × ℕ)) (s : ℕ) :=
        (m : Fin (s + 1)) × (Fin m.val → StepAlphabet pairs)
      have decodeStepWord : (∀ {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : BoundedStepWords pairs s), List SignedStep) := (fun {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : BoundedStepWords pairs s) => List.ofFn (fun i => decodeStep (c.2 i)))
      let ProhibitedCatalog (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :=
        {c : BoundedStepWords pairs s //
          MinimalWord (ForwardProhibited h s (fun d q => (d, q) ∈ pairs)) (decodeStepWord c)}
      have AttachedResiduePositiveWord : (∀ {ι : Type} (p : ι → ℕ) (h : ℕ)
          (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B), Prop) := (fun {ι : Type} (p : ι → ℕ) (h : ℕ)
          (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B) => ∀ (k : Fin w.length) (i : ι),
          p i ∈ ((w.get k).2.2 * (w.get k).2.1).primeFactors →
            ((x i).val : ZMod (p i)) =
              -((attachment + wordDisplacement h (w.take k.val) : ℤ) : ZMod (p i)))
      have witnessAvoidance : (∀ {ι W A:Type} [Fintype W] (I : W → (ι → A) → Bool) (x : ι → A), ℝ) := (fun {ι W A:Type} [Fintype W] (I : W → (ι → A) → Bool) (x : ι → A) => ∏ w : W, (1 - if I w x then 1 else 0))
      have attachedCatalogAvoidance (h:ℕ) (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ)) (s B D : ℕ) (main : List SignedStep)
          (x : ↥(dP ∪ dQ) → Fin B) : ℝ :=
        witnessAvoidance
          (fun a : Fin (D + 1) × ProhibitedCatalog dpairs h s => fun z => @decide
            (AttachedResiduePositiveWord (fun p : ↥(dP ∪ dQ) => p.val) h
              (decodeStepWord a.2.val) (wordDisplacement h (main.take (min a.1.val main.length))) B z) (Classical.propDecidable _)) x
      have MainPaddingTests : (∀ {ι : Type} (p : ι → ℕ) (h B : ℕ)
          (main : List SignedStep) (x : ι → Fin B), Prop) := (fun {ι : Type} (p : ι → ℕ) (h B : ℕ)
          (main : List SignedStep) (x : ι → Fin B) => ∀ (k : Fin main.length) (i : ι), p i ∈ (main.get k).2.2.primeFactors →
          ((x i).val : ZMod (p i)) = -((wordDisplacement h (main.take k.val) : ℤ) : ZMod (p i)))
      have primeHarmonicMass : (∀ (P : Finset ℕ), ℝ) := (fun (P : Finset ℕ) => ∑ p : P, (p.val : ℝ)⁻¹)
      let ColumnPrimeAssignment (J R : ℕ) (P : Fin J → Finset ℕ) :=
        (j : Fin J) → Fin R → P j
      have columnTuple : (∀ {J R : ℕ} {P : Fin J → Finset ℕ}
          (w : ColumnPrimeAssignment J R P) (i : Fin R), ℕ) := (fun {J R : ℕ} {P : Fin J → Finset ℕ}
          (w : ColumnPrimeAssignment J R P) (i : Fin R) => ∏ j, (w j i).val)
      have columnTupleWord : (∀ {J R : ℕ} {P : Fin J → Finset ℕ}
          (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ), List SignedStep) := (fun {J R : ℕ} {P : Fin J → Finset ℕ}
          (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ) => List.ofFn (fun i => ⟨forward i, columnTuple w i, padding i⟩))
      let labelOccurrences {ι τ:Type} [Fintype τ] [DecidableEq ι] (label : τ → ι) (i : ι) : Finset τ :=
        univ.filter (fun t => label t = i)
      let singletonLabels {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) : Finset ι :=
        univ.filter (fun i => (labelOccurrences label i).card = 1)
      have singletonSlots : (∀ {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι), Finset τ) := (fun {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) => univ.filter (fun t => label t ∈ singletonLabels label))
      have nonsingletonLabels : (∀ {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι), Finset ι) := (fun {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) => univ.filter (fun i => 2 ≤ (labelOccurrences label i).card))
      have nonsingletonSlots : (∀ {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι), Finset τ) := (fun {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) => univ.filter (fun t => label t ∈ nonsingletonLabels label))
      have perfectRows : (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {R J : ℕ}
          (label : Fin R × Fin J → ι) (U : Finset (Fin R × Fin J)), Finset (Fin R)) := (fun {ι : Type} [Fintype ι] [DecidableEq ι] {R J : ℕ}
          (label : Fin R × Fin J → ι) (U : Finset (Fin R × Fin J)) => ((singletonSlots label ∪ U).image Prod.fst)ᶜ)
      let EqualLabelPairs {ι α:Type} (label : ι → α) :=
        {p : α × ι × ι // label p.2.1 = p.1 ∧ label p.2.2 = p.1}
      have labelPairVectors {ι α:Type} [Fintype α] [DecidableEq α] (label : ι → α) (offset : ι → α → ℝ)
          (p : EqualLabelPairs label) : Fin 2 → (α → ℝ) :=
        ![offset p.val.2.1 - offset p.val.2.2, Pi.basisFun ℝ α p.val.1]
      have pairFamily : (∀ {κ V:Type} (v : κ → Fin 2 → V) (S : Finset κ), S × Fin 2 → V) := (fun {κ V:Type} (v : κ → Fin 2 → V) (S : Finset κ) => fun z => v z.1 z.2)
      have formalDeparture {α:Type} [Fintype α] [DecidableEq α] (label : ℕ → α) (coefficient : ℕ → ℝ) (n : ℕ) : α → ℝ :=
        ∑ i ∈ range n, coefficient i • Pi.basisFun ℝ α (label i)
      have columnNatLabel : (∀ {α:Type} {n:ℕ} (label : Fin n → α) (hn : 0 < n) (t : ℕ), α) := (fun {α:Type} {n:ℕ} (label : Fin n → α) (hn : 0 < n) (t : ℕ) => if ht : t < n then label ⟨t, ht⟩ else label ⟨0, hn⟩)
      let ColumnWordPattern (α:Type) := ℕ × (ℕ → α) × (ℕ → Bool) × (ℕ → ℕ) × (ℕ → ℕ)
      let coefficient {α:Type} (w : ColumnWordPattern α) (h j : ℕ) : ℤ :=
        (if w.2.2.1 j then 1 else -1) * (h : ℤ) * w.2.2.2.1 j * w.2.2.2.2 j
      let cyclicIndex (R : ℕ) (hR : 0 < R) (t : ℕ) : Fin R :=
        ⟨t % R, Nat.mod_lt _ hR⟩
      let tupleColumnPattern {J R : ℕ} {P : Fin J → Finset ℕ}
          (w : ColumnPrimeAssignment J R P) (hR : 0 < R)
          (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) : ColumnWordPattern (P j) :=
        ⟨R, fun t => w j (cyclicIndex R hR t), fun t => forward (cyclicIndex R hR t),
          fun t => padding (cyclicIndex R hR t), fun t => ∏ l ∈ univ.erase j, (w l (cyclicIndex R hR t)).val⟩
      have ColumnLowRank {α : Type} [Fintype α] [DecidableEq α]
          (w : ColumnWordPattern α) (hn : 0 < w.1) (h : ℕ)
          (perfect : Finset (Fin w.1)) (cut : Fin w.1) (r : ℕ) : Prop :=
        ∀ S : Finset (EqualLabelPairs (fun i : perfect.erase cut => w.2.1 i.val.val)), S.card = r →
          ¬LinearIndependent ℝ (pairFamily (labelPairVectors
            (fun i : perfect.erase cut => w.2.1 i.val.val)
            (fun i => formalDeparture (columnNatLabel (fun i : Fin w.1 => w.2.1 i.val) hn)
              (fun t => (coefficient w h t : ℝ)) i.val.val)) S)
      have LitConsistent : (∀ {ι τ A:Type} (L : Finset τ) (label : τ → ι) (target : τ → A), Prop) := (fun {ι τ A:Type} (L : Finset τ) (label : τ → ι) (target : τ → A) => ∀ t ∈ L, ∀ u ∈ L, label t = label u → target t = target u)
      have designatedReciprocal : (∀ {ι τ:Type} [DecidableEq ι] (p : ι → ℕ) (S : Finset ι)
          (L U : Finset τ) (label : τ → ι), ℝ) := (fun {ι τ:Type} [DecidableEq ι] (p : ι → ℕ) (S : Finset ι)
          (L U : Finset τ) (label : τ → ι) => (∏ t ∈ U, (p (label t) : ℝ)⁻¹) *
          (∏ i ∈ L.image label, (p i : ℝ)⁻¹) * (∏ i ∈ S, (p i : ℝ)⁻¹))
      have forceCoordinates : (∀ {ι A:Type} [DecidableEq ι] (S : Finset ι) (a x : ι → A), ι → A) := (fun {ι A:Type} [DecidableEq ι] (S : Finset ι) (a x : ι → A) => S.piecewise a x)
      have joinCoordinates : (∀ {ι A:Type} [DecidableEq ι] (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A), ι → A) := (fun {ι A:Type} [DecidableEq ι] (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A) => fun i => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩)
      have mixedDifference : (∀ {ι A:Type} [Fintype ι] [DecidableEq ι] (a : ι → A) (F : (ι → A) → ℝ) (x : ι → A), ℝ) := (fun {ι A:Type} [Fintype ι] [DecidableEq ι] (a : ι → A) (F : (ι → A) → ℝ) (x : ι → A) => ∑ S : Finset ι, (-1 : ℝ) ^ Sᶜ.card * F (forceCoordinates S a x))
      have selectedMixedDifference : (∀ {ι A:Type} [DecidableEq ι] (S : Finset ι) (a : ι → A)
          (F : (ι → A) → ℝ) (x : ι → A), ℝ) := (fun {ι A:Type} [DecidableEq ι] (S : Finset ι) (a : ι → A)
          (F : (ι → A) → ℝ) (x : ι → A) => mixedDifference (fun i : S => a i)
          (fun z : S → A => F (joinCoordinates S z (fun i : {i // i ∉ S} => x i)))
          (fun i : S => x i))
      have litForcedTarget : (∀ {ι τ A:Type} [DecidableEq ι] (L : Finset τ) (label : τ → ι) (target : τ → A)
          (base : ι → A) (i : ι), A) := (fun {ι τ A:Type} [DecidableEq ι] (L : Finset τ) (label : τ → ι) (target : τ → A)
          (base : ι → A) (i : ι) => by
        classical
        exact if hi : ∃ t ∈ L, label t = i then target (Classical.choose hi) else base i)
      let singleton_occurrence_exists {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (i : singletonLabels label) :
          ∃ t, label t = i.val := by
        have hc := (mem_filter.mp i.property).2
        have hn : (labelOccurrences label i.val).Nonempty := card_pos.mp (by omega)
        obtain ⟨t, ht⟩ := hn
        exact ⟨t, (mem_filter.mp ht).2⟩
      have singletonRepresentative : (∀ {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (i : singletonLabels label), τ) := (fun {ι τ:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (i : singletonLabels label) => Classical.choose (singleton_occurrence_exists label i))
      have singletonTarget : (∀ {ι τ:Type} {A:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (target : τ → A) (base : ι → A), ι → A) := (fun {ι τ:Type} {A:Type} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) (target : τ → A) (base : ι → A) => fun i => if hi : i ∈ singletonLabels label
          then target (singletonRepresentative label ⟨i, hi⟩) else base i)
      have forcedResidue : (∀ (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (offset : ℤ), Fin B) := (fun (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (offset : ℤ) => letI : NeZero p := ⟨hp.ne'⟩
        ⟨(- (offset : ZMod p)).val, (ZMod.val_lt _).trans_le hpB⟩)
      have tupleForcedTarget (h J : ℕ) {R B : ℕ}
          (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
          (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
          (word : List SignedStep) (label : Fin R × Fin J → ↥(dP ∪ dQ))
          (t : Fin R × Fin J) : Fin B :=
        forcedResidue B (label t).val (by rcases mem_union.mp (label t).property with hp | hp; exact (hprimeP _ hp).pos; exact (hprimeQ _ hp).pos) (hB _ (label t).property)
          (wordDisplacement h (word.take t.1.val))
      have prohibitedWordDifference (h J : ℕ) {R B : ℕ}
          (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
          (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
          (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(dP ∪ dQ))
          (base : ↥(dP ∪ dQ) → Fin B) (U : Finset (Fin R × Fin J))
          (x : ↥(dP ∪ dQ) → Fin B) : ℝ :=
        selectedMixedDifference (singletonLabels label)
          (singletonTarget label (tupleForcedTarget h J dP dQ dpairs hprimeP hprimeQ hB word label) base)
          (fun y => attachedCatalogAvoidance h dP dQ dpairs s B D word
            (forceCoordinates ((nonsingletonSlots label \ U).image label)
              (litForcedTarget (nonsingletonSlots label \ U) label
                (tupleForcedTarget h J dP dQ dpairs hprimeP hprimeQ hB word label) base) y)) x
      have prohibitedDesignatedTerm (h J : ℕ) {R B : ℕ}
          (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
          (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
          (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(dP ∪ dQ))
          (base : ↥(dP ∪ dQ) → Fin B)
          (weight : (↥(dP ∪ dQ) → Fin B) → ℝ) (U : Finset (Fin R × Fin J)) : ℝ :=
        @ite ℝ (LitConsistent (nonsingletonSlots label \ U) label (tupleForcedTarget h J dP dQ dpairs hprimeP hprimeQ hB word label)) (Classical.propDecidable _) (
          designatedReciprocal (fun p : ↥(dP ∪ dQ) => p.val)
            (singletonLabels label) (nonsingletonSlots label \ U) U label *
              residueAvg (dP ∪ dQ) B
                (fun x => weight x * |prohibitedWordDifference h J dP dQ dpairs hprimeP hprimeQ hB s D word label base U x|)
        ) 0
      exact fun (h:ℕ) (Cj Cm Cw L:ℝ) (limit:ℝ) =>
        ∀ (J R M Qmax D Y H B s N : ℕ)
            (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
            (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime)
            (hdis : Disjoint dP dQ) (hexc : ∀ p ∈ dP, ¬p ∣ h)
            (hts : ∀ dq ∈ dpairs, Squarefree dq.1) (hps : ∀ dq ∈ dpairs, Squarefree dq.2)
            (htc : ∀ dq ∈ dpairs, dq.1.primeFactors.card = J)
            (hpc : ∀ dq ∈ dpairs, dq.2.primeFactors.card ≤ M)
            (htp : ∀ dq ∈ dpairs, dq.1.primeFactors ⊆ dP)
            (hpp : ∀ dq ∈ dpairs, dq.2.primeFactors ⊆ dQ)
            (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
            (P : Fin J → Finset ℕ) (Q : Finset ℕ)
            (F : Finset (ColumnPrimeAssignment J R P × (Fin R → Q)))
            (forward : Fin R → Bool) (cut : Fin R)
            (label : (ColumnPrimeAssignment J R P × (Fin R → Q)) →
              Fin R × Fin J → ↥(dP ∪ dQ))
            (base : ↥(dP ∪ dQ) → Fin B)
            (weight : (ColumnPrimeAssignment J R P × (Fin R → Q)) →
              (↥(dP ∪ dQ) → Fin B) → ℝ)
            (cap : (ColumnPrimeAssignment J R P × (Fin R → Q)) → ℝ) (W : ℝ),
            (hR : 1 ≤ R) → (R : ℝ) ≤ 2 * L →
            (J : ℝ) ≤ Cj * Real.log L → (M : ℝ) ≤ Cm * Real.log L →
            ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
            (∀ l, P l ⊆ dP) →
            (∀ l, primeHarmonicMass (P l) ≤ L ^ (2 : ℕ)) →
            primeHarmonicMass dQ ≤ L ^ (2 : ℕ) → (∀ j, 1 ≤ primeHarmonicMass (P j)) →
            (∀ l, ∀ p ∈ P l, p.Prime) →
            (∀ l m, m ≠ l → Disjoint (P l) (P m)) →
            (∀ p ∈ dP, H ≤ p) → (∀ p ∈ dP, p ≤ Y) →
            (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
            (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
            (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ dpairs) →
            (∀ a ∈ F, ∀ i, (a.2 i).val ≤ Qmax) →
            (∀ a ∈ F, ∀ i j, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
            (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
            0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
            (∀ a ∈ F, 0 ≤ cap a) →
            (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
            (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
            (∀ a ∈ F, ∀ x, weight a x ≠ 0 →
              MainPaddingTests Subtype.val h B (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
            (∀ a ∈ F, cap a * 2 ^ (singletonLabels (label a)).card ≤ W) →
            (∑ a ∈ F, ∑ U ∈ (nonsingletonSlots (label a)).powerset.filter
              (fun U => ∃ j, ¬ColumnLowRank (tupleColumnPattern a.1 (by omega) forward (fun i => (a.2 i).val) j)
                (by change 0 < R; omega) h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊),
              prohibitedDesignatedTerm h J dP dQ dpairs hprimeP hprimeQ hB s N (columnTupleWord a.1 forward (fun i => (a.2 i).val))
                (label a) base (weight a) U) ≤ limit
    )
  · intro h Cj Cm Cw L limit
    intro residueAvg
    intro SignedStep
    intro flip h_flip
    subst flip
    intro displacement h_displacement
    subst displacement
    intro wordDisplacement h_wordDisplacement
    subst wordDisplacement
    intro reverseWord h_reverseWord
    subst reverseWord
    intro OrientedInfix h_OrientedInfix
    subst OrientedInfix
    intro MinimalWord h_MinimalWord
    subst MinimalWord
    intro TuplePrimeAt h_TuplePrimeAt
    subst TuplePrimeAt
    intro TuplePrimeIntervals h_TuplePrimeIntervals
    subst TuplePrimeIntervals
    intro ForwardProhibited h_ForwardProhibited
    subst ForwardProhibited
    intro StepAlphabet
    intro decodeStep h_decodeStep
    subst decodeStep
    intro BoundedStepWords
    intro decodeStepWord h_decodeStepWord
    subst decodeStepWord
    intro ProhibitedCatalog
    intro AttachedResiduePositiveWord h_AttachedResiduePositiveWord
    subst AttachedResiduePositiveWord
    intro witnessAvoidance h_witnessAvoidance
    subst witnessAvoidance
    intro attachedCatalogAvoidance
    intro MainPaddingTests h_MainPaddingTests
    subst MainPaddingTests
    intro primeHarmonicMass h_primeHarmonicMass
    subst primeHarmonicMass
    intro ColumnPrimeAssignment
    intro columnTuple h_columnTuple
    subst columnTuple
    intro columnTupleWord h_columnTupleWord
    subst columnTupleWord
    intro labelOccurrences
    intro singletonLabels
    intro singletonSlots h_singletonSlots
    subst singletonSlots
    intro nonsingletonLabels h_nonsingletonLabels
    subst nonsingletonLabels
    intro nonsingletonSlots h_nonsingletonSlots
    subst nonsingletonSlots
    intro perfectRows h_perfectRows
    subst perfectRows
    intro EqualLabelPairs
    intro labelPairVectors
    intro pairFamily h_pairFamily
    subst pairFamily
    intro formalDeparture
    intro columnNatLabel h_columnNatLabel
    subst columnNatLabel
    intro ColumnWordPattern
    intro coefficient
    intro cyclicIndex
    intro tupleColumnPattern
    intro ColumnLowRank
    intro LitConsistent h_LitConsistent
    subst LitConsistent
    intro designatedReciprocal h_designatedReciprocal
    subst designatedReciprocal
    intro forceCoordinates h_forceCoordinates
    subst forceCoordinates
    intro joinCoordinates h_joinCoordinates
    subst joinCoordinates
    intro mixedDifference h_mixedDifference
    subst mixedDifference
    intro selectedMixedDifference h_selectedMixedDifference
    subst selectedMixedDifference
    intro litForcedTarget h_litForcedTarget
    subst litForcedTarget
    intro singleton_occurrence_exists
    intro singletonRepresentative h_singletonRepresentative
    subst singletonRepresentative
    intro singletonTarget h_singletonTarget
    subst singletonTarget
    intro forcedResidue h_forcedResidue
    subst forcedResidue
    intro tupleForcedTarget
    intro prohibitedWordDifference
    intro prohibitedDesignatedTerm
    rfl

def H1 : Prop :=
  ∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop, Classical.choose good_bound_exists W L (fun K J k => (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k))

def H2 : Prop :=
  ∀ (Cs Cw : ℝ)
      (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw),
      ∀ᶠ L : ℝ in atTop, Classical.choose single_bound_exists Cs Cw L (Real.exp (-L ^ (21 / 20 : ℝ)))

def H3 : Prop :=
  ∀ (h : ℕ) (Cj Cm Cw : ℝ)
      (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw),
      ∀ᶠ L : ℝ in atTop, Classical.choose rank_bound_exists h Cj Cm Cw L (Real.exp (-L ^ (101 / 100 : ℝ)))

def H4 : Prop :=
  (∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop, Classical.choose good_bound_exists W L (fun K J k => (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k)))→
  (∀ (Cs Cw : ℝ)
      (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw),
      ∀ᶠ L : ℝ in atTop, Classical.choose single_bound_exists Cs Cw L (Real.exp (-L ^ (21 / 20 : ℝ))))→
  (∀ (h : ℕ) (Cj Cm Cw : ℝ)
      (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw),
      ∀ᶠ L : ℝ in atTop, Classical.choose rank_bound_exists h Cj Cm Cw L (Real.exp (-L ^ (101 / 100 : ℝ))))→
  ∀ (h : ℕ) (C Ce Cs Cw W : ℝ)
      (hC : 0 ≤ C) (hCe : 0 ≤ Ce) (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop, Classical.choose OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1.column_bound_exists h C Ce Cs Cw W L (fun K J k => Real.exp (108 * L) * (Real.exp (-L ^ (21 / 20 : ℝ)) +
            2 * Real.exp (-L ^ (101 / 100 : ℝ))) +
          (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := fun hg hs hr k => k hg hs hr
end OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
