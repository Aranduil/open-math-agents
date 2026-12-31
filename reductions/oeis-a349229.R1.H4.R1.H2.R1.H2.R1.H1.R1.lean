import OMAReductions.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1
open Finset Filter
open scoped Classical ComplexConjugate Topology
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
set_option maxHeartbeats 1600000 in
lemma column_bound_exists : ∃ F : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (ℝ → ℕ → ℕ → ℝ) → Prop,
  ∀ (h:ℕ) (C Ce Cs Cw W L:ℝ) (limit:(ℝ → ℕ → ℕ → ℝ)),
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
  ∀ (crudePaddingWeight : (∀ (q : ℕ), ℝ)), @crudePaddingWeight = (fun (q : ℕ) => 4 ^ q.primeFactors.card) →
  ∀ (crudeTraceWeight : (∀ (R S : ℕ) (q : Fin R → ℕ) (L external : ℝ), ℝ)), @crudeTraceWeight = (fun (R S : ℕ) (q : Fin R → ℕ) (L external : ℝ) => external * 2 ^ S * ∏ i, L * crudePaddingWeight (q i)) →
  F h C Ce Cs Cw W L limit = (fun (h:ℕ) (C Ce Cs Cw W L:ℝ) (limit:(ℝ → ℕ → ℕ → ℝ)) =>
    ∀ (J M B s D k n K₀ H Y Qmax Dmax : ℕ)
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
        (_hR : 0 < 2 * k) (forward : Fin (2 * k) → Bool)
        (label : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) →
          Fin (2 * k) × Fin J → ↥(dP ∪ dQ))
        (_base : ↥(dP ∪ dQ) → Fin B)
        (weight : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) →
          (↥(dP ∪ dQ) → Fin B) → ℝ)
        (cap : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) → ℝ)
        (A external : ℝ) (cut : Fin (2 * k))
        (u : ℕ → ℝ) (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
        (g : ℤ → ℝ) (K : ℝ)
        (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
        (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
        (origin : (↥(dP ∪ dQ) → Fin B) → ℤ),
        1 ≤ J → L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L →
        ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
        ((⌊L ^ (1 / 4 : ℝ)⌋₊ + 2 * k * J : ℕ) : ℝ) ≤ Cs * L * Real.log L →
        ((2 * k * (J + M) : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
        ((2 * k : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
        (∀ j, P j ⊆ dP) →
        (∀ j, 1 ≤ primeHarmonicMass (P j)) →
        (∀ j, primeHarmonicMass (P j) ≤ 2 * W) →
        (∀ j, primeHarmonicMass (P j) ≤ L ^ (2 : ℕ)) →
        1 ≤ primeHarmonicMass dP →
        primeHarmonicMass dP ≤ L ^ (2 : ℕ) → primeHarmonicMass dQ ≤ L ^ (2 : ℕ) →
        (M : ℝ) ≤ 100 * Real.log L →
        (∀ j, ∀ p ∈ P j, p.Prime) →
        (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
        (∀ p ∈ dP, H ≤ p) → (∀ p ∈ dP, p ≤ Y) →
        1 ≤ Y → (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
        (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (Dmax : ℝ) ≤ Real.exp (2 * L) →
        (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ dpairs) →
        (∀ a ∈ F, ∀ i, (a.2 i).val ≤ Qmax) →
        (∀ a ∈ F, ∀ i j, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ Dmax) →
        (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
        0 ≤ A → A ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
        0 ≤ external → external ≤ Real.exp (Ce * L) →
        (∀ a ∈ F, 0 ≤ cap a) →
        (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
        (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
        (∀ a ∈ F, cap a * 2 ^ (2 * k * J + (singletonLabels (label a)).card) ≤ A) →
        (∀ a ∈ F, (singletonLabels (label a)).card ≤ ⌊L ^ (1 / 4 : ℝ)⌋₊ →
          cap a * 2 ^ (singletonLabels (label a)).card ≤
          crudeTraceWeight (2 * k) ⌊L ^ (1 / 4 : ℝ)⌋₊ (fun i => (a.2 i).val) L external) →
        (∀ a ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label a) → x i = y i) → weight a x = weight a y) →
        (∀ a ∈ F, ∀ x, weight a x ≠ 0 → MainPaddingTests Subtype.val h B
          (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
        2 * k + n * s ≤ D →
        (∀ a ∈ F, ⌊L ^ (1 / 4 : ℝ)⌋₊ < (singletonLabels (label a)).card →
          n * (s * J) < (singletonLabels (label a)).card) →
        (D : ℝ) ≤ 4 * L → 0 < n → (n : ℝ) ≤ 4 * L → 8 * K₀ ≤ n →
        L ^ (1 / 12 : ℝ) / 32 ≤ (K₀ : ℝ) → (K₀ : ℝ) ≤ L →
        0 < h → 0 < s → L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ) →
        (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take cut.val).IsChain
          (fun a b => a.2.1 ≠ b.2.1)) →
        (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop cut.val).IsChain
          (fun a b => a.2.1 ≠ b.2.1)) →
        0 ≤ K → (∀ q, 0 ≤ u q) →
        (∀ a ∈ F, ∀ x, weight a x ≤
          retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2) →
        Real.exp (108 * L) * (∑ a ∈ F, |prohibitedCenteredAverage h J dP dQ dpairs hprimeP hprimeQ hB s D
          (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) (weight a)|) ≤ limit K J k) h C Ce Cs Cw W L limit := by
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
      have crudePaddingWeight : (∀ (q : ℕ), ℝ) := (fun (q : ℕ) => 4 ^ q.primeFactors.card)
      have crudeTraceWeight : (∀ (R S : ℕ) (q : Fin R → ℕ) (L external : ℝ), ℝ) := (fun (R S : ℕ) (q : Fin R → ℕ) (L external : ℝ) => external * 2 ^ S * ∏ i, L * crudePaddingWeight (q i))
      exact fun (h:ℕ) (C Ce Cs Cw W L:ℝ) (limit:(ℝ → ℕ → ℕ → ℝ)) =>
        ∀ (J M B s D k n K₀ H Y Qmax Dmax : ℕ)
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
            (_hR : 0 < 2 * k) (forward : Fin (2 * k) → Bool)
            (label : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) →
              Fin (2 * k) × Fin J → ↥(dP ∪ dQ))
            (_base : ↥(dP ∪ dQ) → Fin B)
            (weight : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) →
              (↥(dP ∪ dQ) → Fin B) → ℝ)
            (cap : (ColumnPrimeAssignment J (2 * k) P × (Fin (2 * k) → Q)) → ℝ)
            (A external : ℝ) (cut : Fin (2 * k))
            (u : ℕ → ℝ) (eligible : ColumnPrimeAssignment J (2 * k) P → ℕ → ℕ → Prop)
            (g : ℤ → ℝ) (K : ℝ)
            (extra : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → Prop)
            (next : ColumnPrimeAssignment J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
            (origin : (↥(dP ∪ dQ) → Fin B) → ℤ),
            1 ≤ J → L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L →
            ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
            ((⌊L ^ (1 / 4 : ℝ)⌋₊ + 2 * k * J : ℕ) : ℝ) ≤ Cs * L * Real.log L →
            ((2 * k * (J + M) : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
            ((2 * k : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
            (∀ j, P j ⊆ dP) →
            (∀ j, 1 ≤ primeHarmonicMass (P j)) →
            (∀ j, primeHarmonicMass (P j) ≤ 2 * W) →
            (∀ j, primeHarmonicMass (P j) ≤ L ^ (2 : ℕ)) →
            1 ≤ primeHarmonicMass dP →
            primeHarmonicMass dP ≤ L ^ (2 : ℕ) → primeHarmonicMass dQ ≤ L ^ (2 : ℕ) →
            (M : ℝ) ≤ 100 * Real.log L →
            (∀ j, ∀ p ∈ P j, p.Prime) →
            (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
            (∀ p ∈ dP, H ≤ p) → (∀ p ∈ dP, p ≤ Y) →
            1 ≤ Y → (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
            (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (Dmax : ℝ) ≤ Real.exp (2 * L) →
            (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ dpairs) →
            (∀ a ∈ F, ∀ i, (a.2 i).val ≤ Qmax) →
            (∀ a ∈ F, ∀ i j, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ Dmax) →
            (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
            0 ≤ A → A ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
            0 ≤ external → external ≤ Real.exp (Ce * L) →
            (∀ a ∈ F, 0 ≤ cap a) →
            (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
            (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
            (∀ a ∈ F, cap a * 2 ^ (2 * k * J + (singletonLabels (label a)).card) ≤ A) →
            (∀ a ∈ F, (singletonLabels (label a)).card ≤ ⌊L ^ (1 / 4 : ℝ)⌋₊ →
              cap a * 2 ^ (singletonLabels (label a)).card ≤
              crudeTraceWeight (2 * k) ⌊L ^ (1 / 4 : ℝ)⌋₊ (fun i => (a.2 i).val) L external) →
            (∀ a ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label a) → x i = y i) → weight a x = weight a y) →
            (∀ a ∈ F, ∀ x, weight a x ≠ 0 → MainPaddingTests Subtype.val h B
              (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
            2 * k + n * s ≤ D →
            (∀ a ∈ F, ⌊L ^ (1 / 4 : ℝ)⌋₊ < (singletonLabels (label a)).card →
              n * (s * J) < (singletonLabels (label a)).card) →
            (D : ℝ) ≤ 4 * L → 0 < n → (n : ℝ) ≤ 4 * L → 8 * K₀ ≤ n →
            L ^ (1 / 12 : ℝ) / 32 ≤ (K₀ : ℝ) → (K₀ : ℝ) ≤ L →
            0 < h → 0 < s → L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ) →
            (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take cut.val).IsChain
              (fun a b => a.2.1 ≠ b.2.1)) →
            (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop cut.val).IsChain
              (fun a b => a.2.1 ≠ b.2.1)) →
            0 ≤ K → (∀ q, 0 ≤ u q) →
            (∀ a ∈ F, ∀ x, weight a x ≤
              retainedColumnPaddingWeight Q u eligible g L K extra next (origin x) a.1 a.2) →
            Real.exp (108 * L) * (∑ a ∈ F, |prohibitedCenteredAverage h J dP dQ dpairs hprimeP hprimeQ hB s D
              (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) (weight a)|) ≤ limit K J k
    )
  · intro h C Ce Cs Cw W L limit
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
    intro crudePaddingWeight h_crudePaddingWeight
    subst crudePaddingWeight
    intro crudeTraceWeight h_crudeTraceWeight
    subst crudeTraceWeight
    rfl

def H1 : Prop :=
  ∀ (h : ℕ) (C Ce Cs Cw W : ℝ)
      (hC : 0 ≤ C) (hCe : 0 ≤ Ce) (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop, Classical.choose column_bound_exists h C Ce Cs Cw W L (fun K J k => Real.exp (108 * L) * (Real.exp (-L ^ (21 / 20 : ℝ)) +
            2 * Real.exp (-L ^ (101 / 100 : ℝ))) +
          (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k))

def H2 : Prop :=
  let L:=Real.log
  let E:=Real.exp
  let J (W y:ℝ):=⌊(1/200*Real.log y)/(6*W)⌋₊
  (∃ K C:ℕ,0< K ∧ 0< C ∧ ∀ n:ℕ,
  let X:=Fin n→Bool
  let M (f:X→ℝ):=(∑ x,f x)/Fintype.card X
  ∀ (f:X→Bool) (d s:ℕ),
  (∀ P:(X→Bool)→ℕ→ℕ→Prop,
   (∀ (i:Fin n) (b:Bool),P (fun x=> if b then x i else !(x i)) 0 1)→
   (∀ (k:ℕ) (u:Fin k→X→Bool) (a c:Fin k→ℕ),(∀ i,P (u i) (a i) (c i))→
   P (fun x=> decide (∀ i,u i x=true)) (1+univ.sup a) (1+∑ i,c i) ∧
   P (fun x=> decide (∃ i,u i x=true)) (1+univ.sup a) (1+∑ i,c i))→P f d s)→
  d≤22→∀ ε:ℝ,0<ε→ε≤1/2→∀ t:ℕ,(K:ℝ)*Real.log ((s:ℝ)/ε)^C≤ t→
  ∀ g:X→ℝ,(∀ x,0≤ g x)→M g=1→
  (∀ S:Finset (Fin n),S.card≤ t→∀ z:X,M (fun x=> g x*(if ∀ i∈S,x i=z i then 1 else 0))=1/(2:ℝ)^S.card)→
  let I:X→ℝ:=fun x=> if f x then 1 else 0
  |M (fun x=> g x*I x)-M I|≤ε)→(∃ c C:ℝ,0< c ∧ 0≤ C ∧ ∀ (o:Bool) (x:ℝ),2≤ x→
  |(∑ p∈Icc 0 ⌊x⌋₊,@ite ℝ (p.Prime ∧ (if o then p%5=1 else p%5≠1)) (Classical.propDecidable _) (L p) 0)-(if o then 1/4 else 3/4)*x|≤ C*x*E (-c*Real.sqrt (L x)))→
  (∀ (h : ℕ) (C Ce Cs Cw W : ℝ)
      (hC : 0 ≤ C) (hCe : 0 ≤ Ce) (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop, Classical.choose column_bound_exists h C Ce Cs Cw W L (fun K J k => Real.exp (108 * L) * (Real.exp (-L ^ (21 / 20 : ℝ)) +
            2 * Real.exp (-L ^ (101 / 100 : ℝ))) +
          (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k)))→
  let Z:=Classical.choose OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1.matrix_bound_exists
  ∃ A:ℕ,1000≤ A ∧ ∀ h l:ℕ,0< h→∀ S:Finset ℕ,(∀ p,p.Prime→p∣h→p∈S)→(∀ p,p.Prime→p∣l→p∈S)→
  ∀ W:ℝ,1≤ W→∀ᶠ y:ℝ in atTop,1≤ y→∀ t:ℝ,0< t→t≤1→∀ u:ℕ→ℕ→Prop,
  (∀ d q,u d q→(q.primeFactors.card:ℝ)≤100*L y ∧ ⌊(L (d*q:ℕ)+0)/t⌋∈Icc 0 ⌊100*y/t⌋)→
  let j:=J W y
  Z h l S W y u A ((E (4*j)*(2*E 150*Real.sqrt W)^j)^(2*⌊y⌋₊)+1)

theorem main : H1 → H2 → OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1.H1 := fun h k b p => k b p h
end OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1
