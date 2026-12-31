import OMAReductions.R_erdos_970_R2
import Mathlib
/- Adapted from OpenAI, openai/math, OAI.NumberTheory.Jacobsthal
   0364b3e06d1c3b91010358658966a9ae79491f15 (Apache-2.0).
   裁剪依赖，重组证明，适配 Lean 4.33.1。 -/
/- 以下四条陈述分别描述参考多项式的正下界、局部选取估计、
   停止项的符号以及筛法误差。用局部定义展开筛树和分箱。 -/
namespace OMA.R_erdos_970_R2_H3_R1
open Filter
open scoped Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
noncomputable section

lemma spec_source_root_polynomial_margin : ∃ P : Prop, P ↔ (
    let primeExponent (w : ℝ) (p : ℕ) : ℝ := Real.log p / Real.log w
    let decreasingPrefixes (s : Finset ℕ) : Finset (List ℕ) :=
      s.powerset.image (fun t => t.sort (· ≥ ·))
    let prefixWeight (l : List ℕ) : ℝ := (l.map (fun p : ℕ => (p : ℝ)⁻¹)).prod
    let Side := Bool
    let flip970 : Bool → Bool := fun b => match b with | false => true | true => false
    let Node := Side × ℝ × ℝ × ℝ × Bool
    let childAdmitted : Side → ℝ → ℝ → Prop := fun
      | false,_,_ => True
      | true,r,x => max (2*x) (x+2) ≤ r-x
    let admitted (w : ℝ) (i : Side) (r : ℝ) (ps : List ℕ) : Prop :=
      List.rec (motive := fun _ : List ℕ => Side → ℝ → Prop)
        (fun _ _ => True)
        (fun p _ ih j s => childAdmitted j s (primeExponent w p) ∧ ih (flip970 j) (s-primeExponent w p)) ps i r
    let referencePrefixes (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) : Finset (List ℕ) := by
      classical
      exact (decreasingPrefixes P).filter (admitted w i r)
    let referencePolynomial (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) : ℝ :=
      ∑ ps ∈ referencePrefixes w P i r,(-1:ℝ)^ps.length*prefixWeight ps
    let sourcePrimeSet (w z : ℝ) : Finset ℕ := Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w⌋₊
    let sourceW (z : ℝ) : ℝ := Real.log z/(Real.log (Real.log z))^2
    let sourceB (z : ℝ) : ℝ := Real.log z/Real.log (sourceW z)
    let sourceY (z : ℝ) : ℕ := ⌊z^2/(Real.log z)^2⌋₊
    let sourceRootGap (a z : ℝ) : ℝ :=
      Real.log (sourceY z : ℝ)/Real.log (sourceW z)-a+2
    let sourceRootNode (a z : ℝ) : Node :=
      ⟨false,sourceRootGap a z/sourceB z,sourceRootGap a z,sourceB z,true⟩
    ∃ c_L : ℝ,0 < c_L ∧ ∀ᶠ top : ℝ in atTop,
        c_L ≤ (sourceB top)^2*referencePolynomial (sourceW top) (sourcePrimeSet (sourceW top) top)
          (sourceRootNode (1/100) top).1 (sourceRootNode (1/100) top).2.2.1) :=
  ⟨_,Iff.rfl⟩

lemma spec_source_raw_box_factory : ∃ P : Prop, P ↔ (
    have aligns (a : ℕ → ℤ) (q : ℚ) (p : ℕ) : Prop :=
      (q.den : ZMod p) * (a p : ZMod p) = (q.num : ZMod p)
    let residueBad (a : ℕ → ℕ) (p n : ℕ) : Prop := n % p = a p % p
    let residueCandidates (Y : ℕ) (H small : Finset ℕ)
        (a : ℕ → ℕ) : Finset ℕ := by
      classical
      exact (Finset.Icc 1 Y).filter fun n =>
        (∀ p ∈ H, residueBad a p n) ∧ ∀ q ∈ small, ¬ residueBad a q n
    let modulusCandidates (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ) (m : ℕ) : Finset ℕ :=
      residueCandidates Y m.primeFactors small a
    let modulusCount (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ) (m : ℕ) : ℤ :=
      (modulusCandidates Y small a m).card
    let cutoffPrimes (z : ℕ) : Finset ℕ :=
      (Finset.range (z + 1)).filter Nat.Prime
    let smallEuler (z : ℕ) : ℝ :=
      ∏ p ∈ cutoffPrimes z, (1 - (p : ℝ)⁻¹)
    let primeBin (R xi : ℝ) : Finset ℕ :=
      Nat.primesLE ⌊(1+xi)*R⌋₊ \ Nat.primesLE ⌊R⌋₊
    let primeExponent (w : ℝ) (p : ℕ) : ℝ := Real.log p / Real.log w
    let decreasingPrefixes (s : Finset ℕ) : Finset (List ℕ) :=
      s.powerset.image (fun t => t.sort (· ≥ ·))
    let Side := Bool
    let flip970 : Bool → Bool := fun b => match b with | false => true | true => false
    let childRatio (w r : ℝ) (p : ℕ) : ℝ := r / primeExponent w p - 1
    let Node := Side × ℝ × ℝ × ℝ × Bool
    let step (w : ℝ) (z : Node) (p : ℕ) : Node :=
      ⟨(flip970 z.1),childRatio w z.2.2.1 p,z.2.2.1 - primeExponent w p,primeExponent w p,false⟩
    let terminal (w : ℝ) (z : Node) (ps : List ℕ) : Node := ps.foldl (step w) z
    let Consistent (z : Node) : Prop := z.2.2.2.1 = z.2.2.1/z.2.1
    let sourceHeight (x : ℝ) : ℝ := max (2*x) (x+2)
    let leftExponent (w R : ℝ) : ℝ := Real.log R/Real.log w
    let rightExponent (w R xi : ℝ) : ℝ := Real.log ((1+xi)*R)/Real.log w
    let eligible (Y w Cs : ℝ) (q : ℚ) : Prop :=
      (q.den:ℝ) ≤ w^Cs ∧ (q.num.natAbs:ℝ) ≤ Y*w^(Cs+2)
    have searchBin (w R : ℝ) : Prop := w^((1/4:ℝ)) ≤ leftExponent w R
    let sourceClass (a : ℕ → ℕ) (p : ℕ) : ℤ := a p
    let binCount (w z xi : ℝ) : ℕ := ⌈Real.log (z/w)/Real.log (1+xi)⌉₊
    let logWidth (w z xi : ℝ) : ℝ := Real.log (z/w)/(binCount w z xi:ℝ)
    let effectiveWidth (w z xi : ℝ) : ℝ := Real.exp (logWidth w z xi)-1
    let endpoint (w z xi : ℝ) (k : ℕ) : ℝ := w*Real.exp ((k:ℝ)*logWidth w z xi)
    let lower (w z xi : ℝ) (i : Fin (binCount w z xi)) : ℝ := endpoint w z xi i.1
    let width (w z xi : ℝ) (_i : Fin (binCount w z xi)) : ℝ := effectiveWidth w z xi
    let coordinate (w z xi : ℝ) (p : ℕ) : ℝ := Real.log ((p:ℝ)/w)/logWidth w z xi
    let index (w z xi : ℝ) (p : ℕ) : ℕ :=
      min (binCount w z xi-1) (⌈coordinate w z xi p⌉₊-1)
    let label {w z xi : ℝ} (hw : 0 < w) (hwz : w < z) (hxi : 0 < xi)
        (p : ℕ) : Fin (binCount w z xi) := ⟨index w z xi p,by
          have hn : 0 < binCount w z xi := Nat.ceil_pos.mpr (div_pos
            (Real.log_pos ((one_lt_div hw).mpr hwz)) (Real.log_pos (by linarith)))
          have hm : index w z xi p ≤ binCount w z xi-1 := min_le_left _ _
          omega⟩
    let sourcePrimeSet (w z : ℝ) : Finset ℕ := Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w⌋₊
    have isolatedBin (w top xi B alpha occupationBeta : ℝ) (b : Fin (binCount w top xi)) : Prop :=
      alpha*B ≤ leftExponent w (lower w top xi b) ∧ rightExponent w (lower w top xi b) (width w top xi b) ≤ occupationBeta*B
    let sourceW (z : ℝ) : ℝ := Real.log z/(Real.log (Real.log z))^2
    let sourceB (z : ℝ) : ℝ := Real.log z/Real.log (sourceW z)
    let sourceY (z : ℝ) : ℕ := ⌊z^2/(Real.log z)^2⌋₊
    let selections {ι : Type} [Fintype ι]
        (P : ι → Finset ℕ) (m : ι → ℕ) : Finset (ι → Finset ℕ) :=
      Fintype.piFinset (fun i => (P i).powersetCard (m i))
    let selectionProduct {ι : Type} [Fintype ι] (f : ι → Finset ℕ) : ℕ :=
      ∏ i, ∏ p ∈ f i, p
    let selectionPrimes {ι : Type} [Fintype ι]
        (f : ι → Finset ℕ) : Finset ℕ := Finset.univ.biUnion f
    let selectionMass {n : ℕ} (P : Fin n → Finset ℕ) (mult : Fin n → ℕ) : ℝ :=
      ∑ f ∈ selections P mult,(selectionProduct f:ℝ)⁻¹
    let descendingWord {ι : Type} [Fintype ι] (f : ι → Finset ℕ) : List ℕ :=
      (selectionPrimes f).sort (· ≥ ·)
    let globalBins (w top xi : ℝ) : Fin (binCount w top xi) → Finset ℕ :=
      fun b => primeBin (lower w top xi b) (width w top xi b)
    let wordSelection {n : ℕ} (lab : ℕ → Fin n) (ps : List ℕ) (b : Fin n) : Finset ℕ :=
      ps.toFinset.filter (fun p => lab p=b)
    let wordMultiplicity {n : ℕ} (lab : ℕ → Fin n) (ps : List ℕ) (b : Fin n) : ℕ :=
      (wordSelection lab ps b).card
    have compactAdjacentWord {n : ℕ} (w : ℝ) (lab : ℕ → Fin n) (L : ℝ) (start : Node) (ps : List ℕ) : Prop :=
      ∃ pre p q tail,ps=pre++p::q::tail ∧ lab p=lab q ∧ (terminal w start (pre++[p])).2.2.1 ≤ L
    have actualClearance (w : ℝ) (z : Node) (Delta : ℝ) (ps : List ℕ) : Prop :=
      ∀ qs ∈ ps.inits,qs ≠ [] → (terminal w z qs).1=false →
        sourceHeight (terminal w z qs).2.2.2.1+10*Delta < (terminal w z qs).2.2.1
    let regularWords {w top xi : ℝ} (hw : 1 < w) (htop : w < top) (hxi : 0 < xi)
        (Clen B K : ℝ) (z : Node) : Finset (List ℕ) :=
      (decreasingPrefixes (sourcePrimeSet w top)).filter (fun ps =>
        (ps.length:ℝ) ≤ Clen*Real.log B ∧ actualClearance w z (2*Clen*xi) ps ∧
        (terminal w z ps).2.2.1 ≤ K ∧ ∀ b,searchBin w (lower w top xi b) →
          (ps.map (label (zero_lt_one.trans hw) htop hxi)).count b ≤ 1)
    have noIsolatedWord {w top xi : ℝ} (hw : 1 < w) (htop : w < top) (hxi : 0 < xi)
        (B alpha occupationBeta : ℝ) (ps : List ℕ) : Prop :=
        ∀ p ∈ ps,¬isolatedBin w top xi B alpha occupationBeta (label (zero_lt_one.trans hw) htop hxi p)
    let geometricWords {w top xi : ℝ} (hw : 1 < w) (htop : w < top) (hxi : 0 < xi)
        (Clen B R L alpha occupationBeta : ℝ) (z : Node) : Finset (List ℕ) :=
      (regularWords hw htop hxi Clen B R z).filter (fun ps =>
        ¬compactAdjacentWord w (label (zero_lt_one.trans hw) htop hxi) L z ps ∧
        ¬noIsolatedWord hw htop hxi B alpha occupationBeta ps)
    let geometricBoxes {w top xi : ℝ} (hw : 1 < w) (htop : w < top) (hxi : 0 < xi)
        (C B R L alpha occupationBeta : ℝ) (z : Node) : Finset (Fin (binCount w top xi) → ℕ) :=
      (geometricWords hw htop hxi C B R L alpha occupationBeta z).image
        (wordMultiplicity (label (zero_lt_one.trans hw) htop hxi))
    let relativeCountError (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ) (V0 : ℝ) (d : ℕ) : ℝ :=
      (modulusCount Y small a d:ℝ)/(((Y:ℝ)/(d:ℝ))*V0)-1
    let wordCountError (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ) (V0 : ℝ) (ps : List ℕ) : ℝ :=
      relativeCountError Y small a V0 ps.prod
    have eligibleWordWitness (Y : ℕ) (w Cs : ℝ) (residue : ℕ → ℕ) (Q : Finset ℚ) (ps : List ℕ) : Prop :=
      ∃ r ∈ Q,eligible (Y : ℝ) w Cs r ∧
        ∀ p ∈ ps,Cs < primeExponent w p → aligns (sourceClass residue) r p
    have unwitnessedSelection {w top xi : ℝ} (hw : 1 < w) (htop : w < top) (hxi : 0 < xi)
        (Y : ℕ) (Cs C B K L alpha occupationBeta eps : ℝ) (residue : ℕ → ℕ) (z : Node) (Q : Finset ℚ)
        (f : Fin (binCount w top xi) → Finset ℕ) : Prop :=
      descendingWord f ∈ geometricWords hw htop hxi C B K L alpha occupationBeta z ∧
        eps < |wordCountError Y (cutoffPrimes ⌊w⌋₊) residue (smallEuler ⌊w⌋₊) (descendingWord f)| ∧
        ¬eligibleWordWitness Y w Cs residue Q (descendingWord f)
    ∀ (C K aStar alpha eps tau Cmin : ℝ)
        (hC : 1 ≤ C) (hK : 3 ≤ K) (ha : 0 < aStar) (ha1 : aStar ≤ 1)
        (halpha : 0 < alpha) (heps : 0 < eps) (htau : 0 < tau),
        ∃ Kstar : ℝ,K+10 < Kstar ∧ ∃ NQ : ℕ,∃ Cs : ℝ,0 < Cs ∧ Cmin ≤ Cs ∧ 2*Kstar+4 ≤ Cs ∧
        ∃ xi0 : ℝ,0 < xi0 ∧ xi0 ≤ 1 ∧
        ∀ xi : ℝ,∀ hxi : 0 < xi,xi ≤ xi0 → ∀ᶠ top : ℝ in atTop,
          ∃ hw : 1 < sourceW top,∃ htop : sourceW top < top,
          ∀ z : Node,z.1 = false → 199/100 ≤ z.2.1 → Consistent z →
            z.2.2.2.1 = sourceB top → z.2.2.2.2 = true →
            z.2.2.1 = Real.log (sourceY top : ℝ)/Real.log (sourceW top)-aStar+2 →
          ∀ residue : ℕ → ℕ,
          ∀ m ∈ geometricBoxes hw htop hxi C (sourceB top) K (2*Kstar+5) alpha (1/100) z,
          ∃ Q : Finset ℚ,Q.card ≤ NQ ∧
            (∑ f ∈ (selections (globalBins (sourceW top) top xi) m).filter
              (unwitnessedSelection hw htop hxi (sourceY top) Cs C (sourceB top) K (2*Kstar+5) alpha (1/100) eps residue z Q),
              (selectionProduct f : ℝ)⁻¹) ≤ tau*selectionMass (globalBins (sourceW top) top xi) m) :=
  ⟨_,Iff.rfl⟩

lemma spec_source_stopped_correction : ∃ P : Prop, P ↔ (
    have aligns (a : ℕ → ℤ) (q : ℚ) (p : ℕ) : Prop :=
      (q.den : ZMod p) * (a p : ZMod p) = (q.num : ZMod p)
    let heightCandidates (HA HD : ℕ) : Finset ℚ :=
      (((Finset.Icc (-(HA : ℤ)) (HA : ℤ)).product (Finset.Icc 1 HD)).image
        (fun z : ℤ × ℕ => (z.1 : ℚ)/(z.2 : ℚ))).filter
          (fun q => q.num.natAbs ≤ HA ∧ q.den ≤ HD)
    let rationalList (P : Finset ℕ) (a : ℕ → ℤ) (HA HD : ℕ) (c : ℝ) : Finset ℚ :=
      (heightCandidates HA HD).filter
        (fun q => c*(P.card : ℝ) ≤ ((P.filter (aligns a q)).card : ℝ))
    let survivors {α ι : Type} (C : Finset α) (P : Finset ι)
        (bad : ι → α → Prop) : Finset α := by
      classical
      exact C.filter fun x => ∀ p ∈ P, ¬ bad p x
    let residueBad (a : ℕ → ℕ) (p n : ℕ) : Prop := n % p = a p % p
    let residueCandidates (Y : ℕ) (H small : Finset ℕ)
        (a : ℕ → ℕ) : Finset ℕ := by
      classical
      exact (Finset.Icc 1 Y).filter fun n =>
        (∀ p ∈ H, residueBad a p n) ∧ ∀ q ∈ small, ¬ residueBad a q n
    let cutoffPrimes (z : ℕ) : Finset ℕ :=
      (Finset.range (z + 1)).filter Nat.Prime
    let smallEuler (z : ℕ) : ℝ :=
      ∏ p ∈ cutoffPrimes z, (1 - (p : ℝ)⁻¹)
    let primeBin (R xi : ℝ) : Finset ℕ :=
      Nat.primesLE ⌊(1+xi)*R⌋₊ \ Nat.primesLE ⌊R⌋₊
    let primeExponent (w : ℝ) (p : ℕ) : ℝ := Real.log p / Real.log w
    let decreasingPrefixes (s : Finset ℕ) : Finset (List ℕ) :=
      s.powerset.image (fun t => t.sort (· ≥ ·))
    let prefixWeight (l : List ℕ) : ℝ := (l.map (fun p : ℕ => (p : ℝ)⁻¹)).prod
    let Side := Bool
    let flip970 : Bool → Bool := fun b => match b with | false => true | true => false
    let childRatio (w r : ℝ) (p : ℕ) : ℝ := r / primeExponent w p - 1
    let Node := Side × ℝ × ℝ × ℝ × Bool
    let step (w : ℝ) (z : Node) (p : ℕ) : Node :=
      ⟨(flip970 z.1),childRatio w z.2.2.1 p,z.2.2.1 - primeExponent w p,primeExponent w p,false⟩
    let terminal (w : ℝ) (z : Node) (ps : List ℕ) : Node := ps.foldl (step w) z
    let childAdmitted : Side → ℝ → ℝ → Prop := fun
      | false,_,_ => True
      | true,r,x => max (2*x) (x+2) ≤ r-x
    let admitted (w : ℝ) (i : Side) (r : ℝ) (ps : List ℕ) : Prop :=
      List.rec (motive := fun _ : List ℕ => Side → ℝ → Prop)
        (fun _ _ => True)
        (fun p _ ih j s => childAdmitted j s (primeExponent w p) ∧ ih (flip970 j) (s-primeExponent w p)) ps i r
    let referencePrefixes (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) : Finset (List ℕ) := by
      classical
      exact (decreasingPrefixes P).filter (admitted w i r)
    let referencePolynomial (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) : ℝ :=
      ∑ ps ∈ referencePrefixes w P i r,(-1:ℝ)^ps.length*prefixWeight ps
    let sourceRationalList (P : Finset ℕ) (a : ℕ → ℤ) (Sq R Z c : ℝ) : Finset ℚ :=
      rationalList P a ⌊Sq*R*Z^10⌋₊ ⌊R*Z^10⌋₊ c
    let sourceHeight (x : ℝ) : ℝ := max (2*x) (x+2)
    let representativeGap (rep : ℕ → ℝ) (r : ℝ) (ps : List ℕ) : ℝ :=
      r-(ps.map rep).sum
    let leftExponent (w R : ℝ) : ℝ := Real.log R/Real.log w
    let rightExponent (w R xi : ℝ) : ℝ := Real.log ((1+xi)*R)/Real.log w
    let ownerCandidates (Y w Cs eta R xi : ℝ) (a : ℕ → ℤ) : Finset ℚ :=
      sourceRationalList (primeBin R xi) a (Y*w^2) (w^Cs) 1 (1-eta)
    let chooseOwner (C : Finset ℚ) : Option ℚ :=
      if h : C.Nonempty then some (C.min' h) else none
    let owner (Y w Cs eta R xi : ℝ) (a : ℕ → ℤ) : Option ℚ :=
      chooseOwner (ownerCandidates Y w Cs eta R xi a)
    let Tag (n : ℕ) := ℕ × Fin n × ℚ
    let firstTagFrom {n : ℕ} (F : ℕ → Option (Fin n × ℚ)) (k : ℕ) (ps : List ℕ) : Option (Tag n) :=
      List.rec (motive := fun _ : List ℕ => ℕ → Option (Tag n)) (fun _ => none)
        (fun p _ ih j => match F p with
          | none => ih (j+1)
          | some (b,q) => some ⟨j,b,q⟩) ps k
    let firstTag {n : ℕ} (F : ℕ → Option (Fin n × ℚ)) (ps : List ℕ) : Option (Tag n) :=
      firstTagFrom F 0 ps
    have searchBin (w R : ℝ) : Prop := w^((1/4:ℝ)) ≤ leftExponent w R
    let tagCandidate {n : ℕ} (Y w Cs eta : ℝ) (lower width : Fin n → ℝ)
        (label : ℕ → Fin n) (a : ℕ → ℤ) (p : ℕ) : Option (Fin n × ℚ) :=
      if p ∈ primeBin (lower (label p)) (width (label p)) ∧ searchBin w (lower (label p)) then
        match owner Y w Cs eta (lower (label p)) (width (label p)) a with
        | none => none
        | some q => if aligns a q p then some (label p,q) else none
      else none
    let sourceTag {n : ℕ} (Y w Cs eta : ℝ) (lower width : Fin n → ℝ)
        (label : ℕ → Fin n) (a : ℕ → ℤ) (ps : List ℕ) : Option (Tag n) :=
      firstTag (tagCandidate Y w Cs eta lower width label a) ps
    let Vertex := Node × Finset ℕ × Finset ℕ × List ℕ × ℝ
    let child (w : ℝ) (v : Vertex) (p : ℕ) : Vertex :=
      ⟨step w v.1 p,insert p v.2.1,v.2.2.1.filter (fun q => q < p),v.2.2.2.1++[p],v.2.2.2.2/(p:ℝ)⟩
    let includedPrimes (w : ℝ) (v : Vertex) : Finset ℕ :=
      v.2.2.1.filter fun p => childAdmitted v.1.1 v.1.2.2.1 (primeExponent w p)
    let countSurvivors (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ) (v : Vertex) : ℝ :=
      ((survivors (residueCandidates Y v.2.1 small a) v.2.2.1 (residueBad a)).card : ℝ)
    let referenceValue (w : ℝ) (v : Vertex) : ℝ :=
      v.2.2.2.2*referencePolynomial w v.2.2.1 v.1.1 v.1.2.2.1
    have lowerStop (stop : List ℕ → Prop) (v : Vertex) : Prop :=
      v.1.1 = false ∧ stop v.2.2.2.1
    let after (w : ℝ) (v : Vertex) (ps : List ℕ) : Vertex :=
      List.rec (motive := fun _ : List ℕ => Vertex → Vertex)
        (fun u => u) (fun p _ ih u => ih (child w u p)) ps v
    let childrenTraces (P : Finset ℕ) (T : ℕ → Finset (List ℕ)) : Finset (List ℕ) :=
      P.biUnion (fun p => (T p).image (List.cons p))
    let traces (w : ℝ) (stop : List ℕ → Prop) (n : ℕ) (v : Vertex) :
        Finset (List ℕ) × Finset (List ℕ) :=
      Nat.rec (motive := fun _ => Vertex → Finset (List ℕ) × Finset (List ℕ))
        (fun u => if lowerStop stop u then (∅,{[]}) else ({[]},∅))
        (fun _ ih u => if lowerStop stop u then (∅,{[]}) else
          (insert [] (childrenTraces (includedPrimes w u) (fun p => (ih (child w u p)).1)),
            childrenTraces (includedPrimes w u) (fun p => (ih (child w u p)).2))) n v
    let stopped (w : ℝ) (stop : List ℕ → Prop) (n : ℕ) (v : Vertex) : Finset (List ℕ) :=
      (traces w stop n v).2
    let rootVertex (z : Node) (H P : Finset ℕ) (mu : ℝ) : Vertex :=
      ⟨z,H,P,[],mu⟩
    let sourceClass (a : ℕ → ℕ) (p : ℕ) : ℤ := a p
    let representative {n : ℕ} (w : ℝ) (lower width : Fin n → ℝ)
        (label : ℕ → Fin n) (p : ℕ) : ℝ := rightExponent w (lower (label p)) (width (label p))
    let boxed {n : ℕ} (lower width : Fin n → ℝ) (label : ℕ → Fin n) (ps : List ℕ) : Prop :=
      ∀ p ∈ ps,p ∈ primeBin (lower (label p)) (width (label p))
    let representativeSafe (w : ℝ) (rep : ℕ → ℝ) (z : Node) (Delta : ℝ) (ps : List ℕ) : Prop :=
      ∀ qs ∈ ps.inits,qs ≠ [] → (terminal w z qs).1 = false →
        sourceHeight (rep (qs.getLastD 0))+3*Delta ≤ representativeGap rep z.2.2.1 qs
    let representativeWindow (rep : ℕ → ℝ) (z : Node) (b₀ b₁ : ℝ) (ps : List ℕ) : Prop :=
      b₀ ≤ rep (ps.getLastD 0) ∧ rep (ps.getLastD 0) ≤ b₁ ∧
        206/100 ≤ representativeGap rep z.2.2.1 ps/rep (ps.getLastD 0) ∧
        representativeGap rep z.2.2.1 ps/rep (ps.getLastD 0) ≤ 216/100
    let stopCandidate {n : ℕ} (Y : ℕ) (w Cs eta Clen B xi b₀ b₁ : ℝ)
        (lower width : Fin n → ℝ) (label : ℕ → Fin n) (a : ℕ → ℕ) (z : Node) (ps : List ℕ) : Prop :=
      ps ≠ [] ∧ (ps.length:ℝ) ≤ Clen*Real.log B ∧ boxed lower width label ps ∧
        representativeSafe w (representative w lower width label) z (2*Clen*xi) ps ∧
        representativeWindow (representative w lower width label) z b₀ b₁ ps ∧
        ∃ t : Tag n,sourceTag (Y:ℝ) w Cs eta lower width label (sourceClass a) ps = some t ∧
          (ps.map label).count t.2.1 = 1 ∧ ∀ p ∈ ps,aligns (sourceClass a) t.2.2 p
    let binCount (w z xi : ℝ) : ℕ := ⌈Real.log (z/w)/Real.log (1+xi)⌉₊
    let logWidth (w z xi : ℝ) : ℝ := Real.log (z/w)/(binCount w z xi:ℝ)
    let effectiveWidth (w z xi : ℝ) : ℝ := Real.exp (logWidth w z xi)-1
    let endpoint (w z xi : ℝ) (k : ℕ) : ℝ := w*Real.exp ((k:ℝ)*logWidth w z xi)
    let lower (w z xi : ℝ) (i : Fin (binCount w z xi)) : ℝ := endpoint w z xi i.1
    let width (w z xi : ℝ) (_i : Fin (binCount w z xi)) : ℝ := effectiveWidth w z xi
    let coordinate (w z xi : ℝ) (p : ℕ) : ℝ := Real.log ((p:ℝ)/w)/logWidth w z xi
    let index (w z xi : ℝ) (p : ℕ) : ℕ :=
      min (binCount w z xi-1) (⌈coordinate w z xi p⌉₊-1)
    let label {w z xi : ℝ} (hw : 0 < w) (hwz : w < z) (hxi : 0 < xi)
        (p : ℕ) : Fin (binCount w z xi) := ⟨index w z xi p,by
          have hn : 0 < binCount w z xi := Nat.ceil_pos.mpr (div_pos
            (Real.log_pos ((one_lt_div hw).mpr hwz)) (Real.log_pos (by linarith)))
          have hm : index w z xi p ≤ binCount w z xi-1 := min_le_left _ _
          omega⟩
    let sourcePrimeSet (w z : ℝ) : Finset ℕ := Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w⌋₊
    let sourceW (z : ℝ) : ℝ := Real.log z/(Real.log (Real.log z))^2
    let sourceB (z : ℝ) : ℝ := Real.log z/Real.log (sourceW z)
    let sourceY (z : ℝ) : ℕ := ⌊z^2/(Real.log z)^2⌋₊
    let sourceRootGap (a z : ℝ) : ℝ :=
      Real.log (sourceY z : ℝ)/Real.log (sourceW z)-a+2
    let sourceRootNode (a z : ℝ) : Node :=
      ⟨false,sourceRootGap a z/sourceB z,sourceRootGap a z,sourceB z,true⟩
    ∃ eta0 : ℝ,0 < eta0 ∧ eta0 ≤ 1/4 ∧ ∀ Cs : ℝ,0 ≤ Cs →
          ∃ K : ℝ,0 < K ∧ ∀ Clen : ℝ,0 ≤ Clen → ∀ eta : ℝ,0 ≤ eta → eta ≤ eta0 →
          ∀ xi : ℝ,∀ hxi : 0 < xi,xi ≤ 1 → ∀ rho : ℝ,1 < rho →
          ∀ᶠ top : ℝ in atTop,∃ hw : 1 < sourceW top,∃ htop : sourceW top < top,
          ∀ a : ℕ → ℕ,
          let w := sourceW top
          let B := sourceB top
          let Y := sourceY top
          let mu := (Y : ℝ)*smallEuler ⌊w⌋₊
          let z := sourceRootNode (1/100) top
          let P := sourcePrimeSet w top
          let v := rootVertex z ∅ P mu
          let stop := stopCandidate Y w Cs eta Clen B xi ((2*K)*(Real.log w)^2)
            (rho*(2*K)*(Real.log w)^2) (lower w top xi) (width w top xi)
            (label (zero_lt_one.trans hw) htop hxi) a z
          0 ≤ ∑ ps ∈ stopped w stop P.card v,
            (countSurvivors Y (cutoffPrimes ⌊w⌋₊) a (after w v ps)-referenceValue w (after w v ps))) :=
  ⟨_,Iff.rfl⟩

lemma spec_stopped_error_reduction : ∃ P : Prop, P ↔ (
    have aligns (a : ℕ → ℤ) (q : ℚ) (p : ℕ) : Prop :=
      (q.den : ZMod p) * (a p : ZMod p) = (q.num : ZMod p)
    let heightCandidates (HA HD : ℕ) : Finset ℚ :=
      (((Finset.Icc (-(HA : ℤ)) (HA : ℤ)).product (Finset.Icc 1 HD)).image
        (fun z : ℤ × ℕ => (z.1 : ℚ)/(z.2 : ℚ))).filter
          (fun q => q.num.natAbs ≤ HA ∧ q.den ≤ HD)
    let rationalList (P : Finset ℕ) (a : ℕ → ℤ) (HA HD : ℕ) (c : ℝ) : Finset ℚ :=
      (heightCandidates HA HD).filter
        (fun q => c*(P.card : ℝ) ≤ ((P.filter (aligns a q)).card : ℝ))
    let survivors {α ι : Type} (C : Finset α) (P : Finset ι)
        (bad : ι → α → Prop) : Finset α := by
      classical
      exact C.filter fun x => ∀ p ∈ P, ¬ bad p x
    let residueBad (a : ℕ → ℕ) (p n : ℕ) : Prop := n % p = a p % p
    let residueCandidates (Y : ℕ) (H small : Finset ℕ)
        (a : ℕ → ℕ) : Finset ℕ := by
      classical
      exact (Finset.Icc 1 Y).filter fun n =>
        (∀ p ∈ H, residueBad a p n) ∧ ∀ q ∈ small, ¬ residueBad a q n
    let modulusCandidates (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ) (m : ℕ) : Finset ℕ :=
      residueCandidates Y m.primeFactors small a
    let modulusCount (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ) (m : ℕ) : ℤ :=
      (modulusCandidates Y small a m).card
    let cutoffPrimes (z : ℕ) : Finset ℕ :=
      (Finset.range (z + 1)).filter Nat.Prime
    let smallEuler (z : ℕ) : ℝ :=
      ∏ p ∈ cutoffPrimes z, (1 - (p : ℝ)⁻¹)
    let primeBin (R xi : ℝ) : Finset ℕ :=
      Nat.primesLE ⌊(1+xi)*R⌋₊ \ Nat.primesLE ⌊R⌋₊
    let primeExponent (w : ℝ) (p : ℕ) : ℝ := Real.log p / Real.log w
    let decreasingPrefixes (s : Finset ℕ) : Finset (List ℕ) :=
      s.powerset.image (fun t => t.sort (· ≥ ·))
    let prefixWeight (l : List ℕ) : ℝ := (l.map (fun p : ℕ => (p : ℝ)⁻¹)).prod
    let Side := Bool
    let flip970 : Bool → Bool := fun b => match b with | false => true | true => false
    let childRatio (w r : ℝ) (p : ℕ) : ℝ := r / primeExponent w p - 1
    let Node := Side × ℝ × ℝ × ℝ × Bool
    let step (w : ℝ) (z : Node) (p : ℕ) : Node :=
      ⟨(flip970 z.1),childRatio w z.2.2.1 p,z.2.2.1 - primeExponent w p,primeExponent w p,false⟩
    let terminal (w : ℝ) (z : Node) (ps : List ℕ) : Node := ps.foldl (step w) z
    let childAdmitted : Side → ℝ → ℝ → Prop := fun
      | false,_,_ => True
      | true,r,x => max (2*x) (x+2) ≤ r-x
    let admitted (w : ℝ) (i : Side) (r : ℝ) (ps : List ℕ) : Prop :=
      List.rec (motive := fun _ : List ℕ => Side → ℝ → Prop)
        (fun _ _ => True)
        (fun p _ ih j s => childAdmitted j s (primeExponent w p) ∧ ih (flip970 j) (s-primeExponent w p)) ps i r
    let referencePrefixes (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) : Finset (List ℕ) := by
      classical
      exact (decreasingPrefixes P).filter (admitted w i r)
    let referencePolynomial (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) : ℝ :=
      ∑ ps ∈ referencePrefixes w P i r,(-1:ℝ)^ps.length*prefixWeight ps
    let Consistent (z : Node) : Prop := z.2.2.2.1 = z.2.2.1/z.2.1
    let sourceRationalList (P : Finset ℕ) (a : ℕ → ℤ) (Sq R Z c : ℝ) : Finset ℚ :=
      rationalList P a ⌊Sq*R*Z^10⌋₊ ⌊R*Z^10⌋₊ c
    let sourceHeight (x : ℝ) : ℝ := max (2*x) (x+2)
    let representativeGap (rep : ℕ → ℝ) (r : ℝ) (ps : List ℕ) : ℝ :=
      r-(ps.map rep).sum
    let leftExponent (w R : ℝ) : ℝ := Real.log R/Real.log w
    let rightExponent (w R xi : ℝ) : ℝ := Real.log ((1+xi)*R)/Real.log w
    let ownerCandidates (Y w Cs eta R xi : ℝ) (a : ℕ → ℤ) : Finset ℚ :=
      sourceRationalList (primeBin R xi) a (Y*w^2) (w^Cs) 1 (1-eta)
    let chooseOwner (C : Finset ℚ) : Option ℚ :=
      if h : C.Nonempty then some (C.min' h) else none
    let owner (Y w Cs eta R xi : ℝ) (a : ℕ → ℤ) : Option ℚ :=
      chooseOwner (ownerCandidates Y w Cs eta R xi a)
    let Tag (n : ℕ) := ℕ × Fin n × ℚ
    let firstTagFrom {n : ℕ} (F : ℕ → Option (Fin n × ℚ)) (k : ℕ) (ps : List ℕ) : Option (Tag n) :=
      List.rec (motive := fun _ : List ℕ => ℕ → Option (Tag n)) (fun _ => none)
        (fun p _ ih j => match F p with
          | none => ih (j+1)
          | some (b,q) => some ⟨j,b,q⟩) ps k
    let firstTag {n : ℕ} (F : ℕ → Option (Fin n × ℚ)) (ps : List ℕ) : Option (Tag n) :=
      firstTagFrom F 0 ps
    have searchBin (w R : ℝ) : Prop := w^((1/4:ℝ)) ≤ leftExponent w R
    let tagCandidate {n : ℕ} (Y w Cs eta : ℝ) (lower width : Fin n → ℝ)
        (label : ℕ → Fin n) (a : ℕ → ℤ) (p : ℕ) : Option (Fin n × ℚ) :=
      if p ∈ primeBin (lower (label p)) (width (label p)) ∧ searchBin w (lower (label p)) then
        match owner Y w Cs eta (lower (label p)) (width (label p)) a with
        | none => none
        | some q => if aligns a q p then some (label p,q) else none
      else none
    let sourceTag {n : ℕ} (Y w Cs eta : ℝ) (lower width : Fin n → ℝ)
        (label : ℕ → Fin n) (a : ℕ → ℤ) (ps : List ℕ) : Option (Tag n) :=
      firstTag (tagCandidate Y w Cs eta lower width label a) ps
    let Vertex := Node × Finset ℕ × Finset ℕ × List ℕ × ℝ
    let child (w : ℝ) (v : Vertex) (p : ℕ) : Vertex :=
      ⟨step w v.1 p,insert p v.2.1,v.2.2.1.filter (fun q => q < p),v.2.2.2.1++[p],v.2.2.2.2/(p:ℝ)⟩
    let includedPrimes (w : ℝ) (v : Vertex) : Finset ℕ :=
      v.2.2.1.filter fun p => childAdmitted v.1.1 v.1.2.2.1 (primeExponent w p)
    let countSurvivors (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ) (v : Vertex) : ℝ :=
      ((survivors (residueCandidates Y v.2.1 small a) v.2.2.1 (residueBad a)).card : ℝ)
    let referenceValue (w : ℝ) (v : Vertex) : ℝ :=
      v.2.2.2.2*referencePolynomial w v.2.2.1 v.1.1 v.1.2.2.1
    have lowerStop (stop : List ℕ → Prop) (v : Vertex) : Prop :=
      v.1.1 = false ∧ stop v.2.2.2.1
    let after (w : ℝ) (v : Vertex) (ps : List ℕ) : Vertex :=
      List.rec (motive := fun _ : List ℕ => Vertex → Vertex)
        (fun u => u) (fun p _ ih u => ih (child w u p)) ps v
    let childrenTraces (P : Finset ℕ) (T : ℕ → Finset (List ℕ)) : Finset (List ℕ) :=
      P.biUnion (fun p => (T p).image (List.cons p))
    let traces (w : ℝ) (stop : List ℕ → Prop) (n : ℕ) (v : Vertex) :
        Finset (List ℕ) × Finset (List ℕ) :=
      Nat.rec (motive := fun _ => Vertex → Finset (List ℕ) × Finset (List ℕ))
        (fun u => if lowerStop stop u then (∅,{[]}) else ({[]},∅))
        (fun _ ih u => if lowerStop stop u then (∅,{[]}) else
          (insert [] (childrenTraces (includedPrimes w u) (fun p => (ih (child w u p)).1)),
            childrenTraces (includedPrimes w u) (fun p => (ih (child w u p)).2))) n v
    let expanded (w : ℝ) (stop : List ℕ → Prop) (n : ℕ) (v : Vertex) : Finset (List ℕ) :=
      (traces w stop n v).1
    let stopped (w : ℝ) (stop : List ℕ → Prop) (n : ℕ) (v : Vertex) : Finset (List ℕ) :=
      (traces w stop n v).2
    let rootVertex (z : Node) (H P : Finset ℕ) (mu : ℝ) : Vertex :=
      ⟨z,H,P,[],mu⟩
    let sourceClass (a : ℕ → ℕ) (p : ℕ) : ℤ := a p
    let representative {n : ℕ} (w : ℝ) (lower width : Fin n → ℝ)
        (label : ℕ → Fin n) (p : ℕ) : ℝ := rightExponent w (lower (label p)) (width (label p))
    let boxed {n : ℕ} (lower width : Fin n → ℝ) (label : ℕ → Fin n) (ps : List ℕ) : Prop :=
      ∀ p ∈ ps,p ∈ primeBin (lower (label p)) (width (label p))
    let representativeSafe (w : ℝ) (rep : ℕ → ℝ) (z : Node) (Delta : ℝ) (ps : List ℕ) : Prop :=
      ∀ qs ∈ ps.inits,qs ≠ [] → (terminal w z qs).1 = false →
        sourceHeight (rep (qs.getLastD 0))+3*Delta ≤ representativeGap rep z.2.2.1 qs
    let representativeWindow (rep : ℕ → ℝ) (z : Node) (b₀ b₁ : ℝ) (ps : List ℕ) : Prop :=
      b₀ ≤ rep (ps.getLastD 0) ∧ rep (ps.getLastD 0) ≤ b₁ ∧
        206/100 ≤ representativeGap rep z.2.2.1 ps/rep (ps.getLastD 0) ∧
        representativeGap rep z.2.2.1 ps/rep (ps.getLastD 0) ≤ 216/100
    let stopCandidate {n : ℕ} (Y : ℕ) (w Cs eta Clen B xi b₀ b₁ : ℝ)
        (lower width : Fin n → ℝ) (label : ℕ → Fin n) (a : ℕ → ℕ) (z : Node) (ps : List ℕ) : Prop :=
      ps ≠ [] ∧ (ps.length:ℝ) ≤ Clen*Real.log B ∧ boxed lower width label ps ∧
        representativeSafe w (representative w lower width label) z (2*Clen*xi) ps ∧
        representativeWindow (representative w lower width label) z b₀ b₁ ps ∧
        ∃ t : Tag n,sourceTag (Y:ℝ) w Cs eta lower width label (sourceClass a) ps = some t ∧
          (ps.map label).count t.2.1 = 1 ∧ ∀ p ∈ ps,aligns (sourceClass a) t.2.2 p
    let binCount (w z xi : ℝ) : ℕ := ⌈Real.log (z/w)/Real.log (1+xi)⌉₊
    let logWidth (w z xi : ℝ) : ℝ := Real.log (z/w)/(binCount w z xi:ℝ)
    let effectiveWidth (w z xi : ℝ) : ℝ := Real.exp (logWidth w z xi)-1
    let endpoint (w z xi : ℝ) (k : ℕ) : ℝ := w*Real.exp ((k:ℝ)*logWidth w z xi)
    let lower (w z xi : ℝ) (i : Fin (binCount w z xi)) : ℝ := endpoint w z xi i.1
    let width (w z xi : ℝ) (_i : Fin (binCount w z xi)) : ℝ := effectiveWidth w z xi
    let coordinate (w z xi : ℝ) (p : ℕ) : ℝ := Real.log ((p:ℝ)/w)/logWidth w z xi
    let index (w z xi : ℝ) (p : ℕ) : ℕ :=
      min (binCount w z xi-1) (⌈coordinate w z xi p⌉₊-1)
    let label {w z xi : ℝ} (hw : 0 < w) (hwz : w < z) (hxi : 0 < xi)
        (p : ℕ) : Fin (binCount w z xi) := ⟨index w z xi p,by
          have hn : 0 < binCount w z xi := Nat.ceil_pos.mpr (div_pos
            (Real.log_pos ((one_lt_div hw).mpr hwz)) (Real.log_pos (by linarith)))
          have hm : index w z xi p ≤ binCount w z xi-1 := min_le_left _ _
          omega⟩
    let sourcePrimeSet (w z : ℝ) : Finset ℕ := Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w⌋₊
    let sourceW (z : ℝ) : ℝ := Real.log z/(Real.log (Real.log z))^2
    let sourceB (z : ℝ) : ℝ := Real.log z/Real.log (sourceW z)
    let sourceY (z : ℝ) : ℕ := ⌊z^2/(Real.log z)^2⌋₊
    let sourceRootGap (a z : ℝ) : ℝ :=
      Real.log (sourceY z : ℝ)/Real.log (sourceW z)-a+2
    let sourceRootNode (a z : ℝ) : Node :=
      ⟨false,sourceRootGap a z/sourceB z,sourceRootGap a z,sourceB z,true⟩
    let relativeCountError (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ) (V0 : ℝ) (d : ℕ) : ℝ :=
      (modulusCount Y small a d:ℝ)/(((Y:ℝ)/(d:ℝ))*V0)-1
    let wordCountError (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ) (V0 : ℝ) (ps : List ℕ) : ℝ :=
      relativeCountError Y small a V0 ps.prod
    let badCompactWords (w K eps : ℝ) (Y : ℕ) (small : Finset ℕ) (a : ℕ → ℕ) (V0 : ℝ)
        (z : Node) (F : Finset (List ℕ)) : Finset (List ℕ) :=
      F.filter (fun ps => (terminal w z ps).2.2.1 ≤ K ∧ eps < |wordCountError Y small a V0 ps|)
    ∀ (aStar d eta : ℝ) (ha : 0 < aStar) (hd : 0 < d) (heta : 0 < eta),
        ∃ Cbad K₀ : ℝ,0 < Cbad ∧ 3 ≤ K₀ ∧ ∀ K : ℝ,K₀ ≤ K →
          ∃ Csmall B₀ w₀ : ℝ,0 < Csmall ∧ 3 ≤ B₀ ∧ 1 < w₀ ∧
          ∀ B w top : ℝ,B₀ ≤ B → w₀ ≤ w → w < top → Real.log B ≤ d*Real.log w →
          ∀ Y : ℕ,0 < Y → ∀ z : Node,z.2.2.1=Real.log (Y:ℝ)/Real.log w-aStar+2 →
          z.1=false → 199/100 ≤ z.2.1 → z.2.1 ≤ 23/10 → Consistent z → z.2.2.2.1=B → z.2.2.2.2=true → w^B=top →
          ∀ residue : ℕ → ℕ,∀ eps : ℝ,0 ≤ eps → ∀ stop : List ℕ → Prop,
          let P := sourcePrimeSet w top
          let small := cutoffPrimes ⌊w⌋₊
          let V0 := smallEuler ⌊w⌋₊
          let v := rootVertex z ∅ P ((Y:ℝ)*V0)
          B^2*referencePolynomial w P z.1 z.2.2.1+
            (B^2/((Y:ℝ)*V0))*(∑ ps∈stopped w stop P.card v,
              (countSurvivors Y small residue (after w v ps)-referenceValue w (after w v ps))) -
            eta-Csmall*eps-Cbad*(B^2*(∑ ps∈badCompactWords w K eps Y small residue V0 z (expanded w stop P.card v),prefixWeight ps)) ≤
            (B^2/((Y:ℝ)*V0))*countSurvivors Y small residue v) :=
  ⟨_,Iff.rfl⟩
end

def H1 : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, 2 ≤ x →
        |Chebyshev.psi x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x))) →
  Classical.choose spec_source_root_polynomial_margin

def H2 : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, 2 ≤ x →
        |Chebyshev.psi x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x))) →
  (∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ (q : ℕ) (r : ℤ), 0 < q → IsCoprime r (q:ℤ) →
      (q:ℝ) ≤ Real.exp (c*(Real.log X)^((1:ℝ)/3)) →
      |(((Finset.range (⌊max (0+X) 0⌋₊+1)).filter (fun p : ℕ =>
        p.Prime ∧ 0 < (p:ℝ) ∧ (p:ℝ) ≤ 0+X ∧ Int.ModEq (q:ℤ) (p:ℤ) r)).card:ℝ)-
        (∫ t in (2:ℝ)..X, 1 / Real.log t)/(q.totient:ℝ)| ≤
        C*X*Real.exp (-c*(Real.log X)^((1:ℝ)/3))) →
  Classical.choose spec_source_raw_box_factory

def H3 : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, 2 ≤ x →
        |Chebyshev.psi x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x))) →
  (∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ (q : ℕ) (r : ℤ), 0 < q → IsCoprime r (q:ℤ) →
      (q:ℝ) ≤ Real.exp (c*(Real.log X)^((1:ℝ)/3)) →
      |(((Finset.range (⌊max (0+X) 0⌋₊+1)).filter (fun p : ℕ =>
        p.Prime ∧ 0 < (p:ℝ) ∧ (p:ℝ) ≤ 0+X ∧ Int.ModEq (q:ℤ) (p:ℤ) r)).card:ℝ)-
        (∫ t in (2:ℝ)..X, 1 / Real.log t)/(q.totient:ℝ)| ≤
        C*X*Real.exp (-c*(Real.log X)^((1:ℝ)/3))) →
  Classical.choose spec_source_stopped_correction ∧ Classical.choose spec_stopped_error_reduction

def H4 : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, 2 ≤ x →
        |Chebyshev.psi x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x))) →
  (∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ (q : ℕ) (r : ℤ), 0 < q → IsCoprime r (q:ℤ) →
      (q:ℝ) ≤ Real.exp (c*(Real.log X)^((1:ℝ)/3)) →
      |(((Finset.range (⌊max (0+X) 0⌋₊+1)).filter (fun p : ℕ =>
        p.Prime ∧ 0 < (p:ℝ) ∧ (p:ℝ) ≤ 0+X ∧ Int.ModEq (q:ℤ) (p:ℤ) r)).card:ℝ)-
        (∫ t in (2:ℝ)..X, 1 / Real.log t)/(q.totient:ℝ)| ≤
        C*X*Real.exp (-c*(Real.log X)^((1:ℝ)/3))) →
  Classical.choose spec_source_root_polynomial_margin →
  Classical.choose spec_source_raw_box_factory →
  Classical.choose spec_source_stopped_correction →
  Classical.choose spec_stopped_error_reduction →
  ∀ᶠ k : ℕ in Filter.atTop,
    ∃ m : ℕ, (∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n) ∧ (m : ℝ) ≤ (1 : ℝ) * (k : ℝ) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_erdos_970_R2.H3 := by
  intro hM hB hC hT hp ha
  obtain ⟨hS,hE⟩ := hC hp ha
  exact hT hp ha (hM hp) (hB hp ha) hS hE
end OMA.R_erdos_970_R2_H3_R1
