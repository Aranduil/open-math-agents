import OMAReductions.R_mo_515583_R1

namespace OMA.R_mo_515583_R1_H4_R1
open Finset MvPolynomial

def H1 : Prop :=
  let V:=MvPolynomial ℕ+ ℚ
  let w:=fun k:ℕ+ => (k:ℕ)
  let D:=fun (k:ℤ) (f:V) => let j:=k.natAbs.toPNat'; if k<0 then X j*f else if 0<k then (k:ℚ) • pderiv j f else 0
  let op:=fun (a:V) (r:ℤ) (f:V) => ∑ m ∈ a.support, coeff m a •
    let u:=m.toMultiset.toList
    ∑ᶠ v ∈ {v:List ℤ | v.length=u.length ∧ (∀ k ∈ v,k≠0) ∧ v.sum= -r},
      (((u.zipWith (fun (i:ℕ+) (k:ℤ) => if 0≤(i:ℤ)-1 then Ring.choose (-k-1) ((i:ℤ)-1).toNat else 0) v).prod:ℤ):ℚ) •
      (v.filter (·<0)).foldr D ((v.filter (0<·)).foldr D f)
  ∀ (h:ℕ) (a b:V), 1≤h → b ∈ weightedHomogeneousSubmodule ℚ w h →
    let p:=fun j => weightedHomogeneousComponent w j a
    a=∑ j ∈ range (h+1),p j → ∀ (n:ℕ) (f:V),f ∈ weightedHomogeneousSubmodule ℚ w n →
      let I:=range (2*h+1)
      let t:=fun i:ℕ => ∑ j ∈ range (h+1),((j+h).choose i:ℚ) • p j
      let Q:=fun s:ℤ => ∑ i ∈ I,(-1:ℚ)^i • op (t i) (s-h+i) (op b (h-s-i) f)
      (∀ s:ℤ,Q s=∑ i ∈ I,(-1:ℚ)^i • op b (h-s-i) (op (t i) (s-h+i) f)) ∧
      (∀ s:ℤ,(n:ℤ)+h < |s| → Q s=0) ∧
      ∑ s ∈ Icc (-((n:ℤ)+h)) ((n:ℤ)+h), Q s=coeff 0 (op a (-(h:ℤ)) b) • f

def H2 : Prop :=
  (let V:=MvPolynomial ℕ+ ℚ
   let w:=fun k:ℕ+ => (k:ℕ)
   let D:=fun (k:ℤ) (f:V) => let j:=k.natAbs.toPNat'; if k<0 then X j*f else if 0<k then (k:ℚ) • pderiv j f else 0
   let op:=fun (a:V) (r:ℤ) (f:V) => ∑ m ∈ a.support, coeff m a •
     let u:=m.toMultiset.toList
     ∑ᶠ v ∈ {v:List ℤ | v.length=u.length ∧ (∀ k ∈ v,k≠0) ∧ v.sum= -r},
       (((u.zipWith (fun (i:ℕ+) (k:ℤ) => if 0≤(i:ℤ)-1 then Ring.choose (-k-1) ((i:ℤ)-1).toNat else 0) v).prod:ℤ):ℚ) •
       (v.filter (·<0)).foldr D ((v.filter (0<·)).foldr D f)
   ∀ (h:ℕ) (a b:V), 1≤h → b ∈ weightedHomogeneousSubmodule ℚ w h →
     let p:=fun j => weightedHomogeneousComponent w j a
     a=∑ j ∈ range (h+1),p j → ∀ (n:ℕ) (f:V),f ∈ weightedHomogeneousSubmodule ℚ w n →
       let I:=range (2*h+1)
       let t:=fun i:ℕ => ∑ j ∈ range (h+1),((j+h).choose i:ℚ) • p j
       let Q:=fun s:ℤ => ∑ i ∈ I,(-1:ℚ)^i • op (t i) (s-h+i) (op b (h-s-i) f)
       (∀ s:ℤ,Q s=∑ i ∈ I,(-1:ℚ)^i • op b (h-s-i) (op (t i) (s-h+i) f)) ∧
       (∀ s:ℤ,(n:ℤ)+h < |s| → Q s=0) ∧
       ∑ s ∈ Icc (-((n:ℤ)+h)) ((n:ℤ)+h), Q s=coeff 0 (op a (-(h:ℤ)) b) • f) →
  let F : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ f n => ∑ d ∈ n.divisors.filter (fun d => d * d ∣ n), d.divisors.card * f d)
  let W : ℕ → ℕ := fun x =>
    ∑ n ∈ Finset.Icc 1 x,
      (∑ p ∈ n.divisorsAntidiagonal,
        (p.2.divisorsAntidiagonal.filter fun q => p.1 < q.1 ∧ p.1 ≤ q.2).card) *
          F x.bits.length.bits.length n
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (C q : ℕ), ∀ x : ℕ,
    (W x).bits.length ≤ q * (x.bits.length + 2) ∧
      Nonempty (Turing.TM2OutputsInTime M.tm ((Nat.bits x).map M.inputAlphabet.symm)
        (some ((Nat.bits (W x)).map M.outputAlphabet.symm))
        ⌊(C : ℝ) * (2 : ℝ) ^ ((C : ℝ) * (Nat.bits x).length /
        Real.sqrt (Real.logb 2 ((Nat.bits x).length + 2)))⌋₊)
theorem main : H1 → H2 → OMA.R_mo_515583_R1.H4 := by
  intro h h'
  exact h' h

end OMA.R_mo_515583_R1_H4_R1
