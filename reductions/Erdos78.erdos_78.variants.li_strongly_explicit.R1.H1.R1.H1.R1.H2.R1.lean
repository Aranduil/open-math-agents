import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1
import Mathlib.Data.Nat.Log

/-!
# Leaf B (`R1.H1.R1.H1.R1.H2`): BDT16 / CZ15 conversion split

Splits `OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1.H2`
into four orthogonal hypotheses (`H1`: PT closure, `H2`: `Front 20000`, `H3`: small-bias walk graph, `H4`: explicit-graph conversion).
-/

namespace OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H2_R1

open Filter Finset ComplexityTheory BitstringEncoding

/-- Polynomial-time closure toolkit for `IsPolyTime`. -/
def H1 : Prop :=
  (∀ {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C],
    IsPolyTime (id : A → A) ∧ (∀ c : B, IsPolyTime fun _ : A => c) ∧
    IsPolyTime (@Prod.fst A B) ∧ IsPolyTime (@Prod.snd A B) ∧
    (∀ {g : B → C} {f : A → B}, IsPolyTime g → IsPolyTime f → IsPolyTime (g ∘ f)) ∧
    (∀ {f : A → B} {g : A → C}, IsPolyTime f → IsPolyTime g → IsPolyTime fun x => (f x, g x)) ∧
    (∀ {b : A → Bool} {f g : A → B}, IsPolyTime b → IsPolyTime f → IsPolyTime g → IsPolyTime fun x => if b x then f x else g x) ∧
    (∀ (l : A → ℕ) (p : A × ℕ × ℕ → ℕ), IsPolyTime l → IsPolyTime p →
      IsPolyTime fun s : A × ℕ × ℕ =>
        (fun t : A × ℕ × ℕ => (t.1, t.2.1 + 1, p t % 2 ^ (((bitEncode t.1).length + 1) ^ 2 + 2)))^[min (l s.1) (bitEncode s.1).length - s.2.1] s)) ∧
  IsPolyTime fun p : ℕ × ℕ =>
    (p.1 + p.2, p.1 - p.2, p.1 * p.2, p.1 / p.2, p.1 % p.2, p.1.size, decide (p.1 < p.2), decide (p.1 = p.2), p.1.testBit p.2)

/-- Explicit polynomial-time high-rate front (`Front 20000`). -/
def H2 : Prop :=
  let P {X Y} [BitstringEncoding X] [BitstringEncoding Y] (f:X→Y):=IsPolyTime f
  let L {X} [BitstringEncoding X] (x:X):=(bitEncode x).length
  let F:=Finset ℕ; let N2:=ℕ×ℕ; let N3:=ℕ×ℕ×ℕ
  ((∀ {A B C} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C], let K:=A×N2
  P (id:A→A) ∧ (∀ c:B, P fun _:A=>c) ∧ P (@Prod.fst A B) ∧ P (@Prod.snd A B) ∧
  (∀ {g:B→C} {f:A→B}, P g→P f→P (g∘f)) ∧ (∀ {f:A→B} {g:A→C}, P f→P g→P fun x=>(f x,g x)) ∧
  (∀ {b:A→Bool} {f g:A→B}, P b→P f→P g→P fun x=>if b x then f x else g x) ∧
  (∀ (l:A→ℕ) (p:K→ℕ), P l→P p→P fun s:K=>(fun t:K=>(t.1,t.2.1+1,p t%2^((L t.1+1)^2+2)))^[min (l s.1) (L s.1)-s.2.1] s)) ∧
  P fun p:N2=>(p.1+p.2,p.1-p.2,p.1*p.2,p.1/p.2,p.1%p.2,p.1.size,decide (p.1<p.2),decide (p.1=p.2),p.1.testBit p.2)) →
  (∃ (a D:ℕ), 1≤D ∧ ∃ (m:ℕ→ℕ) (f:N3→ℕ), P (fun z:ℕ=>m (Nat.log 2 z)) ∧ P f ∧
  ∀ᶠ w in atTop, 20000*Nat.log 2 w ≤ m w ∧ m w ≤ 4*a*Nat.log 2 w ∧ ∀ z, Nat.log 2 z=w →
  (∀ i<(w^(a+1))^2, ∀ j<D, f (z,i,j)<2^m w) ∧
  ∀ S:F, (∀ i∈S, i<(w^(a+1))^2)→w^a≤S.card→∃ j:Fin D, 2^(98*m w/100)≤(S.image fun i=>f (z,i,j.val)).card)

/-- Explicit small-bias walk composition producing a `3/w`-coverage bipartite graph. -/
def H3 : Prop :=
  let P {X Y} [BitstringEncoding X] [BitstringEncoding Y] (f:X→Y):=IsPolyTime f
  let L {X} [BitstringEncoding X] (x:X):=(bitEncode x).length
  let F:=Finset ℕ; let N2:=ℕ×ℕ; let N3:=ℕ×ℕ×ℕ; let Q:=fun w=>2^(2*3^Nat.clog 3 (256*Nat.clog 2 w)+6*3^Nat.clog 3 (256*Nat.clog 2 w))
  ((∀ {A B C} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C], let K:=A×N2
  P (id:A→A) ∧ (∀ c:B, P fun _:A=>c) ∧ P (@Prod.fst A B) ∧ P (@Prod.snd A B) ∧
  (∀ {g:B→C} {f:A→B}, P g→P f→P (g∘f)) ∧ (∀ {f:A→B} {g:A→C}, P f→P g→P fun x=>(f x,g x)) ∧
  (∀ {b:A→Bool} {f g:A→B}, P b→P f→P g→P fun x=>if b x then f x else g x) ∧
  (∀ (l:A→ℕ) (p:K→ℕ), P l→P p→P fun s:K=>(fun t:K=>(t.1,t.2.1+1,p t%2^((L t.1+1)^2+2)))^[min (l s.1) (L s.1)-s.2.1] s)) ∧
  P fun p:N2=>(p.1+p.2,p.1-p.2,p.1*p.2,p.1/p.2,p.1%p.2,p.1.size,decide (p.1<p.2),decide (p.1=p.2),p.1.testBit p.2)) →
  (∃ (a D:ℕ), 1≤D ∧ ∃ (m:ℕ→ℕ) (f:N3→ℕ), P (fun z:ℕ=>m (Nat.log 2 z)) ∧ P f ∧
  ∀ᶠ w in atTop, 20000*Nat.log 2 w ≤ m w ∧ m w ≤ 4*a*Nat.log 2 w ∧ ∀ z, Nat.log 2 z=w →
  (∀ i<(w^(a+1))^2, ∀ j<D, f (z,i,j)<2^m w) ∧
  ∀ S:F, (∀ i∈S, i<(w^(a+1))^2)→w^a≤S.card→∃ j:Fin D, 2^(98*m w/100)≤(S.image fun i=>f (z,i,j.val)).card) →
  (∃ (a k:ℕ), 1≤k ∧ ∃ (G:∀ w, Fin ((w^(a+1))^2)→Fin k→Fin (Q w)),
  (∀ᶠ w in atTop, ∀ P:Finset (Fin ((w^(a+1))^2)), w^a≤P.card →
    (3/(w:ℝ))*(Q w:ℝ)≤((P.biUnion fun i=>Finset.univ.image (G w i)).card:ℝ)) ∧
  (∃ g:N3→ℕ, P g ∧ ∀ z (i:Fin (((Nat.log 2 z)^(a+1))^2)) (c:Fin k), g (z,i.val,c.val)=(G (Nat.log 2 z) i c).val))

/-- Explicit bipartite graph with `3/w` neighbor coverage closes the two-source extractor conversion. -/
def H4 : Prop :=
  let P {X Y} [BitstringEncoding X] [BitstringEncoding Y] (f:X→Y):=IsPolyTime f
  let L {X} [BitstringEncoding X] (x:X):=(bitEncode x).length
  let F:=Finset ℕ; let N2:=ℕ×ℕ; let N3:=ℕ×ℕ×ℕ; let Q:=fun w=>2^(2*3^Nat.clog 3 (256*Nat.clog 2 w)+6*3^Nat.clog 3 (256*Nat.clog 2 w))
  ((∀ {A B C} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C], let K:=A×N2
  P (id:A→A) ∧ (∀ c:B, P fun _:A=>c) ∧ P (@Prod.fst A B) ∧ P (@Prod.snd A B) ∧
  (∀ {g:B→C} {f:A→B}, P g→P f→P (g∘f)) ∧ (∀ {f:A→B} {g:A→C}, P f→P g→P fun x=>(f x,g x)) ∧
  (∀ {b:A→Bool} {f g:A→B}, P b→P f→P g→P fun x=>if b x then f x else g x) ∧
  (∀ (l:A→ℕ) (p:K→ℕ), P l→P p→P fun s:K=>(fun t:K=>(t.1,t.2.1+1,p t%2^((L t.1+1)^2+2)))^[min (l s.1) (L s.1)-s.2.1] s)) ∧
  P fun p:N2=>(p.1+p.2,p.1-p.2,p.1*p.2,p.1/p.2,p.1%p.2,p.1.size,decide (p.1<p.2),decide (p.1=p.2),p.1.testBit p.2)) →
  (∃ (a k:ℕ), 1≤k ∧ ∃ (G:∀ w, Fin ((w^(a+1))^2)→Fin k→Fin (Q w)),
  (∀ᶠ w in atTop, ∀ P:Finset (Fin ((w^(a+1))^2)), w^a≤P.card →
    (3/(w:ℝ))*(Q w:ℝ)≤((P.biUnion fun i=>Finset.univ.image (G w i)).card:ℝ)) ∧
  (∃ g:N3→ℕ, P g ∧ ∀ z (i:Fin (((Nat.log 2 z)^(a+1))^2)) (c:Fin k), g (z,i.val,c.val)=(G (Nat.log 2 z) i c).val)) →
  ((∀ t c:ℕ, 1≤t→1≤c→∃ C:ℕ, 1≤C ∧ ∃ snm:N3→Bool, P snm ∧ ∀ᶠ w in atTop, let d:=C*Nat.clog 2 w
  ∀ A:F, (∀ a∈A, a<2^w)→w^C≤A.card→∀ (tamper:Fin t→Fin (2^d)→Fin (2^d)), (∀ i y, tamper i y≠y)→
  w^c*∑ y:Fin (2^d), ∑ v:Fin t→Bool, Int.natAbs (((A.filter fun x=>(∀ i, snm (2^w,x,(tamper i y).val)=v i) ∧ snm (2^w,x,y.val)=true).card:ℤ)-
  ((A.filter fun x=>(∀ i, snm (2^w,x,(tamper i y).val)=v i) ∧ snm (2^w,x,y.val)=false).card:ℤ))≤2*A.card*2^d)→
  ∃ D:ℕ, ∃ f:N3→Bool, P f ∧ ∀ᶠ w in atTop, ∀ A B:F, (∀ a∈A, a<2^w)→(∀ b∈B, b<2^w)→w^D≤A.card→w^D≤B.card→
  ∀ c:Bool, A.card*B.card≤4*((A×ˢB).filter fun z=>f (2^w,z.1,z.2)=c).card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1.H2 :=
  fun h1 h2 h3 h4 => h4 h1 (h3 h1 (h2 h1))

end OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H2_R1
