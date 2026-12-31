import OMAStatements.S_mo_464189_c2
import Mathlib

-- Reduction mo-464189-c2.R1
-- Credit: @GearoidDC
-- The strip argument follows the observation in MathOverflow question 464189.
-- https://mathoverflow.net/questions/464189#comment1205334_464189
-- Based on work by OpenAI and @laurilehtinen (Apache-2.0).
-- https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis
-- https://github.com/lefttosolve2/open-math-agents/blob/a7bb6f5145b4ad124faca02cf81d039df9d17be6/reductions/ERH.extended_riemann_hypothesis.R1.H2.R4.H2.R1.H2.R2.lean
-- Related profile and residue argument from my P-0117 reduction
-- https://github.com/lefttosolve2/open-math-agents/pull/406924
/- Distinct zeros at one positive ordinate. We use four inputs. H1 allows
   arbitrary bounded real coefficients on the finite integer tables. Rounding
   and rescaling link this formulation to the dyadic obstruction. H2 supplies
   the profile. H3 and H4 use comparison of Frobenius residues to locate
   the zeros. Only equality of points is needed, with no simplicity claim. -/
namespace OMA.R_mo_464189_c2_R1
open IsDedekindDomain NumberField Real MeasureTheory
open scoped Classical
open OMA.S_mo_464189_c2

/-- Obstruction to approximation even with bounded real scalar factors. -/
def H1 : Prop :=
  ¬ (∀ B D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in Filter.atTop,
    let L := fun n : ℕ => Fin (2 ^ n)
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℝ)
      (a b c d : (k : Fin r) → L w → L (u k) → L (v k) → ℤ),
      r ≤ 2 ^ (w / D) ∧ (∀ k, u k + v k ≤ w) ∧
      (∀ k, |e k| ≤ 2 ^ (C * w) ∧
        (∀ x i j, |a k x i j| ≤ 2 ^ (C * w)) ∧
        (∀ x i j, |b k x i j| ≤ 2 ^ (C * w)) ∧
        (∀ x i j, |c k x i j| ≤ 2 ^ (C * w)) ∧
        (∀ x i j, |d k x i j| ≤ 2 ^ (C * w))) ∧
      ∀ x₁ x₂ x₃ x₄ : L w, ∃ z : ℤ,
        |(if x₁ = x₃ ∧ x₂ = x₄ then (1 : ℝ) else 0)
         - (∑ k, e k * ↑(∑ i, ∑ j, ∑ m, ∑ n,
           a k x₁ i n * b k x₂ i m * c k x₃ j m * d k x₄ j n : ℤ))
         - 2 ^ (B * w) * z| ≤ (2 ^ (B * w))⁻¹)

/-- Transfer the real obstruction to a multiplicative profile over number fields. -/
def H2 : Prop :=
  (¬ (∀ B D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in Filter.atTop,
    let L := fun n : ℕ => Fin (2 ^ n)
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℝ)
      (a b c d : (k : Fin r) → L w → L (u k) → L (v k) → ℤ),
      r ≤ 2 ^ (w / D) ∧ (∀ k, u k + v k ≤ w) ∧
      (∀ k, |e k| ≤ 2 ^ (C * w) ∧
        (∀ x i j, |a k x i j| ≤ 2 ^ (C * w)) ∧
        (∀ x i j, |b k x i j| ≤ 2 ^ (C * w)) ∧
        (∀ x i j, |c k x i j| ≤ 2 ^ (C * w)) ∧
        (∀ x i j, |d k x i j| ≤ 2 ^ (C * w))) ∧
      ∀ x₁ x₂ x₃ x₄ : L w, ∃ z : ℤ,
        |(if x₁ = x₃ ∧ x₂ = x₄ then (1 : ℝ) else 0)
         - (∑ k, e k * ↑(∑ i, ∑ j, ∑ m, ∑ n,
           a k x₁ i n * b k x₂ i m * c k x₃ j m * d k x₄ j n : ℤ))
         - 2 ^ (B * w) * z| ≤ (2 ^ (B * w))⁻¹)) →
  ∀(K:Subfield ℂ)[NumberField K],Complex.I∈K→
  let P:=EuclideanSpace ℝ (Fin 2)
  let L:=fun X:Type=>P→X→X→Prop
  let G:=fun {X}(l:L X)=>Finite X∧Nonempty X∧(∀s, Equivalence (l s))∧
  (∀x y,(∀s,l s x y)→x=y)∧(∀f:P→X,∃x,∀s,l s x (f s))
  ∃ v:∀{X},L X→(X→ℂ)→ℝ,
  (∀{X} (l:L X),G l→v l 0=0∧(∀t,0≤v l t)∧
  (∀{Y} (m:L Y),G m→∀ (t:X→ℂ) (c:ℂ) (S:Finset P) (f:P→X→Y→ℂ),
  (∀s x y a b,l s x y→m s a b→f s x a=f s y b)→
  v m (fun y=>∑ᶠ x,t x*(c*∏s∈S,f s x y))≤v l t)∧
  (∀t:X→K,t≠0→(∀x,IsIntegral ℤ (t x))→
  ¬∀n:ℕ,∃e:(Fin n→X)→K,
  (∀w:InfinitePlace K,sqrt (∑ᶠ x,w (e x)^2)≤exp (-(n:ℝ)))∧
  v (fun s (x y:Fin n→X)=>∀i,l s (x i) (y i)) (fun x=>((∏i,t (x i))-e x:K))≤
  exp (n*(log (v l (K.subtype ∘ t))-1)))∧
  ∀ t (a:ℝ),0<a→v (fun s x y=>∀z:P,a•z=s→l z x y) t=(v l t)^a)∧
  (∀{I} [Fintype I] {X:I→Type} (l:∀i,L (X i)) (t:∀i,X i→ℂ),
  (∀i,G (l i))→v (fun s (x y:∀i,X i)=>∀i,l i s (x i) (y i))
  (fun x=>∏i,t i (x i))=∏i,v (l i) (t i))∧
  (∀S:Finset P,∃c:ℝ,0≤c∧∀{X} (l:L X),G l→(∀s∉S,∀x y,l s x y)→
  ∀{I:Type} [Fintype I] [Nonempty I] (t:I→X→ℂ),∃i,v l (∑j,t j)≤v l (t i)*2^(c*logb 2 (Nat.card I)))∧
  ∀a b:P,v (fun s (x y:Bool×Bool)=>(s=a→x.1=y.1)∧(s=b→x.2=y.2))
  (fun x=>if x.1=x.2 then 1 else 0)=2^dist a b

/-- The profile and principal unramified primes give Frobenius residue cancellation. -/
def H3 : Prop :=
  (∀(K:Subfield ℂ)[NumberField K],Complex.I∈K→
  let P:=EuclideanSpace ℝ (Fin 2)
  let L:=fun X:Type=>P→X→X→Prop
  let G:=fun {X}(l:L X)=>Finite X∧Nonempty X∧(∀s, Equivalence (l s))∧
  (∀x y,(∀s,l s x y)→x=y)∧(∀f:P→X,∃x,∀s,l s x (f s))
  ∃ v:∀{X},L X→(X→ℂ)→ℝ,
  (∀{X} (l:L X),G l→v l 0=0∧(∀t,0≤v l t)∧
  (∀{Y} (m:L Y),G m→∀ (t:X→ℂ) (c:ℂ) (S:Finset P) (f:P→X→Y→ℂ),
  (∀s x y a b,l s x y→m s a b→f s x a=f s y b)→
  v m (fun y=>∑ᶠ x,t x*(c*∏s∈S,f s x y))≤v l t)∧
  (∀t:X→K,t≠0→(∀x,IsIntegral ℤ (t x))→
  ¬∀n:ℕ,∃e:(Fin n→X)→K,
  (∀w:InfinitePlace K,sqrt (∑ᶠ x,w (e x)^2)≤exp (-(n:ℝ)))∧
  v (fun s (x y:Fin n→X)=>∀i,l s (x i) (y i)) (fun x=>((∏i,t (x i))-e x:K))≤
  exp (n*(log (v l (K.subtype ∘ t))-1)))∧
  ∀ t (a:ℝ),0<a→v (fun s x y=>∀z:P,a•z=s→l z x y) t=(v l t)^a)∧
  (∀{I} [Fintype I] {X:I→Type} (l:∀i,L (X i)) (t:∀i,X i→ℂ),
  (∀i,G (l i))→v (fun s (x y:∀i,X i)=>∀i,l i s (x i) (y i))
  (fun x=>∏i,t i (x i))=∏i,v (l i) (t i))∧
  (∀S:Finset P,∃c:ℝ,0≤c∧∀{X} (l:L X),G l→(∀s∉S,∀x y,l s x y)→
  ∀{I:Type} [Fintype I] [Nonempty I] (t:I→X→ℂ),∃i,v l (∑j,t j)≤v l (t i)*2^(c*logb 2 (Nat.card I)))∧
  ∀a b:P,v (fun s (x y:Bool×Bool)=>(s=a→x.1=y.1)∧(s=b→x.2=y.2))
  (fun x=>if x.1=x.2 then 1 else 0)=2^dist a b) →
  (∀ (K:Type) [Field K] [NumberField K] (n:ℕ),∃v:HeightOneSpectrum (𝓞 K),let I:=v.asIdeal
  I.IsPrincipal∧I.ramificationIdx ℤ=1∧I.absNorm.Prime∧n<I.absNorm) →
  ∀(K:Type)[Field K][NumberField K][IsGalois ℚ K][Fintype Gal(K/ℚ)]
  (r:Gal(K/ℚ)→ℂ→ℂ)(w:Gal(K/ℚ)→Nat.Primes→ℝ),
  let d:=Module.finrank ℚ K
  (∀g p,w g p=(∑ᶠ v:HeightOneSpectrum (𝓞 K),let I:=v.asIdeal
  if (p.val:𝓞 K)∈I∧I.ramificationIdx ℤ=1∧∀x:𝓞 K,g•x-x^p.val∈I
  then (I.inertiaDeg ℤ:ℝ)/d else 0)*(((p.val:ℝ)-1)/p.val^2*log p.val))→
  (∀g,(∀z:ℂ,z.re=1→ r g z=if z=1 then 1/(d:ℂ) else 0)∧∃F:ℂ→ℂ,
  (∀z:ℂ,1/2<z.re→AnalyticAt ℂ (fun s=>F s-r g z/(s-z)) z) ∧
  ∀z:ℂ,1<z.re→ r g z=0∧HasSum (fun p=>(w g p:ℂ)*Complex.exp ((1-z)*↑(log p.val))) (F z))→
  (∀x:ℝ,1/2<x→x<1→∑g,r g x=0)→
  ∀g(z:ℂ),1/2<z.re→z.re<1→ r g z=0

/-- From the residue implication to the real parts of zeros inside the strip. -/
def H4 : Prop :=
  ((∀ (K:Type) [Field K] [NumberField K] (n:ℕ),∃v:HeightOneSpectrum (𝓞 K),let I:=v.asIdeal
  I.IsPrincipal∧I.ramificationIdx ℤ=1∧I.absNorm.Prime∧n<I.absNorm) →
  ∀(K:Type)[Field K][NumberField K][IsGalois ℚ K][Fintype Gal(K/ℚ)]
  (r:Gal(K/ℚ)→ℂ→ℂ)(w:Gal(K/ℚ)→Nat.Primes→ℝ),
  let d:=Module.finrank ℚ K
  (∀g p,w g p=(∑ᶠ v:HeightOneSpectrum (𝓞 K),let I:=v.asIdeal
  if (p.val:𝓞 K)∈I∧I.ramificationIdx ℤ=1∧∀x:𝓞 K,g•x-x^p.val∈I
  then (I.inertiaDeg ℤ:ℝ)/d else 0)*(((p.val:ℝ)-1)/p.val^2*log p.val))→
  (∀g,(∀z:ℂ,z.re=1→ r g z=if z=1 then 1/(d:ℂ) else 0)∧∃F:ℂ→ℂ,
  (∀z:ℂ,1/2<z.re→AnalyticAt ℂ (fun s=>F s-r g z/(s-z)) z) ∧
  ∀z:ℂ,1<z.re→ r g z=0∧HasSum (fun p=>(w g p:ℂ)*Complex.exp ((1-z)*↑(log p.val))) (F z))→
  (∀x:ℝ,1/2<x→x<1→∑g,r g x=0)→
  ∀g(z:ℂ),1/2<z.re→z.re<1→ r g z=0) →
  ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_464189_c2.main := by
  intro obstruction transfer residues locate t _ z w
  have line (x : ZerosAt t) : x.val.re = 1 / 2 :=
    locate (residues (transfer obstruction)) x.val x.property.1 x.property.2.1
      x.property.2.2.2
  exact Subtype.ext (Complex.ext ((line z).trans (line w).symm)
    (z.property.2.2.1.trans w.property.2.2.1.symm))

end OMA.R_mo_464189_c2_R1
