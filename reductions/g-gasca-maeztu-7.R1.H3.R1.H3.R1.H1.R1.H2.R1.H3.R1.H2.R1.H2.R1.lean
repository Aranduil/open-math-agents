import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# The dense two-pencil grid and residual incidences

Let B be the distinct lines in the twelve matching covers. Give each residual
point the sum of the residual occupancies of the lines of B through it.
The ten weights sum to the sum of squared residual occupancies.
We isolate a lower bound of six at every point. Repeated hits sharpen it.
At least three points have weight at least seven, giving a total of at least 63.
Every line meeting the residual has at most twice its residual occupancy
in users across the two six-point rows. The second step is to rule out a dense grid satisfying all these constraints.

Degree-seven statement by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  ∀ X : Finset (ℝ×ℝ), IsGC 7 X →
    let P := ℝ×ℝ
    let line := fun l : Finset P => ∃ z : ℝ×ℝ×ℝ, (z.1≠0 ∨ z.2.1≠0) ∧
      l = X.filter fun p => z.1*p.1 + z.2.1*p.2 + z.2.2 = 0
    (∀ l,line l → l.card≤7) →
    ∀ a b c d, line a → line b → line c → line d →
    a.card=7 → b.card=7 → c.card=6 → d.card=6 →
    Disjoint a b → Disjoint (a ∪ b) (c ∪ d) → Disjoint c d →
    let U := X \ (a ∪ b)
    let Z := X \ ((a ∪ b) ∪ (c ∪ d))
    ∀ T : P → Finset (P×P), (∀ x,T x ⊆ a ×ˢ b) →
    let L := fun e : P×P => insert e.1 (insert e.2 (U.filter fun y => e ∈ T y))
    (∀ e ∈ a ×ˢ b,line (L e)) →
    ∀ F : P → Finset (P×P),
    (∀ x ∈ c ∪ d,(∃ f : P → P, a.image f=b ∧ F x=a.image fun p => (p,f p)) ∧
      ∀ z ∈ U,(∃ e ∈ F x,e ∈ T z) ↔ z ≠ x) →
    (∀ l m n,line l → line m → line n → l.card=7 → m.card=7 → n.card=7 →
      Disjoint l m → Disjoint l n → m=n) →
    (∀ l ∈ ({c,d} : Finset _), ∀ x ∈ l, ∀ y ∈ c ∪ d, x ≠ y → F x ∩ F y ⊆ l.biUnion T) →
    let S := fun x => (F x).image L
    let B := (c ∪ d).biUnion S
    let W := fun z => ∑ l ∈ B.filter (fun l => z ∈ l), (Z ∩ l).card
    let nu := fun (E l : Finset P) => (E.filter fun x => l ∈ S x).card
    let rep := fun (E : Finset P) (z : P) => (E.filter fun x =>
      ¬ ∃ k ∈ S x, z ∈ k ∧ ∀ l ∈ S x, z ∈ l → l = k).card
    (∀ l ∈ B, 0 < (Z ∩ l).card → nu c l + nu d l ≤ 2 * (Z ∩ l).card) ∧
    (∀ z ∈ Z, 12 + rep c z + rep d z ≤ 2 * W z) ∧
    (3 ≤ (Z.filter fun z => 6 < W z).card)

def H2 : Prop :=
  ∀ X:Finset (ℝ×ℝ),IsGC 7 X→
  let P:=ℝ×ℝ
  let ln:=fun l:Finset P=>∃ z:ℝ×ℝ×ℝ,
    (z.1≠0∨z.2.1≠0)∧l=X.filter (fun p=>z.1*p.1+z.2.1*p.2+z.2.2=0)
  (∀ l,ln l→l.card≤7)→
  (∀ l m n,ln l→ln m→ln n→l.card=7→m.card=7→n.card=7→
    Disjoint l m→Disjoint l n→m=n)→
  ∀ a b c d,ln a→ln b→ln c→ln d→
  a.card=7→b.card=7→c.card=6→d.card=6→
  Disjoint a b→Disjoint (a∪b) (c∪d)→Disjoint c d→
  let U:=X \ (a∪b)
  let D:=({c,d}:Finset _)
  ∀ s t u v:P→ℝ,Set.InjOn s ↑a→Set.InjOn t ↑b→
  Set.InjOn (fun y=>(u y,v y)) ↑U→(∀ y∈U,u y≠0)→
  (∀ p∈a,∀ q∈b,let W:=U.filter fun y=>t q=u y*s p+v y
    W.card≤5∧ln (insert p (insert q W)))→
  (∀ l∈D,∃ r w:ℝ,(∀ p∈a,s p≠r)∧
    (∀ q∈b,t q≠w)∧∀ y∈U,y∈l ↔ w=u y*r+v y)→
  let T:=fun y=>(a×ˢ b).filter fun e=>t e.2=u y*s e.1+v y
  ∀ F:P→Finset (P×P),
  (∀ x∈c∪d,(∃ f:P→P,a.image f=b∧F x=a.image fun p=>(p,f p))∧
    ∀ z∈U,(∃ e∈F x,e∈T z) ↔ z≠x)→
  (∀ l∈D,∀ x∈l,∀ y∈c∪d,x≠y→
    F x∩F y⊆l.biUnion T)→
  (∀ l∈D,∀ z∈U \ l,2≤(T z∩l.biUnion F).card)→
  (∀ l∈D,∀ x∈l,∀ y∈c∪d,x≠y→
    ∀ S⊆F x∩F y,S.card+(l.filter fun z=>S⊆F z).card≤6)→
  (∀ l∈D,∃ k m:ℝ,∀ f:P→P,a.image f=b→
    (∀ y∈l,∃ p∈a,t (f p)=u y*s p+v y)→
    ∃ e∈a,t (f e)=k*s e+m∧
    ∀ p∈a,p≠e→∃ y∈l,t (f p)=u y*s p+v y)→
  let Z:=X \ ((a∪b)∪(c∪d))
  let L:=fun e:P×P=>insert e.1 (insert e.2 (U.filter fun y=>e∈T y))
  let j:=fun (l:Finset P) (e:P×P)=>(l.filter fun x=>e∈F x).card
  (∀ e∈a×ˢ b,
    let m:=j c e
    let n:=j d e
    let r:=(Z∩L e).card
    m≤r+1∧n≤r+1∧m+n≤5∧
    (0 < m→0 < n→m≤3∧n≤3∧(r≤2→m≤2∧n≤2)))→
  (∀ z∈U,
    let V:=T z∩(c∪d).biUnion F
    3≤V.card∧(z ∉ c∪d→V.card=3→ ∀ i∈V,2≤j (c∪d) i))→(
  let S:=fun x=>(F x).image L
  let B:=(c∪d).biUnion S
  let W:=fun z=>∑ l∈B.filter (fun l=>z∈l),(Z∩l).card
  let nu:=fun (E l:Finset P)=>(E.filter fun x=>l∈S x).card
  let R:=fun (E:Finset P) (z:P)=>(E.filter fun x =>
    ¬ ∃ k∈S x,z∈k∧∀ l∈S x,z∈l→l=k).card
  (∀ l∈B,0 < (Z∩l).card→nu c l+nu d l≤2*(Z∩l).card)∧
  (∀ z∈Z,12+R c z+R d z≤2*W z)∧
  (3≤(Z.filter fun z=>6 < W z).card))→False


theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro cost dense X gc P line cap unique a b c d la lb lc ld na nb nc nd ab gap cd
    U D s t u v ai bi inj nz cell centre T F picked share used bounds forced Z L count slots support
  have sub : ∀ y, T y ⊆ a ×ˢ b := fun _ => filter_subset _ _
  have traces : ∀ e ∈ a ×ˢ b, line (L e) := by
    intro e he
    obtain ⟨ea,eb⟩ := mem_product.mp he
    have h := (cell e.1 ea e.2 eb).2
    have eq : L e =
        insert e.1 (insert e.2 (U.filter fun y => t e.2 = u y*s e.1 + v y)) := by
      simp only [L,T,mem_filter,he,true_and]
    rw [eq]
    exact h
  exact dense X gc cap unique a b c d la lb lc ld na nb nc nd ab gap cd
    s t u v ai bi inj nz cell centre F picked share used bounds forced slots support
    (cost X gc cap a b c d la lb lc ld na nb nc nd ab gap cd T sub traces F picked unique share)
end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
