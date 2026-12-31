import OMAStatements.S_wp_1_3_2_3_conjecture
import Mathlib
/- H1 把前缀排除准则转为有限偏序上的计数结论。
   H2 至 H4 按添加最大元后的前驱集编码，逐段证明这个准则。 -/
namespace OMA.R_wp_1_3_2_3_conjecture_R4
open scoped Classical
open Finset
def H1 : Prop := (let L:=List ℕ;
let P (d:L)(s:List L):=
  let n:=d.length;
  (∀i (a:i<n),d[i]<2^i)∧
(∀i (a:i<n) j (b:j<n),d[j].testBit i=true→∀k,d[i].testBit k=true→d[j].testBit k=true)∧
s.Nodup∧(∀w,w∈s↔w.Perm (List.range n)∧∀i (a:i<n) j,d[i].testBit j=true→w.idxOf j<w.idxOf i)∧
∀i j,i<j→j<n→300000000*s.countP (fun w=>decide (w.idxOf j<w.idxOf i))≤100000003*s.length;
(∀d s,P d s→3≤d.length→(∃e:L,d=e++[2^e.length-1])→
let N:ℤ:=s.length
let p i:=d.getD i 0
let h i:=(s.map fun w=>(w.idxOf i:ℤ)+1).sum
let r (c:ℕ):List ℕ→ℕ:=@List.rec ℕ (fun _=>ℕ) 0 (fun i v n=>if (i::v).any c.testBit then n+1 else 0)
let m c:ℤ:=(s.map fun w=>Int.ofNat (r c w)).sum
((∀i,i<d.length→let b:=125*(h i-((i:ℤ)+1)*N); -211*N≤b∧b≤211*N∧(p i<8→h i≤37*N))∧
(d.count 0=2→200000000*h 0≤300000006*N)∧
∀i j,i<j→j<d.length→let x:ℤ:=(j-i:ℕ)
let y:=h j-h i
let u k:=h k-m (p k)
3*12500000*y+3*x*N≥25000000*x*N∧12*12500000*y+12*x*N≥12500000*(9*x-2)*N∧
((p j).testBit i=false→2000*y≥774*N+147*(u i+u j)∧(∀k,k=i∨k=j→5000*y≥2265*N+469*u k)∧
100000000*(3*y+15*(s.countP (fun w=>decide (w.idxOf j<w.idxOf i)):ℤ))+3*N≥700000000*N))∧((∀i j,i<j→j<d.length→(p j).testBit i=false→(∀k,(p j).testBit k=true→(p i).testBit k=true)→i<12→
12000000*(h j-h i)+12*N≥1000000*(4*N+3*(h i-m (p j)+(((List.range i).countP fun k=>(p i).testBit k&&decide (p j&&&p k=p j)):ℤ)*N)))∧
∀(n c j:ℕ),1≤j→j≤n→c<2^(n-1)→c∈d.drop n→n≤12→
let w:=j-(List.range n).countP c.testBit
1000000*(6*27345*h (j-1))≤1000000*(6*(20000*(j:ℤ)+60948)*N+6*7345*m c+27345*(if w<3 then 0 else 5*((w:ℤ)+3))*(s.countP (fun e=>@decide _ (Nat.decLt (e.findIdx fun i=>decide (n-1 ≤ i)) (r c e))):ℤ))+3*6*27345*N))→
∀d s,P d s→let c k:=∃(i j:ℕ)(a:j<d.length),i<k∧k≤j∧d[j].testBit i=false
c 1→c 3→False) →
∀ (P : Type) [Fintype P] [PartialOrder P], (∃ a b : P, ¬a ≤ b ∧ ¬b ≤ a) →
  let S := Finset.univ.filter (fun f : P ≃ Fin (Fintype.card P) => StrictMono f)
  0 < S.card ∧ ∃ x y : P, x ≠ y ∧
    S.card ≤ 3 * (S.filter fun f => f x < f y).card ∧
    3 * (S.filter fun f => f x < f y).card ≤ 2 * S.card

def H2 : Prop := let L:=List ℕ;
let P (d:L)(s:List L):=
  let n:=d.length;
  (∀i (a:i<n),d[i]<2^i)∧
(∀i (a:i<n) j (b:j<n),d[j].testBit i=true→∀k,d[i].testBit k=true→d[j].testBit k=true)∧
s.Nodup∧(∀w,w∈s↔w.Perm (List.range n)∧∀i (a:i<n) j,d[i].testBit j=true→w.idxOf j<w.idxOf i)∧
∀i j,i<j→j<n→300000000*s.countP (fun w=>decide (w.idxOf j<w.idxOf i))≤100000003*s.length;
(∀d s,P d s→3≤d.length→(∃e:L,d=e++[2^e.length-1])→
let N:ℤ:=s.length
let p i:=d.getD i 0
let h i:=(s.map fun w=>(w.idxOf i:ℤ)+1).sum
let r (c:ℕ):List ℕ→ℕ:=@List.rec ℕ (fun _=>ℕ) 0 (fun i v n=>if (i::v).any c.testBit then n+1 else 0)
let m c:ℤ:=(s.map fun w=>Int.ofNat (r c w)).sum
((∀i,i<d.length→let b:=125*(h i-((i:ℤ)+1)*N); -211*N≤b∧b≤211*N∧(p i<8→h i≤37*N))∧
(d.count 0=2→200000000*h 0≤300000006*N)∧
∀i j,i<j→j<d.length→let x:ℤ:=(j-i:ℕ)
let y:=h j-h i
let u k:=h k-m (p k)
3*12500000*y+3*x*N≥25000000*x*N∧12*12500000*y+12*x*N≥12500000*(9*x-2)*N∧
((p j).testBit i=false→2000*y≥774*N+147*(u i+u j)∧(∀k,k=i∨k=j→5000*y≥2265*N+469*u k)∧
100000000*(3*y+15*(s.countP (fun w=>decide (w.idxOf j<w.idxOf i)):ℤ))+3*N≥700000000*N))∧((∀i j,i<j→j<d.length→(p j).testBit i=false→(∀k,(p j).testBit k=true→(p i).testBit k=true)→i<12→
12000000*(h j-h i)+12*N≥1000000*(4*N+3*(h i-m (p j)+(((List.range i).countP fun k=>(p i).testBit k&&decide (p j&&&p k=p j)):ℤ)*N)))∧
∀(n c j:ℕ),1≤j→j≤n→c<2^(n-1)→c∈d.drop n→n≤12→
let w:=j-(List.range n).countP c.testBit
1000000*(6*27345*h (j-1))≤1000000*(6*(20000*(j:ℤ)+60948)*N+6*7345*m c+27345*(if w<3 then 0 else 5*((w:ℤ)+3))*(s.countP (fun e=>@decide _ (Nat.decLt (e.findIdx fun i=>decide (n-1 ≤ i)) (r c e))):ℤ))+3*6*27345*N))→
∀d s,P d s→let c k:=∃(i j:ℕ)(a:j<d.length),i<k∧k≤j∧d[j].testBit i=false
c 1→c 3→
let v:=Nat.rec (motive := fun _ => List ℕ) d (fun _ v => v ++ [2^v.length-1]) 100
v < [0,0,1,1,7,3,13,15,35,0,0,0,0] → False

def H3 : Prop := let L:=List ℕ;
let P (d:L)(s:List L):=
  let n:=d.length;
  (∀i (a:i<n),d[i]<2^i)∧
(∀i (a:i<n) j (b:j<n),d[j].testBit i=true→∀k,d[i].testBit k=true→d[j].testBit k=true)∧
s.Nodup∧(∀w,w∈s↔w.Perm (List.range n)∧∀i (a:i<n) j,d[i].testBit j=true→w.idxOf j<w.idxOf i)∧
∀i j,i<j→j<n→300000000*s.countP (fun w=>decide (w.idxOf j<w.idxOf i))≤100000003*s.length;
(∀d s,P d s→3≤d.length→(∃e:L,d=e++[2^e.length-1])→
let N:ℤ:=s.length
let p i:=d.getD i 0
let h i:=(s.map fun w=>(w.idxOf i:ℤ)+1).sum
let r (c:ℕ):List ℕ→ℕ:=@List.rec ℕ (fun _=>ℕ) 0 (fun i v n=>if (i::v).any c.testBit then n+1 else 0)
let m c:ℤ:=(s.map fun w=>Int.ofNat (r c w)).sum
((∀i,i<d.length→let b:=125*(h i-((i:ℤ)+1)*N); -211*N≤b∧b≤211*N∧(p i<8→h i≤37*N))∧
(d.count 0=2→200000000*h 0≤300000006*N)∧
∀i j,i<j→j<d.length→let x:ℤ:=(j-i:ℕ)
let y:=h j-h i
let u k:=h k-m (p k)
3*12500000*y+3*x*N≥25000000*x*N∧12*12500000*y+12*x*N≥12500000*(9*x-2)*N∧
((p j).testBit i=false→2000*y≥774*N+147*(u i+u j)∧(∀k,k=i∨k=j→5000*y≥2265*N+469*u k)∧
100000000*(3*y+15*(s.countP (fun w=>decide (w.idxOf j<w.idxOf i)):ℤ))+3*N≥700000000*N))∧((∀i j,i<j→j<d.length→(p j).testBit i=false→(∀k,(p j).testBit k=true→(p i).testBit k=true)→i<12→
12000000*(h j-h i)+12*N≥1000000*(4*N+3*(h i-m (p j)+(((List.range i).countP fun k=>(p i).testBit k&&decide (p j&&&p k=p j)):ℤ)*N)))∧
∀(n c j:ℕ),1≤j→j≤n→c<2^(n-1)→c∈d.drop n→n≤12→
let w:=j-(List.range n).countP c.testBit
1000000*(6*27345*h (j-1))≤1000000*(6*(20000*(j:ℤ)+60948)*N+6*7345*m c+27345*(if w<3 then 0 else 5*((w:ℤ)+3))*(s.countP (fun e=>@decide _ (Nat.decLt (e.findIdx fun i=>decide (n-1 ≤ i)) (r c e))):ℤ))+3*6*27345*N))→
∀d s,P d s→let c k:=∃(i j:ℕ)(a:j<d.length),i<k∧k≤j∧d[j].testBit i=false
c 1→c 3→
let v:=Nat.rec (motive := fun _ => List ℕ) d (fun _ v => v ++ [2^v.length-1]) 100
[0,0,1,1,7,3,13,15,35,0,0,0,0] ≤ v → v < [0,0,1,1,7,7,31,23,0,0,0,0,0] → False

def H4 : Prop := let L:=List ℕ;
let P (d:L)(s:List L):=
  let n:=d.length;
  (∀i (a:i<n),d[i]<2^i)∧
(∀i (a:i<n) j (b:j<n),d[j].testBit i=true→∀k,d[i].testBit k=true→d[j].testBit k=true)∧
s.Nodup∧(∀w,w∈s↔w.Perm (List.range n)∧∀i (a:i<n) j,d[i].testBit j=true→w.idxOf j<w.idxOf i)∧
∀i j,i<j→j<n→300000000*s.countP (fun w=>decide (w.idxOf j<w.idxOf i))≤100000003*s.length;
(∀d s,P d s→3≤d.length→(∃e:L,d=e++[2^e.length-1])→
let N:ℤ:=s.length
let p i:=d.getD i 0
let h i:=(s.map fun w=>(w.idxOf i:ℤ)+1).sum
let r (c:ℕ):List ℕ→ℕ:=@List.rec ℕ (fun _=>ℕ) 0 (fun i v n=>if (i::v).any c.testBit then n+1 else 0)
let m c:ℤ:=(s.map fun w=>Int.ofNat (r c w)).sum
((∀i,i<d.length→let b:=125*(h i-((i:ℤ)+1)*N); -211*N≤b∧b≤211*N∧(p i<8→h i≤37*N))∧
(d.count 0=2→200000000*h 0≤300000006*N)∧
∀i j,i<j→j<d.length→let x:ℤ:=(j-i:ℕ)
let y:=h j-h i
let u k:=h k-m (p k)
3*12500000*y+3*x*N≥25000000*x*N∧12*12500000*y+12*x*N≥12500000*(9*x-2)*N∧
((p j).testBit i=false→2000*y≥774*N+147*(u i+u j)∧(∀k,k=i∨k=j→5000*y≥2265*N+469*u k)∧
100000000*(3*y+15*(s.countP (fun w=>decide (w.idxOf j<w.idxOf i)):ℤ))+3*N≥700000000*N))∧((∀i j,i<j→j<d.length→(p j).testBit i=false→(∀k,(p j).testBit k=true→(p i).testBit k=true)→i<12→
12000000*(h j-h i)+12*N≥1000000*(4*N+3*(h i-m (p j)+(((List.range i).countP fun k=>(p i).testBit k&&decide (p j&&&p k=p j)):ℤ)*N)))∧
∀(n c j:ℕ),1≤j→j≤n→c<2^(n-1)→c∈d.drop n→n≤12→
let w:=j-(List.range n).countP c.testBit
1000000*(6*27345*h (j-1))≤1000000*(6*(20000*(j:ℤ)+60948)*N+6*7345*m c+27345*(if w<3 then 0 else 5*((w:ℤ)+3))*(s.countP (fun e=>@decide _ (Nat.decLt (e.findIdx fun i=>decide (n-1 ≤ i)) (r c e))):ℤ))+3*6*27345*N))→
∀d s,P d s→let c k:=∃(i j:ℕ)(a:j<d.length),i<k∧k≤j∧d[j].testBit i=false
c 1→c 3→
let v:=Nat.rec (motive := fun _ => List ℕ) d (fun _ v => v ++ [2^v.length-1]) 100
[0,0,1,1,7,7,31,23,0,0,0,0,0] ≤ v → False

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wp_1_3_2_3_conjecture.main := by
  intro h1 h2 h3 h4 P po ft nt
  have h := h1 (fun estimates d s order left right => by
    let v := Nat.rec (motive := fun _ => List ℕ) d (fun _ v => v ++ [2^v.length-1]) 100
    rcases lt_or_ge v [0,0,1,1,7,3,13,15,35,0,0,0,0] with a | a
    · exact h2 estimates d s order left right a
    rcases lt_or_ge v [0,0,1,1,7,7,31,23,0,0,0,0,0] with b | b
    · exact h3 estimates d s order left right a b
    exact h4 estimates d s order left right b)
  let Q := Shrink.{0} P
  let d : Q ≃ P := (equivShrink.{0} P).symm
  let : PartialOrder Q := PartialOrder.lift d d.injective
  let : Fintype Q := Fintype.ofEquiv P d.symm
  let e : Q ≃o P := ⟨d,Iff.rfl⟩
  push Not at nt
  obtain ⟨a,b,ab,ba⟩ := nt
  obtain ⟨i,rfl⟩ := e.surjective a
  obtain ⟨j,rfl⟩ := e.surjective b
  let ordersP := univ.filter (fun f : P ≃ Fin (Fintype.card P) => StrictMono f)
  let precedesP (x y : P) := ordersP.filter (fun f => f x < f y)
  let ordersQ := univ.filter (fun f : Q ≃ Fin (Fintype.card Q) => StrictMono f)
  let precedesQ (x y : Q) := ordersQ.filter (fun f => f x < f y)
  let k := Fin.castOrderIso (Fintype.card_congr e.toEquiv)
  let E : (Q ≃ Fin (Fintype.card Q)) ≃ (P ≃ Fin (Fintype.card P)) := Equiv.equivCongr e.toEquiv k.toEquiv
  have app (r : (Q ≃ Fin (Fintype.card Q))) (x : Q) : E r (e x) = k (r x) := by
    change k (r (e.symm (e x))) = k (r x)
    rw [e.symm_apply_apply]
  have mono (r : (Q ≃ Fin (Fintype.card Q))) : StrictMono (E r) ↔ StrictMono r := by
    constructor
    · intro m x y hxy
      simpa only [app, OrderIso.lt_iff_lt] using m (e.strictMono hxy)
    · intro m
      exact k.strictMono.comp (m.comp e.symm.strictMono)
  have card (A : (P ≃ Fin (Fintype.card P)) → Prop) :
      ((ordersP).filter A).card = ((ordersQ).filter fun f => A (E f)).card := by
    symm
    refine card_bij' (fun f _ => E f) (fun g _ => E.symm g) ?_ ?_ ?_ ?_
    · intro r hr
      simpa only [ordersP, ordersQ, mem_filter, mem_univ, true_and, mono] using hr
    · intro s hs
      obtain ⟨r,rfl⟩ := E.surjective s
      simpa only [ordersP, ordersQ, mem_filter, mem_univ, true_and, mono, Equiv.symm_apply_apply] using hs
    · exact fun f _ => E.symm_apply_apply f
    · exact fun g _ => E.apply_symm_apply g
  obtain ⟨hp,x,y,ne,lo,hi⟩ := h Q ⟨i,j,fun t => ab (e.monotone t),fun t => ba (e.monotone t)⟩
  change 0 < (ordersQ).card at hp
  change (ordersQ).card ≤ 3 * (precedesQ x y).card at lo
  change 3 * (precedesQ x y).card ≤ 2 * (ordersQ).card at hi
  have total : (ordersP).card = (ordersQ).card := by simpa using card (fun _ => True)
  have pair : (precedesP (e x) (e y)).card = (precedesQ x y).card := by
    convert card (fun f => f (e x) < f (e y)) using 1 <;>
      apply congrArg Finset.card <;> ext r <;>
      simp only [precedesP, precedesQ, mem_filter, app, OrderIso.lt_iff_lt]


  refine ⟨e x,e y,e.injective.ne ne,?_⟩
  change 1 / 3 ≤ ((precedesP (e x) (e y)).card : ℚ) / (ordersP).card ∧
    ((precedesP (e x) (e y)).card : ℚ) / (ordersP).card ≤ 2 / 3
  rw [total,pair]
  have den : 0 < ((ordersQ).card : ℚ) := by exact_mod_cast hp
  rw [le_div_iff₀ den,div_le_iff₀ den]
  have l : ((ordersQ).card : ℚ) ≤ 3 * (precedesQ x y).card := by exact_mod_cast lo
  have u : 3 * ((precedesQ x y).card : ℚ) ≤ 2 * (ordersQ).card := by exact_mod_cast hi
  constructor <;> linarith

end OMA.R_wp_1_3_2_3_conjecture_R4
